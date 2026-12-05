"""Compositional random typed program generator, pure-Python reference evaluator,
and multi-module Roc emitter (`Lib.roc` + `app.roc`) for `static-dispatch-methods`.

Exercises Roc's static method dispatch, `where` clauses (single, multi-method,
multi-variable, aliases, open-record rest constraints, and unannotated inference),
polymorphic methods (`score`, `combine`, `to_str`, `is_eq`, `to_inspect`, `map`),
derived methods (`is_eq : _`, `to_hash : _`, `map : _`) including large 256+ tag
unions, polymorphic-callable method aliases (`to_inspect = poly_show`,
`is_eq = poly_eq`), record defaulted fields (`??`) and optional fields (`?:`),
higher-order method-forwarding closures (`|x| x.score()`), closures stored in
records and returned from factories, nested generic nominals (`Boxed(a)`,
`Pair(a, b)`, `Tagged(a)`), and cross-module dispatch (`Lib.roc` <-> `app.roc`).

Strictly compositional: no catalog-style handwritten scenario emitters.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import random
from typing import Any

I64_MIN = -(1 << 63)
I64_MAX = (1 << 63) - 1


def _check_i64(v: int) -> int:
    if v < I64_MIN or v > I64_MAX:
        raise OverflowError(f"I64 overflow in reference evaluator: {v}")
    return v


def roc_str(s: str) -> str:
    """Emit a Roc string literal safely escaping quotes, backslashes, and `$`."""
    out = ['"']
    for ch in s:
        c = ord(ch)
        if ch in '"\\$' or c < 0x20 or c >= 0x7F:
            out.append(f"\\u({c:x})")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def roc_i64(n: int) -> str:
    if n < 0:
        return f"(-{-n}.I64)"
    return f"{n}.I64"


# ---------------------------------------------------------------------------
# Type AST
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PrimTy:
    name: str  # "I64" | "Str" | "Bool"


@dataclass(frozen=True)
class StructRecTy:
    fields: tuple[tuple[str, Any], ...]  # sorted (field_name, Ty)


@dataclass(frozen=True)
class OptRecTy:
    alias_name: str  # refers to OptRecDecl


@dataclass(frozen=True)
class StructUnionTy:
    tags: tuple[tuple[str, tuple[Any, ...]], ...]  # sorted (TagName, (Ty, ...))


@dataclass(frozen=True)
class MonoNomTy:
    decl_name: str  # refers to MonoNomDecl


@dataclass(frozen=True)
class GenNomTy:
    kind: str  # "Boxed" | "Pair" | "Tagged"
    args: tuple[Any, ...]


Ty = PrimTy | StructRecTy | OptRecTy | StructUnionTy | MonoNomTy | GenNomTy

TY_I64 = PrimTy("I64")
TY_STR = PrimTy("Str")
TY_BOOL = PrimTy("Bool")


# ---------------------------------------------------------------------------
# Type & Helper Declarations
# ---------------------------------------------------------------------------


@dataclass
class DefaultFieldSpec:
    name: str
    ty: PrimTy
    default_val: Any  # int | str | bool


@dataclass
class MonoNomDecl:
    name: str
    in_lib: bool
    backing: str  # "rec" | "tuple" | "union" | "big_union"
    # For "rec": required fields + optional defaulted fields
    req_fields: tuple[tuple[str, PrimTy], ...] = ()
    default_fields: tuple[DefaultFieldSpec, ...] = ()
    # For "tuple": 2 primitive fields
    tuple_tys: tuple[PrimTy, PrimTy] = (TY_I64, TY_STR)
    # For "union" / "big_union": list of (TagName, tuple[PrimTy, ...])
    tags: tuple[tuple[str, tuple[PrimTy, ...]], ...] = ()
    # Method configuration
    score_weights: tuple[int, ...] = (1, 2, 3)
    score_bias: int = 0
    has_combine: bool = True
    is_eq_mode: str = "derived"  # "derived" | "custom_struct" | "custom_score" | "poly_alias" | "computed_alias"
    with_to_hash: bool = False
    to_inspect_mode: str = "default"  # "default" | "custom" | "poly_alias" | "const_alias" | "computed_alias"
    inspect_prefix: str = "Nom"
    str_prefix: str = "N"

    def qual_name(self, from_lib: bool) -> str:
        if self.in_lib and not from_lib:
            return f"Lib.{self.name}"
        return self.name


@dataclass
class GenNomDecl:
    kind: str  # "Boxed" | "Pair" | "Tagged"
    in_lib: bool
    score_mul: int
    score_bias: int
    to_inspect_mode: str  # "default" | "custom"
    str_prefix: str
    inspect_prefix: str

    def qual_name(self, from_lib: bool) -> str:
        if self.in_lib and not from_lib:
            return f"Lib.{self.kind}"
        return self.kind


@dataclass
class OptRecDecl:
    name: str
    in_lib: bool
    req_fields: tuple[tuple[str, PrimTy], ...]
    opt_fields: tuple[tuple[str, PrimTy, Any], ...]  # (name, ty, fallback_val)

    def qual_name(self, from_lib: bool) -> str:
        if self.in_lib and not from_lib:
            return f"Lib.{self.name}"
        return self.name


# ---------------------------------------------------------------------------
# Expression AST (compositional values + dispatch observations)
# ---------------------------------------------------------------------------


@dataclass
class ValExpr:
    kind: str
    ty: Ty
    data: dict[str, Any]


@dataclass
class CaseSpec:
    case_id: int
    kind: str  # "score" | "to_str" | "eq" | "multi" | "opt_read" | "to_inspect_method" | "str_inspect"
    data: dict[str, Any]


@dataclass
class Expectation:
    """Reference expectation for one output line."""
    case_id: int
    mode: str  # "exact" | "inspect"
    exact_value: str | None = None
    # For mode == "inspect": concrete substrings that MUST appear, and forbid "{}"
    must_contain: tuple[str, ...] = ()
    forbid_empty_record: bool = True


@dataclass
class Program:
    seed: int
    mono_noms: list[MonoNomDecl]
    gen_noms: dict[str, GenNomDecl]
    opt_recs: list[OptRecDecl]
    cases: list[CaseSpec]
    poly_show_prefix: str = "SHOW:"
    const_inspect_tag: str = "CONST_INS"
    # Module placement of polymorphic helpers (True -> Lib.roc, False -> app.roc)
    helper_in_lib: dict[str, bool] = field(default_factory=dict)

    def mono(self, name: str) -> MonoNomDecl:
        for d in self.mono_noms:
            if d.name == name:
                return d
        raise KeyError(name)

    def opt_rec(self, name: str) -> OptRecDecl:
        for d in self.opt_recs:
            if d.name == name:
                return d
        raise KeyError(name)


# ---------------------------------------------------------------------------
# Capability predicates over Ty
# ---------------------------------------------------------------------------


def has_score(prog: Program, ty: Ty) -> bool:
    if isinstance(ty, MonoNomTy):
        return True
    if isinstance(ty, GenNomTy):
        return all(has_score(prog, a) for a in ty.args)
    return False


def has_to_str(prog: Program, ty: Ty) -> bool:
    if isinstance(ty, PrimTy):
        return ty.name in ("I64", "Str")
    if isinstance(ty, MonoNomTy):
        return True
    if isinstance(ty, GenNomTy):
        return all(has_to_str(prog, a) for a in ty.args)
    return False


def has_combine(prog: Program, ty: Ty) -> bool:
    if isinstance(ty, MonoNomTy):
        return prog.mono(ty.decl_name).has_combine
    if isinstance(ty, GenNomTy):
        if ty.kind in ("Boxed", "Pair"):
            return all(has_combine(prog, a) for a in ty.args)
        return False
    return False


def has_is_eq(prog: Program, ty: Ty) -> bool:
    # All generated types support is_eq (primitives, structural recs/unions, opt recs, all nominals).
    return True


def has_to_inspect_method(prog: Program, ty: Ty) -> bool:
    if isinstance(ty, MonoNomTy):
        return prog.mono(ty.decl_name).to_inspect_mode != "default"
    if isinstance(ty, GenNomTy):
        return prog.gen_noms[ty.kind].to_inspect_mode != "default"
    return False


def has_req_i64_field(prog: Program, ty: Ty) -> bool:
    """Whether `ty` is a record or nominal record with a required `req : I64` field."""
    if isinstance(ty, StructRecTy):
        return any(k == "req" and t == TY_I64 for k, t in ty.fields)
    if isinstance(ty, MonoNomTy):
        d = prog.mono(ty.decl_name)
        return d.backing == "rec" and any(k == "req" and t == TY_I64 for k, t in d.req_fields)
    return False


def emit_ty(prog: Program, ty: Ty, *, from_lib: bool) -> str:
    if isinstance(ty, PrimTy):
        return ty.name
    if isinstance(ty, StructRecTy):
        inner = ", ".join(f"{k} : {emit_ty(prog, t, from_lib=from_lib)}" for k, t in ty.fields)
        return "{ " + inner + " }"
    if isinstance(ty, OptRecTy):
        return prog.opt_rec(ty.alias_name).qual_name(from_lib)
    if isinstance(ty, StructUnionTy):
        parts = []
        for tag, ptys in ty.tags:
            if ptys:
                ps = ", ".join(emit_ty(prog, t, from_lib=from_lib) for t in ptys)
                parts.append(f"{tag}({ps})")
            else:
                parts.append(tag)
        return "[" + ", ".join(parts) + "]"
    if isinstance(ty, MonoNomTy):
        return prog.mono(ty.decl_name).qual_name(from_lib)
    if isinstance(ty, GenNomTy):
        qn = prog.gen_noms[ty.kind].qual_name(from_lib)
        args = ", ".join(emit_ty(prog, a, from_lib=from_lib) for a in ty.args)
        return f"{qn}({args})"
    raise TypeError(ty)


# ---------------------------------------------------------------------------
# Pure-Python Reference Evaluator
# ---------------------------------------------------------------------------


def _prim_score_term(ty: PrimTy, v: Any) -> int:
    if ty.name == "I64":
        return int(v)
    if ty.name == "Str":
        return len(v.encode("utf-8"))
    if ty.name == "Bool":
        return 1 if v else 0
    raise ValueError(ty)


def _prim_to_str(ty: PrimTy, v: Any) -> str:
    if ty.name == "I64":
        return str(int(v))
    if ty.name == "Str":
        return str(v)
    if ty.name == "Bool":
        return "True" if v else "False"
    raise ValueError(ty)


def _prim_combine(ty: PrimTy, a: Any, b: Any) -> Any:
    if ty.name == "I64":
        return _check_i64(a + b)
    if ty.name == "Str":
        # Keep strings bounded when combining repeatedly
        return str(a) + str(b)
    if ty.name == "Bool":
        return bool(a) != bool(b)
    raise ValueError(ty)


def ref_score(prog: Program, ty: Ty, val: Any) -> int:
    if isinstance(ty, MonoNomTy):
        d = prog.mono(ty.decl_name)
        acc = d.score_bias
        if d.backing == "rec":
            all_fields = [(k, t) for k, t in d.req_fields] + [(df.name, df.ty) for df in d.default_fields]
            for idx, (fname, fty) in enumerate(all_fields):
                w = d.score_weights[idx % len(d.score_weights)]
                acc = _check_i64(acc + w * _prim_score_term(fty, val[fname]))
            return acc
        if d.backing == "tuple":
            for idx, fty in enumerate(d.tuple_tys):
                w = d.score_weights[idx % len(d.score_weights)]
                acc = _check_i64(acc + w * _prim_score_term(fty, val[idx]))
            return acc
        if d.backing in ("union", "big_union"):
            tag, payloads = val
            tag_idx = next(i for i, (tname, _) in enumerate(d.tags) if tname == tag)
            ptys = d.tags[tag_idx][1]
            acc = _check_i64(acc + tag_idx * 3)
            for idx, (pty, pv) in enumerate(zip(ptys, payloads)):
                w = d.score_weights[idx % len(d.score_weights)]
                acc = _check_i64(acc + w * _prim_score_term(pty, pv))
            return acc
    if isinstance(ty, GenNomTy):
        gd = prog.gen_noms[ty.kind]
        if ty.kind == "Boxed":
            return _check_i64(gd.score_mul * ref_score(prog, ty.args[0], val[1]) + gd.score_bias)
        if ty.kind == "Pair":
            s1 = ref_score(prog, ty.args[0], val["first"])
            s2 = ref_score(prog, ty.args[1], val["second"])
            return _check_i64(gd.score_mul * s1 + s2 + gd.score_bias)
        if ty.kind == "Tagged":
            tag = val[0]
            if tag == "Empty":
                return gd.score_bias
            if tag == "Single":
                return _check_i64(gd.score_mul * ref_score(prog, ty.args[0], val[1]) + gd.score_bias + 1)
            if tag == "Weighted":
                return _check_i64(gd.score_mul * ref_score(prog, ty.args[0], val[1]) + val[2] + gd.score_bias)
    raise ValueError(f"type has no score: {ty}")


def ref_to_str(prog: Program, ty: Ty, val: Any) -> str:
    if isinstance(ty, PrimTy):
        if ty.name in ("I64", "Str"):
            return _prim_to_str(ty, val)
        raise ValueError(f"Bool has no to_str")
    if isinstance(ty, MonoNomTy):
        d = prog.mono(ty.decl_name)
        if d.backing == "rec":
            all_fields = [(k, t) for k, t in d.req_fields] + [(df.name, df.ty) for df in d.default_fields]
            parts = [f"{fname}={_prim_to_str(fty, val[fname])}" for fname, fty in all_fields]
            return f"{d.str_prefix}(" + ",".join(parts) + ")"
        if d.backing == "tuple":
            p0 = _prim_to_str(d.tuple_tys[0], val[0])
            p1 = _prim_to_str(d.tuple_tys[1], val[1])
            return f"{d.str_prefix}({p0},{p1})"
        if d.backing in ("union", "big_union"):
            tag, payloads = val
            if d.backing == "big_union":
                if payloads:
                    return f"{d.str_prefix}:{tag}({payloads[0]})"
                return f"{d.str_prefix}:{tag}"
            tag_idx = next(i for i, (tname, _) in enumerate(d.tags) if tname == tag)
            ptys = d.tags[tag_idx][1]
            if ptys:
                ps = ",".join(_prim_to_str(pt, pv) for pt, pv in zip(ptys, payloads))
                return f"{d.str_prefix}:{tag}({ps})"
            return f"{d.str_prefix}:{tag}"
    if isinstance(ty, GenNomTy):
        gd = prog.gen_noms[ty.kind]
        if ty.kind == "Boxed":
            return f"{gd.str_prefix}({ref_to_str(prog, ty.args[0], val[1])})"
        if ty.kind == "Pair":
            s1 = ref_to_str(prog, ty.args[0], val["first"])
            s2 = ref_to_str(prog, ty.args[1], val["second"])
            return f"{gd.str_prefix}({s1}|{s2})"
        if ty.kind == "Tagged":
            tag = val[0]
            if tag == "Empty":
                return f"{gd.str_prefix}:E"
            if tag == "Single":
                return f"{gd.str_prefix}:S({ref_to_str(prog, ty.args[0], val[1])})"
            if tag == "Weighted":
                return f"{gd.str_prefix}:W({ref_to_str(prog, ty.args[0], val[1])},{val[2]})"
    raise ValueError(f"type has no to_str: {ty}")


def ref_combine(prog: Program, ty: Ty, a: Any, b: Any) -> Any:
    if isinstance(ty, MonoNomTy):
        d = prog.mono(ty.decl_name)
        assert d.has_combine
        if d.backing == "rec":
            out: dict[str, Any] = {}
            for k, t in d.req_fields:
                out[k] = _prim_combine(t, a[k], b[k])
            for df in d.default_fields:
                out[df.name] = _prim_combine(df.ty, a[df.name], b[df.name])
            return out
        if d.backing == "tuple":
            return (
                _prim_combine(d.tuple_tys[0], a[0], b[0]),
                _prim_combine(d.tuple_tys[1], a[1], b[1]),
            )
        if d.backing == "union":
            # Deterministic union combine: keep the tag with higher score (tie -> left)
            sa = ref_score(prog, ty, a)
            sb = ref_score(prog, ty, b)
            return a if sa >= sb else b
    if isinstance(ty, GenNomTy):
        if ty.kind == "Boxed":
            return ("Boxed", ref_combine(prog, ty.args[0], a[1], b[1]))
        if ty.kind == "Pair":
            return {
                "first": ref_combine(prog, ty.args[0], a["first"], b["first"]),
                "second": ref_combine(prog, ty.args[1], a["second"], b["second"]),
            }
    raise ValueError(f"type has no combine: {ty}")


def ref_is_eq(prog: Program, ty: Ty, a: Any, b: Any) -> bool:
    if isinstance(ty, PrimTy):
        return a == b
    if isinstance(ty, StructRecTy):
        return all(ref_is_eq(prog, ft, a[fn], b[fn]) for fn, ft in ty.fields)
    if isinstance(ty, OptRecTy):
        od = prog.opt_rec(ty.alias_name)
        for fn, ft in od.req_fields:
            if a[fn] != b[fn]:
                return False
        for fn, ft, _ in od.opt_fields:
            pa = fn in a
            pb = fn in b
            if pa != pb:
                return False
            if pa and a[fn] != b[fn]:
                return False
        return True
    if isinstance(ty, StructUnionTy):
        ta, pa = a
        tb, pb = b
        if ta != tb:
            return False
        ptys = dict(ty.tags)[ta]
        return all(ref_is_eq(prog, pt, x, y) for pt, x, y in zip(ptys, pa, pb))
    if isinstance(ty, MonoNomTy):
        d = prog.mono(ty.decl_name)
        if d.is_eq_mode in ("custom_score", "poly_alias", "computed_alias"):
            return ref_score(prog, ty, a) == ref_score(prog, ty, b)
        # derived or custom_struct: exact structural equality
        if d.backing == "rec":
            all_fields = [(k, t) for k, t in d.req_fields] + [(df.name, df.ty) for df in d.default_fields]
            return all(a[k] == b[k] for k, _ in all_fields)
        if d.backing == "tuple":
            return a[0] == b[0] and a[1] == b[1]
        if d.backing in ("union", "big_union"):
            return a[0] == b[0] and a[1] == b[1]
    if isinstance(ty, GenNomTy):
        if ty.kind == "Boxed":
            return ref_is_eq(prog, ty.args[0], a[1], b[1])
        if ty.kind == "Pair":
            return ref_is_eq(prog, ty.args[0], a["first"], b["first"]) and ref_is_eq(
                prog, ty.args[1], a["second"], b["second"]
            )
        if ty.kind == "Tagged":
            if a[0] != b[0]:
                return False
            if a[0] == "Empty":
                return True
            if a[0] == "Single":
                return ref_is_eq(prog, ty.args[0], a[1], b[1])
            if a[0] == "Weighted":
                return ref_is_eq(prog, ty.args[0], a[1], b[1]) and a[2] == b[2]
    raise ValueError(f"cannot compare {ty}")


def ref_inspect_info(prog: Program, ty: Ty, val: Any) -> tuple[str | None, list[str]]:
    """Return (exact_str_or_None, must_contain_tokens) for Str.inspect(val)."""
    if isinstance(ty, PrimTy):
        if ty.name == "I64":
            s = str(int(val))
            return (s, [s])
        if ty.name == "Bool":
            s = "True" if val else "False"
            return (s, [s])
        if ty.name == "Str":
            # Str.inspect wraps string in quotes; check inner token if non-empty
            toks = [val] if val else ['""']
            return (None, toks)
    if isinstance(ty, StructRecTy):
        toks: list[str] = []
        for fn, ft in ty.fields:
            toks.append(fn)
            _, sub = ref_inspect_info(prog, ft, val[fn])
            toks.extend(sub)
        return (None, toks)
    if isinstance(ty, OptRecTy):
        od = prog.opt_rec(ty.alias_name)
        toks = []
        for fn, ft in od.req_fields:
            toks.append(fn)
            _, sub = ref_inspect_info(prog, ft, val[fn])
            toks.extend(sub)
        for fn, ft, _ in od.opt_fields:
            toks.append(fn)
            if fn in val:
                _, sub = ref_inspect_info(prog, ft, val[fn])
                toks.extend(sub)
            else:
                toks.append("<missing>")
        return (None, toks)
    if isinstance(ty, StructUnionTy):
        tag, payloads = val
        ptys = dict(ty.tags)[tag]
        toks = [tag]
        for pt, pv in zip(ptys, payloads):
            _, sub = ref_inspect_info(prog, pt, pv)
            toks.extend(sub)
        return (None, toks)
    if isinstance(ty, MonoNomTy):
        d = prog.mono(ty.decl_name)
        if d.to_inspect_mode == "custom":
            exact = f"{d.inspect_prefix}<{ref_to_str(prog, ty, val)}>"
            return (exact, [exact])
        if d.to_inspect_mode == "poly_alias":
            exact = f"{prog.poly_show_prefix}{ref_to_str(prog, ty, val)}"
            return (exact, [exact])
        if d.to_inspect_mode == "computed_alias":
            exact = f"MK{d.inspect_prefix}:{ref_to_str(prog, ty, val)}"
            return (exact, [exact])
        if d.to_inspect_mode == "const_alias":
            exact = prog.const_inspect_tag
            return (exact, [exact])
        # Default compiler structural inspect
        toks = []
        if d.backing == "rec":
            all_fields = [(k, t) for k, t in d.req_fields] + [(df.name, df.ty) for df in d.default_fields]
            for fn, ft in all_fields:
                toks.append(fn)
                _, sub = ref_inspect_info(prog, ft, val[fn])
                toks.extend(sub)
        elif d.backing == "tuple":
            for ft, pv in zip(d.tuple_tys, val):
                _, sub = ref_inspect_info(prog, ft, pv)
                toks.extend(sub)
        elif d.backing in ("union", "big_union"):
            tag, payloads = val
            toks.append(tag)
            ptys = dict(d.tags)[tag]
            for pt, pv in zip(ptys, payloads):
                _, sub = ref_inspect_info(prog, pt, pv)
                toks.extend(sub)
        return (None, toks)
    if isinstance(ty, GenNomTy):
        gd = prog.gen_noms[ty.kind]
        if gd.to_inspect_mode == "custom":
            if ty.kind == "Boxed":
                ex, sub = ref_inspect_info(prog, ty.args[0], val[1])
                if ex is not None:
                    full = f"{gd.inspect_prefix}({ex})"
                    return (full, [full])
                return (None, [f"{gd.inspect_prefix}("] + sub)
            if ty.kind == "Pair":
                ex1, s1 = ref_inspect_info(prog, ty.args[0], val["first"])
                ex2, s2 = ref_inspect_info(prog, ty.args[1], val["second"])
                if ex1 is not None and ex2 is not None:
                    full = f"{gd.inspect_prefix}({ex1},{ex2})"
                    return (full, [full])
                return (None, [f"{gd.inspect_prefix}("] + s1 + s2)
            if ty.kind == "Tagged":
                tag = val[0]
                if tag == "Empty":
                    full = f"{gd.inspect_prefix}.E"
                    return (full, [full])
                if tag == "Single":
                    ex, sub = ref_inspect_info(prog, ty.args[0], val[1])
                    if ex is not None:
                        full = f"{gd.inspect_prefix}.S({ex})"
                        return (full, [full])
                    return (None, [f"{gd.inspect_prefix}.S("] + sub)
                if tag == "Weighted":
                    ex, sub = ref_inspect_info(prog, ty.args[0], val[1])
                    if ex is not None:
                        full = f"{gd.inspect_prefix}.W({ex},{val[2]})"
                        return (full, [full])
                    return (None, [f"{gd.inspect_prefix}.W(", str(val[2])] + sub)
        # Default structural inspect on generic nominal
        if ty.kind == "Boxed":
            _, sub = ref_inspect_info(prog, ty.args[0], val[1])
            return (None, ["Boxed"] + sub)
        if ty.kind == "Pair":
            _, s1 = ref_inspect_info(prog, ty.args[0], val["first"])
            _, s2 = ref_inspect_info(prog, ty.args[1], val["second"])
            return (None, ["first", "second"] + s1 + s2)
        if ty.kind == "Tagged":
            tag = val[0]
            if tag == "Empty":
                return (None, ["Empty"])
            if tag == "Single":
                _, sub = ref_inspect_info(prog, ty.args[0], val[1])
                return (None, ["Single"] + sub)
            if tag == "Weighted":
                _, sub = ref_inspect_info(prog, ty.args[0], val[1])
                return (None, ["Weighted", str(val[2])] + sub)
    return (None, [])


def eval_val(prog: Program, expr: ValExpr, env: dict[str, Any]) -> Any:
    k = expr.kind
    d = expr.data
    if k == "lit_i64":
        return d["val"]
    if k == "lit_str":
        return d["val"]
    if k == "lit_bool":
        return d["val"]
    if k == "var":
        return env[d["name"]]
    if k == "struct_rec":
        return {fn: eval_val(prog, fe, env) for fn, fe in d["fields"].items()}
    if k == "opt_rec":
        out = {fn: eval_val(prog, fe, env) for fn, fe in d["req"].items()}
        for fn, fe in d["opt"].items():
            out[fn] = eval_val(prog, fe, env)
        return out
    if k == "struct_union":
        return (d["tag"], tuple(eval_val(prog, pe, env) for pe in d["payloads"]))
    if k == "mono_rec":
        decl = prog.mono(d["decl"])
        out = {fn: eval_val(prog, fe, env) for fn, fe in d["req"].items()}
        for df in decl.default_fields:
            if df.name in d["supplied"]:
                out[df.name] = eval_val(prog, d["supplied"][df.name], env)
            else:
                out[df.name] = df.default_val
        return out
    if k == "mono_tuple":
        return (eval_val(prog, d["e0"], env), eval_val(prog, d["e1"], env))
    if k == "mono_tag":
        return (d["tag"], tuple(eval_val(prog, pe, env) for pe in d["payloads"]))
    if k == "gen_box":
        return ("Boxed", eval_val(prog, d["inner"], env))
    if k == "gen_pair":
        return {
            "first": eval_val(prog, d["first"], env),
            "second": eval_val(prog, d["second"], env),
        }
    if k == "gen_tagged":
        tag = d["tag"]
        if tag == "Empty":
            return ("Empty",)
        if tag == "Single":
            return ("Single", eval_val(prog, d["inner"], env))
        if tag == "Weighted":
            return ("Weighted", eval_val(prog, d["inner"], env), eval_val(prog, d["weight"], env))
    if k == "combine":
        lv = eval_val(prog, d["left"], env)
        rv = eval_val(prog, d["right"], env)
        return ref_combine(prog, expr.ty, lv, rv)
    if k == "map_box":
        bv = eval_val(prog, d["box"], env)
        inner_ty = d["box"].ty.args[0]
        fn_kind = d["fn_kind"]
        iv = bv[1]
        if fn_kind == "self_combine":
            return ("Boxed", ref_combine(prog, inner_ty, iv, iv))
        if fn_kind == "to_score":
            return ("Boxed", ref_score(prog, inner_ty, iv))
        if fn_kind == "to_str":
            return ("Boxed", ref_to_str(prog, inner_ty, iv))
        raise ValueError(fn_kind)
    if k == "map_tagged":
        tv = eval_val(prog, d["tagged"], env)
        inner_ty = d["tagged"].ty.args[0]
        fn_kind = d["fn_kind"]

        def apply_fn(iv: Any) -> Any:
            if fn_kind == "self_combine":
                return ref_combine(prog, inner_ty, iv, iv)
            if fn_kind == "to_score":
                return ref_score(prog, inner_ty, iv)
            if fn_kind == "to_str":
                return ref_to_str(prog, inner_ty, iv)
            raise ValueError(fn_kind)

        if tv[0] == "Empty":
            return ("Empty",)
        if tv[0] == "Single":
            return ("Single", apply_fn(tv[1]))
        if tv[0] == "Weighted":
            return ("Weighted", apply_fn(tv[1]), tv[2])
    if k == "if_expr":
        cv = eval_val(prog, d["cond"], env)
        return eval_val(prog, d["then"] if cv else d["else"], env)
    if k == "let_expr":
        bv = eval_val(prog, d["bound"], env)
        new_env = dict(env)
        new_env[d["name"]] = bv
        return eval_val(prog, d["body"], new_env)
    raise ValueError(f"unknown ValExpr kind: {k}")


def eval_case(prog: Program, case: CaseSpec) -> Expectation:
    d = case.data
    cid = case.case_id
    if case.kind == "score":
        v = eval_val(prog, d["expr"], {})
        sc = ref_score(prog, d["expr"].ty, v)
        path = d["path"]
        bias = d.get("bias", 0)
        if path in ("unann", "rec_closure", "factory"):
            sc = _check_i64(sc + bias)
        elif path == "compose_combine":
            v2 = ref_combine(prog, d["expr"].ty, v, v)
            sc = ref_score(prog, d["expr"].ty, v2)
        elif path == "list_sum":
            v2 = eval_val(prog, d["expr2"], {})
            sc = _check_i64(sc + ref_score(prog, d["expr2"].ty, v2))
        elif path == "open_rec":
            sc = _check_i64(sc + v["req"])
        return Expectation(cid, "exact", exact_value=f"c{cid} {sc}")

    if case.kind == "to_str":
        v = eval_val(prog, d["expr"], {})
        s = ref_to_str(prog, d["expr"].ty, v)
        path = d["path"]
        if path == "list_join":
            v2 = eval_val(prog, d["expr2"], {})
            s2 = ref_to_str(prog, d["expr2"].ty, v2)
            s = f"{s};{s2}"
        elif path == "multi_score_str":
            sc = ref_score(prog, d["expr"].ty, v)
            s = f"{s}#{sc}"
        return Expectation(cid, "exact", exact_value=f"c{cid} {s}")

    if case.kind == "eq":
        v1 = eval_val(prog, d["lhs"], {})
        v2 = eval_val(prog, d["rhs"], {})
        eq = ref_is_eq(prog, d["lhs"].ty, v1, v2)
        if d["path"] == "open_rec":
            eq = (v1["req"] == v2["req"]) and eq
        if d.get("negate", False):
            eq = not eq
        return Expectation(cid, "exact", exact_value=f"c{cid} {'True' if eq else 'False'}")

    if case.kind == "multi":
        va = eval_val(prog, d["a"], {})
        vb = eval_val(prog, d["b"], {})
        mode = d["mode"]
        if mode == "same_ty":
            sa = ref_score(prog, d["a"].ty, va)
            sb = ref_score(prog, d["b"].ty, vb)
            ta = ref_to_str(prog, d["a"].ty, va)
            eq = ref_is_eq(prog, d["a"].ty, va, vb)
            res = f"{sa}:{sb}:{ta}:{'T' if eq else 'F'}"
        else:  # "two_ty"
            sa = ref_score(prog, d["a"].ty, va)
            tb = ref_to_str(prog, d["b"].ty, vb)
            res = f"{sa}|{tb}"
        return Expectation(cid, "exact", exact_value=f"c{cid} {res}")

    if case.kind == "opt_read":
        od = prog.opt_rec(d["decl"])
        v1 = eval_val(prog, d["e1"], {})
        v2 = eval_val(prog, d["e2"], {})
        parts = []
        for fn, ft in od.req_fields:
            parts.append(_prim_to_str(ft, v1[fn]))
        for fn, ft, fb in od.opt_fields:
            actual = v1[fn] if fn in v1 else fb
            parts.append(_prim_to_str(ft, actual))
        eq = ref_is_eq(prog, OptRecTy(od.name), v1, v2)
        parts.append("T" if eq else "F")
        return Expectation(cid, "exact", exact_value=f"c{cid} " + "/".join(parts))

    if case.kind in ("to_inspect_method", "str_inspect"):
        v = eval_val(prog, d["expr"], {})
        exact, toks = ref_inspect_info(prog, d["expr"].ty, v)
        if exact is not None:
            return Expectation(cid, "exact", exact_value=f"c{cid} {exact}")
        # Deduplicate tokens preserving order
        seen: set[str] = set()
        uniq_toks = []
        for t in toks:
            if t and t not in seen:
                seen.add(t)
                uniq_toks.append(t)
        return Expectation(
            cid,
            "inspect",
            exact_value=None,
            must_contain=tuple(uniq_toks),
            forbid_empty_record=True,
        )

    if case.kind == "multi_inst":
        op = d["op"]
        if op == "score":
            exprs: list[ValExpr] = d["exprs"]
            parts = [str(ref_score(prog, e.ty, eval_val(prog, e, {}))) for e in exprs]
            return Expectation(cid, "exact", exact_value=f"c{cid} " + "/".join(parts))
        if op == "to_str":
            exprs = d["exprs"]
            parts = [ref_to_str(prog, e.ty, eval_val(prog, e, {})) for e in exprs]
            return Expectation(cid, "exact", exact_value=f"c{cid} " + "/".join(parts))
        if op == "eq":
            pairs: list[tuple[ValExpr, ValExpr]] = d["pairs"]
            parts = [
                "T" if ref_is_eq(prog, e1.ty, eval_val(prog, e1, {}), eval_val(prog, e2, {})) else "F"
                for e1, e2 in pairs
            ]
            return Expectation(cid, "exact", exact_value=f"c{cid} " + "/".join(parts))
        if op == "inspect":
            exprs = d["exprs"]
            exact_parts: list[str] = []
            all_exact = True
            toks: list[str] = []
            for e in exprs:
                ex, sub = ref_inspect_info(prog, e.ty, eval_val(prog, e, {}))
                if ex is None:
                    all_exact = False
                else:
                    exact_parts.append(ex)
                toks.extend(sub)
            if all_exact:
                return Expectation(cid, "exact", exact_value=f"c{cid} " + " || ".join(exact_parts))
            seen_t: set[str] = set()
            uniq_t = [t for t in toks if t and not (t in seen_t or seen_t.add(t))]
            return Expectation(
                cid,
                "inspect",
                exact_value=None,
                must_contain=tuple(uniq_t),
                forbid_empty_record=True,
            )
        raise ValueError(op)

    raise ValueError(f"unknown CaseSpec kind: {case.kind}")


def evaluate_program(prog: Program) -> list[Expectation]:
    return [eval_case(prog, c) for c in prog.cases]


# ---------------------------------------------------------------------------
# Compositional Random Program Generator
# ---------------------------------------------------------------------------

STR_POOL = ["a", "bc", "xyz", "k0", "roc", "m9", "ok", "hi", "val", "t1"]


def _rand_prim(rng: random.Random, ty: PrimTy) -> Any:
    if ty.name == "I64":
        return rng.randint(-15, 25)
    if ty.name == "Str":
        return rng.choice(STR_POOL)
    if ty.name == "Bool":
        return rng.choice([True, False])
    raise ValueError(ty)


def _gen_mono_noms(
    rng: random.Random,
    *,
    allow_big_union: bool = True,
    allow_computed_alias: bool = True,
) -> list[MonoNomDecl]:
    decls: list[MonoNomDecl] = []

    # 1. Always generate at least one defaulted-field nominal record (with `req : I64` for open-rec where)
    # 2. Generate 3-4 additional monomorphic nominals of random backing shapes
    backings = ["rec_def", "rec", "tuple", "union"]
    if rng.random() < 0.55:
        backings.append(rng.choice(["rec_def", "union", "tuple"]))
    if allow_big_union and rng.random() < 0.35:
        backings.append("big_union")
    rng.shuffle(backings)

    is_eq_modes = ["derived", "custom_struct", "custom_score", "poly_alias"]
    inspect_modes = ["default", "custom", "poly_alias", "const_alias"]
    if allow_computed_alias:
        is_eq_modes.append("computed_alias")
        inspect_modes.append("computed_alias")

    for idx, bkind in enumerate(backings):
        name = f"Nom{idx}"
        in_lib = rng.choice([True, False])
        # Guarantee cross-module mix: first two cover both modules
        if idx == 0:
            in_lib = True
        elif idx == 1:
            in_lib = False

        weights = tuple(rng.randint(1, 5) for _ in range(4))
        bias = rng.randint(-4, 7)

        if bkind in ("rec", "rec_def"):
            req_fields: list[tuple[str, PrimTy]] = [("req", TY_I64)]
            extra_ty = rng.choice([TY_I64, TY_STR, TY_BOOL])
            req_fields.append(("tag_f", extra_ty))
            req_fields.sort(key=lambda x: x[0])

            def_fields: list[DefaultFieldSpec] = []
            if bkind == "rec_def":
                n_def = rng.randint(1, 2)
                cand = [("def_a", TY_I64), ("def_b", TY_STR), ("def_c", TY_BOOL)]
                rng.shuffle(cand)
                for fn, ft in sorted(cand[:n_def], key=lambda x: x[0]):
                    def_fields.append(DefaultFieldSpec(fn, ft, _rand_prim(rng, ft)))

            eq_m = rng.choice(is_eq_modes)
            ins_m = rng.choice(inspect_modes)
            decls.append(
                MonoNomDecl(
                    name=name,
                    in_lib=in_lib,
                    backing="rec",
                    req_fields=tuple(req_fields),
                    default_fields=tuple(def_fields),
                    score_weights=weights,
                    score_bias=bias,
                    has_combine=True,
                    is_eq_mode=eq_m,
                    with_to_hash=(eq_m == "derived" and rng.random() < 0.5),
                    to_inspect_mode=ins_m,
                    inspect_prefix=f"IN{idx}",
                    str_prefix=f"N{idx}",
                )
            )
        elif bkind == "tuple":
            t0 = rng.choice([TY_I64, TY_STR])
            t1 = rng.choice([TY_I64, TY_STR, TY_BOOL])
            eq_m = rng.choice(is_eq_modes)
            ins_m = rng.choice(inspect_modes)
            decls.append(
                MonoNomDecl(
                    name=name,
                    in_lib=in_lib,
                    backing="tuple",
                    tuple_tys=(t0, t1),
                    score_weights=weights,
                    score_bias=bias,
                    has_combine=True,
                    is_eq_mode=eq_m,
                    with_to_hash=(eq_m == "derived" and rng.random() < 0.4),
                    to_inspect_mode=ins_m,
                    inspect_prefix=f"IT{idx}",
                    str_prefix=f"T{idx}",
                )
            )
        elif bkind == "union":
            n_tags = rng.randint(2, 4)
            tags: list[tuple[str, tuple[PrimTy, ...]]] = []
            for ti in range(n_tags):
                tname = f"U{idx}_{ti}"
                arity = rng.choices([0, 1, 2], weights=[30, 45, 25])[0]
                ptys = tuple(rng.choice([TY_I64, TY_STR, TY_BOOL]) for _ in range(arity))
                tags.append((tname, ptys))
            eq_m = rng.choice(is_eq_modes)
            ins_m = rng.choice(inspect_modes)
            decls.append(
                MonoNomDecl(
                    name=name,
                    in_lib=in_lib,
                    backing="union",
                    tags=tuple(tags),
                    score_weights=weights,
                    score_bias=bias,
                    has_combine=True,
                    is_eq_mode=eq_m,
                    with_to_hash=(eq_m == "derived" and rng.random() < 0.4),
                    to_inspect_mode=ins_m,
                    inspect_prefix=f"IU{idx}",
                    str_prefix=f"U{idx}",
                )
            )
        elif bkind == "big_union":
            # 258..268 tags (U16 discriminant) with derived is_eq : _ (exercises #13653)
            n_tags = rng.randint(258, 268)
            tags = []
            for ti in range(n_tags):
                tname = f"B{idx}_{ti}"
                ptys = (TY_I64,) if (ti % 8 == 0) else ()
                tags.append((tname, ptys))
            big_ins_modes = ["default", "custom", "poly_alias"]
            if allow_computed_alias:
                big_ins_modes.append("computed_alias")
            ins_m = rng.choice(big_ins_modes)
            decls.append(
                MonoNomDecl(
                    name=name,
                    in_lib=in_lib,
                    backing="big_union",
                    tags=tuple(tags),
                    score_weights=weights,
                    score_bias=bias,
                    has_combine=False,
                    is_eq_mode="derived",
                    with_to_hash=False,
                    to_inspect_mode=ins_m,
                    inspect_prefix=f"IB{idx}",
                    str_prefix=f"B{idx}",
                )
            )

    # Ensure at least one nominal uses poly_alias for to_inspect or is_eq so #13613-style
    # polymorphic callable bindings are exercised regularly
    if not any(d.to_inspect_mode == "poly_alias" for d in decls):
        decls[0].to_inspect_mode = "poly_alias"
    if not any(d.is_eq_mode == "poly_alias" for d in decls) and len(decls) > 1:
        if decls[1].backing != "big_union":
            decls[1].is_eq_mode = "poly_alias"
    return decls


def _gen_gen_noms(rng: random.Random) -> dict[str, GenNomDecl]:
    return {
        "Boxed": GenNomDecl(
            kind="Boxed",
            in_lib=rng.choice([True, False]),
            score_mul=rng.randint(1, 3),
            score_bias=rng.randint(1, 7),
            to_inspect_mode=rng.choice(["default", "custom"]),
            str_prefix="Bx",
            inspect_prefix="Boxed",
        ),
        "Pair": GenNomDecl(
            kind="Pair",
            in_lib=rng.choice([True, False]),
            score_mul=rng.randint(1, 3),
            score_bias=rng.randint(0, 5),
            to_inspect_mode=rng.choice(["default", "custom"]),
            str_prefix="Pr",
            inspect_prefix="Pair",
        ),
        "Tagged": GenNomDecl(
            kind="Tagged",
            in_lib=rng.choice([True, False]),
            score_mul=rng.randint(1, 3),
            score_bias=rng.randint(0, 6),
            to_inspect_mode=rng.choice(["default", "custom"]),
            str_prefix="Tg",
            inspect_prefix="Tagged",
        ),
    }


def _gen_opt_recs(rng: random.Random) -> list[OptRecDecl]:
    n = rng.randint(1, 2)
    out = []
    for i in range(n):
        req = (("base", TY_I64),)
        opt: list[tuple[str, PrimTy, Any]] = [
            ("extra", TY_I64, rng.randint(1, 9)),
            ("note", TY_STR, rng.choice(STR_POOL)),
        ]
        if i == 1:
            opt = opt[:1]
        out.append(OptRecDecl(name=f"OptRec{i}", in_lib=(i == 0 and rng.random() < 0.5), req_fields=req, opt_fields=tuple(opt)))
    return out


def _build_type_pool(rng: random.Random, prog: Program) -> list[Ty]:
    """Compositionally construct concrete types of depth 0..2 from the program's declarations."""
    pool: list[Ty] = [TY_I64, TY_STR, TY_BOOL]
    monos = [MonoNomTy(d.name) for d in prog.mono_noms]
    pool.extend(monos)
    pool.extend(OptRecTy(o.name) for o in prog.opt_recs)

    # Structural records & tag unions (some with `req : I64` for open-record dispatch!)
    for i in range(2):
        f2_ty = rng.choice([TY_STR, TY_BOOL, rng.choice(monos)])
        pool.append(StructRecTy(tuple(sorted([("req", TY_I64), (f"s{i}", f2_ty)], key=lambda x: x[0]))))
    pool.append(
        StructUnionTy(
            (
                ("Alpha", (TY_I64,)),
                ("Beta", (rng.choice(monos),)),
                ("Gamma", ()),
            )
        )
    )

    # Depth-1 generic nominals
    depth1: list[Ty] = []
    for _ in range(4):
        m1 = rng.choice(monos)
        m2 = rng.choice(monos)
        depth1.append(GenNomTy("Boxed", (m1,)))
        depth1.append(GenNomTy("Pair", (m1, m2)))
        depth1.append(GenNomTy("Tagged", (m1,)))
    # Also mix primitives inside generic nominals (have is_eq / to_str / Str.inspect)
    depth1.append(GenNomTy("Boxed", (TY_I64,)))
    depth1.append(GenNomTy("Pair", (TY_I64, TY_STR)))
    depth1.append(GenNomTy("Tagged", (TY_STR,)))
    pool.extend(depth1)

    # Depth-2 nested generic nominals (e.g. Boxed(Pair(Nom0, Tagged(Nom1))))
    for _ in range(4):
        inner = rng.choice(depth1)
        kind = rng.choice(["Boxed", "Pair", "Tagged"])
        if kind == "Pair":
            other = rng.choice(monos)
            pool.append(GenNomTy("Pair", (inner, other)))
        else:
            pool.append(GenNomTy(kind, (inner,)))

    # Deduplicate preserving order
    seen: set[Ty] = set()
    uniq: list[Ty] = []
    for t in pool:
        if t not in seen:
            seen.add(t)
            uniq.append(t)
    return uniq


def _gen_val_expr(
    rng: random.Random,
    prog: Program,
    ty: Ty,
    depth: int,
    var_counter: list[int],
) -> ValExpr:
    """Compositionally generate a well-typed value expression of type `ty`."""
    # Compositional wrappers at non-leaf depth
    if depth > 0:
        roll = rng.random()
        if roll < 0.14 and has_combine(prog, ty):
            left = _gen_val_expr(rng, prog, ty, depth - 1, var_counter)
            right = _gen_val_expr(rng, prog, ty, depth - 1, var_counter)
            via = rng.choice(["method", "where_fn", "unann_fn", "closure"])
            return ValExpr("combine", ty, {"left": left, "right": right, "via": via})
        if roll < 0.24:
            cond = _gen_val_expr(rng, prog, TY_BOOL, 0, var_counter)
            th = _gen_val_expr(rng, prog, ty, depth - 1, var_counter)
            el = _gen_val_expr(rng, prog, ty, depth - 1, var_counter)
            return ValExpr("if_expr", ty, {"cond": cond, "then": th, "else": el})
        if roll < 0.34 and has_combine(prog, ty):
            vid = var_counter[0]
            var_counter[0] += 1
            vname = f"lv_{vid}"
            bound = _gen_val_expr(rng, prog, ty, depth - 1, var_counter)
            body = ValExpr(
                "combine",
                ty,
                {"left": ValExpr("var", ty, {"name": vname}), "right": ValExpr("var", ty, {"name": vname}), "via": rng.choice(["method", "where_fn"])},
            )
            return ValExpr("let_expr", ty, {"name": vname, "bound": bound, "body": body})
        if isinstance(ty, GenNomTy) and ty.kind == "Boxed" and roll < 0.50:
            inner_ty = ty.args[0]
            if has_combine(prog, inner_ty):
                src = _gen_val_expr(rng, prog, ty, depth - 1, var_counter)
                return ValExpr("map_box", ty, {"box": src, "fn_kind": "self_combine"})
            if inner_ty == TY_I64:
                monos = [MonoNomTy(d.name) for d in prog.mono_noms]
                src_ty = GenNomTy("Boxed", (rng.choice(monos),))
                src = _gen_val_expr(rng, prog, src_ty, depth - 1, var_counter)
                return ValExpr("map_box", ty, {"box": src, "fn_kind": "to_score"})
            if inner_ty == TY_STR:
                monos = [MonoNomTy(d.name) for d in prog.mono_noms]
                src_ty = GenNomTy("Boxed", (rng.choice(monos),))
                src = _gen_val_expr(rng, prog, src_ty, depth - 1, var_counter)
                return ValExpr("map_box", ty, {"box": src, "fn_kind": "to_str"})
        if isinstance(ty, GenNomTy) and ty.kind == "Tagged" and roll < 0.50:
            inner_ty = ty.args[0]
            if has_combine(prog, inner_ty):
                src = _gen_val_expr(rng, prog, ty, depth - 1, var_counter)
                return ValExpr("map_tagged", ty, {"tagged": src, "fn_kind": "self_combine"})
            if inner_ty == TY_I64:
                monos = [MonoNomTy(d.name) for d in prog.mono_noms]
                src_ty = GenNomTy("Tagged", (rng.choice(monos),))
                src = _gen_val_expr(rng, prog, src_ty, depth - 1, var_counter)
                return ValExpr("map_tagged", ty, {"tagged": src, "fn_kind": "to_score"})
            if inner_ty == TY_STR:
                monos = [MonoNomTy(d.name) for d in prog.mono_noms]
                src_ty = GenNomTy("Tagged", (rng.choice(monos),))
                src = _gen_val_expr(rng, prog, src_ty, depth - 1, var_counter)
                return ValExpr("map_tagged", ty, {"tagged": src, "fn_kind": "to_str"})

    # Base value constructors
    if isinstance(ty, PrimTy):
        if ty.name == "I64":
            return ValExpr("lit_i64", ty, {"val": _rand_prim(rng, ty)})
        if ty.name == "Str":
            return ValExpr("lit_str", ty, {"val": _rand_prim(rng, ty)})
        if ty.name == "Bool":
            return ValExpr("lit_bool", ty, {"val": _rand_prim(rng, ty)})

    if isinstance(ty, StructRecTy):
        fdict = {fn: _gen_val_expr(rng, prog, ft, max(0, depth - 1), var_counter) for fn, ft in ty.fields}
        return ValExpr("struct_rec", ty, {"fields": fdict})

    if isinstance(ty, OptRecTy):
        od = prog.opt_rec(ty.alias_name)
        req = {fn: _gen_val_expr(rng, prog, ft, 0, var_counter) for fn, ft in od.req_fields}
        opt = {}
        for fn, ft, _ in od.opt_fields:
            if rng.random() < 0.5:
                opt[fn] = _gen_val_expr(rng, prog, ft, 0, var_counter)
        return ValExpr("opt_rec", ty, {"decl": od.name, "req": req, "opt": opt})

    if isinstance(ty, StructUnionTy):
        tname, ptys = rng.choice(ty.tags)
        payloads = [_gen_val_expr(rng, prog, pt, max(0, depth - 1), var_counter) for pt in ptys]
        return ValExpr("struct_union", ty, {"tag": tname, "payloads": payloads})

    if isinstance(ty, MonoNomTy):
        decl = prog.mono(ty.decl_name)
        if decl.backing == "rec":
            req = {fn: _gen_val_expr(rng, prog, ft, 0, var_counter) for fn, ft in decl.req_fields}
            supplied = {}
            for df in decl.default_fields:
                # 55% omit defaulted field (exercises default materialization!), 45% override it
                if rng.random() < 0.45:
                    supplied[df.name] = _gen_val_expr(rng, prog, df.ty, 0, var_counter)
            return ValExpr("mono_rec", ty, {"decl": decl.name, "req": req, "supplied": supplied})
        if decl.backing == "tuple":
            e0 = _gen_val_expr(rng, prog, decl.tuple_tys[0], 0, var_counter)
            e1 = _gen_val_expr(rng, prog, decl.tuple_tys[1], 0, var_counter)
            return ValExpr("mono_tuple", ty, {"decl": decl.name, "e0": e0, "e1": e1})
        if decl.backing in ("union", "big_union"):
            if decl.backing == "big_union":
                # Pick across low, mid, and high (>=256) tag indices to stress U16 discriminants!
                buckets = [0, 1, 8, 64, 128, 200, 255, 256, len(decl.tags) - 1]
                valid = [i for i in buckets if i < len(decl.tags)]
                ti = rng.choice(valid) if rng.random() < 0.7 else rng.randrange(len(decl.tags))
                tname, ptys = decl.tags[ti]
            else:
                tname, ptys = rng.choice(decl.tags)
            payloads = [_gen_val_expr(rng, prog, pt, 0, var_counter) for pt in ptys]
            return ValExpr("mono_tag", ty, {"decl": decl.name, "tag": tname, "payloads": payloads})

    if isinstance(ty, GenNomTy):
        if ty.kind == "Boxed":
            inner = _gen_val_expr(rng, prog, ty.args[0], max(0, depth - 1), var_counter)
            return ValExpr("gen_box", ty, {"inner": inner})
        if ty.kind == "Pair":
            e1 = _gen_val_expr(rng, prog, ty.args[0], max(0, depth - 1), var_counter)
            e2 = _gen_val_expr(rng, prog, ty.args[1], max(0, depth - 1), var_counter)
            return ValExpr("gen_pair", ty, {"first": e1, "second": e2})
        if ty.kind == "Tagged":
            tag = rng.choices(["Empty", "Single", "Weighted"], weights=[20, 40, 40])[0]
            if tag == "Empty":
                return ValExpr("gen_tagged", ty, {"tag": "Empty"})
            if tag == "Single":
                inner = _gen_val_expr(rng, prog, ty.args[0], max(0, depth - 1), var_counter)
                return ValExpr("gen_tagged", ty, {"tag": "Single", "inner": inner})
            inner = _gen_val_expr(rng, prog, ty.args[0], max(0, depth - 1), var_counter)
            w = _gen_val_expr(rng, prog, TY_I64, 0, var_counter)
            return ValExpr("gen_tagged", ty, {"tag": "Weighted", "inner": inner, "weight": w})

    raise ValueError(f"cannot generate value for {ty}")


def _gen_case(rng: random.Random, prog: Program, pool: list[Ty], case_id: int, force_kind: str | None = None) -> CaseSpec:
    vc = [0]
    score_tys = [t for t in pool if has_score(prog, t)]
    str_tys = [t for t in pool if has_to_str(prog, t)]
    ins_method_tys = [t for t in pool if has_to_inspect_method(prog, t)]

    kinds = ["score", "to_str", "eq", "multi", "opt_read", "str_inspect", "multi_inst"]
    weights = [20, 16, 18, 12, 8, 14, 16]
    if ins_method_tys:
        kinds.append("to_inspect_method")
        weights.append(12)

    kind = force_kind if force_kind is not None else rng.choices(kinds, weights=weights)[0]
    if kind == "to_inspect_method" and not ins_method_tys:
        kind = "str_inspect"

    if kind == "score":
        ty = rng.choice(score_tys)
        paths = [
            "method",
            "where_fn",
            "where_alias",
            "unann",
            "ho_closure",
            "ho_poly_val",
            "rec_closure",
            "factory",
            "list_sum",
        ]
        if isinstance(ty, MonoNomTy):
            paths.append("qualified")
        if has_combine(prog, ty):
            paths.append("compose_combine")
        if has_req_i64_field(prog, ty) and has_score(prog, ty):
            paths.append("open_rec")
        path = rng.choice(paths)
        expr = _gen_val_expr(rng, prog, ty, rng.randint(0, 2), vc)
        data: dict[str, Any] = {"expr": expr, "path": path, "bias": rng.randint(-5, 9)}
        if path == "list_sum":
            data["expr2"] = _gen_val_expr(rng, prog, ty, rng.randint(0, 1), vc)
        return CaseSpec(case_id, "score", data)

    if kind == "to_str":
        ty = rng.choice(str_tys)
        paths = ["method", "where_fn", "unann", "ho_closure", "ho_poly_val", "rec_closure", "list_join"]
        if has_score(prog, ty):
            paths.append("multi_score_str")
        path = rng.choice(paths)
        expr = _gen_val_expr(rng, prog, ty, rng.randint(0, 2), vc)
        data = {"expr": expr, "path": path}
        if path == "list_join":
            data["expr2"] = _gen_val_expr(rng, prog, ty, rng.randint(0, 1), vc)
        return CaseSpec(case_id, "to_str", data)

    if kind == "eq":
        ty = rng.choice(pool)
        paths = ["op_eq", "method_is_eq", "where_fn", "unann", "ho_closure", "ho_poly_val", "rec_closure"]
        if has_req_i64_field(prog, ty):
            paths.append("open_rec")
        path = rng.choice(paths)
        lhs = _gen_val_expr(rng, prog, ty, rng.randint(0, 1), vc)
        # Half the time build a sibling value that might match (e.g., same fields with explicit vs omitted defaults!)
        if isinstance(ty, MonoNomTy) and prog.mono(ty.decl_name).default_fields and rng.random() < 0.5:
            decl = prog.mono(ty.decl_name)
            # Construct explicit-defaults twin of an omitted-defaults record (or vice versa)
            req = {fn: _gen_val_expr(rng, prog, ft, 0, vc) for fn, ft in decl.req_fields}
            lhs = ValExpr("mono_rec", ty, {"decl": decl.name, "req": req, "supplied": {}})
            explicit_sup = {
                df.name: ValExpr(
                    {"I64": "lit_i64", "Str": "lit_str", "Bool": "lit_bool"}[df.ty.name],
                    df.ty,
                    {"val": df.default_val},
                )
                for df in decl.default_fields
            }
            rhs = ValExpr("mono_rec", ty, {"decl": decl.name, "req": req, "supplied": explicit_sup})
        elif rng.random() < 0.35:
            rhs = lhs
        else:
            rhs = _gen_val_expr(rng, prog, ty, rng.randint(0, 1), vc)
        negate = (path == "op_eq") and (rng.random() < 0.35)
        return CaseSpec(case_id, "eq", {"lhs": lhs, "rhs": rhs, "path": path, "negate": negate})

    if kind == "multi":
        mode = rng.choice(["same_ty", "two_ty"])
        if mode == "same_ty":
            both_tys = [t for t in pool if has_score(prog, t) and has_to_str(prog, t)]
            ty = rng.choice(both_tys)
            a = _gen_val_expr(rng, prog, ty, rng.randint(0, 1), vc)
            b = _gen_val_expr(rng, prog, ty, rng.randint(0, 1), vc)
            return CaseSpec(case_id, "multi", {"mode": "same_ty", "a": a, "b": b})
        ty_a = rng.choice(score_tys)
        ty_b = rng.choice(str_tys)
        a = _gen_val_expr(rng, prog, ty_a, rng.randint(0, 1), vc)
        b = _gen_val_expr(rng, prog, ty_b, rng.randint(0, 1), vc)
        return CaseSpec(case_id, "multi", {"mode": "two_ty", "a": a, "b": b})

    if kind == "opt_read":
        od = rng.choice(prog.opt_recs)
        ty = OptRecTy(od.name)
        e1 = _gen_val_expr(rng, prog, ty, 0, vc)
        e2 = _gen_val_expr(rng, prog, ty, 0, vc)
        return CaseSpec(case_id, "opt_read", {"decl": od.name, "e1": e1, "e2": e2})

    if kind == "to_inspect_method":
        ty = rng.choice(ins_method_tys)
        path = rng.choice(["method", "where_fn", "unann", "ho_closure", "rec_closure"])
        expr = _gen_val_expr(rng, prog, ty, rng.randint(0, 1), vc)
        return CaseSpec(case_id, "to_inspect_method", {"expr": expr, "path": path})

    if kind == "multi_inst":
        op = rng.choice(["score", "to_str", "eq", "inspect"])
        k = rng.randint(2, 3)
        if op == "score":
            chosen = rng.sample(score_tys, min(k, len(score_tys)))
            exprs = [_gen_val_expr(rng, prog, t, rng.randint(0, 1), vc) for t in chosen]
            return CaseSpec(case_id, "multi_inst", {"op": "score", "exprs": exprs})
        if op == "to_str":
            chosen = rng.sample(str_tys, min(k, len(str_tys)))
            exprs = [_gen_val_expr(rng, prog, t, rng.randint(0, 1), vc) for t in chosen]
            return CaseSpec(case_id, "multi_inst", {"op": "to_str", "exprs": exprs})
        if op == "eq":
            chosen = rng.sample(pool, min(k, len(pool)))
            pairs = []
            for t in chosen:
                e1 = _gen_val_expr(rng, prog, t, 0, vc)
                e2 = e1 if rng.random() < 0.4 else _gen_val_expr(rng, prog, t, 0, vc)
                pairs.append((e1, e2))
            return CaseSpec(case_id, "multi_inst", {"op": "eq", "pairs": pairs})
        # inspect
        chosen = rng.sample(pool, min(k, len(pool)))
        exprs = [_gen_val_expr(rng, prog, t, rng.randint(0, 1), vc) for t in chosen]
        return CaseSpec(case_id, "multi_inst", {"op": "inspect", "exprs": exprs})

    # str_inspect
    # Bias slightly toward nominals (including poly_alias and generic nominals) so #13613 is hit often
    ins_pool = [t for t in pool if isinstance(t, (MonoNomTy, GenNomTy, StructRecTy, StructUnionTy, OptRecTy))]
    ty = rng.choice(ins_pool if ins_pool and rng.random() < 0.85 else pool)
    path = rng.choice(["direct", "poly_fn", "unann", "ho_closure", "rec_closure"])
    expr = _gen_val_expr(rng, prog, ty, rng.randint(0, 1), vc)
    return CaseSpec(case_id, "str_inspect", {"expr": expr, "path": path})


def generate(
    seed: int,
    *,
    cases: int = 10,
    allow_big_union: bool = True,
    allow_computed_alias: bool = True,
) -> Program:
    rng = random.Random(seed)
    mono_noms = _gen_mono_noms(
        rng,
        allow_big_union=allow_big_union,
        allow_computed_alias=allow_computed_alias,
    )
    gen_noms = _gen_gen_noms(rng)
    opt_recs = _gen_opt_recs(rng)

    helper_names = [
        "poly_score",
        "poly_score_alias",
        "unann_score",
        "make_scorer",
        "poly_to_str",
        "unann_to_str",
        "poly_eq",
        "unann_eq",
        "poly_combine",
        "unann_combine",
        "poly_to_inspect",
        "unann_to_inspect",
        "poly_str_inspect",
        "unann_str_inspect",
        "apply1",
        "apply2",
        "compose",
        "sum_scores",
        "join_strs",
        "multi_same",
        "multi_two",
        "multi_score_str",
        "open_rec_eq",
        "open_rec_score",
    ]
    helper_in_lib = {h: rng.choice([True, False]) for h in helper_names}

    prog = Program(
        seed=seed,
        mono_noms=mono_noms,
        gen_noms=gen_noms,
        opt_recs=opt_recs,
        cases=[],
        poly_show_prefix=f"SH{seed % 97}:",
        const_inspect_tag=f"CINS{seed % 89}",
        helper_in_lib=helper_in_lib,
    )

    pool = _build_type_pool(rng, prog)

    # Guarantee coverage of core dispatch categories when cases >= 6, rest purely random
    forced: list[str | None] = []
    if cases >= 6:
        forced = ["score", "to_str", "eq", "str_inspect", "multi", "opt_read", "multi_inst"]
        if any(has_to_inspect_method(prog, t) for t in pool):
            forced.append("to_inspect_method")
        forced = forced[:cases]
        rng.shuffle(forced)
    while len(forced) < cases:
        forced.append(None)

    for i in range(cases):
        prog.cases.append(_gen_case(rng, prog, pool, i, force_kind=forced[i]))

    return prog


# ---------------------------------------------------------------------------
# Roc Source Emitter (`Lib.roc` + `app.roc`)
# ---------------------------------------------------------------------------


def _emit_prim_score_expr(ty: PrimTy, var: str) -> str:
    if ty.name == "I64":
        return var
    if ty.name == "Str":
        return f"{var}.count_utf8_bytes().to_i64_wrap()"
    if ty.name == "Bool":
        return f"(if {var} 1.I64 else 0.I64)"
    raise ValueError(ty)


def _emit_prim_to_str_expr(ty: PrimTy, var: str) -> str:
    if ty.name == "I64":
        return f"{var}.to_str()"
    if ty.name == "Str":
        return var
    if ty.name == "Bool":
        return f'(if {var} "True" else "False")'
    raise ValueError(ty)


def _emit_prim_combine_expr(ty: PrimTy, a: str, b: str) -> str:
    if ty.name == "I64":
        return f"({a} + {b})"
    if ty.name == "Str":
        return f"Str.concat({a}, {b})"
    if ty.name == "Bool":
        return f"({a} != {b})"
    raise ValueError(ty)


def _emit_prim_lit(ty: PrimTy, val: Any) -> str:
    if ty.name == "I64":
        return roc_i64(val)
    if ty.name == "Str":
        return roc_str(val)
    if ty.name == "Bool":
        return "True" if val else "False"
    raise ValueError(ty)


def _emit_mono_nom_decl(prog: Program, d: MonoNomDecl, indent: str) -> list[str]:
    I = indent
    I2 = indent + "\t"
    I3 = indent + "\t\t"
    lines: list[str] = []

    if d.backing == "rec":
        fparts = [f"{fn} : {ft.name}" for fn, ft in d.req_fields]
        for df in d.default_fields:
            fparts.append(f"{df.name} : {df.ty.name} ?? {_emit_prim_lit(df.ty, df.default_val)}")
        header = f"{I}{d.name} := {{ " + ", ".join(fparts) + " }.{"
    elif d.backing == "tuple":
        header = f"{I}{d.name} := ({d.tuple_tys[0].name}, {d.tuple_tys[1].name}).{{"
    else:
        tparts = []
        for tname, ptys in d.tags:
            if ptys:
                tparts.append(f"{tname}({', '.join(p.name for p in ptys)})")
            else:
                tparts.append(tname)
        header = f"{I}{d.name} := [" + ", ".join(tparts) + "].{"
    lines.append(header)

    # 1. score
    lines.append(f"{I2}score : {d.name} -> I64")
    if d.backing == "rec":
        all_fields = [(k, t) for k, t in d.req_fields] + [(df.name, df.ty) for df in d.default_fields]
        terms = [roc_i64(d.score_bias)]
        for idx, (fn, ft) in enumerate(all_fields):
            w = d.score_weights[idx % len(d.score_weights)]
            terms.append(f"({roc_i64(w)} * {_emit_prim_score_expr(ft, f'v.{fn}')})")
        lines.append(f"{I2}score = |v| " + " + ".join(terms))
    elif d.backing == "tuple":
        t0 = f"({roc_i64(d.score_weights[0])} * {_emit_prim_score_expr(d.tuple_tys[0], 'a')})"
        t1 = f"({roc_i64(d.score_weights[1])} * {_emit_prim_score_expr(d.tuple_tys[1], 'b')})"
        lines.append(f"{I2}score = |{d.name}.(a, b)| {roc_i64(d.score_bias)} + {t0} + {t1}")
    else:
        lines.append(f"{I2}score = |v| match v {{")
        for tidx, (tname, ptys) in enumerate(d.tags):
            if ptys:
                pvars = [f"p{pi}" for pi in range(len(ptys))]
                pat = f"{tname}({', '.join(pvars)})"
                terms = [roc_i64(d.score_bias + tidx * 3)]
                for pi, (pt, pv) in enumerate(zip(ptys, pvars)):
                    w = d.score_weights[pi % len(d.score_weights)]
                    terms.append(f"({roc_i64(w)} * {_emit_prim_score_expr(pt, pv)})")
                rhs = " + ".join(terms)
            else:
                pat = tname
                rhs = roc_i64(d.score_bias + tidx * 3)
            lines.append(f"{I3}{pat} => {rhs}")
        lines.append(f"{I2}}}")
    lines.append("")

    # 2. to_str
    lines.append(f"{I2}to_str : {d.name} -> Str")
    if d.backing == "rec":
        all_fields = [(k, t) for k, t in d.req_fields] + [(df.name, df.ty) for df in d.default_fields]
        parts = [f'"{fn}=" , {_emit_prim_to_str_expr(ft, f"v.{fn}")}' for fn, ft in all_fields]
        # Build via Str.join_with
        item_exprs = [f'Str.concat("{fn}=", {_emit_prim_to_str_expr(ft, f"v.{fn}")})' for fn, ft in all_fields]
        joined = f'Str.join_with([{", ".join(item_exprs)}], ",")'
        lines.append(f'{I2}to_str = |v| Str.concat("{d.str_prefix}(", Str.concat({joined}, ")"))')
    elif d.backing == "tuple":
        s0 = _emit_prim_to_str_expr(d.tuple_tys[0], "a")
        s1 = _emit_prim_to_str_expr(d.tuple_tys[1], "b")
        lines.append(f'{I2}to_str = |{d.name}.(a, b)| Str.concat("{d.str_prefix}(", Str.concat({s0}, Str.concat(",", Str.concat({s1}, ")"))))')
    else:
        lines.append(f"{I2}to_str = |v| match v {{")
        for tname, ptys in d.tags:
            if ptys:
                pvars = [f"p{pi}" for pi in range(len(ptys))]
                pat = f"{tname}({', '.join(pvars)})"
                pe = [_emit_prim_to_str_expr(pt, pv) for pt, pv in zip(ptys, pvars)]
                if len(pe) == 1:
                    inner = pe[0]
                else:
                    inner = f'Str.join_with([{", ".join(pe)}], ",")'
                rhs = f'Str.concat("{d.str_prefix}:{tname}(", Str.concat({inner}, ")"))'
            else:
                pat = tname
                rhs = roc_str(f"{d.str_prefix}:{tname}")
            lines.append(f"{I3}{pat} => {rhs}")
        lines.append(f"{I2}}}")
    lines.append("")

    # 3. combine (if supported)
    if d.has_combine:
        lines.append(f"{I2}combine : {d.name}, {d.name} -> {d.name}")
        if d.backing == "rec":
            all_fields = [(k, t) for k, t in d.req_fields] + [(df.name, df.ty) for df in d.default_fields]
            inits = [f"{fn}: {_emit_prim_combine_expr(ft, f'a.{fn}', f'b.{fn}')}" for fn, ft in all_fields]
            lines.append(f"{I2}combine = |a, b| {d.name}.{{ {', '.join(inits)} }}")
        elif d.backing == "tuple":
            c0 = _emit_prim_combine_expr(d.tuple_tys[0], "a0", "b0")
            c1 = _emit_prim_combine_expr(d.tuple_tys[1], "a1", "b1")
            lines.append(f"{I2}combine = |{d.name}.(a0, a1), {d.name}.(b0, b1)| {d.name}.({c0}, {c1})")
        elif d.backing == "union":
            lines.append(f"{I2}combine = |a, b| if a.score() >= b.score() a else b")
        lines.append("")

    # 4. is_eq (and optional to_hash)
    if d.is_eq_mode == "derived":
        lines.append(f"{I2}is_eq : _")
        if d.with_to_hash:
            lines.append(f"{I2}to_hash : _")
    elif d.is_eq_mode == "custom_score":
        lines.append(f"{I2}is_eq : {d.name}, {d.name} -> Bool")
        lines.append(f"{I2}is_eq = |a, b| a.score() == b.score()")
    elif d.is_eq_mode == "poly_alias":
        # Polymorphic callable binding! (like #13613)
        lines.append(f"{I2}is_eq = poly_eq_by_score")
    elif d.is_eq_mode == "computed_alias":
        lines.append(f"{I2}is_eq = make_eq_by_score(1.I64)")
    elif d.is_eq_mode == "custom_struct":
        lines.append(f"{I2}is_eq : {d.name}, {d.name} -> Bool")
        if d.backing == "rec":
            all_fields = [(k, t) for k, t in d.req_fields] + [(df.name, df.ty) for df in d.default_fields]
            cmps = [f"a.{fn} == b.{fn}" for fn, _ in all_fields]
            lines.append(f"{I2}is_eq = |a, b| " + " and ".join(cmps))
        elif d.backing == "tuple":
            lines.append(f"{I2}is_eq = |{d.name}.(a0, a1), {d.name}.(b0, b1)| a0 == b0 and a1 == b1")
        else:
            lines.append(f"{I2}is_eq = |a, b| match (a, b) {{")
            for tname, ptys in d.tags:
                if ptys:
                    av = [f"a{i}" for i in range(len(ptys))]
                    bv = [f"b{i}" for i in range(len(ptys))]
                    cond = " and ".join(f"{x} == {y}" for x, y in zip(av, bv))
                    lines.append(f"{I3}({tname}({', '.join(av)}), {tname}({', '.join(bv)})) => {cond}")
                else:
                    lines.append(f"{I3}({tname}, {tname}) => True")
            lines.append(f"{I3}_ => False")
            lines.append(f"{I2}}}")
    lines.append("")

    # 5. to_inspect (optional override or polymorphic callable alias)
    if d.to_inspect_mode == "custom":
        lines.append(f"{I2}to_inspect : {d.name} -> Str")
        lines.append(f'{I2}to_inspect = |v| Str.concat("{d.inspect_prefix}<", Str.concat(v.to_str(), ">"))')
    elif d.to_inspect_mode == "poly_alias":
        lines.append(f"{I2}to_inspect = poly_show_override")
    elif d.to_inspect_mode == "computed_alias":
        lines.append(f'{I2}to_inspect = make_show_override("MK{d.inspect_prefix}:")')
    elif d.to_inspect_mode == "const_alias":
        lines.append(f"{I2}to_inspect = poly_const_inspect")

    lines.append(f"{I}}}")
    lines.append("")
    return lines


def _emit_gen_nom_decl(gd: GenNomDecl, indent: str) -> list[str]:
    I = indent
    I2 = indent + "\t"
    I3 = indent + "\t\t"
    lines: list[str] = []

    if gd.kind == "Boxed":
        lines.append(f"{I}Boxed(a) := [Boxed(a)].{{")
        lines.append(f"{I2}is_eq : _")
        lines.append(f"{I2}map : _")
        lines.append("")
        lines.append(f"{I2}score : Boxed(a) -> I64 where [a.score : a -> I64]")
        lines.append(f"{I2}score = |Boxed.Boxed(x)| {roc_i64(gd.score_mul)} * x.score() + {roc_i64(gd.score_bias)}")
        lines.append("")
        lines.append(f"{I2}to_str : Boxed(a) -> Str where [a.to_str : a -> Str]")
        lines.append(f'{I2}to_str = |Boxed.Boxed(x)| Str.concat("{gd.str_prefix}(", Str.concat(x.to_str(), ")"))')
        lines.append("")
        lines.append(f"{I2}combine : Boxed(a), Boxed(a) -> Boxed(a) where [a.combine : a, a -> a]")
        lines.append(f"{I2}combine = |Boxed.Boxed(x), Boxed.Boxed(y)| Boxed.Boxed(x.combine(y))")
        if gd.to_inspect_mode == "custom":
            lines.append("")
            lines.append(f"{I2}to_inspect : Boxed(a) -> Str")
            lines.append(f'{I2}to_inspect = |Boxed.Boxed(x)| Str.concat("{gd.inspect_prefix}(", Str.concat(Str.inspect(x), ")"))')
        lines.append(f"{I}}}")
        lines.append("")
        return lines

    if gd.kind == "Pair":
        lines.append(f"{I}Pair(a, b) := {{ first : a, second : b }}.{{")
        lines.append(f"{I2}is_eq : _")
        lines.append("")
        lines.append(f"{I2}score : Pair(a, b) -> I64 where [a.score : a -> I64, b.score : b -> I64]")
        lines.append(f"{I2}score = |p| {roc_i64(gd.score_mul)} * p.first.score() + p.second.score() + {roc_i64(gd.score_bias)}")
        lines.append("")
        lines.append(f"{I2}to_str : Pair(a, b) -> Str where [a.to_str : a -> Str, b.to_str : b -> Str]")
        lines.append(
            f'{I2}to_str = |p| Str.concat("{gd.str_prefix}(", Str.concat(p.first.to_str(), Str.concat("|", Str.concat(p.second.to_str(), ")"))))'
        )
        lines.append("")
        lines.append(f"{I2}combine : Pair(a, b), Pair(a, b) -> Pair(a, b) where [a.combine : a, a -> a, b.combine : b, b -> b]")
        lines.append(f"{I2}combine = |p, q| Pair.{{ first: p.first.combine(q.first), second: p.second.combine(q.second) }}")
        if gd.to_inspect_mode == "custom":
            lines.append("")
            lines.append(f"{I2}to_inspect : Pair(a, b) -> Str")
            lines.append(
                f'{I2}to_inspect = |p| Str.concat("{gd.inspect_prefix}(", Str.concat(Str.inspect(p.first), Str.concat(",", Str.concat(Str.inspect(p.second), ")"))))'
            )
        lines.append(f"{I}}}")
        lines.append("")
        return lines

    if gd.kind == "Tagged":
        lines.append(f"{I}Tagged(a) := [Empty, Single(a), Weighted(a, I64)].{{")
        lines.append(f"{I2}is_eq : _")
        lines.append("")
        lines.append(f"{I2}map : Tagged(a), (a -> b) -> Tagged(b)")
        lines.append(f"{I2}map = |t, f| match t {{")
        lines.append(f"{I3}Empty => Empty")
        lines.append(f"{I3}Single(x) => Single(f(x))")
        lines.append(f"{I3}Weighted(x, w) => Weighted(f(x), w)")
        lines.append(f"{I2}}}")
        lines.append("")
        lines.append(f"{I2}score : Tagged(a) -> I64 where [a.score : a -> I64]")
        lines.append(f"{I2}score = |t| match t {{")
        lines.append(f"{I3}Empty => {roc_i64(gd.score_bias)}")
        lines.append(f"{I3}Single(x) => {roc_i64(gd.score_mul)} * x.score() + {roc_i64(gd.score_bias + 1)}")
        lines.append(f"{I3}Weighted(x, w) => {roc_i64(gd.score_mul)} * x.score() + w + {roc_i64(gd.score_bias)}")
        lines.append(f"{I2}}}")
        lines.append("")
        lines.append(f"{I2}to_str : Tagged(a) -> Str where [a.to_str : a -> Str]")
        lines.append(f"{I2}to_str = |t| match t {{")
        lines.append(f'{I3}Empty => "{gd.str_prefix}:E"')
        lines.append(f'{I3}Single(x) => Str.concat("{gd.str_prefix}:S(", Str.concat(x.to_str(), ")"))')
        lines.append(
            f'{I3}Weighted(x, w) => Str.concat("{gd.str_prefix}:W(", Str.concat(x.to_str(), Str.concat(",", Str.concat(w.to_str(), ")"))))'
        )
        lines.append(f"{I2}}}")
        if gd.to_inspect_mode == "custom":
            lines.append("")
            lines.append(f"{I2}to_inspect : Tagged(a) -> Str")
            lines.append(f"{I2}to_inspect = |t| match t {{")
            lines.append(f'{I3}Empty => "{gd.inspect_prefix}.E"')
            lines.append(f'{I3}Single(x) => Str.concat("{gd.inspect_prefix}.S(", Str.concat(Str.inspect(x), ")"))')
            lines.append(
                f'{I3}Weighted(x, w) => Str.concat("{gd.inspect_prefix}.W(", Str.concat(Str.inspect(x), Str.concat(",", Str.concat(w.to_str(), ")"))))'
            )
            lines.append(f"{I2}}}")
        lines.append(f"{I}}}")
        lines.append("")
        return lines

    raise ValueError(gd.kind)


def _emit_opt_rec_decl(od: OptRecDecl, indent: str) -> list[str]:
    parts = [f"{fn} : {ft.name}" for fn, ft in od.req_fields]
    parts += [f"{fn} ?: {ft.name}" for fn, ft, _ in od.opt_fields]
    return [f"{indent}{od.name} : {{ " + ", ".join(parts) + " }", ""]


def _helper_definitions(prog: Program, *, for_lib: bool) -> list[str]:
    """Emit polymorphic dispatch helpers assigned to either Lib.roc or app.roc."""
    I = "\t" if for_lib else ""
    lines: list[str] = []

    def want(name: str) -> bool:
        return prog.helper_in_lib.get(name, False) == for_lib

    if want("poly_score"):
        lines += [
            f"{I}poly_score : a -> I64 where [a.score : a -> I64]",
            f"{I}poly_score = |x| x.score()",
            "",
        ]
    if want("poly_score_alias"):
        lines += [
            f"{I}poly_score_alias : a -> I64 where [a.Scorable]",
            f"{I}poly_score_alias = |x| x.score()",
            "",
        ]
    if want("unann_score"):
        lines += [
            f"{I}unann_score = |x, bias| x.score() + bias",
            "",
        ]
    if want("make_scorer"):
        lines += [
            f"{I}make_scorer = |bias| |x| x.score() + bias",
            "",
        ]
    if want("poly_to_str"):
        lines += [
            f"{I}poly_to_str : a -> Str where [a.to_str : a -> Str]",
            f"{I}poly_to_str = |x| x.to_str()",
            "",
        ]
    if want("unann_to_str"):
        lines += [
            f"{I}unann_to_str = |x| x.to_str()",
            "",
        ]
    if want("poly_eq"):
        lines += [
            f"{I}poly_eq : a, a -> Bool where [a.is_eq : a, a -> Bool]",
            f"{I}poly_eq = |x, y| x.is_eq(y)",
            "",
        ]
    if want("unann_eq"):
        lines += [
            f"{I}unann_eq = |x, y| x == y",
            "",
        ]
    if want("poly_combine"):
        lines += [
            f"{I}poly_combine : a, a -> a where [a.combine : a, a -> a]",
            f"{I}poly_combine = |x, y| x.combine(y)",
            "",
        ]
    if want("unann_combine"):
        lines += [
            f"{I}unann_combine = |x, y| x.combine(y)",
            "",
        ]
    if want("poly_to_inspect"):
        lines += [
            f"{I}poly_to_inspect : a -> Str where [a.to_inspect : a -> Str]",
            f"{I}poly_to_inspect = |x| x.to_inspect()",
            "",
        ]
    if want("unann_to_inspect"):
        lines += [
            f"{I}unann_to_inspect = |x| x.to_inspect()",
            "",
        ]
    if want("poly_str_inspect"):
        lines += [
            f"{I}poly_str_inspect : a -> Str",
            f"{I}poly_str_inspect = |x| Str.inspect(x)",
            "",
        ]
    if want("unann_str_inspect"):
        lines += [
            f"{I}unann_str_inspect = |x| Str.inspect(x)",
            "",
        ]
    if want("apply1"):
        lines += [
            f"{I}apply1 : (a -> b), a -> b",
            f"{I}apply1 = |f, x| f(x)",
            "",
        ]
    if want("apply2"):
        lines += [
            f"{I}apply2 : (a, a -> b), a, a -> b",
            f"{I}apply2 = |f, x, y| f(x, y)",
            "",
        ]
    if want("compose"):
        lines += [
            f"{I}compose : (b -> c), (a -> b) -> (a -> c)",
            f"{I}compose = |g, f| |x| g(f(x))",
            "",
        ]
    if want("sum_scores"):
        lines += [
            f"{I}sum_scores : List(a) -> I64 where [a.score : a -> I64]",
            f"{I}sum_scores = |items| List.fold(items, 0.I64, |acc, x| acc + x.score())",
            "",
        ]
    if want("join_strs"):
        lines += [
            f"{I}join_strs : List(a) -> Str where [a.to_str : a -> Str]",
            f'{I}join_strs = |items| Str.join_with(List.map(items, |x| x.to_str()), ";")',
            "",
        ]
    if want("multi_same"):
        lines += [
            f"{I}multi_same : a, a -> Str where [a.score : a -> I64, a.to_str : a -> Str, a.is_eq : a, a -> Bool]",
            f'{I}multi_same = |x, y| Str.join_with([x.score().to_str(), y.score().to_str(), x.to_str(), if x == y "T" else "F"], ":")',
            "",
        ]
    if want("multi_two"):
        lines += [
            f"{I}multi_two : a, b -> Str where [a.score : a -> I64, b.to_str : b -> Str]",
            f'{I}multi_two = |x, y| Str.concat(x.score().to_str(), Str.concat("|", y.to_str()))',
            "",
        ]
    if want("multi_score_str"):
        lines += [
            f"{I}multi_score_str : a -> Str where [a.Describable]",
            f'{I}multi_score_str = |x| Str.concat(x.to_str(), Str.concat("#", x.score().to_str()))',
            "",
        ]
    if want("open_rec_eq"):
        lines += [
            f"{I}open_rec_eq : {{ req : I64, ..others }}, {{ req : I64, ..others }} -> Bool where [others.is_eq : others, others -> Bool]",
            f"{I}open_rec_eq = |a, b| a.req == b.req and a == b",
            "",
        ]
    if want("open_rec_score"):
        lines += [
            f"{I}open_rec_score : {{ req : I64, ..others }} -> I64 where [others.score : others -> I64]",
            f"{I}open_rec_score = |r| r.req + r.score()",
            "",
        ]
    return lines


def _hname(prog: Program, name: str) -> str:
    return f"Lib.{name}" if prog.helper_in_lib.get(name, False) else name


def _emit_val_expr(prog: Program, expr: ValExpr) -> str:
    k = expr.kind
    d = expr.data
    if k == "lit_i64":
        return f"({roc_i64(d['val'])} + z)"
    if k == "lit_str":
        return f'(if z == 0 {roc_str(d["val"])} else "!")'
    if k == "lit_bool":
        return "(z == 0)" if d["val"] else "(z != 0)"
    if k == "var":
        return d["name"]
    if k == "struct_rec":
        parts = [f"{fn}: {_emit_val_expr(prog, fe)}" for fn, fe in sorted(d["fields"].items())]
        return "{ " + ", ".join(parts) + " }"
    if k == "opt_rec":
        parts = [f"{fn}: {_emit_val_expr(prog, fe)}" for fn, fe in sorted(d["req"].items())]
        parts += [f"{fn}: {_emit_val_expr(prog, fe)}" for fn, fe in sorted(d["opt"].items())]
        return "{ " + ", ".join(parts) + " }"
    if k == "struct_union":
        if d["payloads"]:
            ps = ", ".join(_emit_val_expr(prog, pe) for pe in d["payloads"])
            return f"{d['tag']}({ps})"
        return d["tag"]
    if k == "mono_rec":
        decl = prog.mono(d["decl"])
        qn = decl.qual_name(from_lib=False)
        parts = [f"{fn}: {_emit_val_expr(prog, fe)}" for fn, fe in sorted(d["req"].items())]
        parts += [f"{fn}: {_emit_val_expr(prog, fe)}" for fn, fe in sorted(d["supplied"].items())]
        return f"{qn}.{{ {', '.join(parts)} }}"
    if k == "mono_tuple":
        decl = prog.mono(d["decl"])
        qn = decl.qual_name(from_lib=False)
        return f"{qn}.({_emit_val_expr(prog, d['e0'])}, {_emit_val_expr(prog, d['e1'])})"
    if k == "mono_tag":
        decl = prog.mono(d["decl"])
        qn = decl.qual_name(from_lib=False)
        if d["payloads"]:
            ps = ", ".join(_emit_val_expr(prog, pe) for pe in d["payloads"])
            main_tag = f"{qn}.{d['tag']}({ps})"
        else:
            main_tag = f"{qn}.{d['tag']}"
        if decl.backing == "big_union":
            # Prevent constant-folding of big_union discriminant by guarding with runtime z == 0
            alt_tag = decl.tags[1][0]  # unit tag (ti == 1, 1 % 8 != 0)
            return f"(if z == 0 {main_tag} else {qn}.{alt_tag})"
        return main_tag
    if k == "gen_box":
        qn = prog.gen_noms["Boxed"].qual_name(from_lib=False)
        return f"{qn}.Boxed({_emit_val_expr(prog, d['inner'])})"
    if k == "gen_pair":
        qn = prog.gen_noms["Pair"].qual_name(from_lib=False)
        return f"{qn}.{{ first: {_emit_val_expr(prog, d['first'])}, second: {_emit_val_expr(prog, d['second'])} }}"
    if k == "gen_tagged":
        qn = prog.gen_noms["Tagged"].qual_name(from_lib=False)
        tag = d["tag"]
        if tag == "Empty":
            return f"{qn}.Empty"
        if tag == "Single":
            return f"{qn}.Single({_emit_val_expr(prog, d['inner'])})"
        return f"{qn}.Weighted({_emit_val_expr(prog, d['inner'])}, {_emit_val_expr(prog, d['weight'])})"
    if k == "combine":
        ls = _emit_val_expr(prog, d["left"])
        rs = _emit_val_expr(prog, d["right"])
        via = d["via"]
        if via == "method":
            return f"({ls}).combine({rs})"
        if via == "where_fn":
            return f"{_hname(prog, 'poly_combine')}({ls}, {rs})"
        if via == "unann_fn":
            return f"{_hname(prog, 'unann_combine')}({ls}, {rs})"
        return f"{_hname(prog, 'apply2')}(|ca, cb| ca.combine(cb), {ls}, {rs})"
    if k == "map_box":
        bs = _emit_val_expr(prog, d["box"])
        fk = d["fn_kind"]
        if fk == "self_combine":
            return f"({bs}).map(|mx| mx.combine(mx))"
        if fk == "to_score":
            return f"({bs}).map(|mx| mx.score())"
        return f"({bs}).map(|mx| mx.to_str())"
    if k == "map_tagged":
        ts = _emit_val_expr(prog, d["tagged"])
        fk = d["fn_kind"]
        if fk == "self_combine":
            return f"({ts}).map(|mx| mx.combine(mx))"
        if fk == "to_score":
            return f"({ts}).map(|mx| mx.score())"
        return f"({ts}).map(|mx| mx.to_str())"
    if k == "if_expr":
        cs = _emit_val_expr(prog, d["cond"])
        th = _emit_val_expr(prog, d["then"])
        el = _emit_val_expr(prog, d["else"])
        return f"(if {cs} {th} else {el})"
    if k == "let_expr":
        bs = _emit_val_expr(prog, d["bound"])
        bd = _emit_val_expr(prog, d["body"])
        return f"{{ {d['name']} = {bs}\n\t\t{bd} }}"
    raise ValueError(f"cannot emit ValExpr {k}")


def _needs_ty_ann(ty: Ty) -> bool:
    """Types that benefit from an explicit binding annotation (OptRec, StructUnion, Tagged.Empty)."""
    if isinstance(ty, (OptRecTy, StructUnionTy)):
        return True
    if isinstance(ty, GenNomTy):
        return ty.kind == "Tagged" or any(_needs_ty_ann(a) for a in ty.args)
    if isinstance(ty, StructRecTy):
        return any(_needs_ty_ann(ft) for _, ft in ty.fields)
    return False


def _emit_bound_val(prog: Program, var_name: str, expr: ValExpr) -> list[str]:
    lines: list[str] = []
    if _needs_ty_ann(expr.ty):
        lines.append(f"\t{var_name} : {emit_ty(prog, expr.ty, from_lib=False)}")
    lines.append(f"\t{var_name} = {_emit_val_expr(prog, expr)}")
    return lines


def _emit_case_fn(prog: Program, case: CaseSpec) -> list[str]:
    cid = case.case_id
    d = case.data
    body: list[str] = []

    if case.kind == "score":
        body += _emit_bound_val(prog, "v0", d["expr"])
        path = d["path"]
        bias = d.get("bias", 0)
        if path == "method":
            body.append("\tres = v0.score()")
        elif path == "qualified":
            assert isinstance(d["expr"].ty, MonoNomTy)
            qn = prog.mono(d["expr"].ty.decl_name).qual_name(from_lib=False)
            body.append(f"\tres = {qn}.score(v0)")
        elif path == "where_fn":
            body.append(f"\tres = {_hname(prog, 'poly_score')}(v0)")
        elif path == "where_alias":
            body.append(f"\tres = {_hname(prog, 'poly_score_alias')}(v0)")
        elif path == "unann":
            body.append(f"\tres = {_hname(prog, 'unann_score')}(v0, {roc_i64(bias)} + z)")
        elif path == "ho_closure":
            body.append(f"\tres = {_hname(prog, 'apply1')}(|x| x.score(), v0)")
        elif path == "ho_poly_val":
            body.append(f"\tres = {_hname(prog, 'apply1')}({_hname(prog, 'poly_score')}, v0)")
        elif path == "rec_closure":
            body.append(f"\tops = {{ run: |x| x.score(), extra: {roc_i64(bias)} + z }}")
            body.append("\tf = ops.run")
            body.append("\tres = f(v0) + ops.extra")
        elif path == "factory":
            body.append(f"\tf = {_hname(prog, 'make_scorer')}({roc_i64(bias)} + z)")
            body.append("\tres = f(v0)")
        elif path == "compose_combine":
            body.append(f"\tf = {_hname(prog, 'compose')}(|y| y.score(), |x| x.combine(x))")
            body.append("\tres = f(v0)")
        elif path == "list_sum":
            body += _emit_bound_val(prog, "v1", d["expr2"])
            body.append(f"\tres = {_hname(prog, 'sum_scores')}([v0, v1])")
        elif path == "open_rec":
            body.append(f"\tres = {_hname(prog, 'open_rec_score')}(v0)")
        else:
            raise ValueError(path)
        body.append(f'\tStr.concat("c{cid} ", res.to_str())')

    elif case.kind == "to_str":
        body += _emit_bound_val(prog, "v0", d["expr"])
        path = d["path"]
        if path == "method":
            body.append("\tres = v0.to_str()")
        elif path == "where_fn":
            body.append(f"\tres = {_hname(prog, 'poly_to_str')}(v0)")
        elif path == "unann":
            body.append(f"\tres = {_hname(prog, 'unann_to_str')}(v0)")
        elif path == "ho_closure":
            body.append(f"\tres = {_hname(prog, 'apply1')}(|x| x.to_str(), v0)")
        elif path == "ho_poly_val":
            body.append(f"\tres = {_hname(prog, 'apply1')}({_hname(prog, 'poly_to_str')}, v0)")
        elif path == "rec_closure":
            body.append("\tops = { run: |x| x.to_str() }")
            body.append("\tf = ops.run")
            body.append("\tres = f(v0)")
        elif path == "list_join":
            body += _emit_bound_val(prog, "v1", d["expr2"])
            body.append(f"\tres = {_hname(prog, 'join_strs')}([v0, v1])")
        elif path == "multi_score_str":
            body.append(f"\tres = {_hname(prog, 'multi_score_str')}(v0)")
        else:
            raise ValueError(path)
        body.append(f'\tStr.concat("c{cid} ", res)')

    elif case.kind == "eq":
        body += _emit_bound_val(prog, "v0", d["lhs"])
        body += _emit_bound_val(prog, "v1", d["rhs"])
        path = d["path"]
        neg = d.get("negate", False)
        if path == "op_eq":
            op = "!=" if neg else "=="
            body.append(f"\tres = v0 {op} v1")
        elif path == "method_is_eq":
            body.append("\tres = v0.is_eq(v1)")
        elif path == "where_fn":
            body.append(f"\tres = {_hname(prog, 'poly_eq')}(v0, v1)")
        elif path == "unann":
            body.append(f"\tres = {_hname(prog, 'unann_eq')}(v0, v1)")
        elif path == "ho_closure":
            body.append(f"\tres = {_hname(prog, 'apply2')}(|x, y| x == y, v0, v1)")
        elif path == "ho_poly_val":
            body.append(f"\tres = {_hname(prog, 'apply2')}({_hname(prog, 'poly_eq')}, v0, v1)")
        elif path == "rec_closure":
            body.append("\tops = { eq: |x, y| x == y }")
            body.append("\tf = ops.eq")
            body.append("\tres = f(v0, v1)")
        elif path == "open_rec":
            body.append(f"\tres = {_hname(prog, 'open_rec_eq')}(v0, v1)")
        else:
            raise ValueError(path)
        body.append(f'\tStr.concat("c{cid} ", fmt_bool(res))')

    elif case.kind == "multi":
        body += _emit_bound_val(prog, "va", d["a"])
        body += _emit_bound_val(prog, "vb", d["b"])
        if d["mode"] == "same_ty":
            body.append(f"\tres = {_hname(prog, 'multi_same')}(va, vb)")
        else:
            body.append(f"\tres = {_hname(prog, 'multi_two')}(va, vb)")
        body.append(f'\tStr.concat("c{cid} ", res)')

    elif case.kind == "opt_read":
        od = prog.opt_rec(d["decl"])
        body += _emit_bound_val(prog, "r1", d["e1"])
        body += _emit_bound_val(prog, "r2", d["e2"])
        parts: list[str] = []
        for fn, ft in od.req_fields:
            parts.append(_emit_prim_to_str_expr(ft, f"r1.{fn}"))
        for fn, ft, fb in od.opt_fields:
            fb_lit = _emit_prim_lit(ft, fb)
            val_expr = f"(r1.?{fn} ?? {fb_lit})"
            parts.append(_emit_prim_to_str_expr(ft, val_expr))
        parts.append('if r1 == r2 "T" else "F"')
        body.append(f'\tres = Str.join_with([{", ".join(parts)}], "/")')
        body.append(f'\tStr.concat("c{cid} ", res)')

    elif case.kind == "to_inspect_method":
        body += _emit_bound_val(prog, "v0", d["expr"])
        path = d["path"]
        if path == "method":
            body.append("\tres = v0.to_inspect()")
        elif path == "where_fn":
            body.append(f"\tres = {_hname(prog, 'poly_to_inspect')}(v0)")
        elif path == "unann":
            body.append(f"\tres = {_hname(prog, 'unann_to_inspect')}(v0)")
        elif path == "ho_closure":
            body.append(f"\tres = {_hname(prog, 'apply1')}(|x| x.to_inspect(), v0)")
        elif path == "rec_closure":
            body.append("\tops = { ins: |x| x.to_inspect() }")
            body.append("\tf = ops.ins")
            body.append("\tres = f(v0)")
        else:
            raise ValueError(path)
        body.append(f'\tStr.concat("c{cid} ", res)')

    elif case.kind == "str_inspect":
        body += _emit_bound_val(prog, "v0", d["expr"])
        path = d["path"]
        if path == "direct":
            body.append("\tres = Str.inspect(v0)")
        elif path == "poly_fn":
            body.append(f"\tres = {_hname(prog, 'poly_str_inspect')}(v0)")
        elif path == "unann":
            body.append(f"\tres = {_hname(prog, 'unann_str_inspect')}(v0)")
        elif path == "ho_closure":
            body.append(f"\tres = {_hname(prog, 'apply1')}(|x| Str.inspect(x), v0)")
        elif path == "rec_closure":
            body.append("\tops = { ins: |x| Str.inspect(x) }")
            body.append("\tf = ops.ins")
            body.append("\tres = f(v0)")
        else:
            raise ValueError(path)
        body.append(f'\tStr.concat("c{cid} ", res)')

    elif case.kind == "multi_inst":
        op = d["op"]
        if op == "score":
            body.append("\tf = |x| x.score()")
            res_vars = []
            for idx, e in enumerate(d["exprs"]):
                body += _emit_bound_val(prog, f"m{idx}", e)
                body.append(f"\tr{idx} = f(m{idx}).to_str()")
                res_vars.append(f"r{idx}")
            body.append(f'\tres = Str.join_with([{", ".join(res_vars)}], "/")')
        elif op == "to_str":
            body.append("\tf = |x| x.to_str()")
            res_vars = []
            for idx, e in enumerate(d["exprs"]):
                body += _emit_bound_val(prog, f"m{idx}", e)
                body.append(f"\tr{idx} = f(m{idx})")
                res_vars.append(f"r{idx}")
            body.append(f'\tres = Str.join_with([{", ".join(res_vars)}], "/")')
        elif op == "eq":
            body.append("\tf = |x, y| x == y")
            res_vars = []
            for idx, (e1, e2) in enumerate(d["pairs"]):
                body += _emit_bound_val(prog, f"a{idx}", e1)
                body += _emit_bound_val(prog, f"b{idx}", e2)
                body.append(f'\tr{idx} = if f(a{idx}, b{idx}) "T" else "F"')
                res_vars.append(f"r{idx}")
            body.append(f'\tres = Str.join_with([{", ".join(res_vars)}], "/")')
        elif op == "inspect":
            body.append("\tf = |x| Str.inspect(x)")
            res_vars = []
            for idx, e in enumerate(d["exprs"]):
                body += _emit_bound_val(prog, f"m{idx}", e)
                body.append(f"\tr{idx} = f(m{idx})")
                res_vars.append(f"r{idx}")
            body.append(f'\tres = Str.join_with([{", ".join(res_vars)}], " || ")')
        else:
            raise ValueError(op)
        body.append(f'\tStr.concat("c{cid} ", res)')

    else:
        raise ValueError(case.kind)

    uses_z = any(" z)" in ln or " z " in ln or "+ z" in ln or "(z " in ln or "(z)" in ln for ln in body)
    param = "z" if uses_z else "_z"
    return [f"case_{cid} : I64 -> Str", f"case_{cid} = |{param}| {{"] + body + ["}", ""]


def emit_modules(prog: Program) -> tuple[str, str]:
    """Emit (lib_roc_source, app_roc_source) for the generated program."""
    # --- Lib.roc ---
    lib_lines: list[str] = [
        "# Generated library module for static-dispatch-methods",
        "",
        "a.Scorable : where [a.score : a -> I64]",
        "a.Describable : where [a.Scorable, a.to_str : a -> Str]",
        "",
        "poly_show_override : a -> Str where [a.to_str : a -> Str]",
        f"poly_show_override = |x| Str.concat({roc_str(prog.poly_show_prefix)}, x.to_str())",
        "",
        "poly_eq_by_score : a, a -> Bool where [a.score : a -> I64]",
        "poly_eq_by_score = |a, b| a.score() == b.score()",
        "",
        "poly_const_inspect : a -> Str",
        f"poly_const_inspect = |_x| {roc_str(prog.const_inspect_tag)}",
        "",
        "make_show_override : Str -> (a -> Str) where [a.to_str : a -> Str]",
        "make_show_override = |pfx| |x| Str.concat(pfx, x.to_str())",
        "",
        "make_eq_by_score : I64 -> (a, a -> Bool) where [a.score : a -> I64]",
        "make_eq_by_score = |bias| |a, b| (a.score() + bias) == (b.score() + bias)",
        "",
        "Lib :: [].{",
    ]

    for od in prog.opt_recs:
        if od.in_lib:
            lib_lines.extend(_emit_opt_rec_decl(od, "\t"))
    for d in prog.mono_noms:
        if d.in_lib:
            lib_lines.extend(_emit_mono_nom_decl(prog, d, "\t"))
    for kind in ("Boxed", "Pair", "Tagged"):
        gd = prog.gen_noms[kind]
        if gd.in_lib:
            lib_lines.extend(_emit_gen_nom_decl(gd, "\t"))

    lib_lines.extend(_helper_definitions(prog, for_lib=True))
    # Ensure Lib body is never empty even after aggressive reduction
    lib_lines += [
        "\tmarker : I64",
        "\tmarker = 1.I64",
        "}",
        "",
    ]

    # --- app.roc ---
    app_lines: list[str] = [
        f"# Generated app for static-dispatch-methods (seed={prog.seed})",
        "import Lib",
        "",
        "a.Scorable : where [a.score : a -> I64]",
        "a.Describable : where [a.Scorable, a.to_str : a -> Str]",
        "",
        "poly_show_override : a -> Str where [a.to_str : a -> Str]",
        f"poly_show_override = |x| Str.concat({roc_str(prog.poly_show_prefix)}, x.to_str())",
        "",
        "poly_eq_by_score : a, a -> Bool where [a.score : a -> I64]",
        "poly_eq_by_score = |a, b| a.score() == b.score()",
        "",
        "poly_const_inspect : a -> Str",
        f"poly_const_inspect = |_x| {roc_str(prog.const_inspect_tag)}",
        "",
        "make_show_override : Str -> (a -> Str) where [a.to_str : a -> Str]",
        "make_show_override = |pfx| |x| Str.concat(pfx, x.to_str())",
        "",
        "make_eq_by_score : I64 -> (a, a -> Bool) where [a.score : a -> I64]",
        "make_eq_by_score = |bias| |a, b| (a.score() + bias) == (b.score() + bias)",
        "",
        "fmt_bool : Bool -> Str",
        'fmt_bool = |b| if b "True" else "False"',
        "",
    ]

    for od in prog.opt_recs:
        if not od.in_lib:
            app_lines.extend(_emit_opt_rec_decl(od, ""))
    for d in prog.mono_noms:
        if not d.in_lib:
            app_lines.extend(_emit_mono_nom_decl(prog, d, ""))
    for kind in ("Boxed", "Pair", "Tagged"):
        gd = prog.gen_noms[kind]
        if not gd.in_lib:
            app_lines.extend(_emit_gen_nom_decl(gd, ""))

    app_lines.extend(_helper_definitions(prog, for_lib=False))

    for c in prog.cases:
        app_lines.extend(_emit_case_fn(prog, c))

    calls = [f"case_{c.case_id}(z)" for c in prog.cases]
    app_lines += [
        "main! = |args| {",
        "\tz : I64",
        "\tz = args.len().to_i64_wrap() * 0.I64 + (Lib.marker * 0.I64)",
        f'\techo!(Str.join_with([{", ".join(calls)}], "\\n"))',
        "\tOk({})",
        "}",
        "",
    ]

    return "\n".join(lib_lines), "\n".join(app_lines)


def _collect_ty_refs(ty: Ty, monos: set[str], opts: set[str]) -> None:
    if isinstance(ty, MonoNomTy):
        monos.add(ty.decl_name)
    elif isinstance(ty, OptRecTy):
        opts.add(ty.alias_name)
    elif isinstance(ty, StructRecTy):
        for _, ft in ty.fields:
            _collect_ty_refs(ft, monos, opts)
    elif isinstance(ty, StructUnionTy):
        for _, ptys in ty.tags:
            for pt in ptys:
                _collect_ty_refs(pt, monos, opts)
    elif isinstance(ty, GenNomTy):
        for a in ty.args:
            _collect_ty_refs(a, monos, opts)


def _collect_val_refs(expr: ValExpr, monos: set[str], opts: set[str]) -> None:
    _collect_ty_refs(expr.ty, monos, opts)
    d = expr.data
    for v in d.values():
        if isinstance(v, ValExpr):
            _collect_val_refs(v, monos, opts)
        elif isinstance(v, dict):
            for sub in v.values():
                if isinstance(sub, ValExpr):
                    _collect_val_refs(sub, monos, opts)
        elif isinstance(v, (list, tuple)):
            for sub in v:
                if isinstance(sub, ValExpr):
                    _collect_val_refs(sub, monos, opts)


def prune_unused(prog: Program) -> Program:
    """Return a copy of `prog` dropping MonoNomDecls and OptRecDecls unreferenced by `prog.cases`."""
    monos: set[str] = set()
    opts: set[str] = set()
    for c in prog.cases:
        d = c.data
        if "decl" in d and c.kind == "opt_read":
            opts.add(d["decl"])
        for v in d.values():
            if isinstance(v, ValExpr):
                _collect_val_refs(v, monos, opts)
            elif isinstance(v, list):
                for item in v:
                    if isinstance(item, ValExpr):
                        _collect_val_refs(item, monos, opts)
                    elif isinstance(item, tuple):
                        for sub in item:
                            if isinstance(sub, ValExpr):
                                _collect_val_refs(sub, monos, opts)
    return Program(
        seed=prog.seed,
        mono_noms=[m for m in prog.mono_noms if m.name in monos],
        gen_noms=dict(prog.gen_noms),
        opt_recs=[o for o in prog.opt_recs if o.name in opts],
        cases=list(prog.cases),
        poly_show_prefix=prog.poly_show_prefix,
        const_inspect_tag=prog.const_inspect_tag,
        helper_in_lib=dict(prog.helper_in_lib),
    )

