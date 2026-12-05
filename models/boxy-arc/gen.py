"""Compositional typed Roc program generator targeting `.boxy` LIR and ARC.

Generates well-typed, warning-free Roc programs by composing small typed
constructs at random (never a catalog of handwritten scenarios):
  - Primitives (U64, I64, Bool, long heap-allocated Str, zero-sized `{}`)
  - Aggregates (records, tuples, tag unions, Try, Box including Box({}), List
    including List({}), non-recursive and recursive nominals)
  - Polymorphic generic helpers (type parameters, higher-order function params,
    open record rows `{ f : a, ..r }`, open tag rows `[Tag(a), ..r]`)
  - Closures capturing RC locals, passed to generic helpers, returned, or
    invoked multiple times (exercising erased callables, reuse, frame callables)
  - Nested `match` destructuring, `if`/`else` joins, record updates, `Try`/`?`
    early-return chains, `List` transforms, and `Str` interpolation
  - Optional cross-module split (`Lib.roc` imported by `main.roc`)

Every generated program is deterministic for its seed and self-checks via
`expect`s comparing direct evaluation against runtime-guarded evaluation through
polymorphic wrappers so both ownership soundness and value preservation are tested.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import random
import re
import sys
from typing import Any


# ---------------------------------------------------------------------------
# Type Representation
# ---------------------------------------------------------------------------

U64 = ("u64",)
I64 = ("i64",)
BOOL = ("bool",)
STR = ("str",)
UNIT = ("unit",)
ERR_STD = ("tags", (("ListWasEmpty", ()), ("OutOfBounds", ())))
ERR_CUSTOM = ("tags", (("Bad", (STR,)), ("Empty", ())))

FIELD_POOL = ["a", "b", "c", "d", "k"]
TAG_POOL = ["Alpha", "Beta", "Gamma", "Delta"]
LONG_STRS = [
    "heap-allocated-string-alpha-0123456789",
    "heap-allocated-string-beta-9876543210",
    "heap-allocated-string-gamma-abcdefghij",
    "heap-allocated-string-delta-klmnopqrst",
    "heap-allocated-string-epsilon-uvwxyz012",
    "short",
    "",
]


def roc_str(s: str) -> str:
    esc = s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
    return f'"{esc}"'


def is_zst(t: tuple[Any, ...]) -> bool:
    k = t[0]
    if k == "unit":
        return True
    if k == "rec":
        return all(is_zst(ft) for _, ft in t[1])
    if k == "tup":
        return all(is_zst(ft) for ft in t[1])
    if k == "tags":
        return len(t[1]) == 1 and all(is_zst(pt) for pt in t[1][0][1])
    return False


def can_eq(t: tuple[Any, ...]) -> bool:
    k = t[0]
    if k in ("u64", "i64", "bool", "str", "unit"):
        return True
    if k in ("fn", "box", "nom"):
        return False
    if k == "rec":
        return all(can_eq(ft) for _, ft in t[1])
    if k == "tup":
        return all(can_eq(ft) for ft in t[1])
    if k == "tags":
        return all(can_eq(pt) for _, pls in t[1] for pt in pls)
    if k == "list":
        return can_eq(t[1])
    if k == "try":
        return can_eq(t[1]) and can_eq(t[2])
    return False


# ---------------------------------------------------------------------------
# Generated Program IR
# ---------------------------------------------------------------------------


@dataclass
class PolyHelper:
    name: str
    kind: str
    field_name: str = "a"
    tag_name: str = "Alpha"
    extra_tag: str = "Beta"
    in_lib: bool = False


@dataclass
class RecNomHelper:
    name: str
    nom_name: str
    payload_ty: tuple[Any, ...]
    in_lib: bool = False


@dataclass
class GeneratedProgram:
    seed: int
    split: bool
    noms: dict[str, tuple[Any, ...]] = field(default_factory=dict)
    rec_noms: dict[str, tuple[Any, ...]] = field(default_factory=dict)
    poly_helpers: list[PolyHelper] = field(default_factory=list)
    rec_helpers: list[RecNomHelper] = field(default_factory=list)
    test_fns: list[str] = field(default_factory=list)
    expects: list[str] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Compositional Generator
# ---------------------------------------------------------------------------


class Generator:
    def __init__(self, seed: int):
        self.seed = seed
        self.r = random.Random(seed)
        self.counter = 0
        self.prog = GeneratedProgram(seed=seed, split=(self.r.random() < 0.35))

    def fresh(self, prefix: str = "v") -> str:
        self.counter += 1
        return f"{prefix}{self.counter}"

    @staticmethod
    def _param(name: str, body: str) -> str:
        """Prefix `name` with `_` iff it is not referenced as an identifier in `body`."""
        return name if re.search(rf"\b{re.escape(name)}\b", body) else f"_{name}"

    def q(self, in_lib: bool) -> str:
        return "Lib." if (self.prog.split and in_lib) else ""

    # -- Type formatting ---------------------------------------------------

    def fmt_ty(self, t: tuple[Any, ...], *, qualify_noms: bool = True) -> str:
        k = t[0]
        if k == "u64":
            return "U64"
        if k == "i64":
            return "I64"
        if k == "bool":
            return "Bool"
        if k == "str":
            return "Str"
        if k == "unit":
            return "{}"
        if k == "box":
            return f"Box({self.fmt_ty(t[1], qualify_noms=qualify_noms)})"
        if k == "list":
            return f"List({self.fmt_ty(t[1], qualify_noms=qualify_noms)})"
        if k == "rec":
            inner = ", ".join(f"{f} : {self.fmt_ty(ft, qualify_noms=qualify_noms)}" for f, ft in t[1])
            return "{ " + inner + " }" if inner else "{}"
        if k == "tup":
            inner = ", ".join(self.fmt_ty(ft, qualify_noms=qualify_noms) for ft in t[1])
            return f"({inner})"
        if k == "tags":
            parts = []
            for tag, pls in t[1]:
                if pls:
                    ps = ", ".join(self.fmt_ty(pt, qualify_noms=qualify_noms) for pt in pls)
                    parts.append(f"{tag}({ps})")
                else:
                    parts.append(tag)
            return "[" + ", ".join(parts) + "]"
        if k == "try":
            return f"Try({self.fmt_ty(t[1], qualify_noms=qualify_noms)}, {self.fmt_ty(t[2], qualify_noms=qualify_noms)})"
        if k == "nom":
            pref = "Lib." if (self.prog.split and qualify_noms) else ""
            return f"{pref}{t[1]}"
        if k == "fn":
            return f"({self.fmt_ty(t[1], qualify_noms=qualify_noms)} -> {self.fmt_ty(t[2], qualify_noms=qualify_noms)})"
        raise ValueError(f"unknown type {t!r}")

    # -- Random Type Synthesis ---------------------------------------------

    def rand_scalar_type(self) -> tuple[Any, ...]:
        k = self.r.random()
        if k < 0.48:
            return STR
        if k < 0.68:
            return U64
        if k < 0.80:
            return I64
        if k < 0.90:
            return BOOL
        return UNIT

    def rand_type(self, depth: int = 2) -> tuple[Any, ...]:
        if depth <= 0 or self.r.random() < 0.28:
            return self.rand_scalar_type()
        k = self.r.random()
        if k < 0.22:
            fs = sorted(self.r.sample(FIELD_POOL, self.r.randint(1, 3)))
            fields = [(f, self.rand_type(depth - 1)) for f in fs]
            if all(is_zst(ft) for _, ft in fields):
                fields[0] = (fields[0][0], self.r.choice([STR, U64]))
            return ("rec", tuple(fields))
        if k < 0.34:
            ts = [self.rand_type(depth - 1) for _ in range(self.r.randint(2, 3))]
            if all(is_zst(x) for x in ts):
                ts[0] = self.r.choice([STR, U64])
            return ("tup", tuple(ts))
        if k < 0.52:
            return self.rand_tags_type(depth - 1)
        if k < 0.68:
            elem = UNIT if self.r.random() < 0.2 else self.rand_type(depth - 1)
            return ("list", elem)
        if k < 0.80:
            inner = UNIT if self.r.random() < 0.25 else self.rand_type(depth - 1)
            return ("box", inner)
        if k < 0.90:
            err = self.r.choice([ERR_STD, ERR_CUSTOM])
            return ("try", self.rand_type(depth - 1), err)
        return self.rand_nominal(depth - 1)

    def rand_tags_type(self, depth: int) -> tuple[Any, ...]:
        tname_count = self.r.randint(2, 3)
        names = sorted(self.r.sample(TAG_POOL, tname_count))
        out = []
        for tn in names:
            k = self.r.random()
            if k < 0.30:
                pls: tuple[Any, ...] = ()
            elif k < 0.45:
                pls = (UNIT,)
            elif k < 0.82:
                pls = (self.rand_type(depth),)
            else:
                pls = (self.rand_type(depth), self.rand_scalar_type())
            out.append((tn, pls))
        return ("tags", tuple(out))

    def rand_nominal(self, depth: int) -> tuple[Any, ...]:
        if self.prog.noms and self.r.random() < 0.55:
            return ("nom", self.r.choice(sorted(self.prog.noms)))
        if self.r.random() < 0.5:
            name = f"Tree{len(self.prog.noms) + 1}"
            payload = self.r.choice([STR, ("rec", (("a", STR), ("b", U64))), ("list", STR)])
            self.prog.noms[name] = (
                "tags",
                (
                    ("Leaf", (payload,)),
                    ("Node", (("nom", name), payload, ("nom", name))),
                ),
            )
            self.prog.rec_noms[name] = payload
            return ("nom", name)
        name = f"Wrap{len(self.prog.noms) + 1}"
        if self.r.random() < 0.5:
            backing = ("rec", (("a", self.rand_type(depth)), ("b", STR)))
        else:
            backing = self.rand_tags_type(depth)
        self.prog.noms[name] = backing
        return ("nom", name)

    # -- Helper Synthesis --------------------------------------------------

    def synthesize_helpers(self) -> None:
        kinds = [
            "apply",
            "apply2",
            "pair_map",
            "tag_map",
            "rec_upd",
            "rec_proj",
            "list_pipe",
            "box_map",
            "mk_closure",
            "chain_try",
        ]
        chosen = self.r.sample(kinds, self.r.randint(5, len(kinds)))
        if "apply" not in chosen:
            chosen.append("apply")
        if "rec_upd" not in chosen and "tag_map" not in chosen:
            chosen.append(self.r.choice(["rec_upd", "tag_map"]))

        for idx, kind in enumerate(chosen):
            h = PolyHelper(
                name=f"poly_{kind}_{idx}",
                kind=kind,
                field_name=self.r.choice(["a", "b"]),
                tag_name=self.r.choice(["Alpha", "Beta"]),
                extra_tag="Gamma",
                in_lib=(self.prog.split and self.r.random() < 0.65),
            )
            self.prog.poly_helpers.append(h)

        if not self.prog.rec_noms:
            name = f"Tree{len(self.prog.noms) + 1}"
            payload = self.r.choice([STR, ("rec", (("a", STR), ("b", U64)))])
            self.prog.noms[name] = (
                "tags",
                (("Leaf", (payload,)), ("Node", (("nom", name), payload, ("nom", name)))),
            )
            self.prog.rec_noms[name] = payload

        for nom_name, pty in sorted(self.prog.rec_noms.items()):
            self.prog.rec_helpers.append(
                RecNomHelper(
                    name=f"walk_{nom_name.lower()}",
                    nom_name=nom_name,
                    payload_ty=pty,
                    in_lib=self.prog.split,
                )
            )

    def emit_poly_helper(self, h: PolyHelper) -> str:
        n = h.name
        f = h.field_name
        t = h.tag_name
        et = h.extra_tag
        if h.kind == "apply":
            return f"{n} : (a -> b), a -> b\n{n} = |fn, x| fn(x)\n"
        if h.kind == "apply2":
            return f"{n} : (a -> b), (b -> c), a -> c\n{n} = |f1, f2, x| f2(f1(x))\n"
        if h.kind == "pair_map":
            return (
                f"{n} : (a -> b), {{ a : a, b : a }} -> {{ a : b, b : b }}\n"
                f"{n} = |fn, r| {{ a: fn(r.a), b: fn(r.b) }}\n"
            )
        if h.kind == "tag_map":
            return (
                f"{n} : [{t}(a), {et}], (a -> b) -> [{t}(b), {et}]\n"
                f"{n} = |v, fn| match v {{\n"
                f"\t{t}(x) => {t}(fn(x))\n"
                f"\t{et} => {et}\n"
                f"}}\n"
            )
        if h.kind == "rec_upd":
            return (
                f"{n} : {{ {f} : a, ..rest }}, (a -> a) -> {{ {f} : a, ..rest }}\n"
                f"{n} = |rec, fn| {{ ..rec, {f}: fn(rec.{f}) }}\n"
            )
        if h.kind == "rec_proj":
            return f"{n} : {{ {f} : a, ..rest }} -> a\n{n} = |rec| rec.{f}\n"
        if h.kind == "list_pipe":
            return (
                f"{n} : List(a), (a -> b), b -> List(b)\n"
                f"{n} = |xs, fn, extra| List.append(List.map(xs, fn), extra)\n"
            )
        if h.kind == "box_map":
            return (
                f"{n} : Box(a), (a -> b) -> Box(b)\n"
                f"{n} = |bx, fn| Box.box(fn(Box.unbox(bx)))\n"
            )
        if h.kind == "mk_closure":
            return (
                f"{n} : a, (a, b -> c) -> (b -> c)\n"
                f"{n} = |captured, comb| |arg| comb(captured, arg)\n"
            )
        if h.kind == "chain_try":
            return (
                f"{n} : List(a), (a, a -> b) -> Try(b, [ListWasEmpty, OutOfBounds])\n"
                f"{n} = |xs, comb| {{\n"
                f"\tfirst = List.first(xs)?\n"
                f"\tsecond = List.get(xs, 1.U64)?\n"
                f"\tOk(comb(first, second))\n"
                f"}}\n"
            )
        raise ValueError(f"unknown PolyHelper kind {h.kind!r}")

    def emit_rec_helper(self, rh: RecNomHelper) -> str:
        nm = rh.nom_name
        pty = rh.payload_ty
        if pty == STR:
            show = "p"
        elif pty[0] == "rec":
            show = "p.a"
        else:
            show = "Str.inspect(p)"
        return (
            f"{rh.name} : {nm} -> Str\n"
            f"{rh.name} = |node| match node {{\n"
            f"\tLeaf(p) => {show}\n"
            f"\tNode(l, p, r) => \"${{{rh.name}(l)}}|${{{show}}}|${{{rh.name}(r)}}\"\n"
            f"}}\n"
        )

    # -- Type-Directed Compositional Expression Builder --------------------

    def rt_bool(self) -> str:
        """Non-constant runtime boolean expression over `z : U64` (avoids unconditional-condition warnings)."""
        op = self.r.choice(["==", "!="])
        rhs = self.r.choice(["0.U64", "1.U64"])
        return f"(z {op} {rhs})"

    def lit_expr(self, t: tuple[Any, ...], rec_depth: int = 2) -> str:
        k = t[0]
        if k == "u64":
            return f"{self.r.randint(0, 20)}.U64"
        if k == "i64":
            return f"{self.r.randint(-10, 10)}.I64"
        if k == "bool":
            return self.rt_bool()
        if k == "str":
            return roc_str(self.r.choice(LONG_STRS))
        if k == "unit":
            return "{}"
        if k == "box":
            return f"Box.box({self.lit_expr(t[1], rec_depth - 1)})"
        if k == "list":
            n = self.r.randint(0, 3)
            els = ", ".join(self.lit_expr(t[1], rec_depth - 1) for _ in range(n))
            return f"[{els}]"
        if k == "rec":
            inner = ", ".join(f"{f}: {self.lit_expr(ft, rec_depth - 1)}" for f, ft in t[1])
            return "{ " + inner + " }"
        if k == "tup":
            inner = ", ".join(self.lit_expr(ft, rec_depth - 1) for ft in t[1])
            return f"({inner})"
        if k == "tags":
            tag, pls = self.r.choice(t[1])
            if pls:
                ps = ", ".join(self.lit_expr(pt, rec_depth - 1) for pt in pls)
                return f"{tag}({ps})"
            return tag
        if k == "try":
            if self.r.random() < 0.7:
                return f"Ok({self.lit_expr(t[1], rec_depth - 1)})"
            return f"Err({self.lit_expr(t[2], rec_depth - 1)})"
        if k == "nom":
            nm = t[1]
            pref = "Lib." if self.prog.split else ""
            backing = self.prog.noms[nm]
            if nm in self.prog.rec_noms:
                pty = self.prog.rec_noms[nm]
                if rec_depth <= 0 or self.r.random() < 0.45:
                    return f"{pref}{nm}.Leaf({self.lit_expr(pty, 0)})"
                return (
                    f"{pref}{nm}.Node("
                    f"{self.lit_expr(t, rec_depth - 1)}, "
                    f"{self.lit_expr(pty, 0)}, "
                    f"{self.lit_expr(t, rec_depth - 1)})"
                )
            if backing[0] == "rec":
                inner = ", ".join(f"{f}: {self.lit_expr(ft, rec_depth - 1)}" for f, ft in backing[1])
                return f"{pref}{nm}.{{ {inner} }}"
            tag, pls = self.r.choice(backing[1])
            if pls:
                ps = ", ".join(self.lit_expr(pt, rec_depth - 1) for pt in pls)
                return f"{pref}{nm}.{tag}({ps})"
            return f"{pref}{nm}.{tag}"
        raise ValueError(f"unknown type {t!r}")

    def expr(
        self,
        t: tuple[Any, ...],
        env: list[tuple[str, tuple[Any, ...]]],
        depth: int,
    ) -> str:
        """Build a compositional well-typed Roc expression of type `t`."""
        r = self.r
        same = [v for v, vt in env if vt == t]
        if same and (depth <= 0 or r.random() < 0.30):
            return r.choice(same)

        if depth <= 0:
            return self.lit_expr(t, 1)

        # Polymorphic higher-order wrapping (exercises `.boxy` dyn.call_erased + frame callables!)
        apply_helpers = [h for h in self.prog.poly_helpers if h.kind == "apply"]
        if apply_helpers and r.random() < 0.18:
            h = r.choice(apply_helpers)
            src_ty = self.rand_type(max(0, depth - 2))
            arg_e = self.expr(src_ty, env, depth - 1)
            p = self.fresh("x")
            body_e = self.expr(t, env + [(p, src_ty)], depth - 1)
            return f"{self.q(h.in_lib)}{h.name}(|{self._param(p, body_e)}| {body_e}, {arg_e})"

        # Two-stage polymorphic composition (apply2)
        apply2_helpers = [h for h in self.prog.poly_helpers if h.kind == "apply2"]
        if apply2_helpers and r.random() < 0.12:
            h = r.choice(apply2_helpers)
            t1 = self.rand_type(0)
            t2 = self.rand_type(0)
            p1, p2 = self.fresh("x"), self.fresh("y")
            e_arg = self.expr(t1, env, depth - 1)
            e_mid = self.expr(t2, env + [(p1, t1)], depth - 1)
            e_out = self.expr(t, env + [(p2, t2)], depth - 1)
            return f"{self.q(h.in_lib)}{h.name}(|{self._param(p1, e_mid)}| {e_mid}, |{self._param(p2, e_out)}| {e_out}, {e_arg})"

        # Closure-factory helper (`mk_closure`) invoked 1 or 2 times (exercises closure reuse & capture take!)
        mk_helpers = [h for h in self.prog.poly_helpers if h.kind == "mk_closure"]
        if mk_helpers and r.random() < 0.14:
            h = r.choice(mk_helpers)
            cap_ty = r.choice([STR, ("rec", (("a", STR), ("b", U64))), ("list", STR)])
            arg_ty = r.choice([STR, U64, BOOL])
            cap_e = self.expr(cap_ty, env, depth - 1)
            arg_e = self.expr(arg_ty, env, depth - 1)
            p_c, p_a, fn_v = self.fresh("c"), self.fresh("a"), self.fresh("cl")
            body_e = self.expr(t, env + [(p_c, cap_ty), (p_a, arg_ty)], depth - 1)
            pc_s, pa_s = self._param(p_c, body_e), self._param(p_a, body_e)
            if r.random() < 0.5:
                return f"({self.q(h.in_lib)}{h.name}({cap_e}, |{pc_s}, {pa_s}| {body_e}))({arg_e})"
            a2 = self.expr(arg_ty, env, 0)
            r1 = self.fresh("r")
            return (
                f"{{\n"
                f"\t{fn_v} = {self.q(h.in_lib)}{h.name}({cap_e}, |{pc_s}, {pa_s}| {body_e})\n"
                f"\t{r1} = {fn_v}({arg_e})\n"
                f"\tif {self.rt_bool()} {{ {r1} }} else {{ {fn_v}({a2}) }}\n"
                f"}}"
            )

        # Control-flow join (`if / else`) with locally bound RC values
        if r.random() < 0.15:
            cond = self.rt_bool()
            b1 = self.expr(t, env, depth - 1)
            b2 = self.expr(t, env, depth - 1)
            return f"if {cond} {{\n\t{b1}\n}} else {{\n\t{b2}\n}}"

        # Let-block introducing an RC aggregate + nested destructuring / field take / residual shell!
        if r.random() < 0.18:
            bind_ty = self.rand_type(1)
            bn = self.fresh("b")
            be = self.expr(bind_ty, env, depth - 1)
            sub_env = env + [(bn, bind_ty)]
            if bind_ty[0] == "rec":
                chosen_f, chosen_ft = r.choice(bind_ty[1])
                fn_v = self.fresh("f")
                body = self.expr(t, sub_env + [(fn_v, chosen_ft)], depth - 1)
                return f"{{\n\t{bn} = {be}\n\t{self._param(fn_v, body)} = {bn}.{chosen_f}\n\t{body}\n}}"
            if bind_ty[0] == "tags":
                arms = []
                tags_list = bind_ty[1]
                prod_expr = self._all_variants_expr(tags_list, env, max(0, depth - 2))
                for tag, pls in tags_list:
                    pvars = [self.fresh("p") for _ in pls]
                    arm_e = self.expr(t, sub_env + list(zip(pvars, pls)), depth - 1)
                    pv_fmt = [self._param(pv, arm_e) for pv in pvars]
                    pat = f"{tag}({', '.join(pv_fmt)})" if pv_fmt else tag
                    arms.append(f"\t\t{pat} => {arm_e}")
                arms_s = "\n".join(arms)
                return f"{{\n\t{bn} = {prod_expr}\n\tmatch {bn} {{\n{arms_s}\n\t}}\n}}"
            body = self.expr(t, sub_env, depth - 1)
            return f"{{\n\t{self._param(bn, body)} = {be}\n\t{body}\n}}"

        # Type-specific compositional forms
        k = t[0]
        if k == "str":
            choice = r.random()
            if choice < 0.30:
                s1 = self.expr(STR, env, depth - 1)
                s2 = self.expr(STR, env, depth - 1)
                return f'"${{{s1}}}:${{{s2}}}"'
            if choice < 0.50:
                s1 = self.expr(STR, env, depth - 1)
                s2 = self.expr(STR, env, depth - 1)
                return f"Str.concat({s1}, {s2})"
            if choice < 0.70 and self.prog.rec_helpers:
                rh = r.choice(self.prog.rec_helpers)
                tree_e = self.expr(("nom", rh.nom_name), env, depth - 1)
                return f"{self.q(rh.in_lib)}{rh.name}({tree_e})"
            if choice < 0.85:
                any_ty = self.rand_type(1)
                return f"Str.inspect({self.expr(any_ty, env, depth - 1)})"
            return self.lit_expr(STR)

        if k == "u64":
            choice = r.random()
            if choice < 0.35:
                elem_ty = r.choice([STR, UNIT, U64])
                return f"List.len({self.expr(('list', elem_ty), env, depth - 1)})"
            if choice < 0.65:
                a = self.expr(U64, env, depth - 1)
                b = self.expr(U64, env, depth - 1)
                return f"({a}).plus_wrap({b})"
            return self.lit_expr(U64)

        if k == "i64":
            a = self.expr(I64, env, depth - 1)
            b = self.expr(I64, env, depth - 1)
            return f"({a}).plus_wrap({b})"

        if k == "bool":
            choice = r.random()
            if choice < 0.40:
                s1 = self.expr(STR, env, depth - 1)
                s2 = self.expr(STR, env, depth - 1)
                return f"(({s1}) == ({s2}))"
            if choice < 0.70:
                u1 = self.expr(U64, env, depth - 1)
                u2 = self.expr(U64, env, depth - 1)
                return f"(({u1}) == ({u2}))"
            return self.rt_bool()

        if k == "unit":
            if r.random() < 0.5:
                return f"Box.unbox({self.expr(('box', UNIT), env, depth - 1)})"
            return "{}"

        if k == "box":
            box_helpers = [h for h in self.prog.poly_helpers if h.kind == "box_map"]
            if box_helpers and r.random() < 0.45:
                h = r.choice(box_helpers)
                in_ty = self.rand_type(0)
                p = self.fresh("u")
                body_e = self.expr(t[1], env + [(p, in_ty)], depth - 1)
                return (
                    f"{self.q(h.in_lib)}{h.name}("
                    f"{self.expr(('box', in_ty), env, depth - 1)}, "
                    f"|{self._param(p, body_e)}| {body_e})"
                )
            return f"Box.box({self.expr(t[1], env, depth - 1)})"

        if k == "list":
            elem_ty = t[1]
            list_helpers = [h for h in self.prog.poly_helpers if h.kind == "list_pipe"]
            if list_helpers and r.random() < 0.35:
                h = r.choice(list_helpers)
                src_el = self.rand_type(0)
                p = self.fresh("el")
                body_e = self.expr(elem_ty, env + [(p, src_el)], depth - 1)
                return (
                    f"{self.q(h.in_lib)}{h.name}("
                    f"{self.expr(('list', src_el), env, depth - 1)}, "
                    f"|{self._param(p, body_e)}| {body_e}, "
                    f"{self.expr(elem_ty, env, depth - 1)})"
                )
            if r.random() < 0.35:
                base_l = self.expr(t, env, depth - 1)
                el_e = self.expr(elem_ty, env, depth - 1)
                return f"List.append({base_l}, {el_e})"
            n = r.randint(0, 3)
            els = ", ".join(self.expr(elem_ty, env, depth - 1) for _ in range(n))
            return f"[{els}]"

        if k == "rec":
            fields = t[1]
            upd_helpers = [h for h in self.prog.poly_helpers if h.kind == "rec_upd"]
            fmap = dict(fields)
            matching_upd = [h for h in upd_helpers if h.field_name in fmap]
            if matching_upd and r.random() < 0.40:
                h = r.choice(matching_upd)
                ft = fmap[h.field_name]
                p = self.fresh("fv")
                base_rec = self.expr(t, env, depth - 1)
                body_e = self.expr(ft, env + [(p, ft)], depth - 1)
                return f"{self.q(h.in_lib)}{h.name}({base_rec}, |{self._param(p, body_e)}| {body_e})"
            pm_helpers = [h for h in self.prog.poly_helpers if h.kind == "pair_map"]
            if (
                pm_helpers
                and len(fields) == 2
                and fields[0][0] == "a"
                and fields[1][0] == "b"
                and fields[0][1] == fields[1][1]
                and r.random() < 0.45
            ):
                h = r.choice(pm_helpers)
                src_t = self.rand_type(0)
                p = self.fresh("x")
                src_pair = ("rec", (("a", src_t), ("b", src_t)))
                body_e = self.expr(fields[0][1], env + [(p, src_t)], depth - 1)
                return (
                    f"{self.q(h.in_lib)}{h.name}("
                    f"|{self._param(p, body_e)}| {body_e}, "
                    f"{self.expr(src_pair, env, depth - 1)})"
                )
            if r.random() < 0.25:
                base_rec = self.expr(t, env, depth - 1)
                uf, uft = r.choice(fields)
                return f"{{ ..{base_rec}, {uf}: {self.expr(uft, env, depth - 1)} }}"
            inner = ", ".join(f"{fn}: {self.expr(ft, env, depth - 1)}" for fn, ft in fields)
            return "{ " + inner + " }"

        if k == "tup":
            inner = ", ".join(self.expr(ft, env, depth - 1) for ft in t[1])
            return f"({inner})"

        if k == "tags":
            tag, pls = r.choice(t[1])
            if pls:
                ps = ", ".join(self.expr(pt, env, depth - 1) for pt in pls)
                return f"{tag}({ps})"
            return tag

        if k == "try":
            ok_ty, err_ty = t[1], t[2]
            chain_helpers = [h for h in self.prog.poly_helpers if h.kind == "chain_try"]
            if chain_helpers and err_ty == ERR_STD and r.random() < 0.45:
                h = r.choice(chain_helpers)
                el_t = r.choice([STR, U64])
                p1, p2 = self.fresh("a"), self.fresh("b")
                body_e = self.expr(ok_ty, env + [(p1, el_t), (p2, el_t)], depth - 1)
                return (
                    f"{self.q(h.in_lib)}{h.name}("
                    f"{self.expr(('list', el_t), env, depth - 1)}, "
                    f"|{self._param(p1, body_e)}, {self._param(p2, body_e)}| {body_e})"
                )
            if r.random() < 0.7:
                return f"Ok({self.expr(ok_ty, env, depth - 1)})"
            return f"Err({self.expr(err_ty, env, depth - 1)})"

        if k == "nom":
            return self.lit_expr(t, max(1, depth))

        return self.lit_expr(t, 1)

    def _all_variants_expr(
        self,
        tags_list: tuple[tuple[str, tuple[Any, ...]], ...],
        env: list[tuple[str, tuple[Any, ...]]],
        depth: int,
    ) -> str:
        """Build an `if _z == 0u64 ... else if ...` expression that mentions every variant."""
        def make_ctor(tag: str, pls: tuple[Any, ...]) -> str:
            if not pls:
                return tag
            ps = ", ".join(self.expr(pt, env, depth) for pt in pls)
            return f"{tag}({ps})"

        if len(tags_list) == 1:
            return make_ctor(*tags_list[0])
        parts = []
        for idx, (tag, pls) in enumerate(tags_list[:-1]):
            c = make_ctor(tag, pls)
            if idx == 0:
                parts.append(f"if z == {idx}.U64 {{ {c} }}")
            else:
                parts.append(f"else if z == {idx}.U64 {{ {c} }}")
        last_c = make_ctor(*tags_list[-1])
        parts.append(f"else {{ {last_c} }}")
        return " ".join(parts)

    # -- Program Assembly --------------------------------------------------

    def build_program(self, n_tests: int = 3) -> GeneratedProgram:
        self.synthesize_helpers()
        for idx in range(n_tests):
            target_ty = self.rand_type(2)
            # Keep top-level test return type concrete (avoid open-tag ambiguity in `==`)
            fn_name = f"run_case_{idx}"
            ty_s = self.fmt_ty(target_ty)
            body_e = self.expr(target_ty, [], self.r.randint(2, 3))

            extra_lines = []
            tag_helpers = [h for h in self.prog.poly_helpers if h.kind == "tag_map"]
            if tag_helpers and idx == 0:
                h = tag_helpers[0]
                tv = self.fresh("tm")
                extra_lines.append(
                    f"\t{tv} = {self.q(h.in_lib)}{h.name}({h.tag_name}({self.expr(STR, [], 1)}), |s| \"${{s}}!\")"
                )
                extra_lines.append(f"\t_ = Str.inspect({tv})")
            proj_helpers = [h for h in self.prog.poly_helpers if h.kind == "rec_proj"]
            if proj_helpers and idx == 1:
                h = proj_helpers[0]
                pv = self.fresh("rp")
                extra_lines.append(
                    f"\t{pv} = {self.q(h.in_lib)}{h.name}({{ {h.field_name}: {self.expr(STR, [], 1)}, z: {{}}, xs: [{{}}, {{}}] }})"
                )
                extra_lines.append(f"\t_ = Str.inspect({pv})")

            extras = ("\n".join(extra_lines) + "\n") if extra_lines else ""
            full_body = f"{extras}\t{body_e}\n"
            z_param = "z" if ("z ==" in full_body or "z !=" in full_body) else "_z"
            self.prog.test_fns.append(
                f"{fn_name} : U64 -> {ty_s}\n"
                f"{fn_name} = |{z_param}| {{\n"
                f"{full_body}"
                f"}}\n"
            )
            check_expr = (
                f"({fn_name}(0.U64) == id_rt(0.U64, {fn_name}(0.U64)))"
                if can_eq(target_ty)
                else f"(Str.inspect({fn_name}(0.U64)) == Str.inspect(id_rt(0.U64, {fn_name}(0.U64))))"
            )
            self.prog.expects.append(f"expect {check_expr}\n")

        return self.prog

    def emit_files(self) -> dict[str, str]:
        p = self.prog
        lib_defs: list[str] = []
        main_defs: list[str] = []

        for nm in sorted(p.noms):
            decl = f"{nm} := {self.fmt_ty(p.noms[nm], qualify_noms=False)}\n"
            if p.split:
                lib_defs.append(decl)
            else:
                main_defs.append(decl)

        for h in p.poly_helpers:
            src = self.emit_poly_helper(h)
            if p.split and h.in_lib:
                lib_defs.append(src)
            else:
                main_defs.append(src)

        for rh in p.rec_helpers:
            src = self.emit_rec_helper(rh)
            if p.split and rh.in_lib:
                lib_defs.append(src)
            else:
                main_defs.append(src)

        main_defs.append(
            "id_rt : U64, a -> a\n"
            "id_rt = |z, x| if z != 0.U64 {\n"
            '\tcrash "unreachable"\n'
            "} else {\n"
            "\tx\n"
            "}\n"
        )

        main_defs.extend(p.test_fns)
        main_defs.extend(p.expects)

        if not p.split:
            return {"main.roc": "\n".join(main_defs)}

        lib_body = "\n".join(lib_defs).strip()
        indented = "\n".join(("\t" + line) if line else "" for line in lib_body.splitlines())
        lib_src = f"Lib :: [].{{\n{indented}\n}}\n"
        main_src = "import Lib\n\n" + "\n".join(main_defs)
        return {"Lib.roc": lib_src, "main.roc": main_src}


def generate(seed: int, n_tests: int = 3) -> dict[str, str]:
    """Generate a deterministic `.boxy`-exercising Roc program for `seed`."""
    g = Generator(seed)
    g.build_program(n_tests=n_tests)
    return g.emit_files()


def main(argv: list[str]) -> int:
    seed = int(argv[1]) if len(argv) > 1 else 1
    files = generate(seed)
    for name, src in sorted(files.items()):
        print(f"# ==== {name} ====")
        print(src)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
