"""Pure-Python typed AST and exact reference evaluator for `record-pattern-mut`.

Models Roc's:
  - multi-field records (mixing U8, Bool, U64, Str, List, nested records, tuples, tag unions),
  - record updates `{ ..r, f: v }` (local, chained, and cross-module row-polymorphic),
  - open-record row polymorphism `{ k : U64, ..r }` and rest-record extraction `{ k: _, ..rest }`,
  - nested destructuring patterns (records with `..` and `..rest`, tuples, tag unions,
    list exact & rest patterns `[a, .. as mid, b]`, `as`-patterns, `|` or-patterns, `if` guards),
  - mutable `var $x` bindings, mixed structural reassignment, `while`/`for` loops,
    `break` and `return`, and closures capturing `$var` / loop / destructured values by snapshot.

No compiler internals are touched; every emitted Roc expression corresponds 1-to-1 to an AST node
evaluated here.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any


# --------------------------------------------------------------------------------------------- Types

class Ty:
    """Base class for immutable, hashable AST types."""


@dataclass(frozen=True)
class TU8(Ty):
    pass


@dataclass(frozen=True)
class TU64(Ty):
    pass


@dataclass(frozen=True)
class TBool(Ty):
    pass


@dataclass(frozen=True)
class TStr(Ty):
    pass


@dataclass(frozen=True)
class TList(Ty):
    elem: Ty


@dataclass(frozen=True)
class TRec(Ty):
    # Fields stored sorted by field name for canonical hashing & observation.
    fields: tuple[tuple[str, Ty], ...]

    def field_map(self) -> dict[str, Ty]:
        return dict(self.fields)


@dataclass(frozen=True)
class TTuple(Ty):
    elems: tuple[Ty, ...]


@dataclass(frozen=True)
class TTag(Ty):
    alias: str
    variants: tuple[tuple[str, tuple[Ty, ...]], ...]

    def variant_map(self) -> dict[str, tuple[Ty, ...]]:
        return dict(self.variants)


@dataclass(frozen=True)
class TFn(Ty):
    params: tuple[Ty, ...]
    ret: Ty


@dataclass(frozen=True)
class TRowRec(Ty):
    """Open record type `{ req_fields..., ..row_var }` for polymorphic helper signatures."""
    req_fields: tuple[tuple[str, Ty], ...]
    row_var: str


@dataclass(frozen=True)
class TRowVar(Ty):
    """Bare row variable `r` returned by `{ f: _, ..rest } -> r`."""
    name: str


@dataclass(frozen=True)
class TTyVar(Ty):
    """Generic type variable `a` for higher-order polymorphic helpers."""
    name: str


U8_TY = TU8()
U64_TY = TU64()
BOOL_TY = TBool()
STR_TY = TStr()


def make_rec_ty(fields: dict[str, Ty] | list[tuple[str, Ty]]) -> TRec:
    items = fields.items() if isinstance(fields, dict) else fields
    return TRec(tuple(sorted(items, key=lambda kv: kv[0])))


# --------------------------------------------------------------------------------------------- Patterns

class Pat:
    """Base class for pattern AST nodes."""


@dataclass(frozen=True)
class PWild(Pat):
    pass


@dataclass(frozen=True)
class PVar(Pat):
    name: str
    ty: Ty
    is_mut: bool = False  # True only for `$name` reassignment targets inside SPatReassign


@dataclass(frozen=True)
class PBoolLit(Pat):
    val: bool


@dataclass(frozen=True)
class PU64Lit(Pat):
    val: int


@dataclass(frozen=True)
class PU8Lit(Pat):
    val: int


@dataclass(frozen=True)
class PStrLit(Pat):
    val: str


@dataclass(frozen=True)
class PTup(Pat):
    elems: tuple[Pat, ...]


@dataclass(frozen=True)
class PRec(Pat):
    # `fields` maps field name -> subpattern.
    # If `has_rest` is True and `rest_name` is None -> `{ ..., .. }`.
    # If `has_rest` is True and `rest_name` is str  -> `{ ..., ..rest_name }`.
    # If `has_rest` is False -> all fields of the record are matched.
    fields: tuple[tuple[str, Pat], ...]
    has_rest: bool = False
    rest_name: str | None = None
    rest_ty: Ty | None = None


@dataclass(frozen=True)
class PTag(Pat):
    tag: str
    args: tuple[Pat, ...] = ()


@dataclass(frozen=True)
class PList(Pat):
    prefix: tuple[Pat, ...] = ()
    has_rest: bool = False
    rest_name: str | None = None
    suffix: tuple[Pat, ...] = ()
    elem_ty: Ty = U64_TY


@dataclass(frozen=True)
class PAs(Pat):
    inner: Pat
    name: str
    ty: Ty


@dataclass(frozen=True)
class POr(Pat):
    alts: tuple[Pat, ...]


def pat_bound_vars(pat: Pat) -> dict[str, tuple[Ty, bool]]:
    """Return `{name: (ty, is_mut)}` bound by `pat`."""
    out: dict[str, tuple[Ty, bool]] = {}
    if isinstance(pat, PWild) or isinstance(pat, (PBoolLit, PU64Lit, PU8Lit, PStrLit)):
        return out
    if isinstance(pat, PVar):
        out[pat.name] = (pat.ty, pat.is_mut)
        return out
    if isinstance(pat, PTup):
        for p in pat.elems:
            out.update(pat_bound_vars(p))
        return out
    if isinstance(pat, PRec):
        for _, p in pat.fields:
            out.update(pat_bound_vars(p))
        if pat.has_rest and pat.rest_name is not None:
            assert pat.rest_ty is not None
            out[pat.rest_name] = (pat.rest_ty, False)
        return out
    if isinstance(pat, PTag):
        for p in pat.args:
            out.update(pat_bound_vars(p))
        return out
    if isinstance(pat, PList):
        for p in pat.prefix:
            out.update(pat_bound_vars(p))
        if pat.has_rest and pat.rest_name is not None:
            out[pat.rest_name] = (TList(pat.elem_ty), False)
        for p in pat.suffix:
            out.update(pat_bound_vars(p))
        return out
    if isinstance(pat, PAs):
        out.update(pat_bound_vars(pat.inner))
        out[pat.name] = (pat.ty, False)
        return out
    if isinstance(pat, POr):
        assert pat.alts
        first = pat_bound_vars(pat.alts[0])
        for alt in pat.alts[1:]:
            other = pat_bound_vars(alt)
            assert first == other, f"or-pattern binder mismatch: {first} vs {other}"
        return first
    raise TypeError(f"unknown pattern: {pat!r}")


# --------------------------------------------------------------------------------------------- Expressions & Statements

class Expr:
    """Base class for expression AST nodes."""


class Stmt:
    """Base class for statement AST nodes."""


@dataclass(frozen=True)
class EU8(Expr):
    val: int  # 0..255


@dataclass(frozen=True)
class EU64(Expr):
    val: int
    runtime_z: bool = False  # if True, emits `(val.U64 + z)` to defeat CTFE


@dataclass(frozen=True)
class EBool(Expr):
    val: bool


@dataclass(frozen=True)
class EStr(Expr):
    val: str


@dataclass(frozen=True)
class EVar(Expr):
    name: str
    is_mut: bool = False


@dataclass(frozen=True)
class EBinOp(Expr):
    # Supported ops: "+", "*", "%", "==", "!=", "<", "<=", ">", ">=", "and", "or"
    op: str
    left: Expr
    right: Expr


@dataclass(frozen=True)
class ESubSat(Expr):
    """Safe U64 saturating subtraction: `if a >= b (a - b) else 0.U64`."""
    left: Expr
    right: Expr


@dataclass(frozen=True)
class EAddU8Safe(Expr):
    """Safe U8 step: `(a.to_u64() + b.to_u64()).to_u8_wrap()`."""
    left: Expr
    right: Expr


@dataclass(frozen=True)
class ENot(Expr):
    expr: Expr


@dataclass(frozen=True)
class EStrConcat(Expr):
    left: Expr
    right: Expr


@dataclass(frozen=True)
class EStrLen(Expr):
    expr: Expr


@dataclass(frozen=True)
class EU64ToStr(Expr):
    expr: Expr


@dataclass(frozen=True)
class EU8ToStr(Expr):
    expr: Expr


@dataclass(frozen=True)
class EU8ToU64(Expr):
    expr: Expr


@dataclass(frozen=True)
class EListLit(Expr):
    items: tuple[Expr, ...]
    elem_ty: Ty


@dataclass(frozen=True)
class EListAppend(Expr):
    lst: Expr
    item: Expr


@dataclass(frozen=True)
class EListConcat(Expr):
    left: Expr
    right: Expr


@dataclass(frozen=True)
class EListLen(Expr):
    lst: Expr


@dataclass(frozen=True)
class ERecLit(Expr):
    fields: tuple[tuple[str, Expr], ...]


@dataclass(frozen=True)
class ERecField(Expr):
    rec: Expr
    field: str


@dataclass(frozen=True)
class ERecUpdate(Expr):
    base: Expr
    updates: tuple[tuple[str, Expr], ...]


@dataclass(frozen=True)
class ETupLit(Expr):
    elems: tuple[Expr, ...]


@dataclass(frozen=True)
class ETupIdx(Expr):
    tup: Expr
    idx: int


@dataclass(frozen=True)
class ETagLit(Expr):
    tag: str
    args: tuple[Expr, ...]
    tag_ty: TTag


@dataclass(frozen=True)
class ELambda(Expr):
    params: tuple[tuple[str, Ty], ...]
    body: Expr


@dataclass(frozen=True)
class ECall(Expr):
    fn_expr: Expr
    args: tuple[Expr, ...]


@dataclass(frozen=True)
class EHelperCall(Expr):
    mod: str  # "Helper" or "" (local function in app.roc)
    name: str
    args: tuple[Expr, ...]


@dataclass(frozen=True)
class EIf(Expr):
    cond: Expr
    then_br: Expr
    else_br: Expr


@dataclass(frozen=True)
class MatchArm:
    pat: Pat
    guard: Expr | None
    body: Expr


@dataclass(frozen=True)
class EMatch(Expr):
    scrutinee: Expr
    arms: tuple[MatchArm, ...]


@dataclass(frozen=True)
class EBlock(Expr):
    stmts: tuple[Stmt, ...]
    result: Expr


@dataclass(frozen=True)
class EShow(Expr):
    """Canonical structural formatter `show_<ty>(expr)` observing every field/element."""
    expr: Expr
    ty: Ty


@dataclass(frozen=True)
class SLet(Stmt):
    pat: Pat
    rhs: Expr
    ty_annot: Ty | None = None  # Only used when `pat` is a simple PVar


@dataclass(frozen=True)
class SVarDecl(Stmt):
    name: str
    rhs: Expr
    ty_annot: Ty | None = None


@dataclass(frozen=True)
class SVarAssign(Stmt):
    name: str
    rhs: Expr


@dataclass(frozen=True)
class SPatReassign(Stmt):
    """Mixed structural destructuring that reassigns one or more existing `$var`s."""
    pat: Pat
    rhs: Expr


@dataclass(frozen=True)
class SWhile(Stmt):
    cond: Expr
    body: tuple[Stmt, ...]


@dataclass(frozen=True)
class SFor(Stmt):
    binder: Pat
    iterable: Expr
    body: tuple[Stmt, ...]


@dataclass(frozen=True)
class SIfStmt(Stmt):
    cond: Expr
    then_body: tuple[Stmt, ...]
    else_body: tuple[Stmt, ...]


@dataclass(frozen=True)
class MatchStmtArm:
    pat: Pat
    guard: Expr | None
    body: tuple[Stmt, ...]


@dataclass(frozen=True)
class SMatchStmt(Stmt):
    scrutinee: Expr
    arms: tuple[MatchStmtArm, ...]


@dataclass(frozen=True)
class SBreak(Stmt):
    pass


@dataclass(frozen=True)
class SReturn(Stmt):
    expr: Expr


# --------------------------------------------------------------------------------------------- Program AST

@dataclass
class FuncDef:
    name: str
    mod: str  # "Helper" or ""
    param_pats: tuple[Pat, ...]
    param_tys: tuple[Ty, ...]
    ret_ty: Ty
    body: Expr


@dataclass
class CaseDef:
    case_id: int
    stmts: tuple[Stmt, ...]
    result: Expr  # evaluates to Str


@dataclass
class Prog:
    seed: int
    tag_aliases: list[TTag] = field(default_factory=list)
    helper_funcs: list[FuncDef] = field(default_factory=list)
    local_funcs: list[FuncDef] = field(default_factory=list)
    cases: list[CaseDef] = field(default_factory=list)


# --------------------------------------------------------------------------------------------- Runtime values

@dataclass(frozen=True)
class ListVal:
    items: tuple[Any, ...]


@dataclass(frozen=True)
class RecVal:
    fields: tuple[tuple[str, Any], ...]  # sorted by field name

    def get(self, name: str) -> Any:
        for k, v in self.fields:
            if k == name:
                return v
        raise KeyError(f"record missing field {name!r} in {self.fields!r}")

    def as_dict(self) -> dict[str, Any]:
        return dict(self.fields)

    def updated(self, updates: dict[str, Any]) -> RecVal:
        d = dict(self.fields)
        for k, v in updates.items():
            if k not in d:
                raise KeyError(f"record update field {k!r} not in {sorted(d)}")
            d[k] = v
        return make_rec_val(d)

    def without(self, drop_keys: set[str]) -> RecVal:
        return RecVal(tuple((k, v) for k, v in self.fields if k not in drop_keys))


def make_rec_val(fields: dict[str, Any]) -> RecVal:
    return RecVal(tuple(sorted(fields.items(), key=lambda kv: kv[0])))


@dataclass(frozen=True)
class TupVal:
    elems: tuple[Any, ...]


@dataclass(frozen=True)
class TagVal:
    tag: str
    args: tuple[Any, ...]


@dataclass(frozen=True)
class ClosureVal:
    params: tuple[str, ...]
    body: Expr
    env: dict[str, Any]
    mut_snap: dict[str, Any]


# --------------------------------------------------------------------------------------------- Canonical formatting

def fmt_val(val: Any, ty: Ty) -> str:
    """Exact canonical string representation matching emitted `show_<ty>` Roc functions."""
    if isinstance(ty, TU8):
        assert isinstance(val, int) and not isinstance(val, bool)
        return str(val)
    if isinstance(ty, TU64):
        assert isinstance(val, int) and not isinstance(val, bool)
        return str(val)
    if isinstance(ty, TBool):
        assert isinstance(val, bool)
        return "T" if val else "F"
    if isinstance(ty, TStr):
        assert isinstance(val, str)
        return val
    if isinstance(ty, TList):
        assert isinstance(val, ListVal)
        inner = ",".join(fmt_val(x, ty.elem) for x in val.items)
        return f"[{inner}]"
    if isinstance(ty, TTuple):
        assert isinstance(val, TupVal) and len(val.elems) == len(ty.elems)
        inner = ",".join(fmt_val(x, t) for x, t in zip(val.elems, ty.elems))
        return f"({inner})"
    if isinstance(ty, TRec):
        assert isinstance(val, RecVal)
        parts = [f"{k}={fmt_val(val.get(k), ft)}" for k, ft in ty.fields]
        return "{" + ",".join(parts) + "}"
    if isinstance(ty, TTag):
        assert isinstance(val, TagVal)
        vmap = ty.variant_map()
        arg_tys = vmap[val.tag]
        if not arg_tys:
            return val.tag
        inner = ",".join(fmt_val(a, t) for a, t in zip(val.args, arg_tys))
        return f"{val.tag}({inner})"
    raise TypeError(f"cannot format value of type {ty!r}: {val!r}")


# --------------------------------------------------------------------------------------------- Exact Evaluator

class _BreakSignal(Exception):
    pass


class _ReturnSignal(Exception):
    def __init__(self, val: Any) -> None:
        self.val = val


class EvalError(RuntimeError):
    pass


MAX_STEPS = 200_000


class Evaluator:
    def __init__(self, prog: Prog) -> None:
        self.prog = prog
        self.funcs: dict[tuple[str, str], FuncDef] = {}
        for fn in prog.helper_funcs:
            self.funcs[(fn.mod, fn.name)] = fn
        for fn in prog.local_funcs:
            self.funcs[(fn.mod, fn.name)] = fn
        self.steps = 0

    def _tick(self) -> None:
        self.steps += 1
        if self.steps > MAX_STEPS:
            raise EvalError("evaluator step limit exceeded (non-terminating loop?)")

    def match_pat(self, pat: Pat, val: Any) -> tuple[dict[str, Any], dict[str, Any]] | None:
        """Match `pat` against `val`.

        Returns `(imm_binds, mut_reassigns)` on success, or `None` on mismatch.
        """
        if isinstance(pat, PWild):
            return ({}, {})
        if isinstance(pat, PVar):
            if pat.is_mut:
                return ({}, {pat.name: val})
            return ({pat.name: val}, {})
        if isinstance(pat, PBoolLit):
            return ({}, {}) if (isinstance(val, bool) and val == pat.val) else None
        if isinstance(pat, PU64Lit):
            return ({}, {}) if (isinstance(val, int) and not isinstance(val, bool) and val == pat.val) else None
        if isinstance(pat, PU8Lit):
            return ({}, {}) if (isinstance(val, int) and not isinstance(val, bool) and val == pat.val) else None
        if isinstance(pat, PStrLit):
            return ({}, {}) if (isinstance(val, str) and val == pat.val) else None
        if isinstance(pat, PTup):
            if not isinstance(val, TupVal) or len(val.elems) != len(pat.elems):
                return None
            imm: dict[str, Any] = {}
            mut: dict[str, Any] = {}
            for sub_p, sub_v in zip(pat.elems, val.elems):
                m = self.match_pat(sub_p, sub_v)
                if m is None:
                    return None
                imm.update(m[0])
                mut.update(m[1])
            return (imm, mut)
        if isinstance(pat, PRec):
            if not isinstance(val, RecVal):
                return None
            vdict = val.as_dict()
            matched_keys: set[str] = set()
            imm = {}
            mut = {}
            for fname, sub_p in pat.fields:
                if fname not in vdict:
                    return None
                matched_keys.add(fname)
                m = self.match_pat(sub_p, vdict[fname])
                if m is None:
                    return None
                imm.update(m[0])
                mut.update(m[1])
            if not pat.has_rest and len(matched_keys) != len(vdict):
                return None
            if pat.has_rest and pat.rest_name is not None:
                imm[pat.rest_name] = val.without(matched_keys)
            return (imm, mut)
        if isinstance(pat, PTag):
            if not isinstance(val, TagVal) or val.tag != pat.tag or len(val.args) != len(pat.args):
                return None
            imm = {}
            mut = {}
            for sub_p, sub_v in zip(pat.args, val.args):
                m = self.match_pat(sub_p, sub_v)
                if m is None:
                    return None
                imm.update(m[0])
                mut.update(m[1])
            return (imm, mut)
        if isinstance(pat, PList):
            if not isinstance(val, ListVal):
                return None
            items = val.items
            n_pre = len(pat.prefix)
            n_suf = len(pat.suffix)
            if not pat.has_rest:
                if len(items) != n_pre:
                    return None
                imm = {}
                mut = {}
                for sub_p, sub_v in zip(pat.prefix, items):
                    m = self.match_pat(sub_p, sub_v)
                    if m is None:
                        return None
                    imm.update(m[0])
                    mut.update(m[1])
                return (imm, mut)
            if len(items) < n_pre + n_suf:
                return None
            imm = {}
            mut = {}
            for i, sub_p in enumerate(pat.prefix):
                m = self.match_pat(sub_p, items[i])
                if m is None:
                    return None
                imm.update(m[0])
                mut.update(m[1])
            end_mid = len(items) - n_suf
            if pat.rest_name is not None:
                imm[pat.rest_name] = ListVal(items[n_pre:end_mid])
            for j, sub_p in enumerate(pat.suffix):
                m = self.match_pat(sub_p, items[end_mid + j])
                if m is None:
                    return None
                imm.update(m[0])
                mut.update(m[1])
            return (imm, mut)
        if isinstance(pat, PAs):
            m = self.match_pat(pat.inner, val)
            if m is None:
                return None
            imm = dict(m[0])
            imm[pat.name] = val
            return (imm, m[1])
        if isinstance(pat, POr):
            for alt in pat.alts:
                m = self.match_pat(alt, val)
                if m is not None:
                    return m
            return None
        raise TypeError(f"unknown pattern: {pat!r}")

    def eval_expr(self, expr: Expr, env: dict[str, Any], mut_env: dict[str, Any]) -> Any:
        self._tick()
        if isinstance(expr, EU8):
            return expr.val & 0xFF
        if isinstance(expr, EU64):
            return expr.val
        if isinstance(expr, EBool):
            return expr.val
        if isinstance(expr, EStr):
            return expr.val
        if isinstance(expr, EVar):
            if expr.is_mut:
                if expr.name not in mut_env:
                    raise EvalError(f"unbound mutable var ${expr.name}")
                return mut_env[expr.name]
            if expr.name not in env:
                raise EvalError(f"unbound var {expr.name}")
            return env[expr.name]
        if isinstance(expr, EBinOp):
            if expr.op == "and":
                lv = self.eval_expr(expr.left, env, mut_env)
                return False if not lv else bool(self.eval_expr(expr.right, env, mut_env))
            if expr.op == "or":
                lv = self.eval_expr(expr.left, env, mut_env)
                return True if lv else bool(self.eval_expr(expr.right, env, mut_env))
            lv = self.eval_expr(expr.left, env, mut_env)
            rv = self.eval_expr(expr.right, env, mut_env)
            op = expr.op
            if op == "+":
                return lv + rv
            if op == "*":
                return lv * rv
            if op == "%":
                if rv == 0:
                    raise EvalError("modulo by zero")
                return lv % rv
            if op == "==":
                return lv == rv
            if op == "!=":
                return lv != rv
            if op == "<":
                return lv < rv
            if op == "<=":
                return lv <= rv
            if op == ">":
                return lv > rv
            if op == ">=":
                return lv >= rv
            raise EvalError(f"unknown binop {op!r}")
        if isinstance(expr, ESubSat):
            lv = self.eval_expr(expr.left, env, mut_env)
            rv = self.eval_expr(expr.right, env, mut_env)
            return lv - rv if lv >= rv else 0
        if isinstance(expr, EAddU8Safe):
            lv = self.eval_expr(expr.left, env, mut_env)
            rv = self.eval_expr(expr.right, env, mut_env)
            return (lv + rv) & 0xFF
        if isinstance(expr, ENot):
            return not bool(self.eval_expr(expr.expr, env, mut_env))
        if isinstance(expr, EStrConcat):
            return self.eval_expr(expr.left, env, mut_env) + self.eval_expr(expr.right, env, mut_env)
        if isinstance(expr, EStrLen):
            s = self.eval_expr(expr.expr, env, mut_env)
            return len(s.encode("utf-8"))
        if isinstance(expr, EU64ToStr):
            return str(self.eval_expr(expr.expr, env, mut_env))
        if isinstance(expr, EU8ToStr):
            return str(self.eval_expr(expr.expr, env, mut_env))
        if isinstance(expr, EU8ToU64):
            return int(self.eval_expr(expr.expr, env, mut_env))
        if isinstance(expr, EListLit):
            return ListVal(tuple(self.eval_expr(it, env, mut_env) for it in expr.items))
        if isinstance(expr, EListAppend):
            lv = self.eval_expr(expr.lst, env, mut_env)
            iv = self.eval_expr(expr.item, env, mut_env)
            return ListVal(lv.items + (iv,))
        if isinstance(expr, EListConcat):
            lv = self.eval_expr(expr.left, env, mut_env)
            rv = self.eval_expr(expr.right, env, mut_env)
            return ListVal(lv.items + rv.items)
        if isinstance(expr, EListLen):
            lv = self.eval_expr(expr.lst, env, mut_env)
            return len(lv.items)
        if isinstance(expr, ERecLit):
            return make_rec_val({k: self.eval_expr(v, env, mut_env) for k, v in expr.fields})
        if isinstance(expr, ERecField):
            rv = self.eval_expr(expr.rec, env, mut_env)
            assert isinstance(rv, RecVal), f"expected RecVal, got {rv!r}"
            return rv.get(expr.field)
        if isinstance(expr, ERecUpdate):
            # Roc evaluates base first, then updated fields left-to-right.
            base_v = self.eval_expr(expr.base, env, mut_env)
            assert isinstance(base_v, RecVal), f"expected RecVal, got {base_v!r}"
            upd = {k: self.eval_expr(v, env, mut_env) for k, v in expr.updates}
            return base_v.updated(upd)
        if isinstance(expr, ETupLit):
            return TupVal(tuple(self.eval_expr(e, env, mut_env) for e in expr.elems))
        if isinstance(expr, ETupIdx):
            tv = self.eval_expr(expr.tup, env, mut_env)
            assert isinstance(tv, TupVal)
            return tv.elems[expr.idx]
        if isinstance(expr, ETagLit):
            return TagVal(expr.tag, tuple(self.eval_expr(a, env, mut_env) for a in expr.args))
        if isinstance(expr, ELambda):
            # Snapshot both immutable bindings and current values of mutable `$var`s!
            return ClosureVal(
                params=tuple(p for p, _ in expr.params),
                body=expr.body,
                env=dict(env),
                mut_snap=dict(mut_env),
            )
        if isinstance(expr, ECall):
            fn_v = self.eval_expr(expr.fn_expr, env, mut_env)
            arg_vs = [self.eval_expr(a, env, mut_env) for a in expr.args]
            assert isinstance(fn_v, ClosureVal), f"expected ClosureVal, got {fn_v!r}"
            assert len(arg_vs) == len(fn_v.params)
            call_env = dict(fn_v.env)
            for pname, aval in zip(fn_v.params, arg_vs):
                call_env[pname] = aval
            call_mut = dict(fn_v.mut_snap)
            try:
                return self.eval_expr(fn_v.body, call_env, call_mut)
            except _ReturnSignal as ret:
                return ret.val
        if isinstance(expr, EHelperCall):
            fn_def = self.funcs[(expr.mod, expr.name)]
            arg_vs = [self.eval_expr(a, env, mut_env) for a in expr.args]
            assert len(arg_vs) == len(fn_def.param_pats)
            call_env: dict[str, Any] = {}
            call_mut: dict[str, Any] = {}
            for pat, aval in zip(fn_def.param_pats, arg_vs):
                m = self.match_pat(pat, aval)
                if m is None:
                    raise EvalError(f"irrefutable param pattern failed in {fn_def.name}")
                call_env.update(m[0])
            try:
                return self.eval_expr(fn_def.body, call_env, call_mut)
            except _ReturnSignal as ret:
                return ret.val
        if isinstance(expr, EIf):
            cv = self.eval_expr(expr.cond, env, mut_env)
            branch = expr.then_br if cv else expr.else_br
            return self.eval_expr(branch, env, mut_env)
        if isinstance(expr, EMatch):
            sv = self.eval_expr(expr.scrutinee, env, mut_env)
            for arm in expr.arms:
                m = self.match_pat(arm.pat, sv)
                if m is None:
                    continue
                arm_env = dict(env)
                arm_env.update(m[0])
                if arm.guard is not None:
                    gv = self.eval_expr(arm.guard, arm_env, mut_env)
                    if not gv:
                        continue
                return self.eval_expr(arm.body, arm_env, mut_env)
            raise EvalError(f"non-exhaustive match for value {sv!r}")
        if isinstance(expr, EBlock):
            block_env = dict(env)
            declared_muts: set[str] = set()
            try:
                self.exec_stmts(expr.stmts, block_env, mut_env, declared_muts)
                return self.eval_expr(expr.result, block_env, mut_env)
            finally:
                for mname in declared_muts:
                    mut_env.pop(mname, None)
        if isinstance(expr, EShow):
            v = self.eval_expr(expr.expr, env, mut_env)
            return fmt_val(v, expr.ty)
        raise TypeError(f"unknown expr: {expr!r}")

    def exec_stmts(
        self,
        stmts: tuple[Stmt, ...],
        env: dict[str, Any],
        mut_env: dict[str, Any],
        declared_muts: set[str],
    ) -> None:
        for st in stmts:
            self._tick()
            if isinstance(st, SLet):
                rv = self.eval_expr(st.rhs, env, mut_env)
                m = self.match_pat(st.pat, rv)
                if m is None:
                    raise EvalError(f"let pattern mismatch: {st.pat!r} vs {rv!r}")
                env.update(m[0])
            elif isinstance(st, SVarDecl):
                rv = self.eval_expr(st.rhs, env, mut_env)
                mut_env[st.name] = rv
                declared_muts.add(st.name)
            elif isinstance(st, SVarAssign):
                if st.name not in mut_env:
                    raise EvalError(f"assign to undeclared var ${st.name}")
                mut_env[st.name] = self.eval_expr(st.rhs, env, mut_env)
            elif isinstance(st, SPatReassign):
                rv = self.eval_expr(st.rhs, env, mut_env)
                m = self.match_pat(st.pat, rv)
                if m is None:
                    raise EvalError(f"pat reassign mismatch: {st.pat!r} vs {rv!r}")
                env.update(m[0])
                for k, v in m[1].items():
                    if k not in mut_env:
                        raise EvalError(f"pat reassign to undeclared var ${k}")
                    mut_env[k] = v
            elif isinstance(st, SWhile):
                while self.eval_expr(st.cond, env, mut_env):
                    self._tick()
                    iter_env = dict(env)
                    iter_muts: set[str] = set()
                    try:
                        self.exec_stmts(st.body, iter_env, mut_env, iter_muts)
                    except _BreakSignal:
                        break
                    finally:
                        for mname in iter_muts:
                            mut_env.pop(mname, None)
            elif isinstance(st, SFor):
                iterable = self.eval_expr(st.iterable, env, mut_env)
                assert isinstance(iterable, ListVal)
                for item in iterable.items:
                    self._tick()
                    m = self.match_pat(st.binder, item)
                    if m is None:
                        raise EvalError(f"for binder mismatch: {st.binder!r} vs {item!r}")
                    iter_env = dict(env)
                    iter_env.update(m[0])
                    iter_muts: set[str] = set()
                    try:
                        self.exec_stmts(st.body, iter_env, mut_env, iter_muts)
                    except _BreakSignal:
                        break
                    finally:
                        for mname in iter_muts:
                            mut_env.pop(mname, None)
            elif isinstance(st, SIfStmt):
                cv = self.eval_expr(st.cond, env, mut_env)
                br = st.then_body if cv else st.else_body
                br_env = dict(env)
                br_muts: set[str] = set()
                try:
                    self.exec_stmts(br, br_env, mut_env, br_muts)
                finally:
                    for mname in br_muts:
                        mut_env.pop(mname, None)
            elif isinstance(st, SMatchStmt):
                sv = self.eval_expr(st.scrutinee, env, mut_env)
                matched = False
                for arm in st.arms:
                    m = self.match_pat(arm.pat, sv)
                    if m is None:
                        continue
                    arm_env = dict(env)
                    arm_env.update(m[0])
                    if arm.guard is not None:
                        if not self.eval_expr(arm.guard, arm_env, mut_env):
                            continue
                    matched = True
                    arm_muts: set[str] = set()
                    try:
                        self.exec_stmts(arm.body, arm_env, mut_env, arm_muts)
                    finally:
                        for mname in arm_muts:
                            mut_env.pop(mname, None)
                    break
                if not matched:
                    raise EvalError(f"non-exhaustive match stmt for {sv!r}")
            elif isinstance(st, SBreak):
                raise _BreakSignal()
            elif isinstance(st, SReturn):
                val = self.eval_expr(st.expr, env, mut_env)
                raise _ReturnSignal(val)
            else:
                raise TypeError(f"unknown stmt: {st!r}")

    def eval_case(self, case: CaseDef) -> str:
        env: dict[str, Any] = {"z": 0}
        mut_env: dict[str, Any] = {}
        declared: set[str] = set()
        try:
            self.exec_stmts(case.stmts, env, mut_env, declared)
            out = self.eval_expr(case.result, env, mut_env)
        except _ReturnSignal as ret:
            out = ret.val
        assert isinstance(out, str), f"case {case.case_id} returned non-Str: {out!r}"
        return f"c{case.case_id} {out}"


def expected_lines(prog: Prog) -> list[str]:
    ev = Evaluator(prog)
    return [ev.eval_case(c) for c in prog.cases]
