"""Compositional typed random program generator, Roc emitter, and independent Python
reference evaluator for the `trmc-tailcall` formal model.

Strictly compositional: synthesizes recursive nominal tag unions, typed expressions,
statements, loops, closures, self-tail functions, TRMC builders/transformers,
monomorphic and polymorphic mutual tail-recursion cycles, equality/logic tail
combinators, and deep-recursion probes from small typed grammar productions.
Zero hardcoded scenario catalogs.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import copy
import random
import sys
from typing import Any


# --------------------------------------------------------------------------------------------- Type algebra

@dataclass(frozen=True)
class TyU64:
    pass


@dataclass(frozen=True)
class TyBool:
    pass


@dataclass(frozen=True)
class TyStr:
    pass


@dataclass(frozen=True)
class TyList:
    elem: "Ty"


@dataclass(frozen=True)
class TyRec:
    fields: tuple[tuple[str, "Ty"], ...]


@dataclass(frozen=True)
class TyTup:
    left: "Ty"
    right: "Ty"


@dataclass(frozen=True)
class TyNom:
    name: str


@dataclass(frozen=True)
class TyVar:
    name: str


@dataclass(frozen=True)
class TyFn:
    arg: "Ty"
    ret: "Ty"


Ty = TyU64 | TyBool | TyStr | TyList | TyRec | TyTup | TyNom | TyVar | TyFn


def emit_ty(ty: Ty) -> str:
    if isinstance(ty, TyU64):
        return "U64"
    if isinstance(ty, TyBool):
        return "Bool"
    if isinstance(ty, TyStr):
        return "Str"
    if isinstance(ty, TyList):
        return f"List({emit_ty(ty.elem)})"
    if isinstance(ty, TyRec):
        inner = ", ".join(f"{k} : {emit_ty(v)}" for k, v in ty.fields)
        return "{ " + inner + " }"
    if isinstance(ty, TyTup):
        return f"({emit_ty(ty.left)}, {emit_ty(ty.right)})"
    if isinstance(ty, TyNom):
        return ty.name
    if isinstance(ty, TyVar):
        return ty.name
    if isinstance(ty, TyFn):
        return f"({emit_ty(ty.arg)} -> {emit_ty(ty.ret)})"
    raise TypeError(f"unknown type: {ty!r}")


def ty_contains_nom(ty: Ty, nom: str) -> bool:
    if isinstance(ty, TyNom):
        return ty.name == nom
    if isinstance(ty, TyList):
        return ty_contains_nom(ty.elem, nom)
    if isinstance(ty, TyRec):
        return any(ty_contains_nom(ft, nom) for _, ft in ty.fields)
    if isinstance(ty, TyTup):
        return ty_contains_nom(ty.left, nom) or ty_contains_nom(ty.right, nom)
    if isinstance(ty, TyFn):
        return ty_contains_nom(ty.arg, nom) or ty_contains_nom(ty.ret, nom)
    return False


def ty_collect_noms(ty: Ty, out: set[str]) -> None:
    if isinstance(ty, TyNom):
        out.add(ty.name)
    elif isinstance(ty, TyList):
        ty_collect_noms(ty.elem, out)
    elif isinstance(ty, TyRec):
        for _, ft in ty.fields:
            ty_collect_noms(ft, out)
    elif isinstance(ty, TyTup):
        ty_collect_noms(ty.left, out)
        ty_collect_noms(ty.right, out)
    elif isinstance(ty, TyFn):
        ty_collect_noms(ty.arg, out)
        ty_collect_noms(ty.ret, out)


# --------------------------------------------------------------------------------------------- Nominal definitions

@dataclass(frozen=True)
class Variant:
    tag: str
    fields: tuple[Ty, ...]


@dataclass(frozen=True)
class NominalType:
    name: str
    shape: str  # "list" | "tree" | "rose" | "nested_rec" | "nested_tup"
    variants: tuple[Variant, ...]
    has_is_eq: bool = True

    def base_variants(self) -> list[Variant]:
        return [v for v in self.variants if not any(ty_contains_nom(f, self.name) for f in v.fields)]

    def rec_variants(self) -> list[Variant]:
        return [v for v in self.variants if any(ty_contains_nom(f, self.name) for f in v.fields)]


# --------------------------------------------------------------------------------------------- Expressions & Statements AST

@dataclass(frozen=True)
class LitU64:
    val: int


@dataclass(frozen=True)
class LitBool:
    val: bool


@dataclass(frozen=True)
class LitStr:
    val: str


@dataclass(frozen=True)
class RuntimeZero:
    pass


@dataclass(frozen=True)
class Var:
    name: str
    is_mut: bool = False


@dataclass(frozen=True)
class BinOp:
    op: str
    left: "Expr"
    right: "Expr"


@dataclass(frozen=True)
class UnaryOp:
    op: str
    arg: "Expr"


@dataclass(frozen=True)
class MkList:
    elem_ty: Ty
    elems: tuple["Expr", ...]


@dataclass(frozen=True)
class MkRec:
    fields: tuple[tuple[str, "Expr"], ...]


@dataclass(frozen=True)
class MkTup:
    left: "Expr"
    right: "Expr"


@dataclass(frozen=True)
class FieldGet:
    rec: "Expr"
    field: str


@dataclass(frozen=True)
class TupGet:
    tup: "Expr"
    idx: int


@dataclass(frozen=True)
class MkTag:
    nom: str
    tag: str
    args: tuple["Expr", ...]


@dataclass(frozen=True)
class IfExpr:
    cond: "Expr"
    then_e: "Expr"
    else_e: "Expr"


@dataclass(frozen=True)
class MatchArm:
    tag: str
    binders: tuple[str, ...]
    body: "Expr"


@dataclass(frozen=True)
class MatchNom:
    scrut: "Expr"
    nom: str
    arms: tuple[MatchArm, ...]


@dataclass(frozen=True)
class Call:
    fn: str
    args: tuple["Expr", ...]


@dataclass(frozen=True)
class CallVar:
    fn_var: str
    arg: "Expr"


@dataclass(frozen=True)
class Lambda:
    param: str
    body: "Expr"


@dataclass(frozen=True)
class LambdaApply:
    param: str
    body: "Expr"
    arg: "Expr"
    dbg_result: bool = False


@dataclass(frozen=True)
class BlockExpr:
    stmts: tuple["Stmt", ...]
    result: "Expr"


Expr = (
    LitU64
    | LitBool
    | LitStr
    | RuntimeZero
    | Var
    | BinOp
    | UnaryOp
    | MkList
    | MkRec
    | MkTup
    | FieldGet
    | TupGet
    | MkTag
    | IfExpr
    | MatchNom
    | Call
    | CallVar
    | Lambda
    | LambdaApply
    | BlockExpr
)


@dataclass(frozen=True)
class LetStmt:
    name: str
    ty: Ty | None
    expr: Expr


@dataclass(frozen=True)
class VarDecl:
    name: str
    ty: Ty | None
    expr: Expr


@dataclass(frozen=True)
class VarSet:
    name: str
    expr: Expr


@dataclass(frozen=True)
class WhileStmt:
    cond: Expr
    body: tuple["Stmt", ...]


@dataclass(frozen=True)
class ForStmt:
    item: str
    iterable: Expr
    body: tuple["Stmt", ...]


@dataclass(frozen=True)
class IfStmt:
    cond: Expr
    then_stmts: tuple["Stmt", ...]
    else_stmts: tuple["Stmt", ...] = ()


@dataclass(frozen=True)
class BreakStmt:
    pass


@dataclass(frozen=True)
class ReturnStmt:
    expr: Expr


@dataclass(frozen=True)
class DbgStmt:
    expr: Expr


Stmt = LetStmt | VarDecl | VarSet | WhileStmt | ForStmt | IfStmt | BreakStmt | ReturnStmt | DbgStmt


@dataclass
class FuncDef:
    name: str
    params: list[tuple[str, Ty]]
    ret_ty: Ty
    body: Expr
    role: str = "helper"  # "self_tail" | "trmc_build" | "trmc_map" | "mutual" | "poly_mutual" | "consumer" | "loop" | "eq_comb"
    expected_tail: str | None = None  # "trmc" | "tce" | "mutual" | None


@dataclass
class TestCase:
    name: str
    body: Expr
    ret_ty: Ty
    kind: str = "general"  # "general" | "deep_trmc" | "deep_tce" | "deep_mutual" | "deep_poly" | "loop" | "eq"


@dataclass
class Prog:
    seed: int
    nominals: list[NominalType]
    funcs: list[FuncDef]
    cases: list[TestCase]


# --------------------------------------------------------------------------------------------- AST dependency analysis & pruning

def _collect_expr_refs(e: Expr, fns: set[str], noms: set[str]) -> None:
    if isinstance(e, (LitU64, LitBool, LitStr, RuntimeZero, Var)):
        return
    if isinstance(e, BinOp):
        _collect_expr_refs(e.left, fns, noms)
        _collect_expr_refs(e.right, fns, noms)
    elif isinstance(e, UnaryOp):
        _collect_expr_refs(e.arg, fns, noms)
    elif isinstance(e, MkList):
        ty_collect_noms(e.elem_ty, noms)
        for el in e.elems:
            _collect_expr_refs(el, fns, noms)
    elif isinstance(e, MkRec):
        for _, fv in e.fields:
            _collect_expr_refs(fv, fns, noms)
    elif isinstance(e, MkTup):
        _collect_expr_refs(e.left, fns, noms)
        _collect_expr_refs(e.right, fns, noms)
    elif isinstance(e, FieldGet):
        _collect_expr_refs(e.rec, fns, noms)
    elif isinstance(e, TupGet):
        _collect_expr_refs(e.tup, fns, noms)
    elif isinstance(e, MkTag):
        noms.add(e.nom)
        for a in e.args:
            _collect_expr_refs(a, fns, noms)
    elif isinstance(e, IfExpr):
        _collect_expr_refs(e.cond, fns, noms)
        _collect_expr_refs(e.then_e, fns, noms)
        _collect_expr_refs(e.else_e, fns, noms)
    elif isinstance(e, MatchNom):
        noms.add(e.nom)
        _collect_expr_refs(e.scrut, fns, noms)
        for arm in e.arms:
            _collect_expr_refs(arm.body, fns, noms)
    elif isinstance(e, Call):
        fns.add(e.fn)
        for a in e.args:
            _collect_expr_refs(a, fns, noms)
    elif isinstance(e, CallVar):
        _collect_expr_refs(e.arg, fns, noms)
    elif isinstance(e, Lambda):
        _collect_expr_refs(e.body, fns, noms)
    elif isinstance(e, LambdaApply):
        _collect_expr_refs(e.body, fns, noms)
        _collect_expr_refs(e.arg, fns, noms)
    elif isinstance(e, BlockExpr):
        for s in e.stmts:
            _collect_stmt_refs(s, fns, noms)
        _collect_expr_refs(e.result, fns, noms)


def _collect_stmt_refs(s: Stmt, fns: set[str], noms: set[str]) -> None:
    if isinstance(s, (LetStmt, VarDecl)):
        if s.ty is not None:
            ty_collect_noms(s.ty, noms)
        _collect_expr_refs(s.expr, fns, noms)
    elif isinstance(s, (VarSet, ReturnStmt, DbgStmt)):
        _collect_expr_refs(s.expr, fns, noms)
    elif isinstance(s, WhileStmt):
        _collect_expr_refs(s.cond, fns, noms)
        for st in s.body:
            _collect_stmt_refs(st, fns, noms)
    elif isinstance(s, ForStmt):
        _collect_expr_refs(s.iterable, fns, noms)
        for st in s.body:
            _collect_stmt_refs(st, fns, noms)
    elif isinstance(s, IfStmt):
        _collect_expr_refs(s.cond, fns, noms)
        for st in s.then_stmts:
            _collect_stmt_refs(st, fns, noms)
        for st in s.else_stmts:
            _collect_stmt_refs(st, fns, noms)
    elif isinstance(s, BreakStmt):
        pass


def prune_program(prog: Prog) -> Prog:
    """Return a pruned copy keeping only functions and nominals reachable from `prog.cases`."""
    fn_map = {f.name: f for f in prog.funcs}
    nom_map = {n.name: n for n in prog.nominals}
    used_fns: set[str] = set()
    used_noms: set[str] = set()

    for c in prog.cases:
        ty_collect_noms(c.ret_ty, used_noms)
        _collect_expr_refs(c.body, used_fns, used_noms)

    work = list(used_fns)
    while work:
        fn_name = work.pop()
        f = fn_map.get(fn_name)
        if f is None:
            continue
        for _, pt in f.params:
            ty_collect_noms(pt, used_noms)
        ty_collect_noms(f.ret_ty, used_noms)
        new_fns: set[str] = set()
        _collect_expr_refs(f.body, new_fns, used_noms)
        for nf in new_fns:
            if nf not in used_fns:
                used_fns.add(nf)
                work.append(nf)

    # Transitively collect nominals referenced inside nominal payloads
    nom_work = list(used_noms)
    while nom_work:
        nn = nom_work.pop()
        nt = nom_map.get(nn)
        if nt is None:
            continue
        extra: set[str] = set()
        for v in nt.variants:
            for ft in v.fields:
                ty_collect_noms(ft, extra)
        for en in extra:
            if en not in used_noms:
                used_noms.add(en)
                nom_work.append(en)

    return Prog(
        seed=prog.seed,
        nominals=[n for n in prog.nominals if n.name in used_noms],
        funcs=[f for f in prog.funcs if f.name in used_fns],
        cases=list(prog.cases),
    )


# --------------------------------------------------------------------------------------------- Independent Python Reference Evaluator

@dataclass(frozen=True)
class NomVal:
    nom: str
    tag: str
    args: tuple[Any, ...]


@dataclass(frozen=True)
class ClosureVal:
    param: str
    body: Expr
    env: dict[str, Any]


class _BreakSignal(Exception):
    pass


class _ReturnSignal(Exception):
    def __init__(self, val: Any) -> None:
        self.val = val


class _TailCallSignal(Exception):
    def __init__(self, fn_name: str, args: list[Any], cont: Any = None) -> None:
        self.fn_name = fn_name
        self.args = args
        self.cont = cont


def _deep_clone(v: Any) -> Any:
    if isinstance(v, list):
        return [_deep_clone(x) for x in v]
    if isinstance(v, dict):
        return {k: _deep_clone(val) for k, val in v.items()}
    if isinstance(v, tuple):
        return tuple(_deep_clone(x) for x in v)
    return v


def _roc_val_eq(a: Any, b: Any) -> bool:
    stack = [(a, b)]
    while stack:
        x, y = stack.pop()
        if type(x) is not type(y):
            return False
        if isinstance(x, NomVal):
            if x.nom != y.nom or x.tag != y.tag or len(x.args) != len(y.args):
                return False
            stack.extend(zip(x.args, y.args))
        elif isinstance(x, list):
            if len(x) != len(y):
                return False
            stack.extend(zip(x, y))
        elif isinstance(x, dict):
            if x.keys() != y.keys():
                return False
            for k in x:
                stack.append((x[k], y[k]))
        elif isinstance(x, tuple):
            if len(x) != len(y):
                return False
            stack.extend(zip(x, y))
        else:
            if x != y:
                return False
    return True


def _roc_inspect_canonical(v: Any) -> str:
    if isinstance(v, bool):
        return "True" if v else "False"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return f'"{v}"'
    if isinstance(v, list):
        return "[" + ", ".join(_roc_inspect_canonical(x) for x in v) + "]"
    raise TypeError(f"non-canonical inspect value: {v!r}")


def format_val(ty: Ty, val: Any, nom_map: dict[str, NominalType]) -> str:
    """Canonical string format matching the emitted Roc `fmt_*` functions byte-for-byte."""
    if isinstance(ty, TyU64):
        return str(val)
    if isinstance(ty, TyBool):
        return "True" if val else "False"
    if isinstance(ty, TyStr):
        return f'"{val}"'
    if isinstance(ty, TyList):
        return "[" + ",".join(format_val(ty.elem, x, nom_map) for x in val) + "]"
    if isinstance(ty, TyRec):
        inner = ",".join(f"{k}={format_val(ft, val[k], nom_map)}" for k, ft in ty.fields)
        return "{" + inner + "}"
    if isinstance(ty, TyTup):
        return f"({format_val(ty.left, val[0], nom_map)},{format_val(ty.right, val[1], nom_map)})"
    if isinstance(ty, TyNom):
        assert isinstance(val, NomVal) and val.nom == ty.name
        nt = nom_map[ty.name]
        vdef = next(v for v in nt.variants if v.tag == val.tag)
        if not vdef.fields:
            return val.tag
        parts = [format_val(ft, av, nom_map) for ft, av in zip(vdef.fields, val.args)]
        return f"{val.tag}({','.join(parts)})"
    raise TypeError(f"cannot format type {ty!r}")


class RefEvaluator:
    """Independent reference interpreter for `Prog` ASTs with tail-call and TRMC trampolining."""

    def __init__(self, prog: Prog, max_steps: int = 20_000_000) -> None:
        self.prog = prog
        self.fn_map = {f.name: f for f in prog.funcs}
        self.nom_map = {n.name: n for n in prog.nominals}
        self.steps = 0
        self.max_steps = max_steps

    def _tick(self) -> None:
        self.steps += 1
        if self.steps > self.max_steps:
            raise RuntimeError("reference evaluator step budget exceeded")

    def call_func(self, fn_name: str, arg_vals: list[Any]) -> Any:
        # Iterative trampoline handles arbitrarily deep self/mutual tail calls and TRMC in O(1) Python stack.
        cur_name = fn_name
        cur_args = arg_vals
        conts: list[Any] = []
        while True:
            self._tick()
            f = self.fn_map[cur_name]
            env: dict[str, Any] = {}
            for (pname, _), aval in zip(f.params, cur_args):
                env[pname] = _deep_clone(aval)
            muts: dict[str, Any] = {}
            try:
                val = self.eval_expr(f.body, env, muts, tail_pos=True)
                while conts:
                    val = conts.pop()(val)
                return val
            except _ReturnSignal as ret:
                val = ret.val
                while conts:
                    val = conts.pop()(val)
                return val
            except _TailCallSignal as tc:
                if tc.cont is not None:
                    conts.append(tc.cont)
                cur_name = tc.fn_name
                cur_args = tc.args

    def eval_stmt_seq(self, stmts: tuple[Stmt, ...], env: dict[str, Any], muts: dict[str, Any]) -> None:
        for s in stmts:
            self._tick()
            if isinstance(s, LetStmt):
                env[s.name] = _deep_clone(self.eval_expr(s.expr, env, muts, tail_pos=False))
            elif isinstance(s, VarDecl):
                muts[s.name] = _deep_clone(self.eval_expr(s.expr, env, muts, tail_pos=False))
            elif isinstance(s, VarSet):
                muts[s.name] = _deep_clone(self.eval_expr(s.expr, env, muts, tail_pos=False))
            elif isinstance(s, WhileStmt):
                while True:
                    self._tick()
                    cond_v = self.eval_expr(s.cond, env, muts, tail_pos=False)
                    if not cond_v:
                        break
                    try:
                        # Local let bindings inside loop iteration do not leak across iterations.
                        iter_env = dict(env)
                        self.eval_stmt_seq(s.body, iter_env, muts)
                    except _BreakSignal:
                        break
            elif isinstance(s, ForStmt):
                items = self.eval_expr(s.iterable, env, muts, tail_pos=False)
                for item_v in list(items):
                    self._tick()
                    iter_env = dict(env)
                    iter_env[s.item] = _deep_clone(item_v)
                    try:
                        self.eval_stmt_seq(s.body, iter_env, muts)
                    except _BreakSignal:
                        break
            elif isinstance(s, IfStmt):
                cond_v = self.eval_expr(s.cond, env, muts, tail_pos=False)
                branch = s.then_stmts if cond_v else s.else_stmts
                branch_env = dict(env)
                self.eval_stmt_seq(branch, branch_env, muts)
            elif isinstance(s, BreakStmt):
                raise _BreakSignal()
            elif isinstance(s, ReturnStmt):
                val = self.eval_expr(s.expr, env, muts, tail_pos=False)
                raise _ReturnSignal(val)
            elif isinstance(s, DbgStmt):
                # Evaluate for side-effect fidelity (must terminate & not crash).
                _ = self.eval_expr(s.expr, env, muts, tail_pos=False)
            else:
                raise TypeError(f"unknown stmt: {s!r}")

    def eval_expr(self, e: Expr, env: dict[str, Any], muts: dict[str, Any], *, tail_pos: bool) -> Any:
        self._tick()
        if isinstance(e, LitU64):
            return e.val
        if isinstance(e, LitBool):
            return e.val
        if isinstance(e, LitStr):
            return e.val
        if isinstance(e, RuntimeZero):
            return 0
        if isinstance(e, Var):
            if e.is_mut:
                return _deep_clone(muts[e.name])
            return _deep_clone(env[e.name])
        if isinstance(e, BinOp):
            if e.op == "and":
                lv = self.eval_expr(e.left, env, muts, tail_pos=False)
                if not lv:
                    return False
                return bool(self.eval_expr(e.right, env, muts, tail_pos=tail_pos))
            if e.op == "or":
                lv = self.eval_expr(e.left, env, muts, tail_pos=False)
                if lv:
                    return True
                return bool(self.eval_expr(e.right, env, muts, tail_pos=tail_pos))
            lv = self.eval_expr(e.left, env, muts, tail_pos=False)
            rv = self.eval_expr(e.right, env, muts, tail_pos=False)
            if e.op == "add_mod":
                return (lv % 100000) + (rv % 100000)
            if e.op == "add_step":
                return lv + rv
            if e.op == "sub_sat":
                return (lv - rv) if lv >= rv else 0
            if e.op == "sub_dec":
                assert lv >= rv, f"underflow in sub_dec: {lv} - {rv}"
                return lv - rv
            if e.op == "mul_mod":
                return (lv % 97) * (rv % 97)
            if e.op == "mod_lit":
                return lv % rv
            if e.op == "eq":
                return _roc_val_eq(lv, rv)
            if e.op == "neq":
                return not _roc_val_eq(lv, rv)
            if e.op == "lt":
                return lv < rv
            if e.op == "lte":
                return lv <= rv
            if e.op == "gt":
                return lv > rv
            if e.op == "gte":
                return lv >= rv
            if e.op == "str_concat":
                return lv + rv
            if e.op == "list_append":
                res = _deep_clone(lv)
                res.append(_deep_clone(rv))
                return res
            if e.op == "list_concat":
                return _deep_clone(lv) + _deep_clone(rv)
            raise ValueError(f"unknown BinOp: {e.op}")
        if isinstance(e, UnaryOp):
            av = self.eval_expr(e.arg, env, muts, tail_pos=False)
            if e.op == "not":
                return not av
            if e.op == "u64_to_str":
                return str(av)
            if e.op == "str_len":
                return len(av.encode("utf-8"))
            if e.op == "list_len":
                return len(av)
            if e.op == "list_rev":
                return list(reversed(_deep_clone(av)))
            if e.op == "inspect_str":
                return _roc_inspect_canonical(av)
            if e.op == "inspect_nonempty":
                return True
            raise ValueError(f"unknown UnaryOp: {e.op}")
        if isinstance(e, MkList):
            return [self.eval_expr(el, env, muts, tail_pos=False) for el in e.elems]
        if isinstance(e, MkRec):
            if tail_pos:
                # Support TRMC trampoline through record payloads (e.g. Wrap({ item, rest: self(...) }))
                rec_vals: list[tuple[str, Any]] = []
                for idx, (k, fv) in enumerate(e.fields):
                    if isinstance(fv, (Call, MkTag, MkRec, MkTup)) and all(
                        not isinstance(ofv, (Call, MkTag, MkRec, MkTup)) for _, ofv in e.fields[idx + 1 :]
                    ):
                        tail_rest = [(ok, self.eval_expr(ofv, env, muts, tail_pos=False)) for ok, ofv in e.fields[idx + 1 :]]
                        prefix = list(rec_vals)
                        try:
                            hole_v = self.eval_expr(fv, env, muts, tail_pos=True)
                            d = dict(prefix)
                            d[k] = hole_v
                            for ok, ov in tail_rest:
                                d[ok] = ov
                            return d
                        except _TailCallSignal as tc:
                            def _mk_rec_cont(inner_c=tc.cont, pfx=prefix, key=k, rst=tail_rest):
                                def _apply(v):
                                    hv = inner_c(v) if inner_c is not None else v
                                    d = dict(pfx)
                                    d[key] = hv
                                    for ok, ov in rst:
                                        d[ok] = ov
                                    return d
                                return _apply
                            raise _TailCallSignal(tc.fn_name, tc.args, _mk_rec_cont())
                    rec_vals.append((k, self.eval_expr(fv, env, muts, tail_pos=False)))
                return dict(rec_vals)
            return {k: self.eval_expr(fv, env, muts, tail_pos=False) for k, fv in e.fields}
        if isinstance(e, MkTup):
            if tail_pos and isinstance(e.right, (Call, MkTag, MkRec, MkTup)):
                lv = self.eval_expr(e.left, env, muts, tail_pos=False)
                try:
                    rv = self.eval_expr(e.right, env, muts, tail_pos=True)
                    return (lv, rv)
                except _TailCallSignal as tc:
                    def _mk_tup_cont(inner_c=tc.cont, left_v=lv):
                        def _apply(v):
                            return (left_v, inner_c(v) if inner_c is not None else v)
                        return _apply
                    raise _TailCallSignal(tc.fn_name, tc.args, _mk_tup_cont())
            return (
                self.eval_expr(e.left, env, muts, tail_pos=False),
                self.eval_expr(e.right, env, muts, tail_pos=False),
            )
        if isinstance(e, FieldGet):
            return _deep_clone(self.eval_expr(e.rec, env, muts, tail_pos=False)[e.field])
        if isinstance(e, TupGet):
            return _deep_clone(self.eval_expr(e.tup, env, muts, tail_pos=False)[e.idx])
        if isinstance(e, MkTag):
            if tail_pos and e.args:
                # Support TRMC trampoline through tag constructors (including nested tags/records/tuples)
                trmc_idxs = [i for i, a in enumerate(e.args) if isinstance(a, (Call, MkTag, MkRec, MkTup))]
                if len(trmc_idxs) == 1:
                    ti = trmc_idxs[0]
                    pre = [self.eval_expr(a, env, muts, tail_pos=False) for a in e.args[:ti]]
                    post = [self.eval_expr(a, env, muts, tail_pos=False) for a in e.args[ti + 1 :]]
                    try:
                        hv = self.eval_expr(e.args[ti], env, muts, tail_pos=True)
                        return NomVal(e.nom, e.tag, tuple(pre + [hv] + post))
                    except _TailCallSignal as tc:
                        def _mk_tag_cont(inner_c=tc.cont, nom=e.nom, tag=e.tag, p=pre, q=post):
                            def _apply(v):
                                hv = inner_c(v) if inner_c is not None else v
                                return NomVal(nom, tag, tuple(p + [hv] + q))
                            return _apply
                        raise _TailCallSignal(tc.fn_name, tc.args, _mk_tag_cont())
            return NomVal(
                e.nom,
                e.tag,
                tuple(self.eval_expr(a, env, muts, tail_pos=False) for a in e.args),
            )
        if isinstance(e, IfExpr):
            cv = self.eval_expr(e.cond, env, muts, tail_pos=False)
            return self.eval_expr(e.then_e if cv else e.else_e, env, muts, tail_pos=tail_pos)
        if isinstance(e, MatchNom):
            sv = self.eval_expr(e.scrut, env, muts, tail_pos=False)
            assert isinstance(sv, NomVal) and sv.nom == e.nom
            for arm in e.arms:
                if arm.tag == sv.tag:
                    arm_env = dict(env)
                    for b, av in zip(arm.binders, sv.args):
                        if b != "_":
                            arm_env[b] = _deep_clone(av)
                    return self.eval_expr(arm.body, arm_env, muts, tail_pos=tail_pos)
            raise RuntimeError(f"non-exhaustive match on {e.nom}.{sv.tag}")
        if isinstance(e, Call):
            avals = [self.eval_expr(a, env, muts, tail_pos=False) for a in e.args]
            if tail_pos:
                raise _TailCallSignal(e.fn, avals)
            return self.call_func(e.fn, avals)
        if isinstance(e, CallVar):
            fn_val = env[e.fn_var]
            assert isinstance(fn_val, ClosureVal)
            av = self.eval_expr(e.arg, env, muts, tail_pos=False)
            c_env = dict(fn_val.env)
            c_env[fn_val.param] = _deep_clone(av)
            return self.eval_expr(fn_val.body, c_env, {}, tail_pos=False)
        if isinstance(e, Lambda):
            return ClosureVal(e.param, e.body, dict(env))
        if isinstance(e, LambdaApply):
            clo = ClosureVal(e.param, e.body, dict(env))
            av = self.eval_expr(e.arg, env, muts, tail_pos=False)
            c_env = dict(clo.env)
            c_env[clo.param] = _deep_clone(av)
            return self.eval_expr(clo.body, c_env, {}, tail_pos=False)
        if isinstance(e, BlockExpr):
            b_env = dict(env)
            b_muts = dict(muts)
            self.eval_stmt_seq(e.stmts, b_env, b_muts)
            return self.eval_expr(e.result, b_env, b_muts, tail_pos=tail_pos)
        raise TypeError(f"unknown Expr: {e!r}")


def expected_lines(prog: Prog) -> list[str]:
    """Evaluate every `TestCase` in `prog` and return canonical expected stdout lines."""
    old_limit = sys.getrecursionlimit()
    if old_limit < 25000:
        sys.setrecursionlimit(25000)
    ev = RefEvaluator(prog)
    lines: list[str] = []
    for c in prog.cases:
        try:
            val = ev.eval_expr(c.body, {}, {}, tail_pos=False)
        except _ReturnSignal as ret:
            val = ret.val
        lines.append(f"{c.name} {format_val(c.ret_ty, val, ev.nom_map)}")
    return lines


# --------------------------------------------------------------------------------------------- Roc Code Emitter

def _roc_str(s: str) -> str:
    out = ['"']
    for ch in s:
        c = ord(ch)
        if ch in '"\\$' or c < 0x20 or c >= 0x7F:
            out.append(f"\\u({c:x})")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _emit_expr(e: Expr, ind: int = 0) -> str:
    t = "\t" * ind
    if isinstance(e, LitU64):
        return f"{e.val}.U64"
    if isinstance(e, LitBool):
        return "True" if e.val else "False"
    if isinstance(e, LitStr):
        return _roc_str(e.val)
    if isinstance(e, RuntimeZero):
        return "z"
    if isinstance(e, Var):
        return f"${e.name}" if e.is_mut else e.name
    if isinstance(e, BinOp):
        l = _emit_expr(e.left, ind)
        r = _emit_expr(e.right, ind)
        if e.op == "add_mod":
            return f"(({l} % 100000.U64) + ({r} % 100000.U64))"
        if e.op == "add_step":
            return f"({l} + {r})"
        if e.op == "sub_sat":
            return f"(if ({l}) >= ({r}) {{ ({l}) - ({r}) }} else {{ 0.U64 }})"
        if e.op == "sub_dec":
            return f"({l} - {r})"
        if e.op == "mul_mod":
            return f"(({l} % 97.U64) * ({r} % 97.U64))"
        if e.op == "mod_lit":
            return f"({l} % {r})"
        if e.op in ("eq", "neq", "lt", "lte", "gt", "gte", "and", "or"):
            sym = {
                "eq": "==",
                "neq": "!=",
                "lt": "<",
                "lte": "<=",
                "gt": ">",
                "gte": ">=",
                "and": "and",
                "or": "or",
            }[e.op]
            return f"({l} {sym} {r})"
        if e.op == "str_concat":
            return f"Str.concat({l}, {r})"
        if e.op == "list_append":
            return f"List.append({l}, {r})"
        if e.op == "list_concat":
            return f"List.concat({l}, {r})"
        raise ValueError(e.op)
    if isinstance(e, UnaryOp):
        a = _emit_expr(e.arg, ind)
        if e.op == "not":
            return f"!({a})"
        if e.op == "u64_to_str":
            return f"({a}).to_str()"
        if e.op == "str_len":
            return f"Str.count_utf8_bytes({a})"
        if e.op == "list_len":
            return f"List.len({a})"
        if e.op == "list_rev":
            return f"List.rev({a})"
        if e.op == "inspect_str":
            return f"Str.inspect({a})"
        if e.op == "inspect_nonempty":
            return f"(Str.count_utf8_bytes(Str.inspect({a})) > 0.U64)"
        raise ValueError(e.op)
    if isinstance(e, MkList):
        if not e.elems:
            return f"{{\n{t}\tempty_list : List({emit_ty(e.elem_ty)})\n{t}\tempty_list = []\n{t}\tempty_list\n{t}}}"
        return "[" + ", ".join(_emit_expr(el, ind) for el in e.elems) + "]"
    if isinstance(e, MkRec):
        inner = ", ".join(f"{k}: {_emit_expr(fv, ind)}" for k, fv in e.fields)
        return "{ " + inner + " }"
    if isinstance(e, MkTup):
        return f"({_emit_expr(e.left, ind)}, {_emit_expr(e.right, ind)})"
    if isinstance(e, FieldGet):
        return f"({_emit_expr(e.rec, ind)}).{e.field}"
    if isinstance(e, TupGet):
        return f"({_emit_expr(e.tup, ind)}).{e.idx}"
    if isinstance(e, MkTag):
        if not e.args:
            return f"{e.nom}.{e.tag}"
        args = ", ".join(_emit_expr(a, ind) for a in e.args)
        return f"{e.nom}.{e.tag}({args})"
    if isinstance(e, IfExpr):
        cond = _emit_expr(e.cond, ind)
        th = _emit_expr(e.then_e, ind + 1)
        el = _emit_expr(e.else_e, ind + 1)
        return f"if {cond} {{\n{t}\t{th}\n{t}}} else {{\n{t}\t{el}\n{t}}}"
    if isinstance(e, MatchNom):
        scrut = _emit_expr(e.scrut, ind)
        arm_lines = []
        for arm in e.arms:
            pat = f"{arm.tag}({', '.join(arm.binders)})" if arm.binders else arm.tag
            body_s = _emit_expr(arm.body, ind + 2)
            arm_lines.append(f"{t}\t{pat} =>\n{t}\t\t{body_s}")
        return f"match {scrut} {{\n" + "\n".join(arm_lines) + f"\n{t}}}"
    if isinstance(e, Call):
        args = ", ".join(_emit_expr(a, ind) for a in e.args)
        return f"{e.fn}({args})"
    if isinstance(e, CallVar):
        return f"{e.fn_var}({_emit_expr(e.arg, ind)})"
    if isinstance(e, Lambda):
        return f"|{e.param}| {_emit_expr(e.body, ind)}"
    if isinstance(e, LambdaApply):
        body_s = _emit_expr(e.body, ind + 1)
        arg_s = _emit_expr(e.arg, ind + 1)
        lines = [
            "{",
            f"{t}\tclo_fn = |{e.param}| {body_s}",
            f"{t}\tclo_res = clo_fn({arg_s})",
        ]
        if e.dbg_result:
            lines.append(f"{t}\tdbg clo_res")
        lines.append(f"{t}\tclo_res")
        lines.append(f"{t}}}")
        return "\n".join(lines)
    if isinstance(e, BlockExpr):
        lines = ["{"]
        for st in e.stmts:
            lines.extend(_emit_stmt(st, ind + 1))
        lines.append(f"{t}\t{_emit_expr(e.result, ind + 1)}")
        lines.append(f"{t}}}")
        return "\n".join(lines)
    raise TypeError(f"unknown Expr: {e!r}")


def _emit_stmt(s: Stmt, ind: int) -> list[str]:
    t = "\t" * ind
    if isinstance(s, LetStmt):
        out: list[str] = []
        if s.ty is not None:
            out.append(f"{t}{s.name} : {emit_ty(s.ty)}")
        out.append(f"{t}{s.name} = {_emit_expr(s.expr, ind)}")
        return out
    if isinstance(s, VarDecl):
        if s.ty is not None:
            tmp = f"init_{s.name}"
            return [
                f"{t}{tmp} : {emit_ty(s.ty)}",
                f"{t}{tmp} = {_emit_expr(s.expr, ind)}",
                f"{t}var ${s.name} = {tmp}",
            ]
        return [f"{t}var ${s.name} = {_emit_expr(s.expr, ind)}"]
    if isinstance(s, VarSet):
        return [f"{t}${s.name} = {_emit_expr(s.expr, ind)}"]
    if isinstance(s, WhileStmt):
        out = [f"{t}while {_emit_expr(s.cond, ind)} {{"]
        for st in s.body:
            out.extend(_emit_stmt(st, ind + 1))
        out.append(f"{t}}}")
        return out
    if isinstance(s, ForStmt):
        out = [f"{t}for {s.item} in {_emit_expr(s.iterable, ind)} {{"]
        for st in s.body:
            out.extend(_emit_stmt(st, ind + 1))
        out.append(f"{t}}}")
        return out
    if isinstance(s, IfStmt):
        out = [f"{t}if {_emit_expr(s.cond, ind)} {{"]
        for st in s.then_stmts:
            out.extend(_emit_stmt(st, ind + 1))
        if s.else_stmts:
            out.append(f"{t}}} else {{")
            for st in s.else_stmts:
                out.extend(_emit_stmt(st, ind + 1))
        out.append(f"{t}}}")
        return out
    if isinstance(s, BreakStmt):
        return [f"{t}break"]
    if isinstance(s, ReturnStmt):
        return [f"{t}return {_emit_expr(s.expr, ind)}"]
    if isinstance(s, DbgStmt):
        return [f"{t}dbg {_emit_expr(s.expr, ind)}"]
    raise TypeError(f"unknown Stmt: {s!r}")


def _emit_eq_expr(ty: Ty, a: str, b: str) -> str:
    """Emit equality comparison keeping recursive self-equality on the RHS of `and` for TCE."""
    if isinstance(ty, TyRec):
        # Put recursive fields last so `t1 == t2` lands in tail position of `and`!
        non_rec = [(k, ft) for k, ft in ty.fields if not isinstance(ft, TyNom)]
        rec = [(k, ft) for k, ft in ty.fields if isinstance(ft, TyNom)]
        parts = [_emit_eq_expr(ft, f"{a}.{k}", f"{b}.{k}") for k, ft in non_rec + rec]
        return " and ".join(parts) if parts else "True"
    if isinstance(ty, TyTup):
        # Put recursive half last
        if isinstance(ty.left, TyNom) and not isinstance(ty.right, TyNom):
            return f"({_emit_eq_expr(ty.right, f'{a}.1', f'{b}.1')}) and ({_emit_eq_expr(ty.left, f'{a}.0', f'{b}.0')})"
        return f"({_emit_eq_expr(ty.left, f'{a}.0', f'{b}.0')}) and ({_emit_eq_expr(ty.right, f'{a}.1', f'{b}.1')})"
    return f"{a} == {b}"


def _emit_nominal(nt: NominalType) -> list[str]:
    v_strs = []
    for v in nt.variants:
        if v.fields:
            v_strs.append(f"{v.tag}({', '.join(emit_ty(f) for f in v.fields)})")
        else:
            v_strs.append(v.tag)
    header = f"{nt.name} := [{', '.join(v_strs)}]"
    if not nt.has_is_eq:
        return [header, ""]

    lines = [
        f"{header}.{{",
        f"\tis_eq : {nt.name}, {nt.name} -> Bool",
        "\tis_eq = |a, b| match (a, b) {",
    ]
    for v in nt.variants:
        if not v.fields:
            lines.append(f"\t\t({v.tag}, {v.tag}) => True")
        else:
            a_bs = [f"a{i}" for i in range(len(v.fields))]
            b_bs = [f"b{i}" for i in range(len(v.fields))]
            # Order non-recursive fields first, recursive fields last so `and` puts self-call in tail position!
            non_rec = [i for i, ft in enumerate(v.fields) if not ty_contains_nom(ft, nt.name)]
            rec = [i for i, ft in enumerate(v.fields) if ty_contains_nom(ft, nt.name)]
            comps = [_emit_eq_expr(v.fields[i], a_bs[i], b_bs[i]) for i in non_rec + rec]
            cond = " and ".join(comps)
            lines.append(f"\t\t({v.tag}({', '.join(a_bs)}), {v.tag}({', '.join(b_bs)})) => {cond}")
    lines += [
        "\t\t_ => False",
        "\t}",
        "}",
        "",
    ]
    return lines


def _fmt_expr_for_ty(ty: Ty, var_expr: str) -> str:
    if isinstance(ty, TyU64):
        return f"({var_expr}).to_str()"
    if isinstance(ty, TyBool):
        return f'(if {var_expr} "True" else "False")'
    if isinstance(ty, TyStr):
        return f'Str.concat("\\u(22)", Str.concat({var_expr}, "\\u(22)"))'
    if isinstance(ty, TyList):
        inner = _fmt_expr_for_ty(ty.elem, "fmt_el")
        return f'Str.concat("[", Str.concat(Str.join_with(List.map({var_expr}, |fmt_el| {inner}), ","), "]"))'
    if isinstance(ty, TyRec):
        parts = [f'Str.concat("{k}=", {_fmt_expr_for_ty(ft, f"({var_expr}).{k}")})' for k, ft in ty.fields]
        return f'Str.concat("{{", Str.concat(Str.join_with([{", ".join(parts)}], ","), "}}"))'
    if isinstance(ty, TyTup):
        p0 = _fmt_expr_for_ty(ty.left, f"({var_expr}).0")
        p1 = _fmt_expr_for_ty(ty.right, f"({var_expr}).1")
        return f'Str.concat("(", Str.concat({p0}, Str.concat(",", Str.concat({p1}, ")"))))'
    if isinstance(ty, TyNom):
        return f"fmt_{ty.name}({var_expr})"
    raise TypeError(f"cannot emit formatter for {ty!r}")


def _emit_nominal_fmt(nt: NominalType) -> list[str]:
    lines = [
        f"fmt_{nt.name} : {nt.name} -> Str",
        f"fmt_{nt.name} = |v| match v {{",
    ]
    for v in nt.variants:
        if not v.fields:
            lines.append(f'\t{v.tag} => "{v.tag}"')
        else:
            bs = [f"f{i}" for i in range(len(v.fields))]
            parts = [_fmt_expr_for_ty(ft, b) for ft, b in zip(v.fields, bs)]
            joined = f'Str.join_with([{", ".join(parts)}], ",")'
            lines.append(f'\t{v.tag}({", ".join(bs)}) => Str.concat("{v.tag}(", Str.concat({joined}, ")"))')
    lines += ["}", ""]
    return lines


def _uses_runtime_z(e: Expr) -> bool:
    if isinstance(e, RuntimeZero):
        return True
    if isinstance(e, (LitU64, LitBool, LitStr, Var)):
        return False
    if isinstance(e, BinOp):
        return _uses_runtime_z(e.left) or _uses_runtime_z(e.right)
    if isinstance(e, UnaryOp):
        return _uses_runtime_z(e.arg)
    if isinstance(e, MkList):
        return any(_uses_runtime_z(el) for el in e.elems)
    if isinstance(e, MkRec):
        return any(_uses_runtime_z(fv) for _, fv in e.fields)
    if isinstance(e, MkTup):
        return _uses_runtime_z(e.left) or _uses_runtime_z(e.right)
    if isinstance(e, FieldGet):
        return _uses_runtime_z(e.rec)
    if isinstance(e, TupGet):
        return _uses_runtime_z(e.tup)
    if isinstance(e, MkTag):
        return any(_uses_runtime_z(a) for a in e.args)
    if isinstance(e, IfExpr):
        return _uses_runtime_z(e.cond) or _uses_runtime_z(e.then_e) or _uses_runtime_z(e.else_e)
    if isinstance(e, MatchNom):
        return _uses_runtime_z(e.scrut) or any(_uses_runtime_z(a.body) for a in e.arms)
    if isinstance(e, Call):
        return any(_uses_runtime_z(a) for a in e.args)
    if isinstance(e, CallVar):
        return _uses_runtime_z(e.arg)
    if isinstance(e, Lambda):
        return _uses_runtime_z(e.body)
    if isinstance(e, LambdaApply):
        return _uses_runtime_z(e.body) or _uses_runtime_z(e.arg)
    if isinstance(e, BlockExpr):
        return any(_stmt_uses_z(st) for st in e.stmts) or _uses_runtime_z(e.result)
    return False


def _stmt_uses_z(s: Stmt) -> bool:
    if isinstance(s, (LetStmt, VarDecl, VarSet, ReturnStmt, DbgStmt)):
        return _uses_runtime_z(s.expr)
    if isinstance(s, WhileStmt):
        return _uses_runtime_z(s.cond) or any(_stmt_uses_z(st) for st in s.body)
    if isinstance(s, ForStmt):
        return _uses_runtime_z(s.iterable) or any(_stmt_uses_z(st) for st in s.body)
    if isinstance(s, IfStmt):
        return (
            _uses_runtime_z(s.cond)
            or any(_stmt_uses_z(st) for st in s.then_stmts)
            or any(_stmt_uses_z(st) for st in s.else_stmts)
        )
    return False


def emit_app(prog: Prog) -> str:
    """Emit a self-contained headerless Roc app printing one canonical line per `TestCase`."""
    lines: list[str] = []

    for nt in prog.nominals:
        lines.extend(_emit_nominal(nt))

    # Only emit formatters for nominals directly formatted in TestCases (or nested in formatted types).
    fmt_noms: set[str] = set()
    for c in prog.cases:
        ty_collect_noms(c.ret_ty, fmt_noms)
    nom_map = {n.name: n for n in prog.nominals}
    work = list(fmt_noms)
    while work:
        nn = work.pop()
        nt = nom_map[nn]
        for v in nt.variants:
            for ft in v.fields:
                extra: set[str] = set()
                ty_collect_noms(ft, extra)
                for en in extra:
                    if en not in fmt_noms:
                        fmt_noms.add(en)
                        work.append(en)

    for nt in prog.nominals:
        if nt.name in fmt_noms:
            lines.extend(_emit_nominal_fmt(nt))

    for f in prog.funcs:
        param_tys = ", ".join(emit_ty(pt) for _, pt in f.params)
        param_names = ", ".join(pn for pn, _ in f.params)
        lines.append(f"{f.name} : {param_tys} -> {emit_ty(f.ret_ty)}")
        lines.append(f"{f.name} = |{param_names}| {{")
        lines.append(f"\t{_emit_expr(f.body, 1)}")
        lines.append("}")
        lines.append("")

    for i, c in enumerate(prog.cases):
        pname = "z" if _uses_runtime_z(c.body) else "_z"
        lines.append(f"case_{i} : U64 -> Str")
        lines.append(f"case_{i} = |{pname}| {{")
        lines.append(f"\tres : {emit_ty(c.ret_ty)}")
        lines.append(f"\tres = {_emit_expr(c.body, 1)}")
        lines.append(f'\tStr.concat("{c.name} ", {_fmt_expr_for_ty(c.ret_ty, "res")})')
        lines.append("}")
        lines.append("")

    calls = [f"case_{i}(z)" for i in range(len(prog.cases))]
    lines += [
        "main! = |args| {",
        "\tz : U64",
        "\tz = args.len() * 0.U64",
        f'\techo!(Str.join_with([{", ".join(calls)}], "\\n"))',
        "\tOk({})",
        "}",
    ]
    return "\n".join(lines) + "\n"


# --------------------------------------------------------------------------------------------- Compositional Random Generator

SAFE_STRS = [
    "", "a", "b", "x", "ok", "hi", "roc", "trmc", "loop", "tail",
    "heap_string_payload_0123456789_alpha",
    "long_allocated_label_9876543210_beta",
]


def _rand_str(rng: random.Random, *, allow_long: bool = True) -> str:
    pool = SAFE_STRS if allow_long else SAFE_STRS[:10]
    return rng.choice(pool)


def _rand_small_u64(rng: random.Random) -> int:
    return rng.choice([0, 1, 2, 3, 4, 5, 7, 11, 13, 19, 42])


def _rand_payload_ty(rng: random.Random, *, allow_compound: bool = True) -> Ty:
    if not allow_compound:
        return rng.choice([TyU64(), TyBool(), TyStr()])
    kind = rng.choices(
        ["u64", "bool", "str", "list_u64", "rec", "tup"],
        weights=[25, 10, 20, 15, 15, 15],
    )[0]
    if kind == "u64":
        return TyU64()
    if kind == "bool":
        return TyBool()
    if kind == "str":
        return TyStr()
    if kind == "list_u64":
        return TyList(TyU64())
    if kind == "rec":
        f1 = rng.choice([TyU64(), TyStr()])
        f2 = rng.choice([TyU64(), TyBool(), TyStr()])
        return TyRec((("k", f1), ("v", f2)))
    return TyTup(rng.choice([TyU64(), TyStr()]), rng.choice([TyU64(), TyBool()]))


class FreshNames:
    def __init__(self) -> None:
        self.n = 0

    def next(self, prefix: str = "v") -> str:
        self.n += 1
        return f"{prefix}_{self.n}"


class GenContext:
    """Compositional typed expression & statement generator."""

    def __init__(self, rng: random.Random, nominals: list[NominalType]) -> None:
        self.rng = rng
        self.nominals = {n.name: n for n in nominals}
        self.fresh = FreshNames()

    def gen_const_expr(self, ty: Ty, *, runtime_z: bool = False) -> Expr:
        if isinstance(ty, TyU64):
            v = _rand_small_u64(self.rng)
            if runtime_z:
                return BinOp("add_step", LitU64(v), RuntimeZero())
            return LitU64(v)
        if isinstance(ty, TyBool):
            b = self.rng.choice([True, False])
            if runtime_z:
                return BinOp("eq", RuntimeZero(), LitU64(0 if b else 1))
            return LitBool(b)
        if isinstance(ty, TyStr):
            s = _rand_str(self.rng)
            if runtime_z:
                return IfExpr(BinOp("eq", RuntimeZero(), LitU64(0)), LitStr(s), LitStr("z"))
            return LitStr(s)
        if isinstance(ty, TyList):
            n = self.rng.randint(0, 3)
            elems = tuple(self.gen_const_expr(ty.elem, runtime_z=runtime_z and i == 0) for i in range(n))
            return MkList(ty.elem, elems)
        if isinstance(ty, TyRec):
            return MkRec(tuple((k, self.gen_const_expr(ft, runtime_z=runtime_z)) for k, ft in ty.fields))
        if isinstance(ty, TyTup):
            return MkTup(
                self.gen_const_expr(ty.left, runtime_z=runtime_z),
                self.gen_const_expr(ty.right, runtime_z=False),
            )
        if isinstance(ty, TyNom):
            nt = self.nominals[ty.name]
            bv = self.rng.choice(nt.base_variants())
            return MkTag(nt.name, bv.tag, tuple(self.gen_const_expr(ft, runtime_z=runtime_z) for ft in bv.fields))
        raise TypeError(f"cannot generate const of {ty!r}")

    def gen_expr(self, ty: Ty, env: list[tuple[str, Ty, bool]], depth: int = 2) -> Expr:
        """Type-directed compositional expression generator."""
        matching = [(n, is_mut) for n, t, is_mut in env if t == ty]
        u64_vars = [(n, is_mut) for n, t, is_mut in env if isinstance(t, TyU64)]
        bool_vars = [(n, is_mut) for n, t, is_mut in env if isinstance(t, TyBool)]
        str_vars = [(n, is_mut) for n, t, is_mut in env if isinstance(t, TyStr)]
        list_u64_vars = [(n, is_mut) for n, t, is_mut in env if isinstance(t, TyList) and isinstance(t.elem, TyU64)]
        rec_fields = [
            (n, is_mut, k)
            for n, t, is_mut in env
            if isinstance(t, TyRec)
            for k, ft in t.fields
            if ft == ty
        ]
        tup_elems = [
            (n, is_mut, idx)
            for n, t, is_mut in env
            if isinstance(t, TyTup)
            for idx, ft in ((0, t.left), (1, t.right))
            if ft == ty
        ]

        if depth <= 0:
            if matching and self.rng.random() < 0.7:
                n, im = self.rng.choice(matching)
                return Var(n, im)
            if rec_fields and self.rng.random() < 0.5:
                n, im, k = self.rng.choice(rec_fields)
                return FieldGet(Var(n, im), k)
            if tup_elems and self.rng.random() < 0.5:
                n, im, idx = self.rng.choice(tup_elems)
                return TupGet(Var(n, im), idx)
            return self.gen_const_expr(ty)

        roll = self.rng.random()
        if matching and roll < 0.28:
            n, im = self.rng.choice(matching)
            return Var(n, im)
        if rec_fields and roll < 0.38:
            n, im, k = self.rng.choice(rec_fields)
            return FieldGet(Var(n, im), k)
        if tup_elems and roll < 0.46:
            n, im, idx = self.rng.choice(tup_elems)
            return TupGet(Var(n, im), idx)
        if roll < 0.58 and depth >= 1:
            cond = self.gen_expr(TyBool(), env, depth - 1)
            return IfExpr(cond, self.gen_expr(ty, env, depth - 1), self.gen_expr(ty, env, depth - 1))

        if isinstance(ty, TyU64):
            choice = self.rng.choice(["add_mod", "sub_sat", "mul_mod", "mod", "str_len", "list_len", "closure", "const"])
            if choice == "add_mod":
                return BinOp("add_mod", self.gen_expr(TyU64(), env, depth - 1), self.gen_expr(TyU64(), env, depth - 1))
            if choice == "sub_sat":
                return BinOp("sub_sat", self.gen_expr(TyU64(), env, depth - 1), self.gen_expr(TyU64(), env, depth - 1))
            if choice == "mul_mod":
                return BinOp("mul_mod", self.gen_expr(TyU64(), env, depth - 1), self.gen_expr(TyU64(), env, depth - 1))
            if choice == "mod":
                return BinOp("mod_lit", self.gen_expr(TyU64(), env, depth - 1), LitU64(self.rng.choice([3, 5, 7, 11, 17])))
            if choice == "str_len" and str_vars:
                n, im = self.rng.choice(str_vars)
                return UnaryOp("str_len", Var(n, im))
            if choice == "list_len" and list_u64_vars:
                n, im = self.rng.choice(list_u64_vars)
                return UnaryOp("list_len", Var(n, im))
            if choice == "closure":
                # Immutable snapshot closure (never captures mutable $var directly)
                imm_env = [(n, t, im) for n, t, im in env if not im]
                p = self.fresh.next("cp")
                body = self.gen_expr(TyU64(), imm_env + [(p, TyU64(), False)], depth - 1)
                return LambdaApply(p, body, self.gen_expr(TyU64(), env, depth - 1), dbg_result=False)
            return self.gen_const_expr(ty)

        if isinstance(ty, TyBool):
            choice = self.rng.choice(["cmp", "and", "or", "not", "eq_str", "inspect_ok", "const"])
            if choice == "cmp":
                op = self.rng.choice(["eq", "neq", "lt", "lte", "gt", "gte"])
                return BinOp(op, self.gen_expr(TyU64(), env, depth - 1), self.gen_expr(TyU64(), env, depth - 1))
            if choice == "and":
                return BinOp("and", self.gen_expr(TyBool(), env, depth - 1), self.gen_expr(TyBool(), env, depth - 1))
            if choice == "or":
                return BinOp("or", self.gen_expr(TyBool(), env, depth - 1), self.gen_expr(TyBool(), env, depth - 1))
            if choice == "not":
                return UnaryOp("not", self.gen_expr(TyBool(), env, depth - 1))
            if choice == "eq_str" and str_vars:
                n, im = self.rng.choice(str_vars)
                op = self.rng.choice(["eq", "neq"])
                return BinOp(op, Var(n, im), LitStr(_rand_str(self.rng, allow_long=False)))
            if choice == "inspect_ok" and env:
                n, t, im = self.rng.choice(env)
                if not isinstance(t, (TyFn, TyVar)):
                    return UnaryOp("inspect_nonempty", Var(n, im))
            return self.gen_const_expr(ty)

        if isinstance(ty, TyStr):
            choice = self.rng.choice(["concat", "u64_to_str", "inspect", "const"])
            if choice == "concat":
                # Keep generated strings bounded in length (< 48 bytes)
                lhs = self.gen_expr(TyStr(), env, depth - 1)
                rhs = LitStr(_rand_str(self.rng, allow_long=False))
                return IfExpr(
                    BinOp("lt", UnaryOp("str_len", lhs), LitU64(36)),
                    BinOp("str_concat", lhs, rhs),
                    lhs,
                )
            if choice == "u64_to_str":
                return UnaryOp("u64_to_str", self.gen_expr(TyU64(), env, depth - 1))
            if choice == "inspect":
                if list_u64_vars and self.rng.random() < 0.5:
                    n, im = self.rng.choice(list_u64_vars)
                    return UnaryOp("inspect_str", Var(n, im))
                if bool_vars and self.rng.random() < 0.5:
                    n, im = self.rng.choice(bool_vars)
                    return UnaryOp("inspect_str", Var(n, im))
                return UnaryOp("inspect_str", self.gen_expr(TyU64(), env, depth - 1))
            return self.gen_const_expr(ty)

        if isinstance(ty, TyList):
            choice = self.rng.choice(["append", "rev", "lit"])
            if choice == "append" and matching:
                n, im = self.rng.choice(matching)
                el = self.gen_expr(ty.elem, env, depth - 1)
                return IfExpr(
                    BinOp("lt", UnaryOp("list_len", Var(n, im)), LitU64(10)),
                    BinOp("list_append", Var(n, im), el),
                    Var(n, im),
                )
            if choice == "rev" and matching:
                n, im = self.rng.choice(matching)
                return UnaryOp("list_rev", Var(n, im))
            cnt = self.rng.randint(0, 3)
            return MkList(ty.elem, tuple(self.gen_expr(ty.elem, env, depth - 1) for _ in range(cnt)))

        if isinstance(ty, TyRec):
            return MkRec(tuple((k, self.gen_expr(ft, env, depth - 1)) for k, ft in ty.fields))

        if isinstance(ty, TyTup):
            return MkTup(self.gen_expr(ty.left, env, depth - 1), self.gen_expr(ty.right, env, depth - 1))

        if isinstance(ty, TyNom):
            nt = self.nominals[ty.name]
            bv = self.rng.choice(nt.base_variants())
            return MkTag(nt.name, bv.tag, tuple(self.gen_expr(ft, env, depth - 1) for ft in bv.fields))

        return self.gen_const_expr(ty)

    def gen_small_loop_stmts(
        self,
        env: list[tuple[str, Ty, bool]],
        ret_ty: Ty | None,
        *,
        allow_dbg: bool = True,
        allow_early_return: bool = False,
    ) -> tuple[list[Stmt], list[tuple[str, Ty, bool]]]:
        """Compose a small terminating `while` or `for` loop updating mutable `$var`s."""
        stmts: list[Stmt] = []
        acc_u = self.fresh.next("lu")
        acc_s = self.fresh.next("ls")
        acc_xs = self.fresh.next("lxs")
        stmts.append(VarDecl(acc_u, None, self.gen_expr(TyU64(), env, depth=1)))
        stmts.append(VarDecl(acc_s, None, LitStr(_rand_str(self.rng, allow_long=False))))
        stmts.append(VarDecl(acc_xs, TyList(TyU64()), MkList(TyU64(), ())))

        use_while = self.rng.choice([True, False])
        mut_env = env + [
            (acc_u, TyU64(), True),
            (acc_s, TyStr(), True),
            (acc_xs, TyList(TyU64()), True),
        ]

        if use_while:
            idx_v = self.fresh.next("wi")
            limit = self.rng.randint(2, 6)
            stmts.append(VarDecl(idx_v, None, LitU64(0)))
            w_body: list[Stmt] = [
                VarSet(idx_v, BinOp("add_step", Var(idx_v, True), LitU64(1))),
            ]
            # Snapshot mutable vars so a closure can capture immutable values inside the loop
            snap_u = self.fresh.next("snap")
            w_body.append(LetStmt(snap_u, None, Var(acc_u, True)))
            cur_i = self.fresh.next("ci")
            w_body.append(LetStmt(cur_i, None, Var(idx_v, True)))

            clo_p = self.fresh.next("cp")
            clo_expr = LambdaApply(
                clo_p,
                BinOp("add_mod", Var(clo_p), BinOp("add_mod", Var(cur_i), Var(snap_u))),
                Var(cur_i),
                dbg_result=allow_dbg and self.rng.random() < 0.25,
            )
            step_v = self.fresh.next("step")
            w_body.append(LetStmt(step_v, None, clo_expr))

            # Optional break
            if self.rng.random() < 0.55:
                brk_at = self.rng.randint(2, limit)
                w_body.append(
                    IfStmt(
                        BinOp("eq", Var(idx_v, True), LitU64(brk_at)),
                        (BreakStmt(),),
                    )
                )

            # Optional early return
            if allow_early_return and ret_ty is not None and self.rng.random() < 0.35:
                ret_at = self.rng.randint(2, limit)
                w_body.append(
                    IfStmt(
                        BinOp("and", BinOp("eq", Var(idx_v, True), LitU64(ret_at)), BinOp("gt", Var(step_v), LitU64(9999))),
                        (ReturnStmt(self.gen_expr(ret_ty, mut_env, depth=1)),),
                    )
                )

            w_body.append(VarSet(acc_u, BinOp("add_mod", Var(acc_u, True), Var(step_v))))
            w_body.append(
                VarSet(
                    acc_xs,
                    IfExpr(
                        BinOp("lt", UnaryOp("list_len", Var(acc_xs, True)), LitU64(8)),
                        BinOp("list_append", Var(acc_xs, True), Var(cur_i)),
                        Var(acc_xs, True),
                    ),
                )
            )
            w_body.append(
                VarSet(
                    acc_s,
                    IfExpr(
                        BinOp("lt", UnaryOp("str_len", Var(acc_s, True)), LitU64(20)),
                        BinOp("str_concat", Var(acc_s, True), UnaryOp("u64_to_str", Var(cur_i))),
                        Var(acc_s, True),
                    ),
                )
            )
            if allow_dbg and self.rng.random() < 0.2:
                w_body.append(DbgStmt(Var(step_v)))
            stmts.append(WhileStmt(BinOp("lt", Var(idx_v, True), LitU64(limit)), tuple(w_body)))
        else:
            # `for` loop over a composed list of U64 or Str
            use_str_list = self.rng.random() < 0.4
            item = self.fresh.next("it")
            if use_str_list:
                elems = tuple(LitStr(_rand_str(self.rng, allow_long=self.rng.random() < 0.3)) for _ in range(self.rng.randint(2, 5)))
                iterable: Expr = MkList(TyStr(), elems)
            else:
                elems_u = tuple(self.gen_expr(TyU64(), env, depth=1) for _ in range(self.rng.randint(2, 5)))
                iterable = MkList(TyU64(), elems_u)

            f_body: list[Stmt] = []
            snap_u = self.fresh.next("snap")
            f_body.append(LetStmt(snap_u, None, Var(acc_u, True)))
            clo_p = self.fresh.next("cp")
            if use_str_list:
                # Closure capturing Str loop item! (Targets #13639 when dbg'd)
                captured = self.fresh.next("cap")
                f_body.append(
                    LetStmt(
                        captured,
                        None,
                        LambdaApply(
                            clo_p,
                            BinOp("str_concat", Var(item), Var(clo_p)),
                            LitStr("!"),
                            dbg_result=allow_dbg and self.rng.random() < 0.35,
                        ),
                    )
                )
                if allow_dbg and self.rng.random() < 0.3:
                    f_body.append(DbgStmt(Var(captured)))
                f_body.append(
                    VarSet(
                        acc_u,
                        BinOp("add_mod", Var(acc_u, True), UnaryOp("str_len", Var(captured))),
                    )
                )
                f_body.append(
                    VarSet(
                        acc_s,
                        IfExpr(
                            BinOp("lt", UnaryOp("str_len", Var(acc_s, True)), LitU64(24)),
                            BinOp("str_concat", Var(acc_s, True), Var(item)),
                            Var(acc_s, True),
                        ),
                    )
                )
                if self.rng.random() < 0.45:
                    f_body.append(
                        IfStmt(
                            BinOp("gt", UnaryOp("str_len", Var(captured)), LitU64(12)),
                            (BreakStmt(),),
                        )
                    )
            else:
                captured_u = self.fresh.next("capu")
                f_body.append(
                    LetStmt(
                        captured_u,
                        None,
                        LambdaApply(
                            clo_p,
                            BinOp("add_mod", Var(item), BinOp("add_mod", Var(clo_p), Var(snap_u))),
                            LitU64(self.rng.randint(1, 5)),
                            dbg_result=allow_dbg and self.rng.random() < 0.35,
                        ),
                    )
                )
                if allow_dbg and self.rng.random() < 0.25:
                    f_body.append(DbgStmt(Var(captured_u)))
                f_body.append(VarSet(acc_u, BinOp("add_mod", Var(acc_u, True), Var(captured_u))))
                f_body.append(
                    VarSet(
                        acc_xs,
                        IfExpr(
                            BinOp("lt", UnaryOp("list_len", Var(acc_xs, True)), LitU64(8)),
                            BinOp("list_append", Var(acc_xs, True), Var(item)),
                            Var(acc_xs, True),
                        ),
                    )
                )
                if self.rng.random() < 0.45:
                    f_body.append(
                        IfStmt(
                            BinOp("gt", Var(acc_u, True), LitU64(50)),
                            (BreakStmt(),),
                        )
                    )
            stmts.append(ForStmt(item, iterable, tuple(f_body)))

        return stmts, mut_env


# --------------------------------------------------------------------------------------------- Nominal Type Synthesizers

def _gen_nominal_type(rng: random.Random, name: str, shape: str) -> NominalType:
    self_ty = TyNom(name)
    base_payload = _rand_payload_ty(rng, allow_compound=rng.random() < 0.5)
    base_variants: list[Variant] = [Variant("Empty", ())]
    if rng.random() < 0.65:
        base_variants.append(Variant("Leaf", (base_payload,)))

    if shape == "list":
        head_ty = _rand_payload_ty(rng, allow_compound=True)
        # Optionally place self in position 0 or 1, or with 2 extra payload fields
        if rng.random() < 0.65:
            rec_v = Variant("Cons", (head_ty, self_ty))
        else:
            extra_ty = rng.choice([TyU64(), TyStr(), TyBool()])
            rec_v = Variant("Cons", (head_ty, extra_ty, self_ty))
        variants = tuple(base_variants + [rec_v])
        return NominalType(name, shape, variants, has_is_eq=True)

    if shape == "nested_rec":
        item_ty = _rand_payload_ty(rng, allow_compound=False)
        extra_ty = rng.choice([TyU64(), TyStr(), TyBool()])
        rec_ty = TyRec((("item", item_ty), ("meta", extra_ty), ("rest", self_ty)))
        rec_v = Variant("Wrap", (rec_ty,))
        return NominalType(name, shape, tuple(base_variants + [rec_v]), has_is_eq=True)

    if shape == "nested_tup":
        item_ty = rng.choice([TyU64(), TyStr(), TyRec((("k", TyU64()), ("s", TyStr())))])
        tup_ty = TyTup(item_ty, self_ty)
        rec_v = Variant("Pair", (tup_ty,))
        return NominalType(name, shape, tuple(base_variants + [rec_v]), has_is_eq=True)

    if shape == "tree":
        node_ty = rng.choice([TyU64(), TyStr(), TyRec((("w", TyU64()), ("lbl", TyStr())))])
        rec_v = Variant("Node", (self_ty, node_ty, self_ty))
        return NominalType(name, shape, tuple(base_variants + [rec_v]), has_is_eq=True)

    if shape == "rose":
        lbl_ty = rng.choice([TyStr(), TyU64(), TyRec((("id", TyU64()), ("tag", TyStr())))])
        rec_v = Variant("Branch", (lbl_ty, TyList(self_ty)))
        return NominalType(name, shape, tuple(base_variants + [rec_v]), has_is_eq=True)

    raise ValueError(f"unknown nominal shape: {shape}")


# --------------------------------------------------------------------------------------------- Compositional Function Synthesizers

def _synth_self_tail_fn(ctx: GenContext, name: str, nominals: list[NominalType]) -> FuncDef:
    """Synthesize a self-tail-recursive function with random accumulator types and control flow."""
    rng = ctx.rng
    acc1_ty = rng.choice([
        TyU64(),
        TyStr(),
        TyList(TyU64()),
        TyRec((("sum", TyU64()), ("tag", TyStr()))),
        TyTup(TyU64(), TyBool()),
        TyBool(),
    ])
    use_two_accs = rng.random() < 0.65
    acc2_ty = rng.choice([TyU64(), TyBool(), TyStr()]) if use_two_accs else None

    params: list[tuple[str, Ty]] = [("n", TyU64()), ("a1", acc1_ty)]
    if acc2_ty is not None:
        params.append(("a2", acc2_ty))

    ret_ty = acc1_ty if rng.random() < 0.7 else TyU64()
    env: list[tuple[str, Ty, bool]] = [(p, t, False) for p, t in params]

    # Base case expression (n == 0)
    if ret_ty == acc1_ty:
        base_expr: Expr = Var("a1")
    else:
        base_expr = ctx.gen_expr(ret_ty, env, depth=1)

    def _next_acc(var_name: str, ty: Ty) -> Expr:
        if isinstance(ty, TyU64):
            return BinOp("add_mod", Var(var_name), BinOp("mod_lit", Var("n"), LitU64(rng.choice([7, 11, 13]))))
        if isinstance(ty, TyBool):
            return BinOp("neq", Var(var_name), BinOp("eq", BinOp("mod_lit", Var("n"), LitU64(2)), LitU64(0)))
        if isinstance(ty, TyStr):
            return IfExpr(
                BinOp("lt", UnaryOp("str_len", Var(var_name)), LitU64(24)),
                BinOp("str_concat", Var(var_name), LitStr(rng.choice(["a", "b", "x", "1"]))),
                Var(var_name),
            )
        if isinstance(ty, TyList):
            return IfExpr(
                BinOp("lt", UnaryOp("list_len", Var(var_name)), LitU64(12)),
                BinOp("list_append", Var(var_name), BinOp("mod_lit", Var("n"), LitU64(19))),
                Var(var_name),
            )
        if isinstance(ty, TyRec):
            return MkRec((
                ("sum", BinOp("add_mod", FieldGet(Var(var_name), "sum"), Var("n"))),
                ("tag", IfExpr(
                    BinOp("lt", UnaryOp("str_len", FieldGet(Var(var_name), "tag")), LitU64(20)),
                    BinOp("str_concat", FieldGet(Var(var_name), "tag"), LitStr("r")),
                    FieldGet(Var(var_name), "tag"),
                )),
            ))
        if isinstance(ty, TyTup):
            return MkTup(
                BinOp("add_mod", TupGet(Var(var_name), 0), Var("n")),
                UnaryOp("not", TupGet(Var(var_name), 1)),
            )
        return Var(var_name)

    step_args_1 = [BinOp("sub_dec", Var("n"), LitU64(1)), _next_acc("a1", acc1_ty)]
    if acc2_ty is not None:
        step_args_1.append(_next_acc("a2", acc2_ty))
    rec_call_1 = Call(name, tuple(step_args_1))

    # Optional alternate tail branch (step 2 or skip)
    if rng.random() < 0.6:
        step_args_2 = [BinOp("sub_dec", Var("n"), LitU64(2)), Var("a1")]
        if acc2_ty is not None:
            step_args_2.append(_next_acc("a2", acc2_ty))
        rec_call_2 = Call(name, tuple(step_args_2))
        rec_branch: Expr = IfExpr(
            BinOp("and", BinOp("gte", Var("n"), LitU64(2)), BinOp("eq", BinOp("mod_lit", Var("n"), LitU64(5)), LitU64(0))),
            rec_call_2,
            rec_call_1,
        )
    else:
        rec_branch = rec_call_1

    # Optionally run a tiny loop before tail call on small n (so deep n=2000 stays fast!)
    if rng.random() < 0.4:
        stmts, mut_env = ctx.gen_small_loop_stmts(env, ret_ty, allow_dbg=False, allow_early_return=False)
        body: Expr = IfExpr(
            BinOp("eq", Var("n"), LitU64(0)),
            base_expr,
            IfExpr(
                BinOp("lte", Var("n"), LitU64(3)),
                BlockExpr(tuple(stmts), rec_branch),
                rec_branch,
            ),
        )
    else:
        body = IfExpr(BinOp("eq", Var("n"), LitU64(0)), base_expr, rec_branch)

    return FuncDef(name, params, ret_ty, body, role="self_tail", expected_tail="tce")


def _build_rec_tag_with_child(ctx: GenContext, nt: NominalType, child_expr: Expr, env: list[tuple[str, Ty, bool]]) -> Expr:
    """Construct a recursive variant of `nt` placing `child_expr` into the recursive slot (TRMC context!)."""
    rv = nt.rec_variants()[0]
    if nt.shape == "list":
        args: list[Expr] = []
        placed = False
        for ft in rv.fields:
            if ft == TyNom(nt.name) and not placed:
                args.append(child_expr)
                placed = True
            else:
                args.append(ctx.gen_expr(ft, env, depth=1))
        return MkTag(nt.name, rv.tag, tuple(args))

    if nt.shape == "nested_rec":
        rec_ty = rv.fields[0]
        assert isinstance(rec_ty, TyRec)
        rec_fields = []
        for k, ft in rec_ty.fields:
            if ft == TyNom(nt.name):
                rec_fields.append((k, child_expr))
            else:
                rec_fields.append((k, ctx.gen_expr(ft, env, depth=1)))
        return MkTag(nt.name, rv.tag, (MkRec(tuple(rec_fields)),))

    if nt.shape == "nested_tup":
        tup_ty = rv.fields[0]
        assert isinstance(tup_ty, TyTup)
        return MkTag(nt.name, rv.tag, (MkTup(ctx.gen_expr(tup_ty.left, env, depth=1), child_expr),))

    if nt.shape == "tree":
        # Node(Self, node_ty, Self): place base leaf on one side, TRMC child on the other!
        bv = ctx.rng.choice(nt.base_variants())
        leaf = MkTag(nt.name, bv.tag, tuple(ctx.gen_expr(ft, env, depth=0) for ft in bv.fields))
        mid = ctx.gen_expr(rv.fields[1], env, depth=1)
        if ctx.rng.random() < 0.5:
            return MkTag(nt.name, rv.tag, (leaf, mid, child_expr))
        return MkTag(nt.name, rv.tag, (child_expr, mid, leaf))

    raise ValueError(f"unsupported TRMC shape {nt.shape}")


def _synth_trmc_builder(ctx: GenContext, name: str, nt: NominalType) -> FuncDef:
    """Synthesize a TRMC recursive builder `U64, U64 -> NominalType`."""
    rng = ctx.rng
    params = [("n", TyU64()), ("seed_k", TyU64())]
    env: list[tuple[str, Ty, bool]] = [("n", TyU64(), False), ("seed_k", TyU64(), False)]

    base_v = rng.choice(nt.base_variants())
    base_expr = MkTag(nt.name, base_v.tag, tuple(ctx.gen_expr(ft, env, depth=0) for ft in base_v.fields))

    # Main TRMC constructor branch
    next_k = BinOp("add_mod", Var("seed_k"), LitU64(rng.randint(1, 5)))
    trmc_call = Call(name, (BinOp("sub_dec", Var("n"), LitU64(1)), next_k))
    trmc_node = _build_rec_tag_with_child(ctx, nt, trmc_call, env)

    # Optionally mix a plain self-tail skip branch in the SAME proc (exercises TRMC + TCE together!)
    if rng.random() < 0.7:
        skip_mod = rng.choice([5, 7, 9])
        skip_call = Call(name, (BinOp("sub_dec", Var("n"), LitU64(1)), BinOp("add_mod", Var("seed_k"), LitU64(2))))
        rec_expr: Expr = IfExpr(
            BinOp("eq", BinOp("mod_lit", Var("n"), LitU64(skip_mod)), LitU64(0)),
            skip_call,
            trmc_node,
        )
    else:
        rec_expr = trmc_node

    # Optionally add a double-constructor branch (nested TRMC constructor: Cons(a, Cons(b, self(n-2))))
    if rng.random() < 0.5:
        dbl_call = Call(name, (BinOp("sub_dec", Var("n"), LitU64(2)), next_k))
        inner_node = _build_rec_tag_with_child(ctx, nt, dbl_call, env)
        outer_node = _build_rec_tag_with_child(ctx, nt, inner_node, env)
        rec_expr = IfExpr(
            BinOp("and", BinOp("gte", Var("n"), LitU64(2)), BinOp("eq", BinOp("mod_lit", Var("n"), LitU64(6)), LitU64(1))),
            outer_node,
            rec_expr,
        )

    body = IfExpr(BinOp("eq", Var("n"), LitU64(0)), base_expr, rec_expr)
    return FuncDef(name, params, TyNom(nt.name), body, role="trmc_build", expected_tail="trmc")


def _synth_trmc_transformer(ctx: GenContext, name: str, nt: NominalType) -> FuncDef:
    """Synthesize a TRMC structural transformer `NominalType, U64 -> NominalType`."""
    rng = ctx.rng
    params = [("xs", TyNom(nt.name)), ("delta", TyU64())]
    arms: list[MatchArm] = []

    for v in nt.variants:
        binders = tuple(f"b{i}" for i in range(len(v.fields)))
        arm_env: list[tuple[str, Ty, bool]] = [("delta", TyU64(), False)] + [
            (b, ft, False) for b, ft in zip(binders, v.fields)
        ]
        if not any(ty_contains_nom(ft, nt.name) for ft in v.fields):
            # Base variant: return possibly transformed base variant
            new_args = tuple(ctx.gen_expr(ft, arm_env, depth=0) for ft in v.fields)
            arms.append(MatchArm(v.tag, binders, MkTag(nt.name, v.tag, new_args)))
        elif nt.shape == "list":
            # Transform payload fields and recurse on self field in TRMC position,
            # optionally skipping an element via a plain self-tail call!
            self_idx = next(i for i, ft in enumerate(v.fields) if ft == TyNom(nt.name))
            new_fields: list[Expr] = []
            for i, (b, ft) in enumerate(zip(binders, v.fields)):
                if i == self_idx:
                    new_fields.append(Call(name, (Var(b), BinOp("add_mod", Var("delta"), LitU64(1)))))
                elif isinstance(ft, TyU64):
                    new_fields.append(BinOp("add_mod", Var(b), Var("delta")))
                elif isinstance(ft, TyStr):
                    new_fields.append(
                        IfExpr(
                            BinOp("lt", UnaryOp("str_len", Var(b)), LitU64(24)),
                            BinOp("str_concat", Var(b), LitStr("t")),
                            Var(b),
                        )
                    )
                else:
                    new_fields.append(Var(b))
            rec_node = MkTag(nt.name, v.tag, tuple(new_fields))
            if rng.random() < 0.55:
                skip_call = Call(name, (Var(binders[self_idx]), BinOp("add_mod", Var("delta"), LitU64(2))))
                arm_body: Expr = IfExpr(
                    BinOp("eq", BinOp("mod_lit", Var("delta"), LitU64(4)), LitU64(3)),
                    skip_call,
                    rec_node,
                )
            else:
                arm_body = rec_node
            arms.append(MatchArm(v.tag, binders, arm_body))
        elif nt.shape == "nested_rec":
            rec_ty = v.fields[0]
            assert isinstance(rec_ty, TyRec)
            b = binders[0]
            new_rfields = []
            for k, ft in rec_ty.fields:
                if ft == TyNom(nt.name):
                    new_rfields.append((k, Call(name, (FieldGet(Var(b), k), BinOp("add_mod", Var("delta"), LitU64(1))))))
                elif isinstance(ft, TyU64):
                    new_rfields.append((k, BinOp("add_mod", FieldGet(Var(b), k), Var("delta"))))
                else:
                    new_rfields.append((k, FieldGet(Var(b), k)))
            arms.append(MatchArm(v.tag, binders, MkTag(nt.name, v.tag, (MkRec(tuple(new_rfields)),))))
        elif nt.shape == "nested_tup":
            b = binders[0]
            rec_call = Call(name, (TupGet(Var(b), 1), BinOp("add_mod", Var("delta"), LitU64(1))))
            arms.append(MatchArm(v.tag, binders, MkTag(nt.name, v.tag, (MkTup(TupGet(Var(b), 0), rec_call),))))
        elif nt.shape == "tree":
            # Node(l, payload, r): transform left and right (right in TRMC position if left is base or recursive!)
            l_b, mid_b, r_b = binders
            l_call = Call(name, (Var(l_b), BinOp("add_mod", Var("delta"), LitU64(1))))
            r_call = Call(name, (Var(r_b), BinOp("add_mod", Var("delta"), LitU64(2))))
            new_mid: Expr = BinOp("add_mod", Var(mid_b), Var("delta")) if isinstance(v.fields[1], TyU64) else Var(mid_b)
            arms.append(MatchArm(v.tag, binders, MkTag(nt.name, v.tag, (l_call, new_mid, r_call))))
        else:
            # Rose tree: Branch(lbl, children) -> use a `for` loop with `var $out`!
            lbl_b, cs_b = binders
            out_v = ctx.fresh.next("rc")
            child_b = ctx.fresh.next("ch")
            stmts: list[Stmt] = [
                VarDecl(out_v, TyList(TyNom(nt.name)), MkList(TyNom(nt.name), ())),
                ForStmt(
                    child_b,
                    Var(cs_b),
                    (
                        VarSet(
                            out_v,
                            BinOp(
                                "list_append",
                                Var(out_v, True),
                                Call(name, (Var(child_b), BinOp("add_mod", Var("delta"), LitU64(1)))),
                            ),
                        ),
                    ),
                ),
            ]
            arms.append(MatchArm(v.tag, binders, BlockExpr(tuple(stmts), MkTag(nt.name, v.tag, (Var(lbl_b), Var(out_v, True))))))

    body = MatchNom(Var("xs"), nt.name, tuple(arms))
    expected = "trmc" if nt.shape in ("list", "nested_rec", "nested_tup") else None
    return FuncDef(name, params, TyNom(nt.name), body, role="trmc_map", expected_tail=expected)


def _synth_tree_or_rose_builder(ctx: GenContext, name: str, nt: NominalType) -> FuncDef:
    """Synthesize a bounded-depth builder `U64, U64 -> NominalType` for binary/rose trees."""
    rng = ctx.rng
    params = [("depth", TyU64()), ("seed_k", TyU64())]
    env: list[tuple[str, Ty, bool]] = [("depth", TyU64(), False), ("seed_k", TyU64(), False)]
    bv = rng.choice(nt.base_variants())
    base_e = MkTag(nt.name, bv.tag, tuple(ctx.gen_expr(ft, env, depth=0) for ft in bv.fields))
    rv = nt.rec_variants()[0]

    if nt.shape == "tree":
        l_call = Call(name, (BinOp("sub_dec", Var("depth"), LitU64(1)), BinOp("add_mod", Var("seed_k"), LitU64(1))))
        r_call = Call(name, (BinOp("sub_dec", Var("depth"), LitU64(1)), BinOp("add_mod", Var("seed_k"), LitU64(3))))
        mid = ctx.gen_expr(rv.fields[1], env, depth=1)
        rec_e = MkTag(nt.name, rv.tag, (l_call, mid, r_call))
    else:
        # Rose tree: Branch(lbl, [c1, c2])
        c1 = Call(name, (BinOp("sub_dec", Var("depth"), LitU64(1)), BinOp("add_mod", Var("seed_k"), LitU64(1))))
        c2 = Call(name, (BinOp("sub_dec", Var("depth"), LitU64(1)), BinOp("add_mod", Var("seed_k"), LitU64(2))))
        lbl = ctx.gen_expr(rv.fields[0], env, depth=1)
        rec_e = MkTag(nt.name, rv.tag, (lbl, MkList(TyNom(nt.name), (c1, c2))))

    body = IfExpr(BinOp("eq", Var("depth"), LitU64(0)), base_e, rec_e)
    return FuncDef(name, params, TyNom(nt.name), body, role="helper")


def _synth_nominal_consumer(ctx: GenContext, name: str, nt: NominalType) -> FuncDef:
    """Synthesize a tail-recursive (for linear nominals) or structural consumer `NominalType, U64 -> U64`."""
    params = [("xs", TyNom(nt.name)), ("acc", TyU64())]
    arms: list[MatchArm] = []

    def _u64_contrib(ty: Ty, expr: Expr) -> Expr:
        if isinstance(ty, TyU64):
            return BinOp("mod_lit", expr, LitU64(97))
        if isinstance(ty, TyBool):
            return IfExpr(expr, LitU64(3), LitU64(1))
        if isinstance(ty, TyStr):
            return UnaryOp("str_len", expr)
        if isinstance(ty, TyList):
            return UnaryOp("list_len", expr)
        if isinstance(ty, TyRec):
            acc_e: Expr = LitU64(1)
            for k, ft in ty.fields:
                if not isinstance(ft, TyNom):
                    acc_e = BinOp("add_mod", acc_e, _u64_contrib(ft, FieldGet(expr, k)))
            return acc_e
        if isinstance(ty, TyTup):
            parts: list[Expr] = []
            if not isinstance(ty.left, TyNom):
                parts.append(_u64_contrib(ty.left, TupGet(expr, 0)))
            if not isinstance(ty.right, TyNom):
                parts.append(_u64_contrib(ty.right, TupGet(expr, 1)))
            return parts[0] if len(parts) == 1 else (BinOp("add_mod", parts[0], parts[1]) if parts else LitU64(1))
        return LitU64(1)

    for v in nt.variants:
        binders = tuple(f"c{i}" for i in range(len(v.fields)))
        if not any(ty_contains_nom(ft, nt.name) for ft in v.fields):
            contrib: Expr = LitU64(1)
            for b, ft in zip(binders, v.fields):
                contrib = BinOp("add_mod", contrib, _u64_contrib(ft, Var(b)))
            arms.append(MatchArm(v.tag, binders, BinOp("add_step", Var("acc"), contrib)))
        elif nt.shape == "list":
            self_idx = next(i for i, ft in enumerate(v.fields) if ft == TyNom(nt.name))
            contrib = LitU64(1)
            for i, (b, ft) in enumerate(zip(binders, v.fields)):
                if i != self_idx:
                    contrib = BinOp("add_mod", contrib, _u64_contrib(ft, Var(b)))
            arms.append(MatchArm(v.tag, binders, Call(name, (Var(binders[self_idx]), BinOp("add_step", Var("acc"), contrib)))))
        elif nt.shape == "nested_rec":
            rec_ty = v.fields[0]
            assert isinstance(rec_ty, TyRec)
            b = binders[0]
            rest_k = next(k for k, ft in rec_ty.fields if ft == TyNom(nt.name))
            contrib = _u64_contrib(rec_ty, Var(b))
            arms.append(MatchArm(v.tag, binders, Call(name, (FieldGet(Var(b), rest_k), BinOp("add_step", Var("acc"), contrib)))))
        elif nt.shape == "nested_tup":
            b = binders[0]
            tup_ty = v.fields[0]
            assert isinstance(tup_ty, TyTup)
            contrib = _u64_contrib(tup_ty.left, TupGet(Var(b), 0))
            arms.append(MatchArm(v.tag, binders, Call(name, (TupGet(Var(b), 1), BinOp("add_step", Var("acc"), contrib)))))
        elif nt.shape == "tree":
            l_b, mid_b, r_b = binders
            mid_c = _u64_contrib(v.fields[1], Var(mid_b))
            # Accumulator-passing: recurse left into acc, then TAIL-CALL right!
            left_acc = Call(name, (Var(l_b), BinOp("add_step", Var("acc"), mid_c)))
            arms.append(MatchArm(v.tag, binders, Call(name, (Var(r_b), left_acc))))
        else:
            # Rose tree: use `for` loop with `var $tot` + closure capture!
            lbl_b, cs_b = binders
            tot_v = ctx.fresh.next("rtot")
            ch_b = ctx.fresh.next("rch")
            lbl_c = _u64_contrib(v.fields[0], Var(lbl_b))
            stmts: list[Stmt] = [
                VarDecl(tot_v, None, BinOp("add_step", Var("acc"), lbl_c)),
                ForStmt(
                    ch_b,
                    Var(cs_b),
                    (
                        VarSet(tot_v, Call(name, (Var(ch_b), Var(tot_v, True)))),
                    ),
                ),
            ]
            arms.append(MatchArm(v.tag, binders, BlockExpr(tuple(stmts), Var(tot_v, True))))

    body = MatchNom(Var("xs"), nt.name, tuple(arms))
    expected = "tce" if nt.shape in ("list", "nested_rec", "nested_tup", "tree") else None
    return FuncDef(name, params, TyU64(), body, role="consumer", expected_tail=expected)


def _synth_mutual_tail_group(ctx: GenContext, prefix: str) -> list[FuncDef]:
    """Synthesize a 2- or 3-function mutual tail-recursion cycle with differing parameter shapes."""
    rng = ctx.rng
    k = rng.choice([2, 3])
    ret_ty = rng.choice([TyU64(), TyBool(), TyStr(), TyRec((("score", TyU64()), ("ok", TyBool())))])
    names = [f"{prefix}_{i}" for i in range(k)]

    # Give each member distinct parameter lists (including aggregate types) to stress tail_group / frame_call!
    param_specs: list[list[tuple[str, Ty]]] = []
    for i in range(k):
        ps: list[tuple[str, Ty]] = [("n", TyU64()), ("acc", TyU64())]
        extra_kind = (i + rng.randint(0, 2)) % 3
        if extra_kind == 0:
            ps.append(("tag", TyStr()))
        elif extra_kind == 1:
            ps.append(("pair", TyTup(TyU64(), TyBool())))
        else:
            ps.append(("rec", TyRec((("x", TyU64()), ("s", TyStr())))))
        param_specs.append(ps)

    def _mk_args_for(target_idx: int, cur_params: list[tuple[str, Ty]], step: int) -> tuple[Expr, ...]:
        env_names = {p for p, _ in cur_params}
        next_n = BinOp("sub_dec", Var("n"), LitU64(step))
        next_acc = BinOp("add_mod", Var("acc"), LitU64(target_idx + 1))
        tps = param_specs[target_idx]
        third_name, third_ty = tps[2]
        if isinstance(third_ty, TyStr):
            if "tag" in env_names:
                arg3: Expr = IfExpr(
                    BinOp("lt", UnaryOp("str_len", Var("tag")), LitU64(18)),
                    BinOp("str_concat", Var("tag"), LitStr("m")),
                    Var("tag"),
                )
            elif "rec" in env_names:
                arg3 = FieldGet(Var("rec"), "s")
            else:
                arg3 = LitStr("mut")
        elif isinstance(third_ty, TyTup):
            if "pair" in env_names:
                arg3 = MkTup(BinOp("add_mod", TupGet(Var("pair"), 0), LitU64(1)), UnaryOp("not", TupGet(Var("pair"), 1)))
            else:
                arg3 = MkTup(Var("acc"), BinOp("eq", BinOp("mod_lit", Var("n"), LitU64(2)), LitU64(0)))
        else:
            if "rec" in env_names:
                arg3 = MkRec((
                    ("x", BinOp("add_mod", FieldGet(Var("rec"), "x"), LitU64(2))),
                    ("s", FieldGet(Var("rec"), "s")),
                ))
            elif "tag" in env_names:
                arg3 = MkRec((("x", Var("acc")), ("s", Var("tag"))))
            else:
                arg3 = MkRec((("x", TupGet(Var("pair"), 0)), ("s", LitStr("r"))))
        return (next_n, next_acc, arg3)

    funcs: list[FuncDef] = []
    for i in range(k):
        ps = param_specs[i]
        env = [(p, t, False) for p, t in ps]
        nxt = (i + 1) % k
        alt = (i + 2) % k if k == 3 else i

        if isinstance(ret_ty, TyU64):
            base_e: Expr = BinOp("add_mod", Var("acc"), LitU64(i * 10 + 1))
        elif isinstance(ret_ty, TyBool):
            base_e = BinOp("eq", BinOp("mod_lit", BinOp("add_mod", Var("acc"), LitU64(i)), LitU64(2)), LitU64(0))
        elif isinstance(ret_ty, TyStr):
            base_e = BinOp("str_concat", LitStr(f"m{i}:"), UnaryOp("u64_to_str", Var("acc")))
        else:
            base_e = MkRec((
                ("score", BinOp("add_mod", Var("acc"), LitU64(i + 1))),
                ("ok", BinOp("eq", BinOp("mod_lit", Var("acc"), LitU64(2)), LitU64(i % 2))),
            ))

        call_nxt = Call(names[nxt], _mk_args_for(nxt, ps, 1))
        call_alt = Call(names[alt], _mk_args_for(alt, ps, 2))

        rec_body = IfExpr(
            BinOp("and", BinOp("gte", Var("n"), LitU64(2)), BinOp("eq", BinOp("mod_lit", Var("n"), LitU64(5)), LitU64(i % 5))),
            call_alt,
            call_nxt,
        )
        body = IfExpr(BinOp("eq", Var("n"), LitU64(0)), base_e, rec_body)
        funcs.append(FuncDef(names[i], ps, ret_ty, body, role="mutual", expected_tail="mutual"))

    return funcs


def _synth_poly_mutual_pair(ctx: GenContext, prefix: str) -> list[FuncDef]:
    """Synthesize a polymorphic mutual tail-call pair `U64, a, (a -> a) -> a`.

    Exercises `.boxy` dynamic `tail_carry`, `relocate` (`f(x)` in caller frame),
    `transfer` (forwarding dynamic `x`), and optionally `deferred` erased calls (`tail_drive`).
    """
    a_ty = TyVar("a")
    fn_ty = TyFn(a_ty, a_ty)
    n0 = f"{prefix}_a"
    n1 = f"{prefix}_b"
    params = [("n", TyU64()), ("x", a_ty), ("f", fn_ty)]

    # poly_a: if n == 0 { x } else if n == 1 { f(x) } else { poly_b(n - 1, f(x), f) }
    # Notice `f(x)` in tail position triggers deferred erased call (`tail_drive`),
    # while `poly_b(n - 1, f(x), f)` triggers `frame_call = relocate` + `tail_carry = True`!
    use_deferred_tail = ctx.rng.random() < 0.75
    rec_a: Expr = Call(n1, (BinOp("sub_dec", Var("n"), LitU64(1)), CallVar("f", Var("x")), Var("f")))
    if use_deferred_tail:
        body_a: Expr = IfExpr(
            BinOp("eq", Var("n"), LitU64(0)),
            Var("x"),
            IfExpr(
                BinOp("eq", Var("n"), LitU64(1)),
                CallVar("f", Var("x")),
                rec_a,
            ),
        )
    else:
        body_a = IfExpr(BinOp("eq", Var("n"), LitU64(0)), Var("x"), rec_a)

    # poly_b: if n == 0 { x } else { poly_a(n - 1, x, f) }  (forwards `x` -> `transfer` edge!)
    body_b = IfExpr(
        BinOp("eq", Var("n"), LitU64(0)),
        Var("x"),
        Call(n0, (BinOp("sub_dec", Var("n"), LitU64(1)), Var("x"), Var("f"))),
    )
    return [
        FuncDef(n0, params, a_ty, body_a, role="poly_mutual", expected_tail="mutual"),
        FuncDef(n1, params, a_ty, body_b, role="poly_mutual", expected_tail="mutual"),
    ]


def _synth_eq_tail_combinator(ctx: GenContext, name: str, target_u64_fn: FuncDef, target_nom: NominalType | None, nom_builder: FuncDef | None) -> FuncDef:
    """Synthesize a recursive function combining `==` / `!=` / `and` / `or` with self-tail calls (#13635 target)."""
    rng = ctx.rng
    params = [("n", TyU64()), ("target", TyU64()), ("acc", TyU64())]
    mode = rng.choice(["and_tail", "or_tail", "eq_wrap", "mixed"])

    base_eq = BinOp("eq", BinOp("mod_lit", Var("acc"), LitU64(7)), BinOp("mod_lit", Var("target"), LitU64(7)))
    step_call = Call(
        name,
        (
            BinOp("sub_dec", Var("n"), LitU64(1)),
            Var("target"),
            BinOp("add_mod", Var("acc"), Var("n")),
        ),
    )

    if mode == "and_tail":
        # `cond == val and self_call(...)` -> self tail call inside `and` RHS!
        lhs_check = BinOp("neq", BinOp("mod_lit", Var("n"), LitU64(13)), LitU64(12))
        rec_e: Expr = BinOp("and", lhs_check, step_call)
    elif mode == "or_tail":
        lhs_check = BinOp("eq", Var("acc"), Var("target"))
        rec_e = BinOp("or", lhs_check, step_call)
    elif mode == "eq_wrap":
        # `self_call(...) == True` / `!= False` — directly targets #13635!
        op = rng.choice(["eq", "neq"])
        rhs = LitBool(rng.choice([True, False]))
        rec_e = BinOp(op, step_call, rhs)
    else:
        # Mix both `==` wrapping self call in one branch and `and` + self tail call in the other!
        rec_e = IfExpr(
            BinOp("eq", BinOp("mod_lit", Var("n"), LitU64(3)), LitU64(0)),
            BinOp("eq", step_call, LitBool(True)),
            BinOp("and", BinOp("neq", Var("n"), LitU64(999)), step_call),
        )

    body = IfExpr(BinOp("eq", Var("n"), LitU64(0)), base_eq, rec_e)
    return FuncDef(name, params, TyBool(), body, role="eq_comb")


def _synth_loop_fn(ctx: GenContext, name: str, nt: NominalType | None) -> FuncDef:
    """Synthesize a compositional `while` + `for` loop function with `$var`s, closures, `break`, `return`, `dbg`, `Str.inspect`."""
    rng = ctx.rng
    params = [("limit", TyU64()), ("seed_s", TyStr())]
    ret_ty = TyRec((("sum", TyU64()), ("text", TyStr()), ("xs", TyList(TyU64())), ("flag", TyBool())))
    env: list[tuple[str, Ty, bool]] = [("limit", TyU64(), False), ("seed_s", TyStr(), False)]

    stmts: list[Stmt] = [
        VarDecl("sum", None, LitU64(0)),
        VarDecl("text", None, Var("seed_s")),
        VarDecl("xs", TyList(TyU64()), MkList(TyU64(), ())),
        VarDecl("flag", None, LitBool(False)),
        VarDecl("rec_acc", None, MkRec((("c", LitU64(0)), ("s", LitStr("init"))))),
        VarDecl("i", None, LitU64(0)),
    ]

    # Outer while loop with nested for loop, closures, break, early return, dbg, Str.inspect
    w_body: list[Stmt] = [
        VarSet("i", BinOp("add_step", Var("i", True), LitU64(1))),
        LetStmt("cur_i", None, Var("i", True)),
        LetStmt("snap_s", None, Var("text", True)),
        LetStmt("snap_sum", None, Var("sum", True)),
    ]

    # Closure capturing immutable snapshots + cur_i
    clo_res = LambdaApply(
        "k",
        BinOp("add_mod", Var("k"), BinOp("add_mod", Var("cur_i"), Var("snap_sum"))),
        UnaryOp("str_len", Var("snap_s")),
        dbg_result=rng.random() < 0.35,
    )
    w_body.append(LetStmt("delta", None, clo_res))

    # Nested for loop iterating over a list (including $xs or a freshly built list of records/strings)
    inner_list: Expr = MkList(TyU64(), (Var("cur_i"), Var("delta"), LitU64(rng.randint(1, 7))))
    f_body: list[Stmt] = [
        LetStmt("inner_snap", None, Var("rec_acc", True)),
        LetStmt(
            "inner_v",
            None,
            LambdaApply(
                "z_arg",
                BinOp("add_mod", Var("el"), BinOp("add_mod", FieldGet(Var("inner_snap"), "c"), Var("z_arg"))),
                LitU64(rng.randint(1, 4)),
                dbg_result=rng.random() < 0.3,
            ),
        ),
        VarSet("sum", BinOp("add_mod", Var("sum", True), Var("inner_v"))),
        VarSet(
            "rec_acc",
            MkRec((
                ("c", BinOp("add_mod", FieldGet(Var("rec_acc", True), "c"), Var("el"))),
                ("s", IfExpr(
                    BinOp("lt", UnaryOp("str_len", FieldGet(Var("rec_acc", True), "s")), LitU64(18)),
                    BinOp("str_concat", FieldGet(Var("rec_acc", True), "s"), UnaryOp("u64_to_str", Var("el"))),
                    FieldGet(Var("rec_acc", True), "s"),
                )),
            )),
        ),
    ]
    if rng.random() < 0.6:
        f_body.append(
            IfStmt(
                BinOp("gt", Var("inner_v"), LitU64(rng.randint(15, 40))),
                (BreakStmt(),),
            )
        )
    if rng.random() < 0.4:
        # `dbg` on captured value inside `for` loop (#13639 target!)
        f_body.append(DbgStmt(Var("inner_snap")))
    w_body.append(ForStmt("el", inner_list, tuple(f_body)))

    # Update $xs, $text, $flag
    w_body.append(
        VarSet(
            "xs",
            IfExpr(
                BinOp("lt", UnaryOp("list_len", Var("xs", True)), LitU64(10)),
                BinOp("list_append", Var("xs", True), Var("cur_i")),
                Var("xs", True),
            ),
        )
    )
    w_body.append(
        VarSet(
            "text",
            IfExpr(
                BinOp("lt", UnaryOp("str_len", Var("text", True)), LitU64(28)),
                BinOp("str_concat", Var("text", True), UnaryOp("inspect_str", Var("cur_i"))),
                Var("text", True),
            ),
        )
    )
    w_body.append(
        VarSet(
            "flag",
            BinOp("or", Var("flag", True), UnaryOp("inspect_nonempty", Var("rec_acc", True))),
        )
    )

    # Conditional early return from inside the while loop!
    ret_at = rng.randint(4, 7)
    w_body.append(
        IfStmt(
            BinOp("and", BinOp("eq", Var("i", True), LitU64(ret_at)), BinOp("eq", BinOp("mod_lit", Var("sum", True), LitU64(3)), LitU64(0))),
            (
                ReturnStmt(
                    MkRec((
                        ("sum", Var("sum", True)),
                        ("text", BinOp("str_concat", Var("text", True), LitStr("|ret"))),
                        ("xs", Var("xs", True)),
                        ("flag", Var("flag", True)),
                    ))
                ),
            ),
        )
    )

    # Conditional break out of the while loop!
    brk_at = rng.randint(5, 8)
    w_body.append(
        IfStmt(
            BinOp("gte", Var("i", True), LitU64(brk_at)),
            (BreakStmt(),),
        )
    )

    stmts.append(WhileStmt(BinOp("lt", Var("i", True), Var("limit")), tuple(w_body)))

    # Post-loop `for` over accumulated `$xs` with Str.inspect observation
    stmts.append(
        ForStmt(
            "item",
            Var("xs", True),
            (
                LetStmt("insp", None, UnaryOp("inspect_str", Var("item"))),
                VarSet("sum", BinOp("add_mod", Var("sum", True), UnaryOp("str_len", Var("insp")))),
            ),
        )
    )

    result = MkRec((
        ("sum", Var("sum", True)),
        ("text", Var("text", True)),
        ("xs", Var("xs", True)),
        ("flag", Var("flag", True)),
    ))
    return FuncDef(name, params, ret_ty, BlockExpr(tuple(stmts), result), role="loop")


# --------------------------------------------------------------------------------------------- Program Generator Entry

def generate_program(seed: int, *, deep_n: int = 2000) -> Prog:
    """Compositionally generate a complete typed Roc program + test cases from `seed`."""
    rng = random.Random(seed)

    # 1. Synthesize 2-3 recursive nominal tag unions; always include >=1 linear TRMC-eligible shape.
    trmc_shape = rng.choice(["list", "nested_rec", "nested_tup"])
    other_shapes = rng.sample([s for s in ["list", "nested_rec", "nested_tup", "tree", "rose"] if s != trmc_shape], k=2)
    nominals = [
        _gen_nominal_type(rng, "N0", trmc_shape),
        _gen_nominal_type(rng, "N1", other_shapes[0]),
        _gen_nominal_type(rng, "N2", other_shapes[1]),
    ]

    ctx = GenContext(rng, nominals)
    funcs: list[FuncDef] = []
    cases: list[TestCase] = []

    # 2. Self-tail recursive functions
    st0 = _synth_self_tail_fn(ctx, "self_tail_0", nominals)
    st1 = _synth_self_tail_fn(ctx, "self_tail_1", nominals)
    funcs.extend([st0, st1])

    # 3. TRMC builders, transformers, and consumers for N0 (guaranteed linear TRMC) + N1/N2
    n0 = nominals[0]
    b0 = _synth_trmc_builder(ctx, "build_n0", n0)
    m0 = _synth_trmc_transformer(ctx, "map_n0", n0)
    c0 = _synth_nominal_consumer(ctx, "sum_n0", n0)
    funcs.extend([b0, m0, c0])

    n1 = nominals[1]
    if n1.shape in ("list", "nested_rec", "nested_tup"):
        b1 = _synth_trmc_builder(ctx, "build_n1", n1)
    else:
        b1 = _synth_tree_or_rose_builder(ctx, "build_n1", n1)
    m1 = _synth_trmc_transformer(ctx, "map_n1", n1)
    c1 = _synth_nominal_consumer(ctx, "sum_n1", n1)
    funcs.extend([b1, m1, c1])

    n2 = nominals[2]
    if n2.shape in ("list", "nested_rec", "nested_tup"):
        b2 = _synth_trmc_builder(ctx, "build_n2", n2)
    else:
        b2 = _synth_tree_or_rose_builder(ctx, "build_n2", n2)
    c2 = _synth_nominal_consumer(ctx, "sum_n2", n2)
    funcs.extend([b2, c2])

    # 4. Monomorphic mutual tail-recursion cycle (2 or 3 functions)
    mut_fns = _synth_mutual_tail_group(ctx, "mut")
    funcs.extend(mut_fns)

    # 5. Polymorphic mutual tail-recursion pair (stresses `.boxy` tail_carry + tail_drive!)
    poly_fns = _synth_poly_mutual_pair(ctx, "poly")
    funcs.extend(poly_fns)

    # 6. `==` / `!=` / `and` / `or` tail-call combinator (#13635 target)
    eq_fn = _synth_eq_tail_combinator(ctx, "eq_tail", st0, n0, b0)
    funcs.append(eq_fn)

    # 7. Compositional loop + closure + break + return + dbg + Str.inspect function
    loop_fn = _synth_loop_fn(ctx, "loop_work", n0)
    funcs.append(loop_fn)

    # ----------------------------------------------------------------------------------------- Build TestCases

    def _init_args_for(f: FuncDef, n_expr: Expr) -> tuple[Expr, ...]:
        out: list[Expr] = [n_expr]
        for _, pt in f.params[1:]:
            out.append(ctx.gen_const_expr(pt, runtime_z=True))
        return tuple(out)

    # Case 0: Small TRMC build + transform + structural equality (`==` / `!=`) + format
    small_n0 = rng.randint(4, 9)
    cases.append(
        TestCase(
            name="trmc_small",
            body=BlockExpr(
                (
                    LetStmt("t_a", None, Call(b0.name, (BinOp("add_step", LitU64(small_n0), RuntimeZero()), LitU64(1)))),
                    LetStmt("t_b", None, Call(b0.name, (LitU64(small_n0), LitU64(1)))),
                    LetStmt("t_m", None, Call(m0.name, (Var("t_a"), LitU64(3)))),
                    LetStmt("same_ab", None, BinOp("eq", Var("t_a"), Var("t_b"))),
                    LetStmt("diff_am", None, BinOp("neq", Var("t_a"), Var("t_m"))),
                ),
                MkRec((
                    ("mapped", Var("t_m")),
                    ("same", Var("same_ab")),
                    ("diff", Var("diff_am")),
                    ("sum", Call(c0.name, (Var("t_m"), LitU64(0)))),
                )),
            ),
            ret_ty=TyRec((("mapped", TyNom(n0.name)), ("same", TyBool()), ("diff", TyBool()), ("sum", TyU64()))),
            kind="general",
        )
    )

    # Case 1: Second nominal (tree/rose/nested) build + map + equality + consumer
    small_n1 = 3 if n1.shape in ("tree", "rose") else rng.randint(4, 8)
    cases.append(
        TestCase(
            name="nom1_ops",
            body=BlockExpr(
                (
                    LetStmt("x1", None, Call(b1.name, (BinOp("add_step", LitU64(small_n1), RuntimeZero()), LitU64(2)))),
                    LetStmt("x2", None, Call(m1.name, (Var("x1"), LitU64(1)))),
                    LetStmt("eq_self", None, BinOp("eq", Var("x1"), Var("x1"))),
                    LetStmt("eq_map", None, BinOp("eq", Var("x1"), Var("x2"))),
                    LetStmt("insp_ok", None, UnaryOp("inspect_nonempty", Var("x2"))),
                ),
                MkRec((
                    ("s1", Call(c1.name, (Var("x1"), LitU64(0)))),
                    ("s2", Call(c1.name, (Var("x2"), LitU64(0)))),
                    ("flags", MkTup(BinOp("and", Var("eq_self"), Var("insp_ok")), Var("eq_map"))),
                )),
            ),
            ret_ty=TyRec((("s1", TyU64()), ("s2", TyU64()), ("flags", TyTup(TyBool(), TyBool())))),
            kind="general",
        )
    )

    # Case 2: Third nominal build + consumer + equality
    small_n2 = 3 if n2.shape in ("tree", "rose") else rng.randint(4, 8)
    cases.append(
        TestCase(
            name="nom2_ops",
            body=BlockExpr(
                (
                    LetStmt("y1", None, Call(b2.name, (BinOp("add_step", LitU64(small_n2), RuntimeZero()), LitU64(5)))),
                    LetStmt("y2", None, Call(b2.name, (LitU64(small_n2), LitU64(5)))),
                ),
                MkTup(Call(c2.name, (Var("y1"), LitU64(0))), BinOp("eq", Var("y1"), Var("y2"))),
            ),
            ret_ty=TyTup(TyU64(), TyBool()),
            kind="general",
        )
    )

    # Case 3: Equality/logic combinators around recursive & tail calls (#13635 target)
    cases.append(
        TestCase(
            name="eq_comb",
            body=BlockExpr(
                (
                    LetStmt("e1", None, Call(eq_fn.name, (BinOp("add_step", LitU64(rng.randint(6, 15)), RuntimeZero()), LitU64(3), LitU64(1)))),
                    LetStmt("e2", None, Call(eq_fn.name, (BinOp("add_step", LitU64(rng.randint(6, 15)), RuntimeZero()), LitU64(5), LitU64(2)))),
                    LetStmt("s0", None, Call(st0.name, _init_args_for(st0, BinOp("add_step", LitU64(12), RuntimeZero())))),
                    LetStmt("s0b", None, Call(st0.name, _init_args_for(st0, LitU64(12)))),
                ),
                MkRec((
                    ("e1", Var("e1")),
                    ("e2", Var("e2")),
                    ("comb", BinOp("and", BinOp("or", Var("e1"), UnaryOp("not", Var("e2"))), BinOp("eq", Var("s0"), Var("s0b")))),
                    ("neq", BinOp("neq", Var("e1"), Var("e2"))),
                )),
            ),
            ret_ty=TyRec((("e1", TyBool()), ("e2", TyBool()), ("comb", TyBool()), ("neq", TyBool()))),
            kind="eq",
        )
    )

    # Case 4: Compositional while/for/closure/break/return/dbg/inspect
    cases.append(
        TestCase(
            name="loop_case",
            body=Call(
                loop_fn.name,
                (
                    BinOp("add_step", LitU64(rng.randint(5, 10)), RuntimeZero()),
                    IfExpr(BinOp("eq", RuntimeZero(), LitU64(0)), LitStr(_rand_str(rng, allow_long=False)), LitStr("x")),
                ),
            ),
            ret_ty=loop_fn.ret_ty,
            kind="loop",
        )
    )

    # Case 5: Polymorphic mutual tail calls instantiated at multiple types (U64, Str, Record, Nominal!)
    cases.append(
        TestCase(
            name="poly_multi",
            body=BlockExpr(
                (
                    LetStmt("p_u", None, Call(poly_fns[0].name, (
                        BinOp("add_step", LitU64(25), RuntimeZero()),
                        BinOp("add_step", LitU64(3), RuntimeZero()),
                        Lambda("v", BinOp("add_mod", Var("v"), LitU64(7))),
                    ))),
                    LetStmt("p_s", None, Call(poly_fns[0].name, (
                        BinOp("add_step", LitU64(12), RuntimeZero()),
                        IfExpr(BinOp("eq", RuntimeZero(), LitU64(0)), LitStr("go"), LitStr("no")),
                        Lambda("s", IfExpr(BinOp("lt", UnaryOp("str_len", Var("s")), LitU64(20)), BinOp("str_concat", Var("s"), LitStr("!")), Var("s"))),
                    ))),
                    LetStmt("p_r", None, Call(poly_fns[0].name, (
                        BinOp("add_step", LitU64(15), RuntimeZero()),
                        MkRec((("k", BinOp("add_step", LitU64(1), RuntimeZero())), ("s", LitStr("p")))),
                        Lambda("r", MkRec((("k", BinOp("add_mod", FieldGet(Var("r"), "k"), LitU64(3))), ("s", FieldGet(Var("r"), "s"))))),
                    ))),
                    LetStmt("p_n", None, Call(poly_fns[0].name, (
                        BinOp("add_step", LitU64(6), RuntimeZero()),
                        Call(b0.name, (BinOp("add_step", LitU64(3), RuntimeZero()), LitU64(1))),
                        Lambda("nd", Call(m0.name, (Var("nd"), LitU64(1)))),
                    ))),
                ),
                MkRec((
                    ("u", Var("p_u")),
                    ("s", Var("p_s")),
                    ("r", Var("p_r")),
                    ("nsum", Call(c0.name, (Var("p_n"), LitU64(0)))),
                )),
            ),
            ret_ty=TyRec((("u", TyU64()), ("s", TyStr()), ("r", TyRec((("k", TyU64()), ("s", TyStr())))), ("nsum", TyU64()))),
            kind="general",
        )
    )

    # Case 6: DEEP TRMC build + transform + tail-recursive consume (`n = deep_n`)
    cases.append(
        TestCase(
            name="deep_trmc",
            body=BlockExpr(
                (
                    LetStmt("big", None, Call(b0.name, (BinOp("add_step", LitU64(deep_n), RuntimeZero()), LitU64(1)))),
                    LetStmt("big2", None, Call(m0.name, (Var("big"), LitU64(2)))),
                    LetStmt("eq_big", None, BinOp("eq", Var("big"), Var("big"))),
                ),
                MkTup(Call(c0.name, (Var("big2"), LitU64(0))), Var("eq_big")),
            ),
            ret_ty=TyTup(TyU64(), TyBool()),
            kind="deep_trmc",
        )
    )

    # Case 7: DEEP self-tail + mutual tail + polymorphic mutual tail (`n = deep_n`)
    cases.append(
        TestCase(
            name="deep_tail",
            body=MkRec((
                ("st0", Call(st0.name, _init_args_for(st0, BinOp("add_step", LitU64(deep_n), RuntimeZero())))),
                ("st1", Call(st1.name, _init_args_for(st1, BinOp("add_step", LitU64(deep_n), RuntimeZero())))),
                ("mut", Call(mut_fns[0].name, _init_args_for(mut_fns[0], BinOp("add_step", LitU64(deep_n), RuntimeZero())))),
                ("poly", Call(poly_fns[0].name, (
                    BinOp("add_step", LitU64(deep_n), RuntimeZero()),
                    BinOp("add_step", LitU64(1), RuntimeZero()),
                    Lambda("v", BinOp("add_mod", Var("v"), LitU64(3))),
                ))),
            )),
            ret_ty=TyRec((
                ("st0", st0.ret_ty),
                ("st1", st1.ret_ty),
                ("mut", mut_fns[0].ret_ty),
                ("poly", TyU64()),
            )),
            kind="deep_mutual",
        )
    )

    return Prog(seed=seed, nominals=nominals, funcs=funcs, cases=cases)


if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    p = generate_program(seed)
    print(emit_app(p))
    print("# --- EXPECTED ---")
    for ln in expected_lines(p):
        print(f"# {ln}")
