"""Compositional typed higher-order Roc program generator and pure-Python reference evaluator.

Generates well-typed Roc type modules by randomly composing small typed language
constructs (never a catalog of fixed scenarios):
  - Records of closures ({ f : a -> a, g : a -> a }) rebuilt by non-recursive
    and bounded-recursive polymorphic lifts
  - Curried higher-order function chains (compose, twice, flip, fan, select)
  - Generic nominals with `where`-constrained methods and wildcard helpers
    (`Wrap(_) -> Str`)
  - Parameterized recursive nominals with derived equality (`is_eq : _`)
  - Recursive nominals holding functions (`RecPipe`, `RecAuto`)
  - Polymorphic top-level constants read by dependent polymorphic constants and
    `where`-constrained functions
  - Closures capturing polymorphic/nominal values and calling generic helpers
  - Mixed annotated and unannotated helpers

The pure-Python reference evaluator interprets the exact same typed AST under
strict call-by-value semantics and produces the expected `[dbg]` lines.
"""

from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Any


# ---------------------------------------------------------------------------
# Types
# ---------------------------------------------------------------------------


class Ty:
    """Base class for static types tracked during compositional generation."""


@dataclass(frozen=True)
class TInt(Ty):
    pass


@dataclass(frozen=True)
class TStr(Ty):
    pass


@dataclass(frozen=True)
class TBool(Ty):
    pass


@dataclass(frozen=True)
class TFn(Ty):
    param: Ty
    ret: Ty


@dataclass(frozen=True)
class TPairOps(Ty):
    elem: Ty


@dataclass(frozen=True)
class TWrap(Ty):
    elem: Ty


@dataclass(frozen=True)
class TRecTree(Ty):
    elem: Ty


@dataclass(frozen=True)
class TRecPipe(Ty):
    pass


@dataclass(frozen=True)
class TRecAuto(Ty):
    pass


INT = TInt()
STR = TStr()
BOOL = TBool()
REC_PIPE = TRecPipe()
REC_AUTO = TRecAuto()


def roc_type(ty: Ty) -> str:
    if isinstance(ty, TInt):
        return "I64"
    if isinstance(ty, TStr):
        return "Str"
    if isinstance(ty, TBool):
        return "Bool"
    if isinstance(ty, TFn):
        p = roc_type(ty.param)
        r = roc_type(ty.ret)
        if isinstance(ty.param, TFn):
            p = f"({p})"
        if isinstance(ty.ret, TFn):
            r = f"({r})"
        return f"{p} -> {r}"
    if isinstance(ty, TPairOps):
        e = roc_type(ty.elem)
        return f"{{ f : {e} -> {e}, g : {e} -> {e} }}"
    if isinstance(ty, TWrap):
        return f"Wrap({roc_type(ty.elem)})"
    if isinstance(ty, TRecTree):
        return f"RecTree({roc_type(ty.elem)})"
    if isinstance(ty, TRecPipe):
        return "RecPipe"
    if isinstance(ty, TRecAuto):
        return "RecAuto"
    raise TypeError(f"unknown type {ty!r}")


# ---------------------------------------------------------------------------
# AST
# ---------------------------------------------------------------------------


class Expr:
    """Base class for typed AST expressions."""


@dataclass(frozen=True)
class IntLit(Expr):
    val: int


@dataclass(frozen=True)
class StrLit(Expr):
    val: str


@dataclass(frozen=True)
class BoolLit(Expr):
    val: bool


@dataclass(frozen=True)
class Var(Expr):
    name: str


@dataclass(frozen=True)
class BinOp(Expr):
    op: str  # "+", "-", "==", "<=", "and"
    left: Expr
    right: Expr


@dataclass(frozen=True)
class StrJoin(Expr):
    sep: str
    left: Expr
    right: Expr


@dataclass(frozen=True)
class IntToStr(Expr):
    expr: Expr


@dataclass(frozen=True)
class ToStrMethod(Expr):
    """Polymorphic `x.to_str()` call inside a `where [a.to_str : a -> Str]` body."""

    expr: Expr


@dataclass(frozen=True)
class If(Expr):
    cond: Expr
    then_e: Expr
    else_e: Expr


@dataclass(frozen=True)
class Let(Expr):
    name: str
    val: Expr
    body: Expr


@dataclass(frozen=True)
class Lambda(Expr):
    params: tuple[str, ...]
    body: Expr


@dataclass(frozen=True)
class Call(Expr):
    fn: Expr
    args: tuple[Expr, ...]


@dataclass(frozen=True)
class Record(Expr):
    fields: tuple[tuple[str, Expr], ...]


@dataclass(frozen=True)
class FieldAccess(Expr):
    rec: Expr
    field: str


@dataclass(frozen=True)
class NominalCtor(Expr):
    type_name: str
    tag: str
    args: tuple[Expr, ...]


@dataclass(frozen=True)
class WrapShow(Expr):
    expr: Expr


@dataclass(frozen=True)
class WrapUnwrap(Expr):
    expr: Expr


@dataclass(frozen=True)
class MatchRecTree(Expr):
    scrut: Expr
    leaf_var: str
    leaf_body: Expr
    left_var: str
    right_var: str
    node_body: Expr


@dataclass(frozen=True)
class MatchRecPipe(Expr):
    scrut: Expr
    done_body: Expr
    fn_var: str
    rest_var: str
    step_body: Expr


@dataclass(frozen=True)
class MatchRecAuto(Expr):
    scrut: Expr
    stop_var: str
    stop_body: Expr
    fn_var: str
    next_body: Expr


@dataclass(frozen=True)
class TopDecl:
    name: str
    annotation: str | None
    expr: Expr
    is_recursive: bool = False


@dataclass(frozen=True)
class ExpectRoot:
    label: str
    ty: Ty
    expr: Expr


@dataclass(frozen=True)
class GeneratedProgram:
    seed: int
    module_name: str
    use_rec_pipe: bool
    use_rec_auto: bool
    decls: tuple[TopDecl, ...]
    roots: tuple[ExpectRoot, ...]
    source: str
    expected_dbg: tuple[str, ...]


# ---------------------------------------------------------------------------
# Pure-Python Reference Evaluator
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class NominalVal:
    type_name: str
    tag: str
    args: tuple[Any, ...]


@dataclass
class ClosureVal:
    params: tuple[str, ...]
    body: Expr
    env: dict[str, Any]


I64_MIN = -(1 << 63)
I64_MAX = (1 << 63) - 1


def _check_i64(n: int) -> int:
    if n < I64_MIN or n > I64_MAX:
        raise OverflowError(f"I64 overflow: {n}")
    return n


def _roc_to_str(val: Any) -> str:
    if isinstance(val, bool):
        return "True" if val else "False"
    if isinstance(val, int):
        return str(val)
    if isinstance(val, str):
        return val
    if isinstance(val, NominalVal) and val.type_name == "Wrap" and val.tag == "Wrap":
        return f"W({_roc_to_str(val.args[0])})"
    raise TypeError(f"cannot apply to_str to {val!r}")


class RefEvaluator:
    def __init__(self, fuel: int = 200_000) -> None:
        self.fuel = fuel
        self.globals: dict[str, Any] = {}

    def _tick(self) -> None:
        self.fuel -= 1
        if self.fuel <= 0:
            raise RuntimeError("reference evaluator out of fuel")

    def eval_expr(self, expr: Expr, env: dict[str, Any]) -> Any:
        self._tick()
        if isinstance(expr, IntLit):
            return _check_i64(expr.val)
        if isinstance(expr, StrLit):
            return expr.val
        if isinstance(expr, BoolLit):
            return expr.val
        if isinstance(expr, Var):
            if expr.name in env:
                return env[expr.name]
            if expr.name in self.globals:
                return self.globals[expr.name]
            raise NameError(f"unbound variable {expr.name!r}")
        if isinstance(expr, BinOp):
            lv = self.eval_expr(expr.left, env)
            if expr.op == "and":
                return bool(lv) and bool(self.eval_expr(expr.right, env))
            rv = self.eval_expr(expr.right, env)
            if expr.op == "+":
                return _check_i64(lv + rv)
            if expr.op == "-":
                return _check_i64(lv - rv)
            if expr.op == "==":
                return lv == rv
            if expr.op == "<=":
                return lv <= rv
            raise ValueError(f"unknown binop {expr.op!r}")
        if isinstance(expr, StrJoin):
            lv = self.eval_expr(expr.left, env)
            rv = self.eval_expr(expr.right, env)
            return f"{lv}{expr.sep}{rv}"
        if isinstance(expr, IntToStr):
            return str(self.eval_expr(expr.expr, env))
        if isinstance(expr, ToStrMethod):
            return _roc_to_str(self.eval_expr(expr.expr, env))
        if isinstance(expr, If):
            cv = self.eval_expr(expr.cond, env)
            return self.eval_expr(expr.then_e if cv else expr.else_e, env)
        if isinstance(expr, Let):
            vv = self.eval_expr(expr.val, env)
            nenv = dict(env)
            nenv[expr.name] = vv
            return self.eval_expr(expr.body, nenv)
        if isinstance(expr, Lambda):
            return ClosureVal(expr.params, expr.body, dict(env))
        if isinstance(expr, Call):
            fn_val = self.eval_expr(expr.fn, env)
            arg_vals = [self.eval_expr(a, env) for a in expr.args]
            if not isinstance(fn_val, ClosureVal):
                raise TypeError(f"expected closure, got {fn_val!r}")
            if len(arg_vals) != len(fn_val.params):
                raise TypeError(
                    f"arity mismatch: expected {len(fn_val.params)}, got {len(arg_vals)}"
                )
            call_env = dict(fn_val.env)
            for p, v in zip(fn_val.params, arg_vals):
                call_env[p] = v
            return self.eval_expr(fn_val.body, call_env)
        if isinstance(expr, Record):
            return {k: self.eval_expr(v, env) for k, v in expr.fields}
        if isinstance(expr, FieldAccess):
            rv = self.eval_expr(expr.rec, env)
            return rv[expr.field]
        if isinstance(expr, NominalCtor):
            return NominalVal(
                expr.type_name,
                expr.tag,
                tuple(self.eval_expr(a, env) for a in expr.args),
            )
        if isinstance(expr, WrapShow):
            wv = self.eval_expr(expr.expr, env)
            assert isinstance(wv, NominalVal) and wv.type_name == "Wrap"
            return f"W({_roc_to_str(wv.args[0])})"
        if isinstance(expr, WrapUnwrap):
            wv = self.eval_expr(expr.expr, env)
            assert isinstance(wv, NominalVal) and wv.type_name == "Wrap"
            return wv.args[0]
        if isinstance(expr, MatchRecTree):
            tv = self.eval_expr(expr.scrut, env)
            assert isinstance(tv, NominalVal) and tv.type_name == "RecTree"
            nenv = dict(env)
            if tv.tag == "Leaf":
                nenv[expr.leaf_var] = tv.args[0]
                return self.eval_expr(expr.leaf_body, nenv)
            assert tv.tag == "Node"
            nenv[expr.left_var] = tv.args[0]
            nenv[expr.right_var] = tv.args[1]
            return self.eval_expr(expr.node_body, nenv)
        if isinstance(expr, MatchRecPipe):
            pv = self.eval_expr(expr.scrut, env)
            assert isinstance(pv, NominalVal) and pv.type_name == "RecPipe"
            if pv.tag == "Done":
                return self.eval_expr(expr.done_body, env)
            assert pv.tag == "Step"
            nenv = dict(env)
            nenv[expr.fn_var] = pv.args[0]
            nenv[expr.rest_var] = pv.args[1]
            return self.eval_expr(expr.step_body, nenv)
        if isinstance(expr, MatchRecAuto):
            av = self.eval_expr(expr.scrut, env)
            assert isinstance(av, NominalVal) and av.type_name == "RecAuto"
            nenv = dict(env)
            if av.tag == "Stop":
                nenv[expr.stop_var] = av.args[0]
                return self.eval_expr(expr.stop_body, nenv)
            assert av.tag == "Next"
            nenv[expr.fn_var] = av.args[0]
            return self.eval_expr(expr.next_body, nenv)
        raise TypeError(f"unknown expr {expr!r}")


def format_root_value(ty: Ty, val: Any) -> str:
    if isinstance(ty, TInt):
        return str(val)
    if isinstance(ty, TStr):
        return val
    if isinstance(ty, TBool):
        return "T" if val else "F"
    raise TypeError(f"unsupported root type {ty!r}")


def eval_program(decls: tuple[TopDecl, ...], roots: tuple[ExpectRoot, ...]) -> tuple[str, ...]:
    ev = RefEvaluator()
    for d in decls:
        ev.globals[d.name] = ev.eval_expr(d.expr, {})
    out: list[str] = []
    for root in roots:
        val = ev.eval_expr(root.expr, {})
        val_str = format_root_value(root.ty, val)
        out.append(f'"{root.label}={val_str}"')
    return tuple(out)


# ---------------------------------------------------------------------------
# Roc Pretty Printer
# ---------------------------------------------------------------------------


def _escape_str(s: str) -> str:
    return (
        s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("$", "\\$")
    )


def emit_expr(expr: Expr, indent: int = 0) -> str:
    pad = "\t" * indent
    if isinstance(expr, IntLit):
        if expr.val < 0:
            return f"({expr.val}.I64)"
        return f"{expr.val}.I64"
    if isinstance(expr, StrLit):
        return f'"{_escape_str(expr.val)}"'
    if isinstance(expr, BoolLit):
        return "Bool.True" if expr.val else "Bool.False"
    if isinstance(expr, Var):
        return expr.name
    if isinstance(expr, BinOp):
        l = emit_expr(expr.left, indent)
        r = emit_expr(expr.right, indent)
        return f"({l} {expr.op} {r})"
    if isinstance(expr, StrJoin):
        l = emit_expr(expr.left, indent)
        r = emit_expr(expr.right, indent)
        return f'"${{{l}}}{_escape_str(expr.sep)}${{{r}}}"'
    if isinstance(expr, IntToStr):
        inner = emit_expr(expr.expr, indent)
        return f"I64.to_str({inner})"
    if isinstance(expr, ToStrMethod):
        inner = emit_expr(expr.expr, indent)
        return f"({inner}).to_str()"
    if isinstance(expr, If):
        c = emit_expr(expr.cond, indent)
        t = emit_expr(expr.then_e, indent + 1)
        e = emit_expr(expr.else_e, indent + 1)
        return f"(if {c} {{\n{pad}\t{t}\n{pad}}} else {{\n{pad}\t{e}\n{pad}}})"
    if isinstance(expr, Let):
        v = emit_expr(expr.val, indent + 1)
        b = emit_expr(expr.body, indent + 1)
        return f"{{\n{pad}\t{expr.name} = {v}\n{pad}\t{b}\n{pad}}}"
    if isinstance(expr, Lambda):
        ps = ", ".join(expr.params)
        b = emit_expr(expr.body, indent + 1)
        return f"(|{ps}| {b})"
    if isinstance(expr, Call):
        fn_s = emit_expr(expr.fn, indent)
        if not isinstance(expr.fn, Var):
            fn_s = f"({fn_s})"
        args_s = ", ".join(emit_expr(a, indent) for a in expr.args)
        return f"{fn_s}({args_s})"
    if isinstance(expr, Record):
        fs = ", ".join(f"{k}: {emit_expr(v, indent)}" for k, v in expr.fields)
        return f"{{ {fs} }}"
    if isinstance(expr, FieldAccess):
        r = emit_expr(expr.rec, indent)
        if not isinstance(expr.rec, Var):
            r = f"({r})"
        return f"{r}.{expr.field}"
    if isinstance(expr, NominalCtor):
        if not expr.args:
            return f"{expr.type_name}.{expr.tag}"
        args_s = ", ".join(emit_expr(a, indent) for a in expr.args)
        return f"{expr.type_name}.{expr.tag}({args_s})"
    if isinstance(expr, WrapShow):
        return f"Wrap.show({emit_expr(expr.expr, indent)})"
    if isinstance(expr, WrapUnwrap):
        return f"Wrap.unwrap({emit_expr(expr.expr, indent)})"
    if isinstance(expr, MatchRecTree):
        s = emit_expr(expr.scrut, indent)
        lb = emit_expr(expr.leaf_body, indent + 2)
        nb = emit_expr(expr.node_body, indent + 2)
        return (
            f"(match {s} {{\n"
            f"{pad}\tRecTree.Leaf({expr.leaf_var}) => {lb}\n"
            f"{pad}\tRecTree.Node({expr.left_var}, {expr.right_var}) => {nb}\n"
            f"{pad}}})"
        )
    if isinstance(expr, MatchRecPipe):
        s = emit_expr(expr.scrut, indent)
        db = emit_expr(expr.done_body, indent + 2)
        sb = emit_expr(expr.step_body, indent + 2)
        return (
            f"(match {s} {{\n"
            f"{pad}\tRecPipe.Done => {db}\n"
            f"{pad}\tRecPipe.Step({expr.fn_var}, {expr.rest_var}) => {sb}\n"
            f"{pad}}})"
        )
    if isinstance(expr, MatchRecAuto):
        s = emit_expr(expr.scrut, indent)
        sb = emit_expr(expr.stop_body, indent + 2)
        nb = emit_expr(expr.next_body, indent + 2)
        return (
            f"(match {s} {{\n"
            f"{pad}\tRecAuto.Stop({expr.stop_var}) => {sb}\n"
            f"{pad}\tRecAuto.Next({expr.fn_var}) => {nb}\n"
            f"{pad}}})"
        )
    raise TypeError(f"unknown expr {expr!r}")


def _referenced_vars(expr: Expr, out: set[str]) -> None:
    if isinstance(expr, Var):
        out.add(expr.name)
    elif isinstance(expr, (BinOp, StrJoin)):
        _referenced_vars(expr.left, out)
        _referenced_vars(expr.right, out)
    elif isinstance(expr, (IntToStr, ToStrMethod, WrapShow, WrapUnwrap)):
        _referenced_vars(expr.expr, out)
    elif isinstance(expr, If):
        _referenced_vars(expr.cond, out)
        _referenced_vars(expr.then_e, out)
        _referenced_vars(expr.else_e, out)
    elif isinstance(expr, Let):
        _referenced_vars(expr.val, out)
        _referenced_vars(expr.body, out)
    elif isinstance(expr, Lambda):
        _referenced_vars(expr.body, out)
    elif isinstance(expr, Call):
        _referenced_vars(expr.fn, out)
        for a in expr.args:
            _referenced_vars(a, out)
    elif isinstance(expr, Record):
        for _, v in expr.fields:
            _referenced_vars(v, out)
    elif isinstance(expr, FieldAccess):
        _referenced_vars(expr.rec, out)
    elif isinstance(expr, NominalCtor):
        for a in expr.args:
            _referenced_vars(a, out)
    elif isinstance(expr, MatchRecTree):
        _referenced_vars(expr.scrut, out)
        _referenced_vars(expr.leaf_body, out)
        _referenced_vars(expr.node_body, out)
    elif isinstance(expr, MatchRecPipe):
        _referenced_vars(expr.scrut, out)
        _referenced_vars(expr.done_body, out)
        _referenced_vars(expr.step_body, out)
    elif isinstance(expr, MatchRecAuto):
        _referenced_vars(expr.scrut, out)
        _referenced_vars(expr.stop_body, out)
        _referenced_vars(expr.next_body, out)


def prune_unused_decls(
    decls: list[TopDecl], roots: list[ExpectRoot]
) -> tuple[TopDecl, ...]:
    by_name = {d.name: d for d in decls}
    needed: set[str] = set()
    work: list[str] = []
    for r in roots:
        refs: set[str] = set()
        _referenced_vars(r.expr, refs)
        for name in refs:
            if name in by_name and name not in needed:
                needed.add(name)
                work.append(name)
    while work:
        cur = work.pop()
        refs = set()
        _referenced_vars(by_name[cur].expr, refs)
        for name in refs:
            if name in by_name and name not in needed:
                needed.add(name)
                work.append(name)
    return tuple(d for d in decls if d.name in needed)


def emit_program(
    module_name: str,
    use_rec_pipe: bool,
    use_rec_auto: bool,
    decls: tuple[TopDecl, ...],
    roots: tuple[ExpectRoot, ...],
) -> str:
    lines: list[str] = [f"{module_name} := [].{{}}", ""]

    # Generic nominal with where-constrained method and derived equality
    lines.extend(
        [
            "Wrap(a) := [Wrap(a)].{",
            "\tshow : Wrap(a) -> Str where [a.to_str : a -> Str]",
            '\tshow = |Wrap.Wrap(x)| "W(${x.to_str()})"',
            "",
            "\tunwrap : Wrap(a) -> a",
            "\tunwrap = |Wrap.Wrap(x)| x",
            "",
            "\tis_eq : _",
            "}",
            "",
            "RecTree(a) := [Leaf(a), Node(RecTree(a), RecTree(a))].{",
            "\tis_eq : _",
            "}",
            "",
        ]
    )

    if use_rec_pipe:
        lines.extend(
            [
                "RecPipe := [Done, Step(I64 -> I64, RecPipe)].{}",
                "",
            ]
        )

    if use_rec_auto:
        lines.extend(
            [
                "RecAuto := [Stop(I64), Next(I64 -> RecAuto)].{}",
                "",
            ]
        )

    for d in decls:
        if d.annotation is not None:
            lines.append(f"{d.name} : {d.annotation}")
        lines.append(f"{d.name} = {emit_expr(d.expr, 0)}")
        lines.append("")

    for r in roots:
        val_expr = emit_expr(r.expr, 1)
        if isinstance(r.ty, TInt):
            fmt = f'"{r.label}=${{I64.to_str(res)}}"'
        elif isinstance(r.ty, TStr):
            fmt = f'"{r.label}=${{res}}"'
        elif isinstance(r.ty, TBool):
            fmt = f'"{r.label}=${{if res {{ "T" }} else {{ "F" }}}}"'
        else:
            raise TypeError(f"unsupported root type {r.ty!r}")
        lines.extend(
            [
                "expect {",
                f"\tres = {val_expr}",
                f"\tdbg {fmt}",
                "\tBool.True",
                "}",
                "",
            ]
        )

    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Compositional Generator
# ---------------------------------------------------------------------------


STR_POOL = ("a", "b", "c", "d", "k", "m", "p", "q")


class Composer:
    """Randomly composes small typed declarations and expressions from a seed."""

    def __init__(self, seed: int, module_name: str | None = None) -> None:
        self.seed = seed
        self.rng = random.Random(seed)
        self.module_name = module_name or f"GenSeed{seed}"
        self._id = 0
        self.decls: list[TopDecl] = []
        self.use_rec_pipe = self.rng.random() < 0.85
        self.use_rec_auto = self.rng.random() < 0.75

        # Track available polymorphic helpers by role so expression composition
        # combines them freely.
        self.poly_id_names: list[str] = []
        self.poly_pair_consts: list[str] = []
        self.lift_unary_names: list[str] = []
        self.lift_wrap_names: list[str] = []
        self.lift_branch_names: list[str] = []
        self.lift_rec_names: list[str] = []
        self.curried_comp_names: list[str] = []
        self.curried_twice_names: list[str] = []
        self.curried_select_names: list[str] = []
        self.where_eq_names: list[str] = []
        self.where_matcher_names: list[str] = []
        self.where_show_ops_names: list[str] = []
        self.where_wrap_show_names: list[str] = []
        self.wildcard_describe_names: list[str] = []
        self.closure_describer_names: list[str] = []

    def fresh(self, prefix: str = "v") -> str:
        self._id += 1
        return f"{prefix}{self._id}"

    def maybe_anno(self, anno: str, prob: float = 0.55) -> str | None:
        return anno if self.rng.random() < prob else None

    def _add(self, name: str, annotation: str | None, expr: Expr, is_recursive: bool = False) -> str:
        self.decls.append(TopDecl(name, annotation, expr, is_recursive))
        return name

    # -- Layer 1: Polymorphic constants & wildcard nominal helpers ----------

    def build_layer1(self) -> None:
        # Wildcard nominal helper(s): Wrap(_) -> Str
        p = self.fresh("_w")
        tag_s = self.rng.choice(("w0", "wr", "tag", "ok"))
        self._add(
            "describe_wrap",
            "Wrap(_) -> Str",
            Lambda((p,), StrLit(tag_s)),
        )
        self.wildcard_describe_names.append("describe_wrap")

        if self.rng.random() < 0.7:
            pw = self.fresh("_w")
            ps = self.fresh("s")
            self._add(
                "describe_wrap_with",
                self.maybe_anno("Wrap(_), Str -> Str", 0.7),
                Lambda((pw, ps), StrJoin(":", StrLit("ww"), Var(ps))),
            )

        # Polymorphic top-level identity & constant combinators
        x = self.fresh("x")
        c_id = self._add("c_id", self.maybe_anno("a -> a", 0.5), Lambda((x,), Var(x)))
        self.poly_id_names.append(c_id)

        x1, y1 = self.fresh("x"), self.fresh("_y")
        self._add(
            "c_const",
            self.maybe_anno("a -> (b -> a)", 0.5),
            Lambda((x1,), Lambda((y1,), Var(x1))),
        )

        # Dependent polymorphic constant reading c_id and c_const
        x2 = self.fresh("x")
        c_id2 = self._add(
            "c_id2",
            self.maybe_anno("a -> a", 0.4),
            Lambda(
                (x2,),
                Call(Call(Var("c_const"), (Call(Var("c_id"), (Var(x2),)),)), (Var(x2),)),
            ),
        )
        self.poly_id_names.append(c_id2)

        # Polymorphic record-of-closures constants
        xa, xb = self.fresh("x"), self.fresh("x")
        c_pair = self._add(
            "c_pair_id",
            self.maybe_anno("{ f : a -> a, g : a -> a }", 0.5),
            Record((("f", Lambda((xa,), Var(xa))), ("g", Lambda((xb,), Call(Var(c_id), (Var(xb),)))))),
        )
        self.poly_pair_consts.append(c_pair)

        # Polymorphic recursive tree helpers
        t = self.fresh("t")
        lf = self.fresh("_lf")
        lt = self.fresh("lt")
        rt = self.fresh("rt")
        self._add(
            "tree_size",
            "RecTree(a) -> I64",
            Lambda(
                (t,),
                MatchRecTree(
                    Var(t),
                    lf,
                    IntLit(1),
                    lt,
                    rt,
                    BinOp("+", Call(Var("tree_size"), (Var(lt),)), Call(Var("tree_size"), (Var(rt),))),
                ),
            ),
            is_recursive=True,
        )

        fn_p = self.fresh("fn")
        tm = self.fresh("t")
        lv = self.fresh("lv")
        lt2 = self.fresh("lt")
        rt2 = self.fresh("rt")
        self._add(
            "tree_map",
            self.maybe_anno("RecTree(a), (a -> b) -> RecTree(b)", 0.7),
            Lambda(
                (tm, fn_p),
                MatchRecTree(
                    Var(tm),
                    lv,
                    NominalCtor("RecTree", "Leaf", (Call(Var(fn_p), (Var(lv),)),)),
                    lt2,
                    rt2,
                    NominalCtor(
                        "RecTree",
                        "Node",
                        (
                            Call(Var("tree_map"), (Var(lt2), Var(fn_p))),
                            Call(Var("tree_map"), (Var(rt2), Var(fn_p))),
                        ),
                    ),
                ),
            ),
            is_recursive=True,
        )

        # Recursive nominal holding functions: RecPipe and RecAuto interpreters
        if self.use_rec_pipe:
            pp = self.fresh("pipe")
            acc = self.fresh("acc")
            pf = self.fresh("pf")
            pr = self.fresh("pr")
            self._add(
                "run_pipe",
                "RecPipe, I64 -> I64",
                Lambda(
                    (pp, acc),
                    MatchRecPipe(
                        Var(pp),
                        Var(acc),
                        pf,
                        pr,
                        Call(Var("run_pipe"), (Var(pr), Call(Var(pf), (Var(acc),)))),
                    ),
                ),
                is_recursive=True,
            )

        if self.use_rec_auto:
            ra = self.fresh("auto")
            st = self.fresh("st")
            sv = self.fresh("sv")
            nf = self.fresh("nf")
            self._add(
                "run_auto",
                "RecAuto, I64 -> I64",
                Lambda(
                    (ra, st),
                    MatchRecAuto(
                        Var(ra),
                        sv,
                        BinOp("+", Var(sv), Var(st)),
                        nf,
                        Call(Var("run_auto"), (Call(Var(nf), (Var(st),)), BinOp("+", Var(st), IntLit(1)))),
                    ),
                ),
                is_recursive=True,
            )

    # -- Layer 2: Polymorphic lifts, curried combinators, where-helpers -----

    def build_layer2(self) -> None:
        # 2a. Record-of-closures lifts (randomly 2-3 distinct unary lifts)
        lift_kinds = self.rng.sample(["compose_fg", "double_f", "swap_wrap", "via_const"], k=3)
        for idx, kind in enumerate(lift_kinds):
            name = f"lift_u{idx}"
            ops = self.fresh("ops")
            x1 = self.fresh("x")
            x2 = self.fresh("x")
            if kind == "compose_fg":
                f_body = Call(FieldAccess(Var(ops), "f"), (Call(FieldAccess(Var(ops), "g"), (Var(x1),)),))
                g_body = Call(FieldAccess(Var(ops), "g"), (Call(FieldAccess(Var(ops), "f"), (Var(x2),)),))
            elif kind == "double_f":
                f_body = Call(FieldAccess(Var(ops), "f"), (Call(FieldAccess(Var(ops), "f"), (Var(x1),)),))
                g_body = Call(FieldAccess(Var(ops), "g"), (Var(x2),))
            elif kind == "swap_wrap":
                f_body = Call(FieldAccess(Var(ops), "g"), (Var(x1),))
                g_body = Call(FieldAccess(Var(ops), "f"), (Var(x2),))
            else:
                id_fn = self.rng.choice(self.poly_id_names)
                f_body = Call(Call(Var(id_fn), (FieldAccess(Var(ops), "f"),)), (Var(x1),))
                g_body = Call(FieldAccess(Var(ops), "g"), (Call(Var(id_fn), (Var(x2),)),))
            self._add(
                name,
                self.maybe_anno("{ f : a -> a, g : a -> a } -> { f : a -> a, g : a -> a }", 0.5),
                Lambda(
                    (ops,),
                    Record((("f", Lambda((x1,), f_body)), ("g", Lambda((x2,), g_body)))),
                ),
            )
            self.lift_unary_names.append(name)

        # Wrapper lift: takes (a -> a) and { f, g }
        h = self.fresh("h")
        ops = self.fresh("ops")
        x1, x2 = self.fresh("x"), self.fresh("x")
        self._add(
            "lift_wrap",
            self.maybe_anno("(a -> a), { f : a -> a, g : a -> a } -> { f : a -> a, g : a -> a }", 0.55),
            Lambda(
                (h, ops),
                Record(
                    (
                        ("f", Lambda((x1,), Call(Var(h), (Call(FieldAccess(Var(ops), "f"), (Var(x1),)),)))),
                        ("g", Lambda((x2,), Call(FieldAccess(Var(ops), "g"), (Call(Var(h), (Var(x2),)),)))),
                    )
                ),
            ),
        )
        self.lift_wrap_names.append("lift_wrap")

        # Branching lift (forces multi-member finite lambda sets)
        flg = self.fresh("flg")
        p1, p2 = self.fresh("p1"), self.fresh("p2")
        xa, xb, xc, xd = self.fresh("x"), self.fresh("x"), self.fresh("x"), self.fresh("x")
        self._add(
            "lift_branch",
            self.maybe_anno(
                "Bool, { f : a -> a, g : a -> a }, { f : a -> a, g : a -> a } -> { f : a -> a, g : a -> a }",
                0.55,
            ),
            Lambda(
                (flg, p1, p2),
                If(
                    Var(flg),
                    Record(
                        (
                            ("f", Lambda((xa,), Call(FieldAccess(Var(p1), "f"), (Var(xa),)))),
                            ("g", Lambda((xb,), Call(FieldAccess(Var(p2), "g"), (Var(xb),)))),
                        )
                    ),
                    Record(
                        (
                            ("f", Lambda((xc,), Call(FieldAccess(Var(p2), "f"), (Var(xc),)))),
                            ("g", Lambda((xd,), Call(FieldAccess(Var(p1), "g"), (Var(xd),)))),
                        )
                    ),
                ),
            ),
        )
        self.lift_branch_names.append("lift_branch")

        # Bounded recursive polymorphic lift rebuilding a record of closures!
        rn = self.fresh("n")
        rops = self.fresh("ops")
        rx1, rx2 = self.fresh("x"), self.fresh("x")
        rec_rebuild = self.rng.choice(["both", "fg_keep"])
        if rec_rebuild == "both":
            rf = Lambda((rx1,), Call(FieldAccess(Var(rops), "f"), (Call(FieldAccess(Var(rops), "g"), (Var(rx1),)),)))
            rg = Lambda((rx2,), Call(FieldAccess(Var(rops), "g"), (Var(rx2),)))
        else:
            rf = Lambda((rx1,), Call(FieldAccess(Var(rops), "g"), (Call(FieldAccess(Var(rops), "f"), (Var(rx1),)),)))
            rg = Lambda((rx2,), Call(FieldAccess(Var(rops), "f"), (Var(rx2),)))
        self._add(
            "lift_rec",
            "I64, { f : a -> a, g : a -> a } -> { f : a -> a, g : a -> a }",
            Lambda(
                (rn, rops),
                If(
                    BinOp("<=", Var(rn), IntLit(0)),
                    Var(rops),
                    Call(
                        Var("lift_rec"),
                        (BinOp("-", Var(rn), IntLit(1)), Record((("f", rf), ("g", rg)))),
                    ),
                ),
            ),
            is_recursive=True,
        )
        self.lift_rec_names.append("lift_rec")

        # Dependent polymorphic constant rebuilt via a lift!
        lift_for_const = self.rng.choice(self.lift_unary_names)
        self._add(
            "c_pair_lifted",
            self.maybe_anno("{ f : a -> a, g : a -> a }", 0.45),
            Call(Var(lift_for_const), (Var("c_pair_id"),)),
        )
        self.poly_pair_consts.append("c_pair_lifted")

        # 2b. Curried higher-order combinators
        f, g, x = self.fresh("f"), self.fresh("g"), self.fresh("x")
        self._add(
            "cur_comp",
            self.maybe_anno("(b -> c) -> ((a -> b) -> (a -> c))", 0.5),
            Lambda((f,), Lambda((g,), Lambda((x,), Call(Var(f), (Call(Var(g), (Var(x),)),))))),
        )
        self.curried_comp_names.append("cur_comp")

        f2, x2 = self.fresh("f"), self.fresh("x")
        self._add(
            "cur_twice",
            self.maybe_anno("(a -> a) -> (a -> a)", 0.5),
            Lambda((f2,), Lambda((x2,), Call(Var(f2), (Call(Var(f2), (Var(x2),)),)))),
        )
        self.curried_twice_names.append("cur_twice")

        b3, f3, g3, x3 = self.fresh("b"), self.fresh("f"), self.fresh("g"), self.fresh("x")
        self._add(
            "cur_select",
            self.maybe_anno("Bool -> ((a -> b) -> ((a -> b) -> (a -> b)))", 0.5),
            Lambda(
                (b3,),
                Lambda(
                    (f3,),
                    Lambda(
                        (g3,),
                        Lambda(
                            (x3,),
                            If(Var(b3), Call(Var(f3), (Var(x3),)), Call(Var(g3), (Var(x3),))),
                        ),
                    ),
                ),
            ),
        )
        self.curried_select_names.append("cur_select")

        # Composed curried combinator (higher-order curried chain!)
        fc, gc = self.fresh("f"), self.fresh("g")
        self._add(
            "cur_chain",
            self.maybe_anno("(a -> a) -> ((a -> a) -> (a -> a))", 0.4),
            Lambda(
                (fc,),
                Lambda(
                    (gc,),
                    Call(Call(Var("cur_comp"), (Call(Var("cur_twice"), (Var(fc),)),)), (Var(gc),)),
                ),
            ),
        )
        self.curried_comp_names.append("cur_chain")

        # 2c. where-constrained helpers reading polymorphic constants & building closures
        a1, a2 = self.fresh("a"), self.fresh("b")
        pair_c = self.rng.choice(self.poly_pair_consts)
        id_c = self.rng.choice(self.poly_id_names)
        self._add(
            "eq_via_poly",
            "a, a -> Bool where [a.is_eq : a, a -> Bool]",
            Lambda(
                (a1, a2),
                BinOp(
                    "==",
                    Call(FieldAccess(Var(pair_c), "f"), (Var(a1),)),
                    Call(Var(id_c), (Var(a2),)),
                ),
            ),
        )
        self.where_eq_names.append("eq_via_poly")

        tgt, cand = self.fresh("tgt"), self.fresh("cand")
        pair_c2 = self.rng.choice(self.poly_pair_consts)
        self._add(
            "mk_eq_matcher",
            "a -> (a -> Bool) where [a.is_eq : a, a -> Bool]",
            Lambda(
                (tgt,),
                Lambda(
                    (cand,),
                    BinOp(
                        "==",
                        Call(FieldAccess(Var(pair_c2), "g"), (Var(cand),)),
                        Call(Var("c_id"), (Var(tgt),)),
                    ),
                ),
            ),
        )
        self.where_matcher_names.append("mk_eq_matcher")

        sx, sops = self.fresh("x"), self.fresh("ops")
        self._add(
            "show_with_ops",
            "a, { f : a -> a, g : a -> a } -> Str where [a.to_str : a -> Str]",
            Lambda(
                (sx, sops),
                ToStrMethod(
                    Call(
                        FieldAccess(Var(sops), "f"),
                        (Call(FieldAccess(Var(sops), "g"), (Call(Var("c_id"), (Var(sx),)),)),),
                    )
                ),
            ),
        )
        self.where_show_ops_names.append("show_with_ops")

        wx, wf = self.fresh("x"), self.fresh("f")
        self._add(
            "wrap_show_with",
            "a, (a -> a) -> Str where [a.to_str : a -> Str]",
            Lambda(
                (wx, wf),
                WrapShow(NominalCtor("Wrap", "Wrap", (Call(Var(wf), (Call(Var("c_id2"), (Var(wx),)),)),))),
            ),
        )
        self.where_wrap_show_names.append("wrap_show_with")

        # 2d. Closure capturing nominal/polymorphic value and calling wildcard Wrap(_) -> Str
        cap_x = self.fresh("cx")
        w_local = self.fresh("wloc")
        w_arg = self.fresh("warg")
        self._add(
            "mk_wrap_describer",
            "a -> (Wrap(b) -> Str) where [a.to_str : a -> Str]",
            Lambda(
                (cap_x,),
                Let(
                    w_local,
                    NominalCtor("Wrap", "Wrap", (Call(Var("c_id"), (Var(cap_x),)),)),
                    Lambda(
                        (w_arg,),
                        StrJoin(
                            ":",
                            Call(Var("describe_wrap"), (Var(w_arg),)),
                            WrapShow(Var(w_local)),
                        ),
                    ),
                ),
            ),
        )
        self.closure_describer_names.append("mk_wrap_describer")

    # -- Layer 3: Type-directed recursive expression composer ---------------

    def _env_of_type(self, env: dict[str, Ty], ty: Ty) -> list[str]:
        return [k for k, t in env.items() if t == ty]

    def gen_expr(self, ty: Ty, env: dict[str, Ty], depth: int) -> Expr:
        # Base case or random leaf
        if depth <= 0:
            return self._gen_leaf(ty, env)

        # Occasionally introduce a local let binding that feeds into the body
        if self.rng.random() < 0.22 and depth >= 1:
            let_ty = self.rng.choice([INT, STR, BOOL, TWrap(INT), TFn(INT, INT)])
            vname = self.fresh("letv")
            val_e = self.gen_expr(let_ty, env, depth - 1)
            nenv = dict(env)
            nenv[vname] = let_ty
            body_e = self.gen_expr(ty, nenv, depth - 1)
            # Ensure vname is actually used in body_e to avoid unused-var warnings
            refs: set[str] = set()
            _referenced_vars(body_e, refs)
            if vname in refs:
                return Let(vname, val_e, body_e)
            return body_e

        if isinstance(ty, TInt):
            return self._gen_int(env, depth)
        if isinstance(ty, TStr):
            return self._gen_str(env, depth)
        if isinstance(ty, TBool):
            return self._gen_bool(env, depth)
        if isinstance(ty, TFn):
            return self._gen_fn(ty, env, depth)
        if isinstance(ty, TPairOps):
            return self._gen_pair_ops(ty, env, depth)
        if isinstance(ty, TWrap):
            return self._gen_wrap(ty, env, depth)
        if isinstance(ty, TRecTree):
            return self._gen_rec_tree(ty, env, depth)
        if isinstance(ty, TRecPipe):
            return self._gen_rec_pipe(env, depth)
        if isinstance(ty, TRecAuto):
            return self._gen_rec_auto(env, depth)
        raise TypeError(f"cannot generate {ty!r}")

    def _gen_leaf(self, ty: Ty, env: dict[str, Ty]) -> Expr:
        avail = self._env_of_type(env, ty)
        if avail and self.rng.random() < 0.65:
            return Var(self.rng.choice(avail))

        if isinstance(ty, TInt):
            return IntLit(self.rng.randint(-5, 9))
        if isinstance(ty, TStr):
            return StrLit(self.rng.choice(STR_POOL))
        if isinstance(ty, TBool):
            return BoolLit(self.rng.choice((True, False)))
        if isinstance(ty, TFn):
            return self._gen_fn_leaf(ty, env)
        if isinstance(ty, TPairOps):
            if self.rng.random() < 0.35:
                return Var(self.rng.choice(self.poly_pair_consts))
            return Record(
                (
                    ("f", self._gen_fn_leaf(TFn(ty.elem, ty.elem), env)),
                    ("g", self._gen_fn_leaf(TFn(ty.elem, ty.elem), env)),
                )
            )
        if isinstance(ty, TWrap):
            return NominalCtor("Wrap", "Wrap", (self._gen_leaf(ty.elem, env),))
        if isinstance(ty, TRecTree):
            return NominalCtor("RecTree", "Leaf", (self._gen_leaf(ty.elem, env),))
        if isinstance(ty, TRecPipe):
            return NominalCtor("RecPipe", "Done", ())
        if isinstance(ty, TRecAuto):
            return NominalCtor("RecAuto", "Stop", (IntLit(self.rng.randint(1, 5)),))
        raise TypeError(f"cannot generate leaf for {ty!r}")

    def _gen_fn_leaf(self, ty: TFn, env: dict[str, Ty]) -> Expr:
        # Build a small closure possibly capturing an env variable of compatible type
        if ty.param == ty.ret and self.rng.random() < 0.2:
            return Var(self.rng.choice(self.poly_id_names))

        p = self.fresh("x")
        if isinstance(ty.param, TInt) and isinstance(ty.ret, TInt):
            int_vars = self._env_of_type(env, INT)
            choice = self.rng.choice(["add_k", "sub_k", "cond", "cap"])
            if choice == "cap" and int_vars:
                cv = self.rng.choice(int_vars)
                return Lambda((p,), BinOp("+", Var(p), Var(cv)))
            if choice == "cond":
                k = self.rng.randint(0, 4)
                a = self.rng.randint(1, 3)
                b = self.rng.randint(-2, 2)
                return Lambda(
                    (p,),
                    If(BinOp("<=", Var(p), IntLit(k)), BinOp("+", Var(p), IntLit(a)), BinOp("+", Var(p), IntLit(b))),
                )
            if choice == "sub_k":
                return Lambda((p,), BinOp("-", Var(p), IntLit(self.rng.randint(1, 4))))
            return Lambda((p,), BinOp("+", Var(p), IntLit(self.rng.randint(1, 5))))

        if isinstance(ty.param, TStr) and isinstance(ty.ret, TStr):
            # Bounded-length string transitions so iterated composition never blows up memory
            s1, s2, s3 = self.rng.sample(STR_POOL, k=3)
            return Lambda(
                (p,),
                If(BinOp("==", Var(p), StrLit(s1)), StrLit(s2), StrLit(s3)),
            )

        if isinstance(ty.param, TBool) and isinstance(ty.ret, TBool):
            return Lambda((p,), If(Var(p), BoolLit(False), BoolLit(True)))

        if isinstance(ty.param, TWrap) and isinstance(ty.ret, TWrap) and ty.param == ty.ret:
            inner_fn = self._gen_fn_leaf(TFn(ty.param.elem, ty.param.elem), env)
            return Lambda((p,), NominalCtor("Wrap", "Wrap", (Call(inner_fn, (WrapUnwrap(Var(p)),)),)))

        if isinstance(ty.param, TInt) and isinstance(ty.ret, TRecAuto):
            k = self.rng.randint(1, 5)
            return Lambda((p,), NominalCtor("RecAuto", "Stop", (BinOp("+", Var(p), IntLit(k)),)))

        # Generic fallback: use a fresh param and construct a leaf of ret
        nenv = dict(env)
        nenv[p] = ty.param
        body = self._gen_leaf(ty.ret, nenv)
        refs: set[str] = set()
        _referenced_vars(body, refs)
        if p not in refs:
            p = f"_{p}"
        return Lambda((p,), body)

    def _gen_fn(self, ty: TFn, env: dict[str, Ty], depth: int) -> Expr:
        # Compose higher-order functions: curried chains, record-of-closures projection,
        # branching between closures, or direct closure literals.
        choices = ["direct_lambda", "branch_fn"]
        if ty.param == ty.ret:
            choices.extend(["cur_comp", "cur_twice", "cur_select", "from_pair_ops", "via_poly_id"])
        pick = self.rng.choice(choices)

        if pick == "cur_comp":
            comp_name = self.rng.choice(self.curried_comp_names)
            f1 = self.gen_expr(ty, env, depth - 1)
            f2 = self.gen_expr(ty, env, depth - 1)
            return Call(Call(Var(comp_name), (f1,)), (f2,))

        if pick == "cur_twice":
            tw = self.rng.choice(self.curried_twice_names)
            f1 = self.gen_expr(ty, env, depth - 1)
            return Call(Var(tw), (f1,))

        if pick == "cur_select":
            sel = self.rng.choice(self.curried_select_names)
            cond = self.gen_expr(BOOL, env, max(0, depth - 2))
            f1 = self.gen_expr(ty, env, depth - 1)
            f2 = self.gen_expr(ty, env, depth - 1)
            return Call(Call(Call(Var(sel), (cond,)), (f1,)), (f2,))

        if pick == "from_pair_ops":
            ops = self.gen_expr(TPairOps(ty.param), env, depth - 1)
            fld = self.rng.choice(("f", "g"))
            return FieldAccess(ops, fld)

        if pick == "via_poly_id":
            id_fn = self.rng.choice(self.poly_id_names)
            inner = self.gen_expr(ty, env, depth - 1)
            return Call(Var(id_fn), (inner,))

        if pick == "branch_fn":
            cond = self.gen_expr(BOOL, env, max(0, depth - 2))
            f1 = self.gen_expr(ty, env, depth - 1)
            f2 = self.gen_expr(ty, env, depth - 1)
            return If(cond, f1, f2)

        return self._gen_fn_leaf(ty, env)

    def _gen_pair_ops(self, ty: TPairOps, env: dict[str, Ty], depth: int) -> Expr:
        pick = self.rng.choice(["lift_u", "lift_wrap", "lift_branch", "lift_rec", "poly_const", "record_lit"])
        if pick == "lift_u":
            lname = self.rng.choice(self.lift_unary_names)
            inner = self.gen_expr(ty, env, depth - 1)
            return Call(Var(lname), (inner,))
        if pick == "lift_wrap":
            wname = self.rng.choice(self.lift_wrap_names)
            h = self.gen_expr(TFn(ty.elem, ty.elem), env, max(0, depth - 1))
            inner = self.gen_expr(ty, env, depth - 1)
            return Call(Var(wname), (h, inner))
        if pick == "lift_branch":
            bname = self.rng.choice(self.lift_branch_names)
            cond = self.gen_expr(BOOL, env, max(0, depth - 2))
            p1 = self.gen_expr(ty, env, depth - 1)
            p2 = self.gen_expr(ty, env, depth - 1)
            return Call(Var(bname), (cond, p1, p2))
        if pick == "lift_rec":
            rname = self.rng.choice(self.lift_rec_names)
            steps = self.rng.randint(0, 2)
            inner = self.gen_expr(ty, env, depth - 1)
            return Call(Var(rname), (IntLit(steps), inner))
        if pick == "poly_const":
            return Var(self.rng.choice(self.poly_pair_consts))
        return Record(
            (
                ("f", self.gen_expr(TFn(ty.elem, ty.elem), env, depth - 1)),
                ("g", self.gen_expr(TFn(ty.elem, ty.elem), env, depth - 1)),
            )
        )

    def _gen_int(self, env: dict[str, Ty], depth: int) -> Expr:
        choices = [
            "apply_fn",
            "apply_pair_ops",
            "arith",
            "branch",
            "unwrap_int",
            "tree_size",
            "poly_id",
        ]
        if self.use_rec_pipe:
            choices.append("run_pipe")
        if self.use_rec_auto:
            choices.append("run_auto")
        pick = self.rng.choice(choices)

        if pick == "apply_fn":
            fn = self.gen_expr(TFn(INT, INT), env, depth - 1)
            arg = self.gen_expr(INT, env, depth - 1)
            return Call(fn, (arg,))
        if pick == "apply_pair_ops":
            ops = self.gen_expr(TPairOps(INT), env, depth - 1)
            fld = self.rng.choice(("f", "g"))
            arg = self.gen_expr(INT, env, depth - 1)
            return Call(FieldAccess(ops, fld), (arg,))
        if pick == "arith":
            op = self.rng.choice(("+", "-"))
            return BinOp(op, self.gen_expr(INT, env, depth - 1), self.gen_expr(INT, env, depth - 1))
        if pick == "branch":
            return If(
                self.gen_expr(BOOL, env, max(0, depth - 1)),
                self.gen_expr(INT, env, depth - 1),
                self.gen_expr(INT, env, depth - 1),
            )
        if pick == "unwrap_int":
            return WrapUnwrap(self.gen_expr(TWrap(INT), env, depth - 1))
        if pick == "tree_size":
            elem_ty = self.rng.choice([INT, STR, TWrap(INT)])
            t = self.gen_expr(TRecTree(elem_ty), env, depth - 1)
            if self.rng.random() < 0.5 and elem_ty == INT:
                f = self.gen_expr(TFn(INT, INT), env, max(0, depth - 2))
                t = Call(Var("tree_map"), (t, f))
            return Call(Var("tree_size"), (t,))
        if pick == "run_pipe":
            pipe = self.gen_expr(REC_PIPE, env, depth - 1)
            seed_v = self.gen_expr(INT, env, max(0, depth - 2))
            return Call(Var("run_pipe"), (pipe, seed_v))
        if pick == "run_auto":
            auto = self.gen_expr(REC_AUTO, env, depth - 1)
            seed_v = self.gen_expr(INT, env, max(0, depth - 2))
            return Call(Var("run_auto"), (auto, seed_v))
        return Call(Var(self.rng.choice(self.poly_id_names)), (self.gen_expr(INT, env, depth - 1),))

    def _gen_str(self, env: dict[str, Ty], depth: int) -> Expr:
        choices = [
            "apply_fn",
            "apply_pair_ops",
            "show_with_ops",
            "wrap_show_with",
            "closure_describer",
            "wrap_show",
            "branch",
        ]
        pick = self.rng.choice(choices)
        if pick == "apply_fn":
            fn = self.gen_expr(TFn(STR, STR), env, depth - 1)
            arg = self.gen_expr(STR, env, depth - 1)
            return Call(fn, (arg,))
        if pick == "apply_pair_ops":
            ops = self.gen_expr(TPairOps(STR), env, depth - 1)
            fld = self.rng.choice(("f", "g"))
            arg = self.gen_expr(STR, env, depth - 1)
            return Call(FieldAccess(ops, fld), (arg,))
        if pick == "show_with_ops":
            fn_name = self.rng.choice(self.where_show_ops_names)
            elem_ty = self.rng.choice([INT, STR])
            x = self.gen_expr(elem_ty, env, depth - 1)
            ops = self.gen_expr(TPairOps(elem_ty), env, depth - 1)
            return Call(Var(fn_name), (x, ops))
        if pick == "wrap_show_with":
            fn_name = self.rng.choice(self.where_wrap_show_names)
            elem_ty = self.rng.choice([INT, STR])
            x = self.gen_expr(elem_ty, env, depth - 1)
            f = self.gen_expr(TFn(elem_ty, elem_ty), env, depth - 1)
            return Call(Var(fn_name), (x, f))
        if pick == "closure_describer":
            desc_mk = self.rng.choice(self.closure_describer_names)
            cap_ty = self.rng.choice([INT, STR])
            arg_ty = self.rng.choice([INT, STR, BOOL])
            cap_v = self.gen_expr(cap_ty, env, max(0, depth - 1))
            w_arg = self.gen_expr(TWrap(arg_ty), env, max(0, depth - 1))
            return Call(Call(Var(desc_mk), (cap_v,)), (w_arg,))
        if pick == "wrap_show":
            elem_ty = self.rng.choice([INT, STR])
            return WrapShow(self.gen_expr(TWrap(elem_ty), env, depth - 1))
        return If(
            self.gen_expr(BOOL, env, max(0, depth - 1)),
            self.gen_expr(STR, env, depth - 1),
            self.gen_expr(STR, env, depth - 1),
        )

    def _gen_bool(self, env: dict[str, Ty], depth: int) -> Expr:
        pick = self.rng.choice(
            [
                "rec_tree_eq",
                "where_eq",
                "where_matcher",
                "wrap_eq",
                "int_cmp",
                "and_bool",
            ]
        )
        if pick == "rec_tree_eq":
            elem_ty = self.rng.choice([INT, STR, TWrap(INT)])
            t1 = self.gen_expr(TRecTree(elem_ty), env, depth - 1)
            if self.rng.random() < 0.5:
                # Compare a tree with itself (or a mapped copy) to get both True and False cases
                v = self.fresh("tr")
                return Let(v, t1, BinOp("==", Var(v), Var(v)))
            t2 = self.gen_expr(TRecTree(elem_ty), env, depth - 1)
            return BinOp("==", t1, t2)
        if pick == "where_eq":
            eq_fn = self.rng.choice(self.where_eq_names)
            elem_ty = self.rng.choice([INT, STR, TWrap(INT), TRecTree(INT)])
            a = self.gen_expr(elem_ty, env, depth - 1)
            b = self.gen_expr(elem_ty, env, depth - 1)
            return Call(Var(eq_fn), (a, b))
        if pick == "where_matcher":
            mk = self.rng.choice(self.where_matcher_names)
            elem_ty = self.rng.choice([INT, STR, TWrap(INT), TRecTree(INT)])
            a = self.gen_expr(elem_ty, env, depth - 1)
            if self.rng.random() < 0.5:
                v = self.fresh("mv")
                return Let(v, a, Call(Call(Var(mk), (Var(v),)), (Var(v),)))
            b = self.gen_expr(elem_ty, env, depth - 1)
            return Call(Call(Var(mk), (a,)), (b,))
        if pick == "wrap_eq":
            elem_ty = self.rng.choice([INT, STR])
            w1 = self.gen_expr(TWrap(elem_ty), env, depth - 1)
            w2 = self.gen_expr(TWrap(elem_ty), env, depth - 1)
            return BinOp("==", w1, w2)
        if pick == "int_cmp":
            op = self.rng.choice(("==", "<="))
            return BinOp(op, self.gen_expr(INT, env, depth - 1), self.gen_expr(INT, env, depth - 1))
        return BinOp("and", self.gen_expr(BOOL, env, depth - 1), self.gen_expr(BOOL, env, depth - 1))

    def _gen_wrap(self, ty: TWrap, env: dict[str, Ty], depth: int) -> Expr:
        if self.rng.random() < 0.35:
            return Call(Var(self.rng.choice(self.poly_id_names)), (self.gen_expr(ty, env, depth - 1),))
        return NominalCtor("Wrap", "Wrap", (self.gen_expr(ty.elem, env, depth - 1),))

    def _gen_rec_tree(self, ty: TRecTree, env: dict[str, Ty], depth: int) -> Expr:
        if depth <= 0 or self.rng.random() < 0.35:
            return NominalCtor("RecTree", "Leaf", (self.gen_expr(ty.elem, env, max(0, depth - 1)),))
        return NominalCtor(
            "RecTree",
            "Node",
            (
                self.gen_expr(ty, env, depth - 1),
                self.gen_expr(ty, env, depth - 1),
            ),
        )

    def _gen_rec_pipe(self, env: dict[str, Ty], depth: int) -> Expr:
        if depth <= 0 or self.rng.random() < 0.25:
            return NominalCtor("RecPipe", "Done", ())
        fn = self.gen_expr(TFn(INT, INT), env, max(0, depth - 1))
        rest = self.gen_expr(REC_PIPE, env, depth - 1)
        return NominalCtor("RecPipe", "Step", (fn, rest))

    def _gen_rec_auto(self, env: dict[str, Ty], depth: int) -> Expr:
        if depth <= 0 or self.rng.random() < 0.3:
            return NominalCtor("RecAuto", "Stop", (self.gen_expr(INT, env, 0),))
        p = self.fresh("st")
        nenv = dict(env)
        nenv[p] = INT
        next_auto = self.gen_expr(REC_AUTO, nenv, depth - 1)
        refs: set[str] = set()
        _referenced_vars(next_auto, refs)
        if p not in refs:
            # Make parameter live by wrapping a Stop or adding it in a branch
            next_auto = If(BinOp("<=", Var(p), IntLit(100)), next_auto, NominalCtor("RecAuto", "Stop", (Var(p),)))
        return NominalCtor("RecAuto", "Next", (Lambda((p,), next_auto),))

    # -- Build full program -------------------------------------------------

    def build(self) -> GeneratedProgram:
        self.build_layer1()
        self.build_layer2()

        # Compose 5 diverse roots covering Int, Str, and Bool (each depth 2..3)
        root_types: list[Ty] = [INT, STR, BOOL, INT, STR]
        self.rng.shuffle(root_types)
        roots: list[ExpectRoot] = []
        for idx, rty in enumerate(root_types):
            depth = self.rng.randint(2, 3)
            expr = self.gen_expr(rty, {}, depth)
            roots.append(ExpectRoot(f"r{idx}", rty, expr))

        # Prune unreferenced decls so `roc check` emits 0 unused warnings
        live_decls = prune_unused_decls(self.decls, roots)
        live_roots = tuple(roots)
        source = emit_program(
            self.module_name,
            self.use_rec_pipe,
            self.use_rec_auto,
            live_decls,
            live_roots,
        )
        expected = eval_program(live_decls, live_roots)
        return GeneratedProgram(
            seed=self.seed,
            module_name=self.module_name,
            use_rec_pipe=self.use_rec_pipe,
            use_rec_auto=self.use_rec_auto,
            decls=live_decls,
            roots=live_roots,
            source=source,
            expected_dbg=expected,
        )


def generate(seed: int, module_name: str | None = None) -> GeneratedProgram:
    """Deterministically generate a typed higher-order Roc program and its expected outputs."""
    return Composer(seed, module_name=module_name).build()


if __name__ == "__main__":
    import sys

    s = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    prog = generate(s)
    print(prog.source)
    print("# EXPECTED [dbg]:")
    for line in prog.expected_dbg:
        print(f"#   {line}")
