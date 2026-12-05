"""Compositional random AST generator for diagnostic-crash-fuzzer.

Generates single-module (`app.roc`) and two-module (`Helper.roc` + `app.roc`) Roc programs
by randomly composing small language building blocks across two regimes:

1. Structured compositional skeleton + surgical edge-case composition (~70% of seeds):
   Builds 1-module or 2-module programs from small composable declarations (record/union
   aliases, opaque `::` nominals, transparent `:=` nominals with optional derived/computed
   methods, recursive nominals, optional circular aliases), top-level constants, 0/1/2-arg
   unannotated and annotated functions (including `where`-constrained functions), dead
   helpers, `expect` blocks, and `main!`. At 1..4 compositional sites, composes edge-case
   and ill-typed AST blocks (`dbg`, unannotated destructuring, string interpolation,
   `Json.to_str`/`Json.parse`, polymorphic constants mixed with errors, `?` on non-`Try`,
   loop-captured `$var`s, `where` mismatches, cross-module opaque access) while keeping
   surrounding definitions unpoisoned so late compiler stages lower them.

2. Free compositional chaos (~30% of seeds):
   Recursively composes arbitrary expressions, statements, patterns, and signatures with
   high ill-typedness to stress multi-error recovery and cascading poisoning.

All AST nodes are structured dataclasses so `driver.py` can delta-reduce crashing programs
directly at the AST level.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import copy
import random
from typing import Any, Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# AST definitions
# ---------------------------------------------------------------------------


@dataclass
class TypeDecl:
    """A type alias (`:`), transparent nominal (`:=`), or opaque nominal (`::`)."""
    name: str
    kind: str  # ":", ":=", "::"
    params: List[str]
    body: str
    methods: List[TopDef] = field(default_factory=list)
    derived: List[str] = field(default_factory=list)


@dataclass
class TopDef:
    """A top-level (or type-associated) value/function definition."""
    name: str
    ann: Optional[str]
    where_clause: Optional[str]
    expr: Expr
    is_dead: bool = False


@dataclass
class Expect:
    """A top-level `expect <expr>`."""
    expr: Expr


@dataclass
class Pat:
    """A pattern for destructuring let-bindings, `match` arms, or `for` loops."""
    kind: str
    data: Any


@dataclass
class Stmt:
    """A statement inside a block or `for` body."""
    kind: str
    data: Any


@dataclass
class Expr:
    """A composable Roc expression node."""
    kind: str
    data: Any


@dataclass
class Module:
    """A single Roc module (either `app.roc` or `Helper.roc`)."""
    name: str
    is_type_module: bool
    type_module_header: str
    imports: List[str] = field(default_factory=list)
    type_decls: List[TypeDecl] = field(default_factory=list)
    defs: List[TopDef] = field(default_factory=list)
    expects: List[Expect] = field(default_factory=list)
    main_def: Optional[TopDef] = None


@dataclass
class Program:
    """A generated 1-module or 2-module Roc program."""
    seed: int
    app: Module
    helper: Optional[Module] = None

    def clone(self) -> "Program":
        return copy.deepcopy(self)

    def files(self) -> Dict[str, str]:
        out: Dict[str, str] = {}
        if self.helper is not None:
            out["Helper.roc"] = render_module(self.helper)
        out["app.roc"] = render_module(self.app)
        return out


# ---------------------------------------------------------------------------
# AST Rendering to Roc Source
# ---------------------------------------------------------------------------


def _ind(level: int) -> str:
    return "\t" * level


def render_pat(p: Pat) -> str:
    k, d = p.kind, p.data
    if k == "var":
        return d
    if k == "wild":
        return "_"
    if k == "lit":
        return d
    if k == "ok":
        return f"Ok({render_pat(d)})"
    if k == "err":
        return f"Err({render_pat(d)})"
    if k == "tag":
        tag, args = d
        if not args:
            return tag
        return f"{tag}({', '.join(render_pat(a) for a in args)})"
    if k == "opaque_ctor":
        qual, args = d
        if not args:
            return qual
        return f"{qual}({', '.join(render_pat(a) for a in args)})"
    if k == "rec":
        fields, rest = d
        parts = [
            f"{fn}: {render_pat(fp)}" if (fp.kind != "var" or fp.data != fn) else fn
            for fn, fp in fields
        ]
        if rest is not None:
            parts.append(f"..{rest}" if rest else "..")
        return "{ " + ", ".join(parts) + " }"
    if k == "tuple":
        return "(" + ", ".join(render_pat(a) for a in d) + ")"
    if k == "list_rest":
        head, tail = d
        if head is None and tail is None:
            return "[]"
        if head is None:
            return f"[.. as {tail}]"
        if tail is None:
            return f"[{render_pat(head)}]"
        return f"[{render_pat(head)}, .. as {tail}]"
    if k == "alt":
        left, right = d
        return f"{render_pat(left)} | {render_pat(right)}"
    raise ValueError(f"unknown pattern kind: {k}")


def _needs_parens(e: Expr) -> bool:
    return e.kind in ("lambda", "if", "match", "dbg", "binop", "try")


def _atom(e: Expr, level: int) -> str:
    s = render_expr(e, level)
    return f"({s})" if _needs_parens(e) else s


def render_stmt(st: Stmt, level: int) -> str:
    t = _ind(level)
    k, d = st.kind, st.data
    if k == "bind":
        name, expr = d
        return f"{t}{name} = {render_expr(expr, level)}"
    if k == "ann_bind":
        name, ann, expr = d
        return f"{t}{name} : {ann}\n{t}{name} = {render_expr(expr, level)}"
    if k == "destruct":
        pat, expr = d
        return f"{t}{render_pat(pat)} = {render_expr(expr, level)}"
    if k == "var_decl":
        name, expr = d
        return f"{t}var {name} = {render_expr(expr, level)}"
    if k == "var_assign":
        name, expr = d
        return f"{t}{name} = {render_expr(expr, level)}"
    if k == "dbg_stmt":
        return f"{t}dbg {render_expr(d, level)}"
    if k == "expect_stmt":
        return f"{t}expect {render_expr(d, level)}"
    if k == "discard":
        return f"{t}_ = {render_expr(d, level)}"
    if k == "for_loop":
        pat, iterable, body_stmts = d
        lines = [f"{t}for {render_pat(pat)} in {render_expr(iterable, level)} {{"]
        for bs in body_stmts:
            lines.append(render_stmt(bs, level + 1))
        if not body_stmts:
            lines.append(f"{_ind(level + 1)}_ = {{}}")
        lines.append(f"{t}}}")
        return "\n".join(lines)
    raise ValueError(f"unknown stmt kind: {k}")


def render_expr(e: Expr, level: int = 0) -> str:
    k, d = e.kind, e.data
    if k in ("lit", "var", "raw"):
        return d
    if k == "dbg":
        return f"dbg {_atom(d, level)}"
    if k == "interp":
        parts, tail = d
        chunks = []
        for pref, sub in parts:
            sub_s = render_expr(sub, level)
            if "\n" in sub_s:
                sub_s = f"({sub_s})"
            chunks.append(f"{pref}${{{sub_s}}}")
        chunks.append(tail)
        return '"' + "".join(chunks) + '"'
    if k == "json_to_str":
        fn_name, arg = d
        return f"Json.{fn_name}({render_expr(arg, level)})"
    if k == "json_parse":
        return f"Json.parse({render_expr(d, level)})"
    if k == "tuple":
        items = d
        if len(items) == 1:
            return f"({render_expr(items[0], level)}, {{}})"
        return "(" + ", ".join(render_expr(x, level) for x in items) + ")"
    if k == "record":
        fields = d
        if not fields:
            return "{}"
        return "{ " + ", ".join(f"{fn}: {render_expr(fv, level)}" for fn, fv in fields) + " }"
    if k == "record_update":
        base, fields = d
        if not fields:
            return render_expr(base, level)
        base_s = render_expr(base, level)
        if base.kind not in ("var", "field", "tuple_idx"):
            base_s = f"({base_s})"
        return "{ .." + base_s + ", " + ", ".join(f"{fn}: {render_expr(fv, level)}" for fn, fv in fields) + " }"
    if k == "list":
        return "[" + ", ".join(render_expr(x, level) for x in d) + "]"
    if k == "field":
        recv, fname = d
        return f"{_atom(recv, level)}.{fname}"
    if k == "tuple_idx":
        recv, idx = d
        return f"{_atom(recv, level)}.{idx}"
    if k == "tag":
        name, args = d
        if not args:
            return name
        return f"{name}({', '.join(render_expr(a, level) for a in args)})"
    if k == "rec_ctor":
        qual, fields = d
        return f"{qual}.{{ " + ", ".join(f"{fn}: {render_expr(fv, level)}" for fn, fv in fields) + " }"
    if k == "lambda":
        params, body = d
        return f"|{', '.join(params)}| {render_expr(body, level)}"
    if k == "call":
        callee, args = d
        return f"{_atom(callee, level)}({', '.join(render_expr(a, level) for a in args)})"
    if k == "method_call":
        recv, method, args = d
        return f"{_atom(recv, level)}.{method}({', '.join(render_expr(a, level) for a in args)})"
    if k == "try":
        return f"{_atom(d, level)}?"
    if k == "binop":
        op, lhs, rhs = d
        return f"{_atom(lhs, level)} {op} {_atom(rhs, level)}"
    if k == "if":
        cond, then_e, else_e = d
        t = _ind(level)
        t1 = _ind(level + 1)
        return (
            f"if {render_expr(cond, level)} {{\n"
            f"{t1}{render_expr(then_e, level + 1)}\n"
            f"{t}}} else {{\n"
            f"{t1}{render_expr(else_e, level + 1)}\n"
            f"{t}}}"
        )
    if k == "match":
        scrut, arms = d
        t = _ind(level)
        t1 = _ind(level + 1)
        lines = [f"match {render_expr(scrut, level)} {{"]
        for pat, guard, body in arms:
            g_s = f" if {render_expr(guard, level + 1)}" if guard is not None else ""
            lines.append(f"{t1}{render_pat(pat)}{g_s} => {render_expr(body, level + 1)}")
        lines.append(f"{t}}}")
        return "\n".join(lines)
    if k == "block":
        stmts, tail = d
        t = _ind(level)
        t1 = _ind(level + 1)
        lines = ["{"]
        for st in stmts:
            lines.append(render_stmt(st, level + 1))
        lines.append(f"{t1}{render_expr(tail, level + 1)}")
        lines.append(f"{t}}}")
        return "\n".join(lines)
    raise ValueError(f"unknown expr kind: {k}")


def render_top_def(td: TopDef, level: int = 0) -> str:
    t = _ind(level)
    lines: List[str] = []
    if td.ann is not None:
        sig = f"{t}{td.name} : {td.ann}"
        if td.where_clause:
            sig += f" {td.where_clause}"
        lines.append(sig)
    lines.append(f"{t}{td.name} = {render_expr(td.expr, level)}")
    return "\n".join(lines)


def render_type_decl(decl: TypeDecl, level: int = 0) -> str:
    t = _ind(level)
    params_s = f"({', '.join(decl.params)})" if decl.params else ""
    head = f"{t}{decl.name}{params_s} {decl.kind} {decl.body}"
    if not decl.methods and not decl.derived:
        return head
    lines = [head + ".{"]
    for drv in decl.derived:
        lines.append(f"{_ind(level + 1)}{drv}")
    if decl.derived and decl.methods:
        lines.append("")
    for m in decl.methods:
        lines.append(render_top_def(m, level + 1))
        lines.append("")
    if lines[-1] == "":
        lines.pop()
    lines.append(f"{t}}}")
    return "\n".join(lines)


def render_module(mod: Module) -> str:
    lines: List[str] = []
    for imp in mod.imports:
        lines.append(f"import {imp}")
    if mod.imports:
        lines.append("")

    if mod.is_type_module:
        lines.append(f"{mod.type_module_header}.{{")
        body_level = 1
    else:
        body_level = 0

    for td in mod.type_decls:
        lines.append(render_type_decl(td, body_level))
        lines.append("")

    for d in mod.defs:
        lines.append(render_top_def(d, body_level))
        lines.append("")

    for ex in mod.expects:
        lines.append(f"{_ind(body_level)}expect {render_expr(ex.expr, body_level)}")
        lines.append("")

    if mod.main_def is not None:
        lines.append(render_top_def(mod.main_def, body_level))
        lines.append("")

    if mod.is_type_module:
        if lines and lines[-1] == "":
            lines.pop()
        lines.append("}")
        lines.append("")

    return "\n".join(lines).rstrip() + "\n"


# ---------------------------------------------------------------------------
# Compositional Generator
# ---------------------------------------------------------------------------


BASE_TYPES = ["I64", "Str", "Bool", "U64", "F64"]
BAD_FIELD_NAMES = ["missing", "no_such", "ghost", "hidden"]
METHOD_NAMES = ["to_str", "score", "is_eq", "len", "step", "unwrap", "missing_m"]


class Generator:
    """Compositional random AST generator parameterized by seed."""

    def __init__(self, seed: int):
        self.seed = seed
        self.rng = random.Random(seed)
        self._fresh = 0
        # 70% structured compositional + surgical edge-case composition; 30% free chaos
        self.surgical = self.coin(0.70)
        self.chaos = self.rng.uniform(0.35, 0.72)

    def fresh(self, prefix: str = "v") -> str:
        self._fresh += 1
        return f"{prefix}{self._fresh}"

    def coin(self, p: float) -> bool:
        return self.rng.random() < p

    # --- Shared type declarations ------------------------------------------

    def gen_type_decls(self, mod_prefix: str, allow_cyclic: bool, allow_derived_fault: bool = False) -> Tuple[List[TypeDecl], dict]:
        decls: List[TypeDecl] = []
        meta: Dict[str, Any] = {
            "types": [],
            "opaque_tag": [],
            "opaque_rec": [],
            "transparent": [],
            "recursive": [],
            "fn_rec": [],
            "rec_alias": [],
            "union_alias": [],
        }

        all_kinds = [
            "rec_alias",
            "fn_rec_alias",
            "union_alias",
            "opaque_tag",
            "opaque_rec",
            "transparent_nom",
            "recursive_nom",
        ]
        chosen = self.rng.sample(all_kinds, k=self.rng.randint(2, 4))

        for idx, kind in enumerate(chosen):
            tname = f"{mod_prefix}T{idx}"
            if kind == "rec_alias":
                decls.append(TypeDecl(tname, ":", [], "{ a : I64, b : Str }"))
                meta["types"].append(tname)
                meta["rec_alias"].append(tname)
            elif kind == "fn_rec_alias":
                decls.append(TypeDecl(tname, ":", [], "{ f : (I64 -> I64), n : I64 }"))
                meta["types"].append(tname)
                meta["fn_rec"].append(tname)
            elif kind == "union_alias":
                decls.append(TypeDecl(tname, ":", [], "[A(I64), B(Str, Bool), C]"))
                meta["types"].append(tname)
                meta["union_alias"].append(tname)
            elif kind == "opaque_tag":
                ctor = f"Secret{idx}"
                mk = TopDef(
                    "make",
                    f"I64, Str -> {tname}",
                    None,
                    Expr("lambda", (["n", "s"], Expr("tag", (ctor, [Expr("var", "n"), Expr("var", "s")])))),
                )
                sc = TopDef(
                    "score",
                    f"{tname} -> I64",
                    None,
                    Expr("lambda", ([f"{ctor}(n, _)"], Expr("var", "n"))),
                )
                derived = []
                if self.coin(0.35):
                    derived.append("is_eq : _")
                if allow_derived_fault and self.coin(0.25):
                    derived.append(self.rng.choice(["encoder_for : _", "parser_for : _"]))
                decls.append(TypeDecl(tname, "::", [], f"[{ctor}(I64, Str)]", [mk, sc], derived))
                meta["types"].append(tname)
                meta["opaque_tag"].append((tname, ctor, 2))
            elif kind == "opaque_rec":
                mk = TopDef(
                    "make",
                    f"I64 -> {tname}",
                    None,
                    Expr("lambda", (["n"], Expr("rec_ctor", (tname, [("hidden", Expr("var", "n")), ("tag", Expr("lit", '"sec"'))])))),
                )
                sc = TopDef(
                    "score",
                    f"{tname} -> I64",
                    None,
                    Expr("lambda", (["r"], Expr("field", (Expr("var", "r"), "hidden")))),
                )
                decls.append(TypeDecl(tname, "::", [], "{ hidden : I64, tag : Str }", [mk, sc]))
                meta["types"].append(tname)
                meta["opaque_rec"].append((tname, ["hidden", "tag"]))
            elif kind == "transparent_nom":
                ctor = f"Wrap{idx}"
                score_body = Expr("lambda", (["v"], Expr("match", (Expr("var", "v"), [
                    (Pat("tag", (ctor, [Pat("var", "n")])), None, Expr("var", "n")),
                    (Pat("tag", ("Empty", [])), None, Expr("lit", "0.I64")),
                ]))))
                methods = [TopDef("score", f"{tname} -> I64", None, score_body)]
                derived = []
                if self.coin(0.45):
                    derived.append("is_eq : _")
                if self.coin(0.35):
                    methods.append(TopDef("to_str", f"{tname} -> Str", None, Expr("lambda", (["v"], Expr("call", (Expr("var", "Str.inspect"), [Expr("var", "v")]))))))
                decls.append(TypeDecl(tname, ":=", [], f"[{ctor}(I64), Empty]", methods, derived))
                meta["types"].append(tname)
                meta["transparent"].append((tname, ctor))
            elif kind == "recursive_nom":
                op_kind = self.rng.choice([":=", "::"])
                leaf_c, node_c = f"Leaf{idx}", f"Node{idx}"
                methods = []
                derived = []
                if op_kind == "::":
                    methods.append(TopDef("leaf", f"I64 -> {tname}", None, Expr("lambda", (["n"], Expr("tag", (leaf_c, [Expr("var", "n")]))))))
                    methods.append(TopDef("branch", f"{tname}, {tname} -> {tname}", None, Expr("lambda", (["l", "r"], Expr("tag", (node_c, [Expr("var", "l"), Expr("var", "r")]))))))
                if self.coin(0.35):
                    derived.append("is_eq : _")
                if allow_derived_fault and self.coin(0.25):
                    derived.append(self.rng.choice(["encoder_for : _", "parser_for : _"]))
                decls.append(TypeDecl(tname, op_kind, [], f"[{leaf_c}(I64), {node_c}({tname}, {tname})]", methods, derived))
                meta["types"].append(tname)
                meta["recursive"].append((tname, op_kind, leaf_c, node_c))

        if allow_cyclic and self.coin(0.16):
            if self.coin(0.5):
                decls.append(TypeDecl(f"{mod_prefix}CycA", ":", [], f"{mod_prefix}CycB"))
                decls.append(TypeDecl(f"{mod_prefix}CycB", ":", [], f"{mod_prefix}CycA"))
                meta["types"].append(f"{mod_prefix}CycA")
            else:
                decls.append(TypeDecl(f"{mod_prefix}SelfCyc", ":", [], f"{{ next : {mod_prefix}SelfCyc, n : I64 }}"))
                meta["types"].append(f"{mod_prefix}SelfCyc")

        return decls, meta

    def _make_valid_nominal(self, meta: dict, prefix: str) -> Optional[Expr]:
        opts = []
        for tname, _, _ in meta["opaque_tag"]:
            opts.append(("opaque_tag", tname, None))
        for tname, _ in meta["opaque_rec"]:
            opts.append(("opaque_rec", tname, None))
        for tname, ctor in meta["transparent"]:
            opts.append(("transparent", tname, ctor))
        for tname, op_k, leaf_c, node_c in meta["recursive"]:
            opts.append(("recursive", tname, (op_k, leaf_c, node_c)))
        if not opts:
            return None
        kind, tname, extra = self.rng.choice(opts)
        q = f"{prefix}{tname}"
        if kind == "opaque_tag":
            return Expr("call", (Expr("var", f"{q}.make"), [Expr("lit", "1.I64"), Expr("lit", '"x"')]))
        if kind == "opaque_rec":
            return Expr("call", (Expr("var", f"{q}.make"), [Expr("lit", "2.I64")]))
        if kind == "transparent":
            return Expr("call", (Expr("var", f"{q}.{extra}"), [Expr("lit", "3.I64")]))
        op_k, leaf_c, node_c = extra
        if op_k == "::":
            l = Expr("call", (Expr("var", f"{q}.leaf"), [Expr("lit", "1.I64")]))
            return Expr("call", (Expr("var", f"{q}.branch"), [l, l]))
        l = Expr("call", (Expr("var", f"{q}.{leaf_c}"), [Expr("lit", "1.I64")]))
        return Expr("call", (Expr("var", f"{q}.{node_c}"), [l, l]))

    # -----------------------------------------------------------------------
    # REGIME A: Structured compositional skeleton + surgical edge-case blocks
    # -----------------------------------------------------------------------

    def gen_typed_expr(self, ty: str, env: dict, depth: int = 1) -> Expr:
        typed_vars: List[Tuple[str, str]] = env.get("typed_vars", [])
        matching = [v for v, t in typed_vars if t == ty]
        if matching and (depth <= 0 or self.coin(0.35)):
            return Expr("var", self.rng.choice(matching))

        if ty == "I64":
            if depth <= 0 or self.coin(0.45):
                return Expr("lit", self.rng.choice(["0.I64", "1.I64", "2.I64", "7.I64"]))
            k = self.rng.choice(["add", "if", "for_sum", "match_int"])
            if k == "add":
                return Expr("binop", ("+", self.gen_typed_expr("I64", env, depth - 1), Expr("lit", "1.I64")))
            if k == "if":
                return Expr("if", (self.gen_typed_expr("Bool", env, 0), self.gen_typed_expr("I64", env, depth - 1), Expr("lit", "3.I64")))
            if k == "for_sum":
                mv = "$" + self.fresh("acc")
                iv = self.fresh("it")
                stmts = [
                    Stmt("var_decl", (mv, Expr("lit", "0.I64"))),
                    Stmt("for_loop", (Pat("var", iv), Expr("list", [Expr("lit", "1.I64"), Expr("lit", "2.I64")]), [
                        Stmt("var_assign", (mv, Expr("binop", ("+", Expr("var", mv), Expr("var", iv))))),
                    ])),
                ]
                return Expr("block", (stmts, Expr("var", mv)))
            return Expr("match", (self.gen_typed_expr("I64", env, 0), [
                (Pat("lit", "0"), None, Expr("lit", "1.I64")),
                (Pat("wild", None), None, Expr("lit", "2.I64")),
            ]))

        if ty == "Str":
            if depth <= 0 or self.coin(0.5):
                return Expr("lit", self.rng.choice(['"hi"', '"ok"', '"1"']))
            k = self.rng.choice(["concat", "interp", "to_str"])
            if k == "concat":
                return Expr("call", (Expr("var", "Str.concat"), [Expr("lit", '"a"'), self.gen_typed_expr("Str", env, depth - 1)]))
            if k == "interp":
                return Expr("interp", ([("k=", self.gen_typed_expr("Str", env, depth - 1))], ""))
            return Expr("method_call", (self.gen_typed_expr("I64", env, 0), "to_str", []))

        if ty == "Bool":
            if depth <= 0 or self.coin(0.55):
                return Expr("lit", self.rng.choice(["Bool.True", "Bool.False"]))
            return Expr("binop", ("==", self.gen_typed_expr("I64", env, 0), Expr("lit", "1.I64")))

        if ty == "Rec":
            return Expr("record", [
                ("a", self.gen_typed_expr("I64", env, max(0, depth - 1))),
                ("b", self.gen_typed_expr("Str", env, max(0, depth - 1))),
            ])

        if ty == "TryI64":
            if self.coin(0.75):
                return Expr("tag", ("Ok", [self.gen_typed_expr("I64", env, max(0, depth - 1))]))
            return Expr("tag", ("Err", [Expr("tag", ("Oops", []))]))

        if ty == "ListI64":
            return Expr("list", [self.gen_typed_expr("I64", env, 0), Expr("lit", "2.I64")])

        if ty == "Tuple":
            return Expr("tuple", [self.gen_typed_expr("I64", env, 0), self.gen_typed_expr("Str", env, 0)])

        return Expr("lit", "0.I64")

    def gen_surgical_fault_stmt(self, env: dict) -> Tuple[Stmt, dict]:
        """Compose one targeted edge-case/ill-typed statement using live in-scope bindings."""
        new_env = {
            **env,
            "typed_vars": list(env.get("typed_vars", [])),
            "muts": list(env.get("muts", [])),
        }
        typed_vars: List[Tuple[str, str]] = new_env["typed_vars"]
        helper_meta = env.get("helper_meta")
        local_meta = env["local_meta"]

        kinds = [
            "dbg_bad_field",
            "dbg_loop_mut",
            "dbg_fn_or_undef",
            "dbg_poly_or_opaque",
            "destruct_ok_mismatch",
            "destruct_err_poly",
            "destruct_rec_rest",
            "destruct_tuple_mismatch",
            "destruct_list_in_match",
            "destruct_list_let",
            "interp_bad_slot",
            "json_unencodable",
            "json_parse_unann",
            "json_parse_destruct",
            "try_on_non_try",
            "poly_tuple_with_err",
            "poly_rec_with_err",
            "unann_open_union_closure",
            "closure_capture_mut_dbg",
            "poly_method_unann",
        ]
        if helper_meta:
            kinds.extend(["cross_opaque_ctor", "cross_opaque_field", "cross_missing_member"])

        pick = self.rng.choice(kinds)

        if pick == "dbg_bad_field":
            recv = Expr("var", self.rng.choice([v for v, _ in typed_vars])) if typed_vars else Expr("record", [("a", Expr("lit", "1.I64"))])
            return Stmt("dbg_stmt", Expr("field", (recv, self.rng.choice(BAD_FIELD_NAMES)))), new_env

        if pick == "dbg_loop_mut":
            mv = "$" + self.fresh("acc")
            iv = self.fresh("it")
            cap = self.fresh("cap")
            loop_body = [
                Stmt("var_assign", (mv, Expr("binop", ("+", Expr("var", mv), Expr("var", iv))))),
                Stmt("dbg_stmt", Expr("var", mv)),
            ]
            if self.coin(0.5):
                loop_body.append(Stmt("bind", (cap, Expr("lambda", ([], Expr("dbg", Expr("var", mv)))))))
            v = self.fresh("lp")
            blk = Expr("block", ([
                Stmt("var_decl", (mv, Expr("lit", "0.I64"))),
                Stmt("for_loop", (Pat("var", iv), Expr("list", [Expr("lit", "1.I64"), Expr("lit", "2.I64")]), loop_body)),
            ], Expr("var", mv)))
            new_env["typed_vars"].append((v, "I64"))
            return Stmt("bind", (v, blk)), new_env

        if pick == "dbg_fn_or_undef":
            sub = self.rng.choice([
                Expr("lambda", ([self.fresh("x")], Expr("lit", "1.I64"))),
                Expr("lambda", ([], Expr("lit", '"a"'))),
                Expr("var", "undef_dbg_val"),
                Expr("call", (Expr("var", "Dict.empty"), [])),
            ])
            if self.coin(0.5):
                return Stmt("dbg_stmt", sub), new_env
            v = self.fresh("db")
            new_env["typed_vars"].append((v, "Unit"))
            return Stmt("bind", (v, Expr("dbg", sub))), new_env

        if pick == "dbg_poly_or_opaque":
            nom = self._make_valid_nominal(helper_meta, "Helper.") if (helper_meta and self.coin(0.5)) else self._make_valid_nominal(local_meta, "")
            sub = nom or Expr("list", [])
            return Stmt("dbg_stmt", sub), new_env

        if pick == "destruct_ok_mismatch":
            v = self.fresh("okv")
            rhs = self.rng.choice([
                Expr("record", [("a", Expr("lit", "1.I64"))]),
                Expr("lit", "42.I64"),
                Expr("tag", ("A", [Expr("lit", "1.I64")])),
                Expr("if", (Expr("lit", "Bool.True"), Expr("tag", ("Ok", [Expr("lit", "1")])), Expr("tag", ("A", [Expr("lit", "2")])))),
                Expr("var", "undef_rhs"),
            ])
            new_env["typed_vars"].append((v, "I64"))
            return Stmt("destruct", (Pat("ok", Pat("var", v)), rhs)), new_env

        if pick == "destruct_err_poly":
            v = self.fresh("errv")
            rhs = self.rng.choice([
                Expr("tag", ("Ok", [Expr("lit", "1")])),
                Expr("json_parse", Expr("lit", '"1"')),
                Expr("list", []),
                Expr("call", (Expr("var", "Dict.empty"), [])),
            ])
            new_env["typed_vars"].append((v, "Str"))
            return Stmt("destruct", (Pat("err", Pat("var", v)), rhs)), new_env

        if pick == "destruct_rec_rest":
            rest = self.fresh("rest")
            rhs = self.rng.choice([
                Expr("lit", "1.I64"),
                Expr("tag", ("Ok", [Expr("lit", "1.I64")])),
                Expr("record", [("b", Expr("lit", '"x"'))]),
                Expr("json_parse", Expr("lit", '"{\\"a\\":1}"')),
                Expr("var", typed_vars[0][0]) if typed_vars else Expr("lit", "{}"),
            ])
            new_env["typed_vars"].append(("a", "I64"))
            new_env["typed_vars"].append((rest, "Rec"))
            return Stmt("destruct", (Pat("rec", ([("a", Pat("var", "a"))], rest)), rhs)), new_env

        if pick == "destruct_tuple_mismatch":
            p, q = self.fresh("p"), self.fresh("q")
            rhs = self.rng.choice([
                Expr("lit", '"not_a_tuple"'),
                Expr("tuple", [Expr("lit", "1.I64"), Expr("list", []), Expr("call", (Expr("var", "Dict.empty"), []))]),
                Expr("tag", ("Ok", [Expr("lit", "1")])),
                Expr("var", "undef_tup"),
            ])
            new_env["typed_vars"].extend([(p, "I64"), (q, "Str")])
            return Stmt("destruct", (Pat("tuple", [Pat("var", p), Pat("var", q)]), rhs)), new_env

        if pick == "destruct_list_in_match":
            h, t, v = self.fresh("hd"), self.fresh("tl"), self.fresh("lm")
            scrut = self.rng.choice([
                Expr("lit", "1.I64"),
                Expr("tag", ("Ok", [Expr("list", [Expr("lit", "1.I64")])])),
                Expr("record", [("a", Expr("list", []))]),
                Expr("list", [Expr("lit", "1"), Expr("lit", '"two"')]),
            ])
            m = Expr("match", (scrut, [
                (Pat("list_rest", (Pat("var", h), t)), None, Expr("tuple", [Expr("var", h), Expr("var", t)])),
                (Pat("wild", None), None, Expr("tuple", [Expr("lit", "0.I64"), Expr("list", [])])),
            ]))
            new_env["typed_vars"].append((v, "Tuple"))
            return Stmt("bind", (v, m)), new_env

        if pick == "destruct_list_let":
            h, t = self.fresh("hd"), self.fresh("tl")
            rhs = Expr("list", [Expr("lit", "1.I64"), Expr("lit", "2.I64")])
            new_env["typed_vars"].extend([(h, "I64"), (t, "ListI64")])
            return Stmt("destruct", (Pat("list_rest", (Pat("var", h), t)), rhs)), new_env

        if pick == "interp_bad_slot":
            v = self.fresh("is")
            p = self.fresh("x")
            slot = self.rng.choice([
                Expr("lambda", ([], Expr("lit", '"a"'))),
                Expr("lambda", ([p], Expr("var", p))),
                Expr("var", "undef_interp"),
                Expr("record", [("a", Expr("lit", "1.I64")), ("b", Expr("lit", '"s"'))]),
                Expr("tag", ("A", [Expr("lit", "1.I64")])),
                Expr("tag", ("Ok", [Expr("lit", '"ok"')])),
                Expr("dbg", Expr("lit", "1.I64")),
                Expr("call", (Expr("var", "Dict.empty"), [])),
            ])
            new_env["typed_vars"].append((v, "Str"))
            return Stmt("bind", (v, Expr("interp", ([("val=", slot)], "_end")))), new_env

        if pick == "json_unencodable":
            v = self.fresh("js")
            p = self.fresh("k")
            nom = self._make_valid_nominal(helper_meta, "Helper.") if (helper_meta and self.coin(0.5)) else self._make_valid_nominal(local_meta, "")
            arg = self.rng.choice([
                Expr("record", [("f", Expr("lambda", ([p], Expr("var", p)))), ("n", Expr("lit", "1.I64"))]),
                nom or Expr("tag", ("Ok", [Expr("lit", "1.I64")])),
                Expr("if", (Expr("lit", "Bool.True"), Expr("tag", ("A", [Expr("lit", "1.I64")])), Expr("tag", ("B", [Expr("lit", '"x"')])) )),
                Expr("tag", ("Ok", [Expr("lit", "1.I64")])),
                Expr("tuple", [Expr("lit", "1.I64"), Expr("lambda", ([p], Expr("var", p)))]),
                Expr("tuple", [Expr("lit", "1.I64"), Expr("lit", '"s"')]),
            ])
            fn_name = self.rng.choice(["to_str", "to_str_try"])
            new_env["typed_vars"].append((v, "Str"))
            return Stmt("bind", (v, Expr("json_to_str", (fn_name, arg)))), new_env

        if pick == "json_parse_destruct":
            v = self.fresh("jp")
            src = self.rng.choice([Expr("lit", '"1"'), Expr("lit", '"{\\"a\\":1}"'), Expr("lit", '"[1,2]"')])
            pat = Pat("ok", Pat("var", v)) if self.coin(0.75) else Pat("err", Pat("var", v))
            new_env["typed_vars"].append((v, "Poly"))
            return Stmt("destruct", (pat, Expr("json_parse", src))), new_env

        if pick == "json_parse_unann":
            v = self.fresh("jp")
            arg = self.rng.choice([Expr("lit", '"1"'), Expr("lit", "123.I64"), Expr("lambda", ([], Expr("lit", '"1"')))])
            new_env["typed_vars"].append((v, "Poly"))
            return Stmt("bind", (v, Expr("json_parse", arg))), new_env

        if pick == "poly_method_unann":
            v = self.fresh("pm")
            recv = Expr("var", typed_vars[0][0]) if typed_vars else Expr("lit", "1.I64")
            m = self.rng.choice(["to_str", "score", "is_eq", "missing_m"])
            args = [recv] if m == "is_eq" else []
            new_env["typed_vars"].append((v, "Poly"))
            return Stmt("bind", (v, Expr("method_call", (recv, m, args)))), new_env

        if pick == "try_on_non_try":
            v = self.fresh("tq")
            sub = self.rng.choice([
                Expr("lit", "1.I64"),
                Expr("lit", '"s"'),
                Expr("record", [("a", Expr("lit", "1.I64"))]),
                Expr("lambda", ([self.fresh("x")], Expr("lit", "1.I64"))),
                Expr("tag", ("Ok", [Expr("lit", "1.I64")])),
            ])
            new_env["typed_vars"].append((v, "I64"))
            return Stmt("bind", (v, Expr("try", sub))), new_env

        if pick == "poly_tuple_with_err":
            v = self.fresh("pt")
            p = self.fresh("x")
            tup = Expr("tuple", [
                self.rng.choice([Expr("list", []), Expr("tag", ("Ok", [Expr("lit", "1")])), Expr("call", (Expr("var", "Dict.empty"), [])), Expr("lambda", ([p], Expr("var", p)))]),
                self.rng.choice([Expr("var", "undef_in_tuple"), Expr("field", (Expr("lit", "1.I64"), "missing")), Expr("binop", ("+", Expr("lit", "1.I64"), Expr("lit", '"bad"')))]),
            ])
            expr = Expr("tuple_idx", (tup, self.rng.choice([0, 1, 5]))) if self.coin(0.55) else tup
            new_env["typed_vars"].append((v, "I64"))
            return Stmt("bind", (v, expr)), new_env

        if pick == "poly_rec_with_err":
            v = self.fresh("pr")
            p = self.fresh("x")
            rec = Expr("record", [
                ("a", self.rng.choice([Expr("list", []), Expr("call", (Expr("var", "Dict.empty"), [])), Expr("tag", ("Ok", [Expr("lit", "1")])), Expr("lambda", ([p], Expr("var", p)))])),
                ("b", self.rng.choice([Expr("var", "undef_in_rec"), Expr("field", (Expr("lit", '"s"'), "missing"))])),
            ])
            expr = Expr("field", (rec, self.rng.choice(["a", "b", "missing"]))) if self.coin(0.55) else rec
            new_env["typed_vars"].append((v, "Rec"))
            return Stmt("bind", (v, expr)), new_env

        if pick == "unann_open_union_closure":
            v = self.fresh("uf")
            p = self.fresh("x")
            fn = Expr("lambda", ([p], Expr("if", (
                Expr("binop", ("==", Expr("var", p), Expr("lit", "0.I64"))),
                Expr("tag", ("A", [Expr("var", p)])),
                self.rng.choice([
                    Expr("record", [("a", Expr("var", p))]),
                    Expr("lambda", ([self.fresh("y")], Expr("var", p))),
                    Expr("tag", ("B", [Expr("lit", '"s"'), Expr("lit", "Bool.True")])),
                ]),
            ))))
            new_env["typed_vars"].append((v, "I64"))
            return Stmt("bind", (v, Expr("call", (fn, [Expr("lit", "1.I64")])))), new_env

        if pick == "closure_capture_mut_dbg":
            mv = "$" + self.fresh("cm")
            v = self.fresh("cl")
            blk = Expr("block", ([
                Stmt("var_decl", (mv, Expr("lit", "1.I64"))),
                Stmt("bind", (v, Expr("lambda", ([], Expr("binop", ("+", Expr("var", mv), Expr("lit", "1.I64"))))))),
                Stmt("var_assign", (mv, Expr("lit", "2.I64"))),
                Stmt("dbg_stmt", Expr("var", mv)),
            ], Expr("call", (Expr("var", v), []))))
            out_v = self.fresh("res")
            new_env["typed_vars"].append((out_v, "I64"))
            return Stmt("bind", (out_v, blk)), new_env

        if pick == "cross_opaque_ctor" and helper_meta:
            v = self.fresh("op")
            if helper_meta["opaque_tag"]:
                tname, ctor, _ = self.rng.choice(helper_meta["opaque_tag"])
                if self.coin(0.5):
                    expr = Expr("call", (Expr("var", f"Helper.{tname}.{ctor}"), [Expr("lit", "1.I64"), Expr("lit", '"x"')]))
                    return Stmt("bind", (v, expr)), new_env
                rhs = Expr("call", (Expr("var", f"Helper.{tname}.make"), [Expr("lit", "1.I64"), Expr("lit", '"x"')]))
                return Stmt("destruct", (Pat("opaque_ctor", (f"Helper.{tname}.{ctor}", [Pat("var", v), Pat("wild", None)])), rhs)), new_env
            if helper_meta["opaque_rec"]:
                tname, _ = self.rng.choice(helper_meta["opaque_rec"])
                expr = Expr("rec_ctor", (f"Helper.{tname}", [("hidden", Expr("lit", "1.I64")), ("tag", Expr("lit", '"x"'))]))
                return Stmt("bind", (v, expr)), new_env

        if pick == "cross_opaque_field" and helper_meta and helper_meta["opaque_rec"]:
            v = self.fresh("of")
            tname, _ = self.rng.choice(helper_meta["opaque_rec"])
            expr = Expr("field", (Expr("call", (Expr("var", f"Helper.{tname}.make"), [Expr("lit", "3.I64")])), "hidden"))
            new_env["typed_vars"].append((v, "I64"))
            return Stmt("bind", (v, expr)), new_env

        v = self.fresh("mm")
        return Stmt("bind", (v, Expr("var", "Helper.no_such_member"))), new_env

    def gen_surgical_where_def(self, name: str, is_dead: bool) -> Tuple[TopDef, int]:
        kind = self.rng.choice([
            "wrong_arity",
            "missing_method",
            "wrong_receiver",
            "cyclic",
            "encodable_bad",
            "concrete_receiver",
        ])
        p1, p2 = self.fresh("x"), self.fresh("y")
        if kind == "wrong_arity":
            return TopDef(
                name=name,
                ann="a -> Str",
                where_clause="where [a.to_str : a, I64 -> Str]",
                expr=Expr("lambda", ([p1], Expr("method_call", (Expr("var", p1), "to_str", [Expr("lit", "1.I64")])))),
                is_dead=is_dead,
            ), 1
        if kind == "missing_method":
            return TopDef(
                name=name,
                ann="a -> I64",
                where_clause="where [a.no_such_method : a -> I64]",
                expr=Expr("lambda", ([p1], Expr("method_call", (Expr("var", p1), "no_such_method", [])))),
                is_dead=is_dead,
            ), 1
        if kind == "wrong_receiver":
            return TopDef(
                name=name,
                ann="a -> Str",
                where_clause="where [b.to_str : a -> Str]",
                expr=Expr("lambda", ([p1], Expr("method_call", (Expr("var", p1), "to_str", [])))),
                is_dead=is_dead,
            ), 1
        if kind == "cyclic":
            return TopDef(
                name=name,
                ann="a, b -> a",
                where_clause="where [a.step : a -> b, b.step : b -> a]",
                expr=Expr("lambda", ([p1, p2], Expr("method_call", (Expr("method_call", (Expr("var", p1), "step", [])), "step", [])))),
                is_dead=is_dead,
            ), 2
        if kind == "encodable_bad":
            return TopDef(
                name=name,
                ann="a -> Str",
                where_clause="where [a.Encodable([])]",
                expr=Expr("lambda", ([p1], Expr("json_to_str", ("to_str", Expr("var", p1))))),
                is_dead=is_dead,
            ), 1
        return TopDef(
            name=name,
            ann="I64 -> I64",
            where_clause="where [I64.no_such : I64 -> I64]",
            expr=Expr("lambda", ([p1], Expr("method_call", (Expr("var", p1), "no_such", [])))),
            is_dead=is_dead,
        ), 1

    def gen_surgical_program(self) -> Program:
        two_mod = self.coin(0.55)
        helper_mod: Optional[Module] = None
        helper_meta: Optional[dict] = None
        imports: List[str] = []

        if two_mod:
            h_decls, helper_meta = self.gen_type_decls("H", allow_cyclic=self.coin(0.22), allow_derived_fault=self.coin(0.30))
            h_defs: List[TopDef] = []
            h_def_names: List[Tuple[str, int]] = []
            h_env = {"typed_vars": [], "muts": [], "local_meta": helper_meta, "helper_meta": None}
            for i in range(self.rng.randint(2, 3)):
                hname = f"hfn{i}"
                if i == 1 and self.coin(0.35):
                    td, ar = self.gen_surgical_where_def(hname, is_dead=False)
                else:
                    p = self.fresh("x")
                    stmts: List[Stmt] = []
                    sub_env = {**h_env, "typed_vars": [(p, "I64")]}
                    if i == 0 and self.coin(0.35):
                        st, sub_env = self.gen_surgical_fault_stmt(sub_env)
                        stmts.append(st)
                    tail = Expr("var", sub_env["typed_vars"][-1][0]) if (stmts and self.coin(0.6)) else self.gen_typed_expr("I64", sub_env, 1)
                    body = Expr("block", (stmts, tail)) if stmts else tail
                    ann = "I64 -> I64" if (not stmts and self.coin(0.5)) else None
                    td = TopDef(hname, ann, None, Expr("lambda", ([p], body)))
                    ar = 1
                h_defs.append(td)
                h_def_names.append((hname, ar))

            helper_meta["def_names"] = h_def_names
            helper_mod = Module(
                name="Helper",
                is_type_module=True,
                type_module_header="Helper :: []",
                type_decls=h_decls,
                defs=h_defs,
                expects=[],
            )
            imports.append("Helper")
            if self.coin(0.06):
                imports.append("MissingMod")

        local_decls, local_meta = self.gen_type_decls("L", allow_cyclic=self.coin(0.20), allow_derived_fault=self.coin(0.30))
        env = {"typed_vars": [], "muts": [], "local_meta": local_meta, "helper_meta": helper_meta}

        n_live = self.rng.randint(3, 4)
        n_dead = self.rng.randint(1, 2)
        fault_budget = self.rng.randint(3, 5)
        fault_targets = self.rng.choices(
            ["live", "dead", "const", "expect", "main", "where"],
            weights=[26, 24, 14, 14, 12, 10],
            k=fault_budget,
        )

        defs: List[TopDef] = []
        live_defs: List[Tuple[str, int, bool]] = []  # (name, arity, is_where)

        for i in range(n_live):
            dname = f"fn{i}"
            if i == 0 and "where" in fault_targets:
                td, ar = self.gen_surgical_where_def(dname, is_dead=False)
                defs.append(td)
                live_defs.append((dname, ar, True))
                continue

            if i == 1 and "const" in fault_targets:
                # Top-level constant (exercises compile-time finalization & constant lowering!)
                sub_env = {**env, "typed_vars": []}
                st, sub_env = self.gen_surgical_fault_stmt(sub_env)
                tail = Expr("var", sub_env["typed_vars"][-1][0]) if sub_env["typed_vars"] else Expr("lit", "0.I64")
                defs.append(TopDef(dname, None, None, Expr("block", ([st], tail))))
                live_defs.append((dname, 0, False))
                continue

            p = self.fresh("p")
            p_ty = self.rng.choice(["I64", "Rec", "Str"])
            sub_env = {**env, "typed_vars": [(p, p_ty)]}
            stmts: List[Stmt] = []
            if i == 0 and "live" in fault_targets:
                for _ in range(fault_targets.count("live")):
                    st, sub_env = self.gen_surgical_fault_stmt(sub_env)
                    stmts.append(st)
            elif i == 2 and self.coin(0.60):
                # Extra unannotated polymorphic/edge-case live def
                st, sub_env = self.gen_surgical_fault_stmt(sub_env)
                stmts.append(st)
            ret_ty = self.rng.choice(["I64", "Str", "Rec", "Tuple"])
            if stmts and sub_env["typed_vars"] and sub_env["typed_vars"][-1][0] != p and self.coin(0.55):
                # Return the bound variable directly so polymorphic/constrained types can flow out
                tail = Expr("var", sub_env["typed_vars"][-1][0])
            else:
                tail = self.gen_typed_expr(ret_ty, sub_env, 1)
                if stmts and sub_env["typed_vars"] and sub_env["typed_vars"][-1][0] != p:
                    tail = Expr("tuple", [tail, Expr("var", sub_env["typed_vars"][-1][0])])
            body = Expr("block", (stmts, tail)) if stmts else tail
            ann = None
            if not stmts and self.coin(0.35):
                ty_map = {"I64": "I64", "Str": "Str", "Rec": "{ a : I64, b : Str }", "Tuple": "(I64, Str)"}
                ann = f"{ty_map[p_ty]} -> {ty_map[ret_ty]}"
            defs.append(TopDef(dname, ann, None, Expr("lambda", ([p], body))))
            live_defs.append((dname, 1, False))

        # Dead helpers (never called from main! or expects)
        for i in range(n_dead):
            dname = f"dead{i}"
            if i == 0 and "dead" in fault_targets:
                p = self.fresh("dp")
                sub_env = {**env, "typed_vars": [(p, "I64")]}
                stmts = []
                for _ in range(fault_targets.count("dead")):
                    st, sub_env = self.gen_surgical_fault_stmt(sub_env)
                    stmts.append(st)
                last_v = sub_env["typed_vars"][-1][0]
                if self.coin(0.30):
                    # Dead top-level constant
                    defs.append(TopDef(dname, None, None, Expr("block", (stmts, Expr("var", last_v))), is_dead=True))
                else:
                    # Dead unannotated function returning the bound value directly
                    defs.append(TopDef(dname, None, None, Expr("lambda", ([p], Expr("block", (stmts, Expr("var", last_v))))), is_dead=True))
            else:
                p = self.fresh("dp")
                sub_env = {**env, "typed_vars": [(p, "I64")]}
                defs.append(TopDef(dname, None, None, Expr("lambda", ([p], self.gen_typed_expr("I64", sub_env, 1))), is_dead=True))

        # Top-level expects (for `roc test`)
        expects: List[Expect] = []
        if "expect" in fault_targets:
            sub_env = {**env, "typed_vars": []}
            st, sub_env = self.gen_surgical_fault_stmt(sub_env)
            last_v = sub_env["typed_vars"][-1][0] if sub_env["typed_vars"] else None
            tail = Expr("binop", ("==", Expr("var", last_v), Expr("var", last_v))) if last_v else Expr("lit", "Bool.True")
            expects.append(Expect(Expr("block", ([st], tail))))
        else:
            expects.append(Expect(Expr("binop", ("==", self.gen_typed_expr("I64", env, 0), Expr("lit", "1.I64")))))

        # main!
        main_stmts: List[Stmt] = []
        main_env = {**env, "typed_vars": [], "muts": []}
        if "main" in fault_targets:
            for _ in range(fault_targets.count("main")):
                st, main_env = self.gen_surgical_fault_stmt(main_env)
                main_stmts.append(st)

        refs: List[Expr] = []
        for dname, ar, is_where in live_defs:
            if ar == 0:
                refs.append(Expr("var", dname))
            elif is_where:
                if ar == 2:
                    refs.append(Expr("call", (Expr("var", dname), [Expr("lit", "1.I64"), Expr("lit", '"s"')])))
                else:
                    arg = Expr("record", [("f", Expr("lambda", (["k"], Expr("var", "k")))), ("n", Expr("lit", "1.I64"))]) if self.coin(0.5) else Expr("lit", "1.I64")
                    refs.append(Expr("call", (Expr("var", dname), [arg])))
            else:
                refs.append(Expr("call", (Expr("var", dname), [Expr("record", [("a", Expr("lit", "1.I64")), ("b", Expr("lit", '"x"'))]) if self.coin(0.35) else Expr("lit", "1.I64")])))

        if helper_meta and helper_meta["def_names"]:
            hname, har = helper_meta["def_names"][0]
            hargs = [Expr("lit", "1.I64") for _ in range(har)]
            refs.append(Expr("call", (Expr("var", f"Helper.{hname}"), hargs)))

        for v, _ in main_env["typed_vars"]:
            refs.append(Expr("var", v))

        if refs:
            summary_e = Expr("tuple", refs) if len(refs) >= 2 else refs[0]
            main_stmts.append(Stmt("discard", Expr("call", (Expr("var", "echo!"), [Expr("call", (Expr("var", "Str.inspect"), [summary_e]))]))))

        main_def = TopDef(
            name="main!",
            ann=None,
            where_clause=None,
            expr=Expr("lambda", (["_args"], Expr("block", (main_stmts, Expr("tag", ("Ok", [Expr("lit", "{}")])))))),
        )

        app_mod = Module(
            name="app",
            is_type_module=False,
            type_module_header="",
            imports=imports,
            type_decls=local_decls,
            defs=defs,
            expects=expects,
            main_def=main_def,
        )
        return Program(seed=self.seed, app=app_mod, helper=helper_mod)

    # -----------------------------------------------------------------------
    # REGIME B: Free compositional chaos (multi-error stress testing)
    # -----------------------------------------------------------------------

    def gen_type(self, depth: int, local_types: List[str], helper_types: List[str], tvars: List[str]) -> str:
        if depth <= 0:
            pool = list(BASE_TYPES) + list(tvars) + local_types + helper_types
            if self.coin(0.08):
                pool.append("UndeclaredTy")
            return self.rng.choice(pool)

        choice = self.rng.choices(
            ["atom", "list", "try", "tuple", "record", "open_rec", "union", "open_union", "fn", "dict"],
            weights=[20, 10, 12, 10, 12, 8, 10, 8, 12, 6],
        )[0]
        if choice == "atom":
            return self.gen_type(0, local_types, helper_types, tvars)
        if choice == "list":
            return f"List({self.gen_type(depth - 1, local_types, helper_types, tvars)})"
        if choice == "dict":
            return f"Dict({self.rng.choice(['Str', 'I64'] + tvars)}, {self.gen_type(depth - 1, local_types, helper_types, tvars)})"
        if choice == "try":
            ok_t = self.gen_type(depth - 1, local_types, helper_types, tvars)
            err_t = self.rng.choice(["[Oops]", "[InvalidJson(Str)]", "Str"])
            return f"Try({ok_t}, {err_t})"
        if choice == "tuple":
            n = self.rng.choice([2, 3])
            return "(" + ", ".join(self.gen_type(depth - 1, local_types, helper_types, tvars) for _ in range(n)) + ")"
        if choice == "record":
            fnames = self.rng.sample(["a", "b", "c", "f"], k=self.rng.choice([1, 2, 3]))
            return "{ " + ", ".join(f"{fn} : {self.gen_type(depth - 1, local_types, helper_types, tvars)}" for fn in fnames) + " }"
        if choice == "open_rec":
            fnames = self.rng.sample(["a", "b", "n"], k=self.rng.choice([1, 2]))
            return "{ " + ", ".join(f"{fn} : {self.gen_type(depth - 1, local_types, helper_types, tvars)}" for fn in fnames) + ", ..r }"
        if choice == "union":
            t1 = self.gen_type(depth - 1, local_types, helper_types, tvars)
            t2 = self.gen_type(depth - 1, local_types, helper_types, tvars)
            return f"[A({t1}), B({t2}), C]"
        if choice == "open_union":
            return f"[A({self.gen_type(depth - 1, local_types, helper_types, tvars)}), C, ..]"
        arity = self.rng.choice([0, 1, 2])
        args_s = "()" if arity == 0 else ", ".join(self.gen_type(depth - 1, local_types, helper_types, tvars) for _ in range(arity))
        return f"({args_s} -> {self.gen_type(depth - 1, local_types, helper_types, tvars)})"

    def gen_where_clause(self, tvars: List[str]) -> str:
        a = tvars[0] if tvars else "a"
        b = tvars[1] if len(tvars) > 1 else "b"
        return self.rng.choice([
            f"where [{a}.to_str : {a} -> Str]",
            f"where [{a}.Encodable([])]",
            f"where [{a}.Parseable([InvalidJson(Str)])]",
            f"where [{a}.to_str : {a}, I64 -> Str]",
            f"where [{a}.no_such_method : {a} -> I64]",
            f"where [{b}.to_str : {a} -> Str]",
            "where [I64.no_method : I64 -> I64]",
            f"where [{a}.step : {a} -> {b}, {b}.step : {b} -> {a}]",
            f"where [{a}.wrap : {a} -> List({a})]",
        ])

    def gen_pat(self, for_match: bool = False, allow_alt: bool = True) -> Tuple[Pat, List[str]]:
        kinds = ["ok", "err", "rec", "rec_rest", "tuple", "tag"]
        if for_match:
            kinds += ["list_rest", "wild"]
            if allow_alt:
                kinds.append("alt")
        elif self.coin(0.10):
            kinds.append("list_rest")
        k = self.rng.choice(kinds)
        if k == "wild":
            return Pat("wild", None), []
        if k == "ok":
            v = self.fresh("okv")
            return Pat("ok", Pat("var", v)), [v]
        if k == "err":
            v = self.fresh("errv")
            return Pat("err", Pat("var", v)), [v]
        if k == "rec":
            v1, v2 = self.fresh("ra"), self.fresh("rb")
            return Pat("rec", ([("a", Pat("var", v1)), ("b", Pat("var", v2))], None)), [v1, v2]
        if k == "rec_rest":
            v1 = "a" if self.coin(0.5) else self.fresh("fa")
            rest = self.fresh("rest")
            return Pat("rec", ([("a", Pat("var", v1))], rest)), [v1, rest]
        if k == "tuple":
            v1, v2 = self.fresh("p"), self.fresh("q")
            return Pat("tuple", [Pat("var", v1), Pat("var", v2)]), [v1, v2]
        if k == "tag":
            v1 = self.fresh("u")
            return Pat("tag", (self.rng.choice(["A", "Tag1"]), [Pat("var", v1)])), [v1]
        if k == "list_rest":
            h, t = self.fresh("hd"), self.fresh("tl")
            return Pat("list_rest", (Pat("var", h), t)), [h, t]
        v = self.fresh("av")
        return Pat("alt", (Pat("tag", ("A", [Pat("var", v)])), Pat("tag", ("B", [Pat("var", v), Pat("wild", None)])))), [v]

    def gen_chaos_atom(self, env: dict) -> Expr:
        vars_in = env["vars"]
        muts_in = env["muts"]
        defs_in = env["defs"]
        helper_meta = env.get("helper_meta")
        local_meta = env["local_meta"]
        opts = [
            ("int", 14), ("str", 10), ("bool", 6), ("unit", 5),
            ("empty_list", 8), ("dict_empty", 9), ("ok_lit", 8), ("err_lit", 6),
            ("id_fn", 8), ("thunk", 7),
            ("var", 24 if vars_in else 0),
            ("mut", 14 if muts_in else 0),
            ("def", 12 if defs_in else 0),
            ("undef", 10),
            ("local_nom", 10 if (local_meta["opaque_tag"] or local_meta["opaque_rec"] or local_meta["transparent"] or local_meta["recursive"]) else 0),
            ("helper_ref", 14 if helper_meta else 0),
        ]
        pick = self.rng.choices([c for c, w in opts if w > 0], weights=[w for _, w in opts if w > 0])[0]
        if pick == "int":
            return Expr("lit", self.rng.choice(["0.I64", "1.I64", "42", "-1.I64", "7.U64", "3.14"]))
        if pick == "str":
            return Expr("lit", self.rng.choice(['"hi"', '""', '"1"']))
        if pick == "bool":
            return Expr("lit", self.rng.choice(["Bool.True", "Bool.False"]))
        if pick == "unit":
            return Expr("lit", "{}")
        if pick == "empty_list":
            return Expr("list", [])
        if pick == "dict_empty":
            return Expr("call", (Expr("var", "Dict.empty"), []))
        if pick == "ok_lit":
            return Expr("tag", ("Ok", [Expr("lit", "1")]))
        if pick == "err_lit":
            return Expr("tag", ("Err", [Expr("tag", ("Oops", []))]))
        if pick == "id_fn":
            p = self.fresh("x")
            return Expr("lambda", ([p], Expr("var", p)))
        if pick == "thunk":
            return Expr("lambda", ([], Expr("lit", '"a"')))
        if pick == "var":
            return Expr("var", self.rng.choice(vars_in))
        if pick == "mut":
            return Expr("var", self.rng.choice(muts_in))
        if pick == "def":
            return Expr("var", self.rng.choice(defs_in))
        if pick == "undef":
            return Expr("var", self.rng.choice(["undef_name", "missing_val", "nope"]))
        if pick == "local_nom":
            return self._make_valid_nominal(local_meta, "") or Expr("lit", "0.I64")
        if pick == "helper_ref" and helper_meta:
            c = self.rng.choice(["nom", "opaque_ctor", "missing", "def"])
            if c == "nom":
                return self._make_valid_nominal(helper_meta, "Helper.") or Expr("var", "Helper.no_such")
            if c == "opaque_ctor" and helper_meta["opaque_tag"]:
                tname, ctor, _ = self.rng.choice(helper_meta["opaque_tag"])
                return Expr("call", (Expr("var", f"Helper.{tname}.{ctor}"), [Expr("lit", "1.I64"), Expr("lit", '"x"')]))
            if c == "def" and helper_meta["def_names"]:
                fn, ar = self.rng.choice(helper_meta["def_names"])
                return Expr("call", (Expr("var", f"Helper.{fn}"), [Expr("lit", "1.I64") for _ in range(ar)]))
            return Expr("var", "Helper.no_such_fn")
        return Expr("lit", "0.I64")

    def gen_chaos_expr(self, depth: int, env: dict) -> Expr:
        if depth <= 0:
            return self.gen_chaos_atom(env)
        d1 = depth - 1
        pick = self.rng.choice([
            "atom", "dbg", "interp", "json_to_str", "json_parse", "tuple", "record",
            "field", "tuple_idx", "list", "tag", "lambda", "call", "method_call",
            "try", "binop", "if", "match", "block", "builtin",
        ])
        if pick == "atom":
            return self.gen_chaos_atom(env)
        if pick == "dbg":
            return Expr("dbg", self.gen_chaos_expr(d1, env))
        if pick == "interp":
            return Expr("interp", ([("p=", self.gen_chaos_expr(d1, env))], "_s"))
        if pick == "json_to_str":
            return Expr("json_to_str", (self.rng.choice(["to_str", "to_str_try"]), self.gen_chaos_expr(d1, env)))
        if pick == "json_parse":
            return Expr("json_parse", Expr("lit", '"1"') if self.coin(0.5) else self.gen_chaos_expr(d1, env))
        if pick == "tuple":
            return Expr("tuple", [self.gen_chaos_expr(d1, env), self.gen_chaos_expr(d1, env)])
        if pick == "record":
            return Expr("record", [("a", self.gen_chaos_expr(d1, env)), ("b", self.gen_chaos_expr(d1, env))])
        if pick == "field":
            return Expr("field", (self.gen_chaos_expr(d1, env), self.rng.choice(["a", "b", "missing", "hidden"])))
        if pick == "tuple_idx":
            return Expr("tuple_idx", (self.gen_chaos_expr(d1, env), self.rng.choice([0, 1, 5])))
        if pick == "list":
            return Expr("list", [self.gen_chaos_expr(d1, env) for _ in range(self.rng.choice([0, 1, 2]))])
        if pick == "tag":
            tag = self.rng.choice(["A", "Ok", "Err", "C", "Oops"])
            args = [] if tag in ("C", "Oops") else [self.gen_chaos_expr(d1, env)]
            return Expr("tag", (tag, args))
        if pick == "lambda":
            params = [self.fresh("p") for _ in range(self.rng.choice([0, 1, 2]))]
            return Expr("lambda", (params, self.gen_chaos_expr(d1, {**env, "vars": env["vars"] + params})))
        if pick == "call":
            callee = Expr("var", self.rng.choice(env["defs"])) if (env["defs"] and self.coin(0.5)) else self.gen_chaos_expr(d1, env)
            return Expr("call", (callee, [self.gen_chaos_expr(max(0, d1 - 1), env) for _ in range(self.rng.choice([0, 1, 2]))]))
        if pick == "method_call":
            m = self.rng.choice(METHOD_NAMES)
            args = [self.gen_chaos_expr(0, env)] if m == "is_eq" else []
            return Expr("method_call", (self.gen_chaos_expr(d1, env), m, args))
        if pick == "try":
            return Expr("try", self.gen_chaos_expr(d1, env))
        if pick == "binop":
            return Expr("binop", (self.rng.choice(["+", "==", "<"]), self.gen_chaos_expr(d1, env), self.gen_chaos_expr(d1, env)))
        if pick == "if":
            return Expr("if", (self.gen_chaos_expr(max(0, d1 - 1), env), self.gen_chaos_expr(d1, env), self.gen_chaos_expr(d1, env)))
        if pick == "match":
            scrut = self.gen_chaos_expr(d1, env)
            p1, b1 = self.gen_pat(for_match=True)
            return Expr("match", (scrut, [
                (p1, None, self.gen_chaos_expr(max(0, d1 - 1), {**env, "vars": env["vars"] + b1})),
                (Pat("wild", None), None, self.gen_chaos_expr(max(0, d1 - 1), env)),
            ]))
        if pick == "block":
            return self.gen_chaos_block(d1, env, self.rng.randint(1, 2))
        return Expr("call", (Expr("var", "Str.inspect"), [self.gen_chaos_expr(d1, env)]))

    def gen_chaos_stmt(self, depth: int, env: dict) -> Tuple[Stmt, dict]:
        new_env = {**env, "vars": list(env["vars"]), "muts": list(env["muts"])}
        pick = self.rng.choice(["bind", "destruct", "var_decl", "for_loop", "dbg_stmt", "expect_stmt", "discard"])
        if pick == "bind":
            v = self.fresh("b")
            rhs = self.gen_chaos_expr(depth, new_env)
            new_env["vars"].append(v)
            return Stmt("bind", (v, rhs)), new_env
        if pick == "destruct":
            pat, bound = self.gen_pat(for_match=False)
            rhs = self.gen_chaos_expr(depth, new_env)
            new_env["vars"].extend(bound)
            return Stmt("destruct", (pat, rhs)), new_env
        if pick == "var_decl":
            mv = "$" + self.fresh("m")
            rhs = self.gen_chaos_expr(max(0, depth - 1), new_env)
            new_env["muts"].append(mv)
            return Stmt("var_decl", (mv, rhs)), new_env
        if pick == "for_loop":
            pat, bound = self.gen_pat(for_match=True, allow_alt=False) if self.coin(0.45) else (Pat("var", self.fresh("it")), [])
            if pat.kind == "var":
                bound = [pat.data]
            l_env = {**new_env, "vars": new_env["vars"] + bound}
            st1, _ = self.gen_chaos_stmt(max(0, depth - 1), l_env)
            return Stmt("for_loop", (pat, self.gen_chaos_expr(max(0, depth - 1), new_env), [st1])), new_env
        if pick == "dbg_stmt":
            return Stmt("dbg_stmt", self.gen_chaos_expr(depth, new_env)), new_env
        if pick == "expect_stmt":
            return Stmt("expect_stmt", self.gen_chaos_expr(max(0, depth - 1), new_env)), new_env
        return Stmt("discard", self.gen_chaos_expr(depth, new_env)), new_env

    def gen_chaos_block(self, depth: int, env: dict, n_stmts: int) -> Expr:
        stmts: List[Stmt] = []
        cur = {**env, "vars": list(env["vars"]), "muts": list(env["muts"])}
        for _ in range(n_stmts):
            st, cur = self.gen_chaos_stmt(max(0, depth - 1), cur)
            stmts.append(st)
        return Expr("block", (stmts, self.gen_chaos_expr(depth, cur)))

    def gen_chaos_program(self) -> Program:
        two_mod = self.coin(0.55)
        helper_mod: Optional[Module] = None
        helper_meta: Optional[dict] = None
        helper_types: List[str] = []
        imports: List[str] = []

        if two_mod:
            h_decls, helper_meta = self.gen_type_decls("H", allow_cyclic=True, allow_derived_fault=True)
            h_env = {"vars": [], "muts": [], "defs": [], "local_meta": helper_meta, "helper_meta": None, "helper_types": []}
            h_defs: List[TopDef] = []
            h_names: List[Tuple[str, int]] = []
            for i in range(self.rng.randint(2, 3)):
                nm = f"hfn{i}"
                ar = self.rng.choice([0, 1, 2])
                params = [self.fresh("hp") for _ in range(ar)]
                body = self.gen_chaos_block(1, {**h_env, "vars": params}, 1)
                h_defs.append(TopDef(nm, None, None, Expr("lambda", (params, body))))
                h_names.append((nm, ar))
                h_env["defs"].append(nm)
            helper_meta["def_names"] = h_names
            helper_types = [f"Helper.{t}" for t in helper_meta["types"]]
            helper_mod = Module("Helper", True, "Helper :: []", [], h_decls, h_defs, [])
            imports.append("Helper")
            if self.coin(0.10):
                imports.append("NonExistentMod")

        local_decls, local_meta = self.gen_type_decls("L", allow_cyclic=True, allow_derived_fault=True)
        env = {"vars": [], "muts": [], "defs": [], "local_meta": local_meta, "helper_meta": helper_meta, "helper_types": helper_types}
        defs: List[TopDef] = []
        live: List[Tuple[str, int]] = []

        for i in range(self.rng.randint(2, 3)):
            nm = f"fn{i}"
            ar = self.rng.choice([0, 1, 2])
            params = [self.fresh("a") for _ in range(ar)]
            ann = None
            wc = None
            if self.coin(0.45):
                tvs = ["a", "b"]
                if self.coin(0.5):
                    wc = self.gen_where_clause(tvs)
                args_s = "()" if ar == 0 else ", ".join(tvs[j % 2] for j in range(ar))
                ann = f"{args_s} -> {self.gen_type(1, local_meta['types'], helper_types, tvs)}"
            body = self.gen_chaos_block(2, {**env, "vars": params}, self.rng.randint(1, 2))
            defs.append(TopDef(nm, ann, wc, Expr("lambda", (params, body))))
            live.append((nm, ar))
            env["defs"].append(nm)

        for i in range(self.rng.randint(1, 2)):
            defs.append(TopDef(f"dead{i}", None, None, self.gen_chaos_block(1, env, 2), is_dead=True))

        expects = [Expect(Expr("binop", ("==", self.gen_chaos_expr(1, env), self.gen_chaos_expr(1, env))))]
        main_stmts: List[Stmt] = []
        m_env = {**env, "vars": ["_args"], "muts": []}
        st, m_env = self.gen_chaos_stmt(1, m_env)
        main_stmts.append(st)
        refs = [Expr("call", (Expr("var", nm), [self.gen_chaos_atom(m_env) for _ in range(ar)])) for nm, ar in live]
        main_stmts.append(Stmt("discard", Expr("call", (Expr("var", "echo!"), [Expr("call", (Expr("var", "Str.inspect"), [Expr("tuple", refs)]))]))))
        main_def = TopDef("main!", None, None, Expr("lambda", (["_args"], Expr("block", (main_stmts, Expr("tag", ("Ok", [Expr("lit", "{}")])))))))

        return Program(
            seed=self.seed,
            app=Module("app", False, "", imports, local_decls, defs, expects, main_def),
            helper=helper_mod,
        )

    def gen_program(self) -> Program:
        if self.surgical:
            return self.gen_surgical_program()
        return self.gen_chaos_program()


def generate(seed: int) -> Program:
    """Generate a deterministic compositional Program for `seed`."""
    return Generator(seed).gen_program()


if __name__ == "__main__":
    import sys

    s = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    prog = generate(s)
    for fname, content in prog.files().items():
        print(f"=== {fname} ===")
        print(content)
