"""Compositional random typed Roc program generator and formatting stressor.

Generates well-typed, terminating, crash-free headerless Roc apps (types, nominal types
with methods, polymorphic functions with `where` clauses, functions/constants, `expect`s,
and `main!`) by recursively composing small typed constructs.

The renderer perturbs whitespace, indentation, line breaks, parenthesization, and injects
uniquely tagged `# c<N>` comments at valid AST boundaries to stress `roc fmt` and parser
round-trip invariants (F1-F5). `--mut-syntax` intensifies formatting perturbations (minimal
whitespace, tight delimiters, CRLF line endings, missing EOF newline, tricky comment
payloads) and can also produce syntax-error mutants for F1 non-truncation checks.
"""

from __future__ import annotations

import copy
import random
import re
from dataclasses import dataclass, field


# Types are immutable tuples:
# ("I64",) ("U64",) ("Dec",) ("Str",) ("Bool",)
# ("List", elem)
# ("Tup", a, b)
# ("Rec", name)
# ("Union", name)
# ("Nom", name)     -- transparent tag-backed nominal `:=`
# ("Opq", name)     -- opaque record-backed nominal `::`
# ("Try", ok)       -- Try(ok, [Oops])
# ("Fn", (arg_types...), ret)
# ("Oops",)

I64 = ("I64",)
U64 = ("U64",)
DEC = ("Dec",)
STR = ("Str",)
BOOL = ("Bool",)
OOPS = ("Oops",)
BASE_NUM = [I64, U64, DEC]
BASE = [I64, U64, DEC, STR, BOOL]

# Operator precedence table matching docs/langref/operators.md
PREC = {
    "or": 1,
    "and": 2,
    "==": 3,
    "!=": 3,
    "<": 3,
    "<=": 3,
    ">": 3,
    ">=": 3,
    "??": 4,
    "+": 5,
    "-": 5,
    "*": 6,
    "//": 6,
    "%": 6,
}

NON_ASSOC_OPS = {"==", "!=", "<", "<=", ">", ">="}
NON_COMM_OPS = {"-", "//", "%", "??"}


def show_type(t: tuple, prog: Prog, arg: bool = False) -> str:
    k = t[0]
    if k in ("I64", "U64", "Dec", "Str", "Bool"):
        return k
    if k == "List":
        return f"List({show_type(t[1], prog)})"
    if k == "Tup":
        return f"({show_type(t[1], prog)}, {show_type(t[2], prog)})"
    if k in ("Rec", "Union", "Nom", "Opq"):
        return t[1]
    if k == "Try":
        return f"Try({show_type(t[1], prog)}, [Oops])"
    if k == "Fn":
        args_s = ", ".join(show_type(a, prog, True) for a in t[1])
        s = f"{args_s} -> {show_type(t[2], prog)}"
        return f"({s})" if arg else s
    if k == "Oops":
        return "[Oops]"
    raise ValueError(f"unknown type: {t!r}")


def is_inspectable(t: tuple) -> bool:
    """Whether Str.inspect and == apply safely."""
    k = t[0]
    if k in ("Fn", "Opq"):
        return False
    if k in ("List", "Try"):
        return is_inspectable(t[1])
    if k == "Tup":
        return is_inspectable(t[1]) and is_inspectable(t[2])
    return True


def is_eq_type(t: tuple) -> bool:
    """Whether == works on values of type t."""
    k = t[0]
    if k in ("I64", "U64", "Dec", "Str", "Bool", "Nom", "Opq"):
        return True
    if k in ("Rec", "Union"):
        return True
    if k in ("List", "Try"):
        return is_eq_type(t[1])
    if k == "Tup":
        return is_eq_type(t[1]) and is_eq_type(t[2])
    return False


class E:
    """One typed expression node."""

    def __init__(self, kind: str, ty: tuple, kids: list[E] | tuple[E, ...] = (), **data):
        self.kind = kind
        self.ty = ty
        self.kids = list(kids)
        self.data = data


@dataclass
class Def:
    name: str
    ty: tuple
    params: list[str] | None
    body: E
    annotated: bool = True
    nominal: str | None = None
    recv: list[str] | None = None
    where_clause: str | None = None
    raw_anno: str | None = None


@dataclass
class Prog:
    records: dict[str, list[tuple[str, tuple]]] = field(default_factory=dict)
    unions: dict[str, list[tuple[str, list[tuple]]]] = field(default_factory=dict)
    nominals: dict[str, list[tuple]] = field(default_factory=dict)
    opaques: dict[str, tuple[str, tuple]] = field(default_factory=dict)  # name -> (field_name, field_ty)
    methods: list[Def] = field(default_factory=list)
    where_fns: list[Def] = field(default_factory=list)
    defs: list[Def] = field(default_factory=list)
    expects: list[E] = field(default_factory=list)
    main_exprs: list[E] = field(default_factory=list)
    comments: list[str] = field(default_factory=list)


class Gen:
    """Compositional typed AST generator."""

    def __init__(self, rng: random.Random, size: float = 1.0):
        self.rng = rng
        self.size = size
        self.n = 0
        self.prog = Prog()

    def fresh(self, prefix: str) -> str:
        self.n += 1
        return f"{prefix}{self.n}"

    # ---- types ---------------------------------------------------------------
    def rand_type(self, depth: int = 2, fn: bool = True, allow_opq: bool = True) -> tuple:
        r = self.rng
        opts = ["base"] * 6 + ["list", "tup", "try"]
        if self.prog.records:
            opts.append("rec")
        if self.prog.unions:
            opts.append("union")
        if self.prog.nominals:
            opts.append("nom")
        if allow_opq and self.prog.opaques:
            opts.append("opq")
        if fn and depth > 0:
            opts.append("fn")
        k = r.choice(opts) if depth > 0 else "base"
        if k == "base":
            return r.choice(BASE)
        if k == "list":
            return ("List", self.rand_type(depth - 1, fn=False, allow_opq=allow_opq))
        if k == "tup":
            return (
                "Tup",
                self.rand_type(depth - 1, fn=False, allow_opq=allow_opq),
                self.rand_type(depth - 1, fn=False, allow_opq=allow_opq),
            )
        if k == "rec":
            return ("Rec", r.choice(list(self.prog.records)))
        if k == "union":
            return ("Union", r.choice(list(self.prog.unions)))
        if k == "nom":
            return ("Nom", r.choice(list(self.prog.nominals)))
        if k == "opq":
            return ("Opq", r.choice(list(self.prog.opaques)))
        if k == "try":
            return ("Try", self.rand_type(depth - 1, fn=False, allow_opq=allow_opq))
        return (
            "Fn",
            tuple(self.rand_type(0, fn=False, allow_opq=False) for _ in range(r.randint(1, 2))),
            self.rand_type(depth - 1, fn=False, allow_opq=allow_opq),
        )

    def data_type(self, depth: int = 1) -> tuple:
        for _ in range(20):
            t = self.rand_type(depth, fn=False, allow_opq=False)
            if is_inspectable(t):
                return t
        return I64

    # ---- literals ------------------------------------------------------------
    def num_lit(self, t: tuple, allow_neg: bool = True) -> E:
        r = self.rng
        k = t[0]
        if k == "I64":
            val = r.randint(-9 if allow_neg else 0, 15)
            style = r.choice(["dec", "dec_suf", "hex", "bin", "oct", "under"])
            if val < 0:
                av = -val
                if style == "hex":
                    txt = f"-0x{av:x}.I64"
                elif style == "bin":
                    txt = f"-0b{av:b}.I64"
                elif style == "under" and av >= 10:
                    s = str(av)
                    txt = f"-{s[0]}_{s[1:]}.I64"
                else:
                    txt = f"-{av}.I64"
                return E("lit", I64, text=txt, neg=True)
            if style == "hex":
                txt = f"0x{val:x}.I64" if val < 16 else f"0x{val // 16:x}_{val % 16:x}.I64"
            elif style == "bin":
                b = f"{val:b}"
                if len(b) > 2 and r.random() < 0.5:
                    b = b[: len(b) // 2] + "_" + b[len(b) // 2 :]
                txt = f"0b{b}.I64"
            elif style == "oct":
                txt = f"0o{val:o}.I64"
            elif style == "under" and val >= 10:
                s = str(val)
                txt = f"{s[0]}_{s[1:]}.I64"
            else:
                txt = f"{val}.I64"
            return E("lit", I64, text=txt, neg=False)

        if k == "U64":
            val = r.randint(0, 20)
            style = r.choice(["dec_suf", "hex", "bin", "oct", "under"])
            if style == "hex":
                txt = f"0x{val:x}.U64"
            elif style == "bin":
                b = f"{val:b}"
                if len(b) > 2 and r.random() < 0.5:
                    b = b[: len(b) // 2] + "_" + b[len(b) // 2 :]
                txt = f"0b{b}.U64"
            elif style == "oct":
                txt = f"0o{val:o}.U64"
            elif style == "under" and val >= 10:
                s = str(val)
                txt = f"{s[0]}_{s[1:]}.U64"
            else:
                txt = f"{val}.U64"
            return E("lit", U64, text=txt, neg=False)

        if k == "Dec":
            whole = r.randint(-9 if allow_neg else 0, 12)
            frac = r.choice(["0", "5", "25", "75", "125", "0_5"])
            neg = whole < 0
            aw = abs(whole)
            w_s = f"{aw // 10}_{aw % 10}" if aw >= 10 and r.random() < 0.5 else str(aw)
            sign = "-" if neg else ""
            if r.random() < 0.25:
                txt = f"{sign}{w_s}.Dec"
            else:
                txt = f"{sign}{w_s}.{frac}.Dec"
            return E("lit", DEC, text=txt, neg=neg)

        raise ValueError(t)

    def str_fragment(self, multiline: bool = False) -> str:
        r = self.rng
        pool = [
            "hi",
            "roc",
            "fmt",
            "x",
            "a b",
            "caf\\u(e9)",
            "e\\u(301)",
            "\\u(1f600)",
            "\\u(41)",
            "\\t",
            "\\\\",
            "\\$",
            "\\${nope}",
            "λ",
            "é",
            "#not_a_comment",
            "0_1",
        ]
        if not multiline:
            pool += ['\\"', "\\n", "\\r", "\\'"]
        parts = [r.choice(pool) for _ in range(r.randint(1, 3))]
        return "".join(parts)

    def str_lit(self, env: list[tuple[str, tuple]], allow_multiline: bool = True) -> E:
        r = self.rng
        if allow_multiline and r.random() < 0.25:
            # Multiline string with 2-3 lines, optionally with safe interpolation
            nlines = r.randint(2, 3)
            lines = []
            interp_kids = []
            for _ in range(nlines):
                frag = self.str_fragment(multiline=True)
                if r.random() < 0.4:
                    # Interpolate a simple safe string expression
                    sub = self.inline_str_expr(env)
                    idx = len(interp_kids)
                    interp_kids.append(sub)
                    lines.append((frag, idx, r.choice(["", "!", " end", "  "])))
                else:
                    lines.append((frag, None, ""))
            return E("mlstr", STR, interp_kids, lines=lines)
        frag = self.str_fragment(multiline=False)
        return E("lit", STR, text=f'"{frag}"', neg=False)

    def inline_str_expr(self, env: list[tuple[str, tuple]]) -> E:
        """A single-line Str expression safe inside `${...}` (no double quotes or newlines)."""
        r = self.rng
        str_vars = [n for n, vt in env if vt == STR]
        num_vars = [(n, vt) for n, vt in env if vt in BASE_NUM]
        opts = ["num_to_str"]
        if str_vars:
            opts += ["var", "var"]
        if num_vars:
            opts += ["num_var_to_str", "num_var_to_str"]
        c = r.choice(opts)
        if c == "var":
            return E("var", STR, name=r.choice(str_vars))
        if c == "num_var_to_str":
            n, vt = r.choice(num_vars)
            return E("to_str", STR, [E("var", vt, name=n)])
        nt = r.choice(BASE_NUM)
        return E("to_str", STR, [self.num_lit(nt, allow_neg=False)])

    # ---- expressions ---------------------------------------------------------
    def leaf(self, t: tuple, env: list[tuple[str, tuple]], allow_multiline: bool = True) -> E:
        r = self.rng
        k = t[0]
        vs = [n for n, vt in env if vt == t]
        if vs and r.random() < 0.55:
            return E("var", t, name=r.choice(vs))
        if k in ("I64", "U64", "Dec"):
            return self.num_lit(t)
        if k == "Str":
            return self.str_lit(env, allow_multiline=allow_multiline)
        if k == "Bool":
            return E("lit", BOOL, text=r.choice(["True", "False"]), neg=False)
        if k == "List":
            return E("list", t, [self.leaf(t[1], env, allow_multiline=False) for _ in range(r.randint(0, 2))])
        if k == "Tup":
            return E(
                "tup",
                t,
                [self.leaf(t[1], env, allow_multiline=False), self.leaf(t[2], env, allow_multiline=False)],
            )
        if k == "Rec":
            fs = self.prog.records[t[1]]
            return E(
                "rec",
                t,
                [self.leaf(ft, env, allow_multiline=False) for _, ft in fs],
                fields=[f for f, _ in fs],
            )
        if k == "Union":
            tag, args = r.choice(self.prog.unions[t[1]])
            return E("tag", t, [self.leaf(a, env, allow_multiline=False) for a in args], tag=tag)
        if k == "Try":
            if r.random() < 0.65:
                return E("tag", t, [self.leaf(t[1], env, allow_multiline=False)], tag="Ok")
            return E("tag", t, [E("lit", OOPS, text="Oops", neg=False)], tag="Err")
        if k == "Fn":
            return self.lam(t, env, 0)
        if k == "Nom":
            return E(
                "tag",
                t,
                [self.leaf(a, env, allow_multiline=False) for a in self.prog.nominals[t[1]]],
                tag=f"{t[1]}.{t[1]}",
            )
        if k == "Opq":
            _, fty = self.prog.opaques[t[1]]
            return E("call", t, [self.leaf(fty, env, allow_multiline=False)], fn=f"{t[1]}.make")
        raise ValueError(f"unknown leaf type: {t!r}")

    def lam(self, t: tuple, env: list[tuple[str, tuple]], depth: int) -> E:
        ps = [(self.fresh("p"), a) for a in t[1]]
        # Closures cannot capture mutable `var $x` bindings.
        clean_env = [(n, vt) for n, vt in env if not n.startswith("$")]
        body = self.expr(t[2], clean_env + ps, depth)
        return E("lam", t, [body], params=[p for p, _ in ps])

    def callables(self, t: tuple, env: list[tuple[str, tuple]]) -> list[tuple[str, tuple]]:
        return [(n, vt) for n, vt in env if vt[0] == "Fn" and vt[2] == t]

    def pipe_targets(self, t: tuple, env: list[tuple[str, tuple]]) -> list[tuple[str, tuple]]:
        """Top-level or scoped functions of >=1 args returning `t` suitable for `x |> f(...)`."""
        return [(n, vt) for n, vt in env if vt[0] == "Fn" and vt[2] == t and len(vt[1]) >= 1]

    def expr(
        self,
        t: tuple,
        env: list[tuple[str, tuple]],
        depth: int,
        ctx: dict | None = None,
    ) -> E:
        r = self.rng
        ctx = ctx or {}
        if depth <= 0 or r.random() < 0.22 / self.size:
            return self.leaf(t, env)
        d = depth - 1
        k = t[0]

        cands = [
            "leaf",
            "if",
            "elseif",
            "let",
            "match_union",
            "match_list",
            "match_tup",
            "field",
            "tupidx",
            "destructure",
            "coalesce",
        ]
        if self.callables(t, env):
            cands += ["call", "call"]
        if self.pipe_targets(t, env):
            cands += ["pipe", "pipe"]
        if [m for m in self.prog.methods if m.ty[2] == t]:
            cands += ["method", "method"]
        if ctx.get("try") and r.random() < 0.65:
            cands += ["question", "try_handler"]

        if k == "I64":
            cands += ["arith_i64", "arith_i64", "neg", "divmod", "while_loop", "for_range", "for_list", "match_int", "len", "opq_get"]
        elif k == "U64":
            cands += ["arith_u64", "arith_u64", "for_range_u64"]
        elif k == "Dec":
            cands += ["arith_dec", "arith_dec", "neg"]
        elif k == "Str":
            cands += ["interp", "interp", "mlstr", "concat", "where_show", "match_str", "inspect"]
        elif k == "Bool":
            cands += ["eq", "cmp", "andor", "andor", "not", "where_eq", "isempty"]
        elif k == "List":
            cands += ["listlit", "map", "append", "lconcat"]
        elif k == "Rec":
            cands += ["update"]
        elif k == "Try":
            cands += ["ok"]
        elif k == "Fn":
            cands += ["lam", "lam"]
        elif k == "Nom":
            cands += ["nomctor"]
        elif k == "Opq":
            cands += ["opq_make"]

        c = r.choice(cands)
        sub = lambda tt, e=env, dd=d: self.expr(tt, e, dd, ctx)

        if c == "leaf":
            return self.leaf(t, env)

        if c == "call":
            fn_name, ft = r.choice(self.callables(t, env))
            return E("call", t, [sub(a) for a in ft[1]], fn=fn_name)

        if c == "pipe":
            # Build a 1- or 2-step pipe chain ending in type `t`
            fn2, ft2 = r.choice(self.pipe_targets(t, env))
            first_ty = ft2[1][0]
            rest2 = [sub(a) for a in ft2[1][1:]]
            # Optionally prepend an earlier pipe stage returning `first_ty`
            earlier = self.pipe_targets(first_ty, env)
            if earlier and r.random() < 0.65:
                fn1, ft1 = r.choice(earlier)
                base = sub(ft1[1][0])
                rest1 = [sub(a) for a in ft1[1][1:]]
                stages = [(fn1, rest1), (fn2, rest2)]
            else:
                base = sub(first_ty)
                stages = [(fn2, rest2)]
            all_kids = [base] + [arg for _, args in stages for arg in args]
            stage_specs = [(fn_n, len(args)) for fn_n, args in stages]
            return E("pipe", t, all_kids, stages=stage_specs)

        if c == "if":
            return E("if", t, [sub(BOOL), sub(t), sub(t)], braceless=r.random() < 0.45)

        if c == "elseif":
            return E("elseif", t, [sub(BOOL), sub(t), sub(BOOL), sub(t), sub(t)])

        if c == "let":
            rt = self.rand_type(1, fn=False)
            name = self.fresh("v")
            return E("let", t, [sub(rt), self.expr(t, env + [(name, rt)], d, ctx)], name=name, anno_ty=rt if r.random() < 0.4 else None)

        if c == "destructure":
            if r.random() < 0.5 and self.prog.records:
                rn = r.choice(list(self.prog.records))
                fs = self.prog.records[rn]
                bs = [(self.fresh("p"), ft) for _, ft in fs]
                return E(
                    "drec",
                    t,
                    [sub(("Rec", rn)), self.expr(t, env + bs, d, ctx)],
                    fields=[f for f, _ in fs],
                    binders=[b for b, _ in bs],
                )
            a, b = self.rand_type(1, fn=False, allow_opq=False), self.rand_type(1, fn=False, allow_opq=False)
            bs = [(self.fresh("p"), a), (self.fresh("p"), b)]
            return E("dtup", t, [sub(("Tup", a, b)), self.expr(t, env + bs, d, ctx)], binders=[x for x, _ in bs])

        if c == "match_union" and self.prog.unions:
            un = r.choice(list(self.prog.unions))
            tags = self.prog.unions[un]
            sv = self.fresh("sv")
            kids: list[E] = [E("annot", ("Union", un), [sub(("Union", un))], name=sv)]
            branches = []  # (pat_str, guard_E_or_None)
            # Optionally emit a guarded arm first, then cover all tags (with optional `|` alternative)
            nullary = [tg for tg, args in tags if not args]
            handled = set()
            if r.random() < 0.5:
                tg0, args0 = tags[0]
                bs0 = [(self.fresh("p"), a) for a in args0]
                pat0 = tg0 + (f"({', '.join(b for b, _ in bs0)})" if bs0 else "")
                guard_e = self.expr(BOOL, env + bs0, 0, ctx)
                branches.append((pat0, guard_e))
                kids.append(self.expr(t, env + bs0, d, ctx))
            if len(nullary) >= 2 and r.random() < 0.5:
                alt = " | ".join(nullary[:2])
                branches.append((alt, None))
                kids.append(sub(t))
                handled.update(nullary[:2])
            for tg, args in tags:
                if tg in handled:
                    continue
                bs = [(self.fresh("p"), a) for a in args]
                pat = tg + (f"({', '.join(b for b, _ in bs)})" if bs else "")
                branches.append((pat, None))
                kids.append(self.expr(t, env + bs, d, ctx))
            return E("match", t, kids, branches=branches)

        if c == "match_list":
            et = self.rand_type(0, fn=False, allow_opq=False)
            h1 = self.fresh("h")
            h2 = self.fresh("h")
            kids = [sub(("List", et))]
            branches = []
            branches.append(("[]", None))
            kids.append(sub(t))
            if r.random() < 0.5:
                branches.append((f"[{h1}, ..]", self.expr(BOOL, env + [(h1, et)], 0, ctx)))
                kids.append(self.expr(t, env + [(h1, et)], d, ctx))
            branches.append((f"[{h2}, ..]", None))
            kids.append(self.expr(t, env + [(h2, et)], d, ctx))
            return E("match", t, kids, branches=branches)

        if c == "match_tup":
            a, b = r.choice(BASE), r.choice(BASE)
            p1, p2 = self.fresh("p"), self.fresh("p")
            q1, q2 = self.fresh("p"), self.fresh("p")
            kids = [sub(("Tup", a, b))]
            branches = []
            if r.random() < 0.5:
                branches.append((f"({p1}, {p2})", self.expr(BOOL, env + [(p1, a), (p2, b)], 0, ctx)))
                kids.append(self.expr(t, env + [(p1, a), (p2, b)], d, ctx))
            branches.append((f"({q1}, {q2})", None))
            kids.append(self.expr(t, env + [(q1, a), (q2, b)], d, ctx))
            return E("match", t, kids, branches=branches)

        if c == "match_int":
            n = self.fresh("n")
            kids = [sub(I64)]
            branches = [
                ("0.I64", None),
                ("1.I64 | 2.I64", None),
                (n, E("binop", BOOL, [E("var", I64, name=n), E("lit", I64, text="3.I64", neg=False)], op=">")),
                ("_", None),
            ]
            kids.append(sub(t))
            kids.append(sub(t))
            kids.append(self.expr(t, env + [(n, I64)], d, ctx))
            kids.append(sub(t))
            return E("match", t, kids, branches=branches)

        if c == "match_str":
            rest = self.fresh("rest")
            kids = [sub(STR)]
            branches = [
                ('"hi"', None),
                ('"roc" | "fmt"', None),
                (f'"hi_${{{rest}}}"', None),
                ("_", None),
            ]
            kids.extend([sub(t), sub(t), self.expr(t, env + [(rest, STR)], d, ctx), sub(t)])
            return E("match", t, kids, branches=branches)

        if c == "field":
            opts = [(rn, f) for rn, fs in self.prog.records.items() for f, ft in fs if ft == t]
            if opts:
                rn, f = r.choice(opts)
                return E("field", t, [sub(("Rec", rn))], field=f)
            return self.leaf(t, env)

        if c == "tupidx":
            o = self.rand_type(0, fn=False, allow_opq=False)
            idx = r.randint(0, 1)
            tt = ("Tup", t, o) if idx == 0 else ("Tup", o, t)
            return E("tupidx", t, [sub(tt)], idx=idx)

        if c == "coalesce":
            return E("binop", t, [sub(("Try", t)), sub(t)], op="??")

        if c == "question":
            return E("question", t, [sub(("Try", t))])

        if c == "try_handler":
            return E("try_handler", t, [sub(("Try", t))])

        if c == "arith_i64":
            # Compose 2- or 3-term arithmetic chain to stress precedence & associativity
            if d > 0 and r.random() < 0.65:
                op1 = r.choice(["+", "-", "*"])
                op2 = r.choice(["+", "-", "*"])
                a, b, c_e = sub(I64), sub(I64), sub(I64)
                if r.random() < 0.5:
                    return E("binop", I64, [E("binop", I64, [a, b], op=op1), c_e], op=op2)
                return E("binop", I64, [a, E("binop", I64, [b, c_e], op=op2)], op=op1)
            return E("binop", I64, [sub(I64), sub(I64)], op=r.choice(["+", "-", "*"]))

        if c == "divmod":
            divisor = E("lit", I64, text=f"{r.choice([1, 2, 3, 5])}.I64", neg=False)
            return E("binop", I64, [sub(I64), divisor], op=r.choice(["//", "%"]))

        if c == "arith_u64":
            op = r.choice(["+", "*"])
            return E("binop", U64, [sub(U64), sub(U64)], op=op)

        if c == "arith_dec":
            op = r.choice(["+", "-", "*"])
            return E("binop", DEC, [sub(DEC), sub(DEC)], op=op)

        if c == "neg":
            return E("neg", t, [sub(t)])

        if c == "while_loop":
            acc = self.fresh("$w")
            idx = self.fresh("$i")
            limit = r.randint(1, 3)
            init = sub(I64)
            step_e = self.expr(I64, env + [(acc, I64), (idx, I64)], max(0, d - 1), ctx)
            return E("while", I64, [init, step_e], acc=acc, idx=idx, limit=limit)

        if c == "for_range":
            acc = self.fresh("$r")
            item = self.fresh("k")
            limit = r.randint(1, 3)
            inclusive = r.random() < 0.5
            init = sub(I64)
            step_e = self.expr(I64, env + [(acc, I64), (item, I64)], max(0, d - 1), ctx)
            return E("for_range", I64, [init, step_e], acc=acc, item=item, limit=limit, inclusive=inclusive, num_ty="I64")

        if c == "for_range_u64":
            acc = self.fresh("$u")
            item = self.fresh("k")
            limit = r.randint(1, 3)
            inclusive = r.random() < 0.5
            init = sub(U64)
            step_e = E("binop", U64, [E("var", U64, name=acc), E("var", U64, name=item)], op="+")
            return E("for_range", U64, [init, step_e], acc=acc, item=item, limit=limit, inclusive=inclusive, num_ty="U64")

        if c == "for_list":
            et = r.choice([I64, STR, BOOL])
            acc = self.fresh("$f")
            item = self.fresh("it")
            init = sub(I64)
            lst = sub(("List", et))
            step_e = self.expr(I64, env + [(acc, I64), (item, et)], max(0, d - 1), ctx)
            return E("for_list", I64, [init, lst, step_e], acc=acc, item=item)

        if c == "len":
            return E("tmpl", I64, [sub(("List", self.rand_type(0, fn=False, allow_opq=False)))], fmt="List.len({0}).to_i64_wrap()")

        if c == "opq_get" and self.prog.opaques:
            matching = [on for on, (_, ft) in self.prog.opaques.items() if ft == I64]
            if matching:
                on = r.choice(matching)
                return E("mcall", I64, [sub(("Opq", on))], method="get", nominal=on, qualified=r.random() < 0.35)
            return self.leaf(t, env)

        if c == "opq_make" and k == "Opq":
            _, fty = self.prog.opaques[t[1]]
            return E("call", t, [sub(fty)], fn=f"{t[1]}.make")

        if c == "interp":
            # Interpolate 1 or 2 inline safe string expressions
            a = self.inline_str_expr(env)
            b = self.inline_str_expr(env)
            pre = self.str_fragment(multiline=False)
            mid = r.choice(["-", ":", " ", "\\t", "/"])
            suf = r.choice(["", "!", "\\u(e9)", "\\$"])
            return E("interp", STR, [a, b], pre=pre, mid=mid, suf=suf)

        if c == "mlstr":
            return self.str_lit(env, allow_multiline=True)

        if c == "concat":
            return E("tmpl", STR, [sub(STR), sub(STR)], fmt="Str.concat({0}, {1})")

        if c == "where_show":
            w = next((wf for wf in self.prog.where_fns if wf.name.startswith("wshow")), None)
            if w is not None:
                nt = r.choice(BASE_NUM)
                return E("call", STR, [sub(nt)], fn=w.name)
            return self.leaf(t, env)

        if c == "inspect":
            return E("tmpl", STR, [sub(self.data_type(0))], fmt="Str.inspect({0})")

        if c == "eq":
            et = r.choice([I64, U64, DEC, STR, BOOL])
            return E("binop", BOOL, [sub(et), sub(et)], op=r.choice(["==", "!="]))

        if c == "cmp":
            et = r.choice(BASE_NUM)
            return E("binop", BOOL, [sub(et), sub(et)], op=r.choice(["<", "<=", ">", ">="]))

        if c == "andor":
            # Mix and / or / comparisons to stress boolean precedence
            op = r.choice(["and", "or"])
            return E("binop", BOOL, [sub(BOOL), sub(BOOL)], op=op)

        if c == "not":
            return E("not", BOOL, [sub(BOOL)])

        if c == "where_eq":
            w = next((wf for wf in self.prog.where_fns if wf.name.startswith("weq")), None)
            if w is not None:
                et = r.choice([I64, U64, STR, BOOL])
                return E("call", BOOL, [sub(et), sub(et)], fn=w.name)
            return self.leaf(t, env)

        if c == "isempty":
            return E("tmpl", BOOL, [sub(("List", self.rand_type(0, fn=False, allow_opq=False)))], fmt="List.is_empty({0})")

        if c == "listlit":
            return E("list", t, [sub(t[1]) for _ in range(r.randint(1, 3))])

        if c == "map":
            et = self.rand_type(0, fn=False, allow_opq=False)
            return E("tmpl", t, [sub(("List", et)), self.lam(("Fn", (et,), t[1]), env, max(0, d - 1))], fmt="List.map({0}, {1})")

        if c == "append":
            return E("tmpl", t, [sub(t), sub(t[1])], fmt="List.append({0}, {1})")

        if c == "lconcat":
            return E("tmpl", t, [sub(t), sub(t)], fmt="List.concat({0}, {1})")

        if c == "update":
            fs = self.prog.records[t[1]]
            f, ft = r.choice(fs)
            return E("update", t, [sub(t), sub(ft)], field=f)

        if c == "ok":
            return E("tag", t, [sub(t[1])], tag="Ok")

        if c == "lam":
            return self.lam(t, env, d)

        if c == "nomctor":
            return E("tag", t, [sub(a) for a in self.prog.nominals[t[1]]], tag=f"{t[1]}.{t[1]}")

        if c == "method":
            m = r.choice([m for m in self.prog.methods if m.ty[2] == t])
            return E(
                "mcall",
                t,
                [sub(a) for a in m.ty[1]],
                method=m.name,
                nominal=m.nominal,
                qualified=r.random() < 0.35,
            )

        return self.leaf(t, env)

    # ---- full program --------------------------------------------------------
    def program(self) -> Prog:
        r, p = self.rng, self.prog

        # Structural record aliases
        for _ in range(r.randint(1, 2)):
            fs = [(self.fresh("fx"), r.choice(BASE + [("List", I64)])) for _ in range(r.randint(2, 3))]
            p.records[self.fresh("Pt")] = fs

        # Structural tag union aliases (ensure at least 2 nullary tags sometimes for `|` alternatives)
        for _ in range(r.randint(1, 2)):
            tags = [
                (self.fresh("T"), [r.choice(BASE)]),
                (self.fresh("T"), []),
                (self.fresh("T"), []),
            ]
            if r.random() < 0.5:
                tags.append((self.fresh("T"), [r.choice(BASE), r.choice(BASE)]))
            p.unions[self.fresh("Sh")] = tags

        # Transparent nominal types `:=` with methods
        for _ in range(r.randint(1, 2)):
            name = self.fresh("Nm")
            payloads = [r.choice(BASE) for _ in range(r.randint(1, 2))]
            p.nominals[name] = payloads
            for _ in range(r.randint(1, 2)):
                args = (("Nom", name),) + tuple(self.rand_type(0, fn=False, allow_opq=False) for _ in range(r.randint(0, 1)))
                ret = self.data_type(0)
                recv = [(self.fresh("r"), a) for a in payloads]
                ps = [(self.fresh("a"), a) for a in args[1:]]
                body = self.expr(ret, recv + ps, int(2 * self.size))
                m = Def(self.fresh("m"), ("Fn", args, ret), [x for x, _ in ps], body, annotated=True, nominal=name, recv=[x for x, _ in recv])
                p.methods.append(m)

        # Opaque nominal type `::` with make/get methods
        if r.random() < 0.8:
            oname = self.fresh("Opq")
            fname = self.fresh("val")
            p.opaques[oname] = (fname, I64)

        # Polymorphic helpers with `where` clauses
        wshow = self.fresh("wshow")
        p.where_fns.append(
            Def(
                name=wshow,
                ty=("Fn", (("Var", "a"),), STR),
                params=["x"],
                body=E("to_str", STR, [E("var", ("Var", "a"), name="x")]),
                annotated=True,
                where_clause="where [a.to_str : a -> Str]",
                raw_anno="a -> Str",
            )
        )
        weq = self.fresh("weq")
        p.where_fns.append(
            Def(
                name=weq,
                ty=("Fn", (("Var", "a"), ("Var", "a")), BOOL),
                params=["x", "y"],
                body=E("binop", BOOL, [E("var", ("Var", "a"), name="x"), E("var", ("Var", "a"), name="y")], op="=="),
                annotated=True,
                where_clause="where [a.is_eq : a, a -> Bool]",
                raw_anno="a, a -> Bool",
            )
        )

        # Top-level defs (functions and constants)
        env: list[tuple[str, tuple]] = []
        # Include a small pure 1-arg I64 -> I64 helper early so pipes always have rich targets
        h1 = self.fresh("f")
        p1 = self.fresh("a")
        h1_ty = ("Fn", (I64,), I64)
        p.defs.append(Def(h1, h1_ty, [p1], self.expr(I64, [(p1, I64)], 2), annotated=True))
        env.append((h1, h1_ty))

        for _ in range(r.randint(3, 5)):
            if r.random() < 0.72:
                args = tuple(self.rand_type(1, fn=False) for _ in range(r.randint(1, 2)))
                ret = self.rand_type(1, fn=False)
                if r.random() < 0.28:
                    ret = ("Try", ret)
                ft = ("Fn", args, ret)
                name = self.fresh("f")
                ps = [(self.fresh("a"), a) for a in args]
                body = self.expr(ret, env + ps, int(2 * self.size) + 1, {"try": ret[0] == "Try"})
                raw_anno = None
                # Occasionally emit a redundant open tag union `..` in output position (exercises src/fmt/open_rows.zig)
                if ret[0] == "Union" and r.random() < 0.5:
                    tags = p.unions[ret[1]]
                    ts = [tg + (f"({', '.join(show_type(a, p) for a in targs)})" if targs else "") for tg, targs in tags]
                    args_s = ", ".join(show_type(a, p, True) for a in args)
                    raw_anno = f"{args_s} -> [{', '.join(ts)}, ..]"
                p.defs.append(Def(name, ft, [x for x, _ in ps], body, annotated=r.random() < 0.85, raw_anno=raw_anno))
                env.append((name, ft))
            else:
                t = self.data_type(1)
                name = self.fresh("c")
                p.defs.append(Def(name, t, None, self.expr(t, env, int(2 * self.size)), annotated=r.random() < 0.85))
                env.append((name, t))

        # Top-level expects (reflexive / tautological on generated expressions so tests pass AND check semantics)
        for _ in range(r.randint(1, 3)):
            et = r.choice([I64, U64, STR, BOOL])
            e = self.expr(et, env, 2)
            vname = self.fresh("ex")
            # { ex = <expr>; ex == ex }
            check_e = E(
                "let",
                BOOL,
                [e, E("binop", BOOL, [E("var", et, name=vname), E("var", et, name=vname)], op="==")],
                name=vname,
            )
            p.expects.append(check_e)

        # main! expressions: evaluate every inspectable top-level def/function so F4 compares rich runtime output
        for d in p.defs:
            if d.params is None:
                if is_inspectable(d.ty):
                    p.main_exprs.append(E("var", d.ty, name=d.name))
            elif is_inspectable(d.ty[2]):
                p.main_exprs.append(E("call", d.ty[2], [self.leaf(a, env, allow_multiline=False) for a in d.ty[1]], fn=d.name))
        if not p.main_exprs:
            p.main_exprs.append(self.expr(I64, env, 2))

        return p


# ---- Compositional formatting & comment stressor -----------------------------

ATOMIC_KINDS = {"lit", "var", "call", "mcall", "rec", "tup", "field", "tupidx", "tag", "list", "to_str"}


class Renderer:
    """Renders a Prog with compositional formatting perturbations and tracked `# c<N>` comments."""

    def __init__(self, prog: Prog, rng: random.Random, mut_syntax: bool = False):
        self.prog = prog
        self.rng = rng
        self.mut = mut_syntax
        self.comment_idx = 0
        self.comments: list[str] = []
        # Choose per-file layout personality
        if mut_syntax:
            self.ind_unit = rng.choice([" ", "  ", "\t", "   "])
            self.compact = rng.random() < 0.75
            self.comment_prob = 0.38
        else:
            self.ind_unit = rng.choice(["  ", "    ", "\t", "   "])
            self.compact = rng.random() < 0.35
            self.comment_prob = 0.28

    def next_comment(self, ind: str = "", trailing: bool = False) -> str:
        self.comment_idx += 1
        marker = f"c{self.comment_idx}"
        self.comments.append(marker)
        r = self.rng
        extras = [
            "",
            " note",
            " check",
            " |> if match",
            " (a + b)",
            ' "str"',
            " café λ",
            " [1, 2]",
        ]
        body = marker + r.choice(extras)
        prefix = "#" if (self.mut and r.random() < 0.5) else "# "
        if trailing:
            sp = "" if (self.mut and r.random() < 0.4) else " "
            return f"{sp}{prefix}{body}"
        return f"{ind}{prefix}{body}"

    def maybe_comment_lines(self, ind: str, prob_scale: float = 1.0) -> list[str]:
        if self.rng.random() < self.comment_prob * prob_scale:
            return [self.next_comment(ind)]
        return []

    def sp(self, normal: str = " ") -> str:
        if self.compact:
            return "" if self.rng.random() < 0.8 else normal
        return self.rng.choice([normal, normal, normal + normal])

    def sep_comma(self) -> str:
        if self.compact:
            return "," if self.rng.random() < 0.8 else ", "
        return self.rng.choice([", ", ", ", " , "])

    def blank_lines(self) -> list[str]:
        if self.mut:
            n = self.rng.choice([0, 0, 1, 2])
            if n == 0:
                return []
            return [self.rng.choice(["", "  ", "\t"]) for _ in range(n)]
        return [""] * self.rng.choice([0, 1, 1, 2])

    def maybe_wrap_parens(self, s: str, allow: bool = True) -> str:
        if not allow or "\n" in s:
            return s
        if self.rng.random() < (0.14 if self.mut else 0.10):
            return f"({s})"
        return s

    def is_single_line_atom_str(self, s: str) -> bool:
        return "\n" not in s

    def safe_atom(self, e: E, ind: str) -> str:
        s = self.pr(e, ind)
        if e.kind in ATOMIC_KINDS and not (e.kind == "lit" and e.data.get("neg")):
            return s
        if "\n" in s:
            return f"(\n{ind}{self.ind_unit}{s}\n{ind})"
        return f"({s})"

    def pr(self, e: E, ind: str, allow_extra_parens: bool = True) -> str:
        r = self.rng
        k, x = e.kind, e.data
        i1 = ind + self.ind_unit

        if k == "lit":
            return self.maybe_wrap_parens(x["text"], allow_extra_parens)

        if k == "var":
            return self.maybe_wrap_parens(x["name"], allow_extra_parens)

        if k == "to_str":
            return f"{self.safe_atom(e.kids[0], ind)}.to_str()"

        if k == "mlstr":
            # Always emit multiline string on indented continuation lines
            out_lines = []
            for frag, interp_idx, tail in x["lines"]:
                if interp_idx is not None:
                    sub_s = self.pr(e.kids[interp_idx], i1, allow_extra_parens=False)
                    out_lines.append(f"{i1}\\\\{frag}${{{sub_s}}}{tail}")
                else:
                    out_lines.append(f"{i1}\\\\{frag}")
            # Wrap in a block `{ \n \\... \n }` so multiline string can appear safely in any expression slot
            # OR return raw `\n\\...` when used directly as a binding RHS!
            return "{\n" + "\n".join(out_lines) + "\n" + ind + "}"

        if k == "interp":
            a = self.pr(e.kids[0], ind, allow_extra_parens=False)
            b = self.pr(e.kids[1], ind, allow_extra_parens=False)
            if "\n" in a or "\n" in b or '"' in a or '"' in b:
                return f"Str.concat({a}, {b})"
            return f'"{x["pre"]}${{{a}}}{x["mid"]}${{{b}}}{x["suf"]}"'

        if k == "tmpl":
            args = [self.pr(c, ind) for c in e.kids]
            return x["fmt"].format(*args)

        if k == "call":
            callee = x["fn"]
            if e.kids and r.random() < 0.25:
                # Multi-line call with optional comments
                parts = []
                for c in e.kids:
                    parts.extend(self.maybe_comment_lines(i1, 0.7))
                    parts.append(f"{i1}{self.pr(c, i1)},")
                parts.extend(self.maybe_comment_lines(i1, 0.5))
                return f"{callee}(\n" + "\n".join(parts) + f"\n{ind})"
            return f"{callee}({self.sep_comma().join(self.pr(c, ind) for c in e.kids)})"

        if k == "mcall":
            if x["qualified"]:
                return f"{x['nominal']}.{x['method']}({self.sep_comma().join(self.pr(c, ind) for c in e.kids)})"
            recv = self.safe_atom(e.kids[0], ind)
            if r.random() < 0.35:
                c_lines = self.maybe_comment_lines(i1, 1.1)
                rest = self.sep_comma().join(self.pr(c, i1) for c in e.kids[1:])
                mid = ("\n" + "\n".join(c_lines)) if c_lines else ""
                return f"{recv}{mid}\n{i1}.{x['method']}({rest})"
            rest = self.sep_comma().join(self.pr(c, ind) for c in e.kids[1:])
            return f"{recv}.{x['method']}({rest})"

        if k == "pipe":
            base_s = self.safe_atom(e.kids[0], ind)
            pos = 1
            multiline = r.random() < 0.6
            if multiline:
                lines = [base_s]
                for fn_n, argc in x["stages"]:
                    lines.extend(self.maybe_comment_lines(i1, 1.3))
                    args = [self.pr(e.kids[pos + j], i1) for j in range(argc)]
                    pos += argc
                    st = fn_n if argc == 0 else f"{fn_n}({self.sep_comma().join(args)})"
                    lines.append(f"{i1}|>{self.sp()}{st}")
                return self.maybe_wrap_parens("\n".join(lines), allow=False)
            sp = self.sp()
            parts = [base_s]
            for fn_n, argc in x["stages"]:
                args = [self.pr(e.kids[pos + j], i1) for j in range(argc)]
                pos += argc
                st = fn_n if argc == 0 else f"{fn_n}({self.sep_comma().join(args)})"
                parts.append(f"{sp}|>{sp}{st}")
            return self.maybe_wrap_parens("".join(parts), allow_extra_parens)

        if k == "binop":
            op = x["op"]
            p_cur = PREC[op]
            lhs, rhs = e.kids[0], e.kids[1]

            def render_side(side: E, is_rhs: bool) -> str:
                s = self.pr(side, i1, allow_extra_parens=False)
                need_parens = False
                if side.kind == "binop":
                    p_sub = PREC[side.data["op"]]
                    if p_sub < p_cur:
                        need_parens = True
                    elif p_sub == p_cur:
                        if op in NON_ASSOC_OPS or side.data["op"] in NON_ASSOC_OPS:
                            need_parens = True
                        elif is_rhs and op in NON_COMM_OPS:
                            need_parens = True
                elif side.kind in ("if", "elseif", "lam", "pipe", "try_handler"):
                    need_parens = True
                elif is_rhs and op == "-" and side.kind == "lit" and side.data.get("neg"):
                    need_parens = True
                elif is_rhs and op == "-" and side.kind == "neg":
                    need_parens = True
                elif side.kind == "not" and p_cur >= 5:
                    need_parens = True
                if need_parens:
                    return f"({s})"
                if not need_parens and "\n" not in s and r.random() < 0.15:
                    return f"({s})"
                return s

            ls = render_side(lhs, False)
            if r.random() < 0.18:
                # Multi-line operator split with optional comment (emit comment before rhs)
                mid_c = self.maybe_comment_lines(i1, 0.8)
                rs = render_side(rhs, True)
                mid = ("\n" + "\n".join(mid_c)) if mid_c else ""
                res = f"({ls} {op}{mid}\n{i1}{rs})"
                return res
            rs = render_side(rhs, True)
            if op in ("and", "or", "!="):
                sp = " "
            else:
                sp = self.sp()
            res = f"{ls}{sp}{op}{sp}{rs}"
            return self.maybe_wrap_parens(res, allow_extra_parens)

        if k == "neg":
            inner = e.kids[0]
            s = self.pr(inner, ind, allow_extra_parens=False)
            if (
                inner.kind in ("lit", "var", "call")
                and "\n" not in s
                and s
                and (s[0].isalnum() or s[0] in ("_", "$"))
            ):
                return f"(-{s})" if r.random() < 0.35 else f"-{s}"
            return f"-({s})"

        if k == "not":
            inner = e.kids[0]
            s = self.pr(inner, ind, allow_extra_parens=False)
            if (
                inner.kind in ("lit", "var", "call")
                and "\n" not in s
                and s
                and (s[0].isalnum() or s[0] in ("_", "$"))
            ):
                return f"!{s}" if r.random() < 0.5 else f"!({s})"
            return f"!({s})"

        if k == "list":
            if not e.kids and r.random() < 0.35:
                cl = self.maybe_comment_lines(i1, 1.4)
                if cl:
                    return "[\n" + "\n".join(cl) + f"\n{ind}]"
                return "[]"
            if e.kids and r.random() < 0.35:
                lines = []
                for c in e.kids:
                    lines.extend(self.maybe_comment_lines(i1, 1.0))
                    lines.append(f"{i1}{self.pr(c, i1)},")
                lines.extend(self.maybe_comment_lines(i1, 0.7))
                return "[\n" + "\n".join(lines) + f"\n{ind}]"
            return "[" + self.sep_comma().join(self.pr(c, ind) for c in e.kids) + "]"

        if k == "tup":
            if r.random() < 0.25:
                lines = []
                for c in e.kids:
                    lines.extend(self.maybe_comment_lines(i1, 0.8))
                    lines.append(f"{i1}{self.pr(c, i1)},")
                return "(\n" + "\n".join(lines) + f"\n{ind})"
            return "(" + self.sep_comma().join(self.pr(c, ind) for c in e.kids) + ")"

        if k == "rec":
            pairs = list(zip(x["fields"], e.kids))
            if r.random() < 0.38:
                lines = []
                for f, c in pairs:
                    lines.extend(self.maybe_comment_lines(i1, 1.0))
                    lines.append(f"{i1}{f}:{self.sp()}{self.pr(c, i1)},")
                lines.extend(self.maybe_comment_lines(i1, 0.6))
                return "{\n" + "\n".join(lines) + f"\n{ind}}}"
            sp = self.sp()
            inner = self.sep_comma().join(f"{f}:{sp}{self.pr(c, ind)}" for f, c in pairs)
            return f"{{{sp}{inner}{sp}}}"

        if k == "update":
            sp = self.sp()
            return f"{{{sp}..{self.pr(e.kids[0], ind)},{sp}{x['field']}:{sp}{self.pr(e.kids[1], ind)}{sp}}}"

        if k == "field":
            return f"{self.safe_atom(e.kids[0], ind)}.{x['field']}"

        if k == "tupidx":
            return f"{self.safe_atom(e.kids[0], ind)}.{x['idx']}"

        if k == "tag":
            if not e.kids:
                return x["tag"]
            return f"{x['tag']}({self.sep_comma().join(self.pr(c, ind) for c in e.kids)})"

        if k == "question":
            return f"({self.pr(e.kids[0], ind)})?"

        if k == "try_handler":
            return f"(({self.pr(e.kids[0], ind)}) ? |_| Oops)"

        if k == "lam":
            ps = self.sep_comma().join(x["params"])
            sp = self.sp()
            return f"|{ps}|{sp}{self.pr(e.kids[0], ind)}"

        if k == "annot":
            body_lines = []
            body_lines.extend(self.maybe_comment_lines(i1, 0.5))
            body_lines.append(f"{i1}{x['name']} : {show_type(e.ty, self.prog)}")
            body_lines.append(f"{i1}{x['name']} = {self.pr(e.kids[0], i1)}")
            body_lines.append(f"{i1}{x['name']}")
            return "{\n" + "\n".join(body_lines) + f"\n{ind}}}"

        if k == "if":
            cond_s = self.pr(e.kids[0], i1, allow_extra_parens=False)
            # Check braceless eligibility without injecting comments out of order
            can_braceless = (
                x.get("braceless")
                and "\n" not in cond_s
                and e.kids[1].kind in ("lit", "var", "tag")
                and e.kids[2].kind in ("lit", "var", "tag")
            )
            if can_braceless:
                then_s = self.pr(e.kids[1], i1)
                else_s = self.pr(e.kids[2], i1)
                if (
                    "\n" not in then_s
                    and "\n" not in else_s
                    and not then_s.startswith("-")
                    and not then_s.startswith("(")
                ):
                    if r.random() < 0.5:
                        return f"if ({cond_s}) {then_s} else {else_s}"
                    return f"if {cond_s} {then_s} else {else_s}"
                return (
                    f"if {cond_s} {{\n"
                    + f"{i1}{then_s}\n"
                    + f"{ind}}} else {{\n"
                    + f"{i1}{else_s}\n"
                    + f"{ind}}}"
                )
            t_open_c = self.next_comment(trailing=True) if r.random() < self.comment_prob * 0.5 else ""
            t_pre = self.maybe_comment_lines(i1, 0.9)
            then_s = self.pr(e.kids[1], i1)
            t_post = self.maybe_comment_lines(i1, 0.4)
            mid_else_c = self.next_comment(trailing=True) if r.random() < self.comment_prob * 0.4 else ""
            e_pre = self.maybe_comment_lines(i1, 0.9)
            else_s = self.pr(e.kids[2], i1)
            t_lines = t_pre + [f"{i1}{then_s}"] + t_post
            e_lines = e_pre + [f"{i1}{else_s}"]
            else_sep = f"\n{ind}}} {mid_else_c}\n{ind}else {{\n" if mid_else_c else f"\n{ind}}} else {{\n"
            return (
                f"if {cond_s} {{{t_open_c}\n"
                + "\n".join(t_lines)
                + else_sep
                + "\n".join(e_lines)
                + f"\n{ind}}}"
            )

        if k == "elseif":
            c1 = self.pr(e.kids[0], i1, allow_extra_parens=False)
            can_braceless = (
                "\n" not in c1
                and e.kids[1].kind in ("lit", "var", "tag")
                and e.kids[2].kind in ("lit", "var", "binop")
                and e.kids[3].kind in ("lit", "var", "tag")
                and e.kids[4].kind in ("lit", "var", "tag")
                and r.random() < 0.35
            )
            if can_braceless:
                b1 = self.pr(e.kids[1], i1)
                c2 = self.pr(e.kids[2], i1, allow_extra_parens=False)
                b2 = self.pr(e.kids[3], i1)
                b3 = self.pr(e.kids[4], i1)
                if (
                    "\n" not in b1 + c2 + b2 + b3
                    and not b1.startswith("-")
                    and not b1.startswith("(")
                    and not b2.startswith("-")
                    and not b2.startswith("(")
                ):
                    return f"if {c1} {b1} else if {c2} {b2} else {b3}"
                return (
                    f"if {c1} {{\n{i1}{b1}\n{ind}}} else if {c2} {{\n{i1}{b2}\n{ind}}} else {{\n{i1}{b3}\n{ind}}}"
                )
            l1 = self.maybe_comment_lines(i1, 0.7) + [f"{i1}{self.pr(e.kids[1], i1)}"]
            c2 = self.pr(e.kids[2], i1, allow_extra_parens=False)
            l2 = self.maybe_comment_lines(i1, 0.7) + [f"{i1}{self.pr(e.kids[3], i1)}"]
            l3 = self.maybe_comment_lines(i1, 0.7) + [f"{i1}{self.pr(e.kids[4], i1)}"]
            return (
                f"if {c1} {{\n"
                + "\n".join(l1)
                + f"\n{ind}}} else if {c2} {{\n"
                + "\n".join(l2)
                + f"\n{ind}}} else {{\n"
                + "\n".join(l3)
                + f"\n{ind}}}"
            )

        if k in ("let", "drec", "dtup"):
            lines = []
            cur = e
            while cur.kind in ("let", "drec", "dtup"):
                d = cur.data
                lines.extend(self.maybe_comment_lines(i1, 0.8))
                if cur.kind == "let":
                    if d.get("anno_ty") is not None:
                        lines.append(f"{i1}{d['name']} : {show_type(d['anno_ty'], self.prog)}")
                    rhs_s = self.pr(cur.kids[0], i1)
                    trail = self.next_comment(trailing=True) if ("\n" not in rhs_s and r.random() < self.comment_prob * 0.6) else ""
                    lines.append(f"{i1}{d['name']}{self.sp()}={self.sp()}{rhs_s}{trail}")
                elif cur.kind == "drec":
                    pat = "{ " + self.sep_comma().join(f"{f}: {b}" for f, b in zip(d["fields"], d["binders"])) + " }"
                    lines.append(f"{i1}{pat} = {self.pr(cur.kids[0], i1)}")
                else:
                    pat = "(" + self.sep_comma().join(d["binders"]) + ")"
                    lines.append(f"{i1}{pat} = {self.pr(cur.kids[0], i1)}")
                cur = cur.kids[-1]
            lines.extend(self.maybe_comment_lines(i1, 0.6))
            lines.append(f"{i1}{self.pr(cur, i1)}")
            return "{\n" + "\n".join(lines) + f"\n{ind}}}"

        if k == "while":
            i2 = i1 + self.ind_unit
            lines = []
            lines.extend(self.maybe_comment_lines(i1, 0.7))
            lines.append(f"{i1}var {x['acc']} = {self.pr(e.kids[0], i1)}")
            lines.append(f"{i1}var {x['idx']} = 0.I64")
            lines.append(f"{i1}while {x['idx']} < {x['limit']}.I64 {{")
            lines.extend(self.maybe_comment_lines(i2, 0.8))
            lines.append(f"{i2}{x['acc']} = {self.pr(e.kids[1], i2)}")
            lines.append(f"{i2}{x['idx']} = {x['idx']} + 1")
            lines.append(f"{i1}}}")
            lines.append(f"{i1}{x['acc']}")
            return "{\n" + "\n".join(lines) + f"\n{ind}}}"

        if k == "for_range":
            i2 = i1 + self.ind_unit
            rop = "..=" if x["inclusive"] else "..<"
            nt = x["num_ty"]
            lines = []
            lines.extend(self.maybe_comment_lines(i1, 0.7))
            lines.append(f"{i1}var {x['acc']} = {self.pr(e.kids[0], i1)}")
            lines.append(f"{i1}for {x['item']} in 0.{nt}{rop}{x['limit']}.{nt} {{")
            lines.extend(self.maybe_comment_lines(i2, 0.8))
            lines.append(f"{i2}{x['acc']} = {self.pr(e.kids[1], i2)}")
            lines.append(f"{i1}}}")
            lines.append(f"{i1}{x['acc']}")
            return "{\n" + "\n".join(lines) + f"\n{ind}}}"

        if k == "for_list":
            i2 = i1 + self.ind_unit
            lines = []
            lines.extend(self.maybe_comment_lines(i1, 0.7))
            lines.append(f"{i1}var {x['acc']} = {self.pr(e.kids[0], i1)}")
            lines.append(f"{i1}for {x['item']} in {self.pr(e.kids[1], i1)} {{")
            lines.extend(self.maybe_comment_lines(i2, 0.8))
            lines.append(f"{i2}{x['acc']} = {self.pr(e.kids[2], i2)}")
            lines.append(f"{i1}}}")
            lines.append(f"{i1}{x['acc']}")
            return "{\n" + "\n".join(lines) + f"\n{ind}}}"

        if k == "match":
            scrut = e.kids[0]
            st = self.pr(scrut, i1)
            scrut_s = st if scrut.kind in ATOMIC_KINDS else f"({st})"
            sp = self.sp()
            open_c = self.next_comment(trailing=True) if r.random() < self.comment_prob * 0.4 else ""
            out = [f"match {scrut_s}{sp}{{{open_c}"]
            out.extend(self.maybe_comment_lines(i1, 0.9))
            i2 = i1 + self.ind_unit
            for (pat, guard_e), body in zip(x["branches"], e.kids[1:]):
                pat_s = pat
                if " | " in pat and r.random() < 0.55:
                    alts = pat.split(" | ")
                    alt_lines = [alts[0]]
                    for a in alts[1:]:
                        alt_lines.extend(self.maybe_comment_lines(i2, 1.1))
                        alt_lines.append(f"{i2}| {a}")
                    pat_s = "\n".join(alt_lines)
                if guard_e is not None:
                    gs = self.pr(guard_e, i1, allow_extra_parens=False)
                    arm_lhs = f"{pat_s} if {gs}"
                else:
                    arm_lhs = pat_s
                if r.random() < self.comment_prob * 0.6:
                    arrow_c = self.next_comment(trailing=True)
                    body_s = self.pr(body, i2)
                    out.append(f"{i1}{arm_lhs}{sp}=>{arrow_c}\n{i2}{body_s}")
                else:
                    body_s = self.pr(body, i1)
                    out.append(f"{i1}{arm_lhs}{sp}=>{sp}{body_s}")
                out.extend(self.maybe_comment_lines(i1, 0.7))
            out.append(f"{ind}}}")
            return "\n".join(out)

        raise ValueError(f"unknown expr kind: {k!r}")

    def render_prog(self) -> tuple[str, list[str]]:
        p = self.prog
        r = self.rng
        lines: list[str] = []

        # Leading top-level comment
        lines.extend(self.maybe_comment_lines("", 2.0))

        # Records
        for n, fs in p.records.items():
            lines.extend(self.maybe_comment_lines("", 0.8))
            sp = self.sp()
            if r.random() < 0.45:
                lines.append(f"{n}{sp}:{sp}{{")
                for f, t in fs:
                    lines.extend(self.maybe_comment_lines(self.ind_unit, 1.0))
                    lines.append(f"{self.ind_unit}{f}{sp}:{sp}{show_type(t, p)},")
                lines.extend(self.maybe_comment_lines(self.ind_unit, 0.6))
                lines.append("}")
            else:
                fields_s = self.sep_comma().join(f"{f}{sp}:{sp}{show_type(t, p)}" for f, t in fs)
                lines.append(f"{n}{sp}:{sp}{{{sp}{fields_s}{sp}}}")
            lines.extend(self.blank_lines())

        # Unions
        for n, tags in p.unions.items():
            lines.extend(self.maybe_comment_lines("", 0.8))
            ts = [tg + (f"({self.sep_comma().join(show_type(a, p) for a in args)})" if args else "") for tg, args in tags]
            if r.random() < 0.45:
                lines.append(f"{n} : [")
                for ts_item in ts:
                    lines.extend(self.maybe_comment_lines(self.ind_unit, 1.0))
                    lines.append(f"{self.ind_unit}{ts_item},")
                lines.append("]")
            else:
                lines.append(f"{n} : [{self.sep_comma().join(ts)}]")
            lines.extend(self.blank_lines())

        # Transparent nominals `:=`
        for n, args in p.nominals.items():
            lines.extend(self.maybe_comment_lines("", 0.8))
            lines.append(f"{n} := [{n}({self.sep_comma().join(show_type(a, p) for a in args)})].{{")
            lines.extend(self.maybe_comment_lines(self.ind_unit, 1.0))
            lines.append(f"{self.ind_unit}is_eq : _")
            for m in p.methods:
                if m.nominal != n:
                    continue
                lines.extend(self.maybe_comment_lines(self.ind_unit, 0.8))
                lines.append(f"{self.ind_unit}{m.name} : {show_type(m.ty, p)}")
                ps = [f"{n}({self.sep_comma().join(m.recv or [])})"] + (m.params or [])
                lines.append(f"{self.ind_unit}{m.name} = |{self.sep_comma().join(ps)}| {self.pr(m.body, self.ind_unit)}")
                lines.extend(self.blank_lines())
            lines.append("}")
            lines.extend(self.blank_lines())

        # Opaque nominals `::`
        for oname, (fname, fty) in p.opaques.items():
            lines.extend(self.maybe_comment_lines("", 0.8))
            ft_s = show_type(fty, p)
            lines.append(f"{oname} :: {{ {fname} : {ft_s} }}.{{")
            lines.extend(self.maybe_comment_lines(self.ind_unit, 0.8))
            lines.append(f"{self.ind_unit}is_eq : _")
            lines.append(f"{self.ind_unit}make : {ft_s} -> {oname}")
            lines.append(f"{self.ind_unit}make = |v| {{ {fname}: v }}")
            lines.append(f"{self.ind_unit}get : {oname} -> {ft_s}")
            lines.append(f"{self.ind_unit}get = |o| o.{fname}")
            lines.append("}")
            lines.extend(self.blank_lines())

        # `where` clause helpers
        for wf in p.where_fns:
            lines.extend(self.maybe_comment_lines("", 0.8))
            if r.random() < 0.65:
                lines.append(f"{wf.name} : {wf.raw_anno}")
                lines.extend(self.maybe_comment_lines(self.ind_unit, 1.0))
                inner_w = wf.where_clause.removeprefix("where [").removesuffix("]")
                lines.append(f"{self.ind_unit}where [")
                lines.extend(self.maybe_comment_lines(self.ind_unit * 2, 1.1))
                lines.append(f"{self.ind_unit * 2}{inner_w},")
                lines.append(f"{self.ind_unit}]")
            else:
                lines.append(f"{wf.name} : {wf.raw_anno} {wf.where_clause}")
            lines.extend(self.maybe_comment_lines("", 0.6))
            lines.append(f"{wf.name} = |{self.sep_comma().join(wf.params or [])}| {self.pr(wf.body, '')}")
            lines.extend(self.blank_lines())

        # Top-level defs
        for d in p.defs:
            lines.extend(self.maybe_comment_lines("", 0.9))
            if d.raw_anno is not None:
                lines.append(f"{d.name} : {d.raw_anno}")
                lines.extend(self.maybe_comment_lines("", 0.6))
            elif d.annotated:
                lines.append(f"{d.name} : {show_type(d.ty, p)}")
                lines.extend(self.maybe_comment_lines("", 0.6))
            sp = self.sp()
            if d.params is None:
                # Directly allow raw multiline string on top-level RHS sometimes
                if d.body.kind == "mlstr" and r.random() < 0.5:
                    ml_lines = []
                    for frag, interp_idx, tail in d.body.data["lines"]:
                        if interp_idx is not None:
                            sub_s = self.pr(d.body.kids[interp_idx], self.ind_unit, allow_extra_parens=False)
                            ml_lines.append(f"{self.ind_unit}\\\\{frag}${{{sub_s}}}{tail}")
                        else:
                            ml_lines.append(f"{self.ind_unit}\\\\{frag}")
                    lines.append(f"{d.name}{sp}=")
                    lines.extend(ml_lines)
                else:
                    rhs = self.pr(d.body, "")
                    trail = self.next_comment(trailing=True) if ("\n" not in rhs and r.random() < self.comment_prob * 0.6) else ""
                    lines.append(f"{d.name}{sp}={sp}{rhs}{trail}")
            else:
                ps = self.sep_comma().join(d.params)
                rhs = self.pr(d.body, "")
                lines.append(f"{d.name}{sp}={sp}|{ps}|{sp}{rhs}")
            lines.extend(self.blank_lines())

        # Top-level expects
        for ex in p.expects:
            lines.extend(self.maybe_comment_lines("", 0.8))
            lines.append(f"expect {self.pr(ex, '')}")
            lines.extend(self.blank_lines())

        # main!
        lines.extend(self.maybe_comment_lines("", 0.8))
        lines.append("main! = |_args| {")
        for me in p.main_exprs:
            lines.extend(self.maybe_comment_lines(self.ind_unit, 0.6))
            lines.append(f"{self.ind_unit}echo!(Str.inspect({self.pr(me, self.ind_unit)}))")
        lines.append(f"{self.ind_unit}Ok({{}})")
        lines.append("}")
        lines.extend(self.maybe_comment_lines("", 1.2))

        eol = "\r\n" if (self.mut and r.random() < 0.45) else "\n"
        # Occasionally add trailing spaces on non-multiline-string lines in mut_syntax mode
        if self.mut:
            out_lines = []
            for ln in lines:
                if not ln.lstrip().startswith("\\\\") and r.random() < 0.25:
                    ln = ln + r.choice([" ", "  ", "\t"])
                out_lines.append(ln)
            lines = out_lines

        src = eol.join(lines)
        if self.mut and r.random() < 0.4:
            pass  # intentionally omit trailing newline
        else:
            src += eol

        p.comments = list(self.comments)
        return src, list(self.comments)


def generate(seed: int, size: float = 1.0, mut_syntax: bool = False) -> tuple[str, list[str], Prog]:
    """Generate a compositional typed Roc program and its tracked comment markers."""
    rng = random.Random(seed)
    g = Gen(rng, size=size)
    prog = g.program()
    render_rng = random.Random(seed * 1000003 + (7919 if mut_syntax else 17))
    renderer = Renderer(prog, render_rng, mut_syntax=mut_syntax)
    src, comments = renderer.render_prog()
    return src, comments, prog


def mutate_to_syntax_error(src: str, seed: int) -> str:
    """Apply a compositional syntax-breaking edit to test F1 (no crash, no file truncation on error)."""
    rng = random.Random(seed * 31337 + 99)
    lines = src.splitlines(keepends=True)
    if not lines:
        return "x = (\n"
    kind = rng.choice(["unclosed_paren", "unclosed_brace", "dangling_op", "bad_token", "truncate_mid"])
    if kind == "unclosed_paren":
        return src + "\n_broken = (1 + \n"
    if kind == "unclosed_brace":
        return src + "\n_broken = {\n    a = 1\n"
    if kind == "dangling_op":
        return src + "\n_broken = 1 + * 2\n"
    if kind == "bad_token":
        return src + "\n_broken = @@@\n"
    # truncate mid-file
    cut = max(1, len(src) // 2)
    return src[:cut]


# ---- Comment extraction for F5 -----------------------------------------------

MARKER_RE = re.compile(r"\bc\d+\b")


def extract_comment_markers(src: str) -> list[str]:
    """Extract `c<N>` markers appearing inside `#` comments (ignoring strings and `\\\\` lines)."""
    markers: list[str] = []
    for line in src.splitlines():
        stripped = line.lstrip(" \t")
        if stripped.startswith("\\\\"):
            # Multiline string literal line: no `#` comment possible here
            continue
        in_str = False
        in_char = False
        esc = False
        comment_start = -1
        i = 0
        n = len(line)
        while i < n:
            ch = line[i]
            if esc:
                esc = False
                i += 1
                continue
            if in_str:
                if ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
                i += 1
                continue
            if in_char:
                if ch == "\\":
                    esc = True
                elif ch == "'":
                    in_char = False
                i += 1
                continue
            if ch == '"':
                in_str = True
            elif ch == "'":
                in_char = True
            elif ch == "#":
                comment_start = i
                break
            i += 1
        if comment_start >= 0:
            comment_body = line[comment_start + 1 :]
            markers.extend(MARKER_RE.findall(comment_body))
    return markers


def clone(prog: Prog) -> Prog:
    return copy.deepcopy(prog)
