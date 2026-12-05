"""Compositional random typed AST generator and 2-module Roc emitter (`Helper.roc` + `app.roc`).

Every generated program is built compositionally from typed AST nodes in `ref_eval.py`
and evaluated directly by `ref_eval.expected_lines(prog)` — never from a catalog of
handwritten scenarios.
"""
from __future__ import annotations

import random
from typing import Any

import ref_eval as ref


# --------------------------------------------------------------------------------------------- Roc Type & Expr Emitter

def esc_str(s: str) -> str:
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "$":
            out.append("\\$")
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def emit_ty(ty: ref.Ty) -> str:
    if isinstance(ty, ref.TU8):
        return "U8"
    if isinstance(ty, ref.TU64):
        return "U64"
    if isinstance(ty, ref.TBool):
        return "Bool"
    if isinstance(ty, ref.TStr):
        return "Str"
    if isinstance(ty, ref.TList):
        return f"List({emit_ty(ty.elem)})"
    if isinstance(ty, ref.TRec):
        inner = ", ".join(f"{k} : {emit_ty(ft)}" for k, ft in ty.fields)
        return "{ " + inner + " }" if inner else "{}"
    if isinstance(ty, ref.TTuple):
        return "(" + ", ".join(emit_ty(t) for t in ty.elems) + ")"
    if isinstance(ty, ref.TTag):
        return ty.alias
    if isinstance(ty, ref.TFn):
        ps = ", ".join(emit_ty(p) for p in ty.params)
        return f"({ps} -> {emit_ty(ty.ret)})"
    if isinstance(ty, ref.TRowRec):
        parts = [f"{k} : {emit_ty(ft)}" for k, ft in ty.req_fields]
        parts.append(f"..{ty.row_var}")
        return "{ " + ", ".join(parts) + " }"
    if isinstance(ty, ref.TRowVar):
        return ty.name
    if isinstance(ty, ref.TTyVar):
        return ty.name
    raise TypeError(f"cannot emit type {ty!r}")


def emit_sig_params(param_tys: tuple[ref.Ty, ...], ret_ty: ref.Ty) -> str:
    ps = ", ".join(emit_ty(p) for p in param_tys)
    return f"{ps} -> {emit_ty(ret_ty)}"


def emit_pat(pat: ref.Pat) -> str:
    if isinstance(pat, ref.PWild):
        return "_"
    if isinstance(pat, ref.PVar):
        return f"${pat.name}" if pat.is_mut else pat.name
    if isinstance(pat, ref.PBoolLit):
        return "Bool.True" if pat.val else "Bool.False"
    if isinstance(pat, ref.PU64Lit):
        return f"{pat.val}.U64"
    if isinstance(pat, ref.PU8Lit):
        return f"{pat.val}.U8"
    if isinstance(pat, ref.PStrLit):
        return esc_str(pat.val)
    if isinstance(pat, ref.PTup):
        return "(" + ", ".join(emit_pat(p) for p in pat.elems) + ")"
    if isinstance(pat, ref.PRec):
        parts: list[str] = []
        for fname, sub_p in pat.fields:
            if isinstance(sub_p, ref.PVar) and not sub_p.is_mut and sub_p.name == fname:
                parts.append(fname)
            else:
                parts.append(f"{fname}: {emit_pat(sub_p)}")
        if pat.has_rest:
            if pat.rest_name is not None:
                parts.append(f"..{pat.rest_name}")
            else:
                parts.append("..")
        return "{ " + ", ".join(parts) + " }"
    if isinstance(pat, ref.PTag):
        if not pat.args:
            return pat.tag
        return f"{pat.tag}(" + ", ".join(emit_pat(a) for a in pat.args) + ")"
    if isinstance(pat, ref.PList):
        parts = [emit_pat(p) for p in pat.prefix]
        if pat.has_rest:
            if pat.rest_name is not None:
                parts.append(f".. as {pat.rest_name}")
            else:
                parts.append("..")
        parts.extend(emit_pat(p) for p in pat.suffix)
        return "[" + ", ".join(parts) + "]"
    if isinstance(pat, ref.PAs):
        inner_s = emit_pat(pat.inner)
        if isinstance(pat.inner, ref.POr):
            inner_s = f"({inner_s})"
        return f"{inner_s} as {pat.name}"
    if isinstance(pat, ref.POr):
        return " | ".join(emit_pat(a) for a in pat.alts)
    raise TypeError(f"cannot emit pattern {pat!r}")


class _EmitCtx:
    """Collects on-demand `show_*`, `empty_list_*`, and tag constructor helpers for `app.roc`."""

    def __init__(self, in_helper: bool = False) -> None:
        self.in_helper = in_helper
        self.show_ids: dict[ref.Ty, str] = {}
        self.show_order: list[ref.Ty] = []
        self.empty_ids: dict[ref.Ty, str] = {}
        self.empty_order: list[ref.Ty] = []
        self.used_tags: set[ref.TTag] = set()
        self.uses_mk_str = False
        self.tmp_counter = 0

    def register_show(self, ty: ref.Ty) -> str:
        if ty in self.show_ids:
            return self.show_ids[ty]
        # Register child types first so definitions are topologically ordered.
        if isinstance(ty, ref.TList):
            self.register_show(ty.elem)
        elif isinstance(ty, ref.TTuple):
            for t in ty.elems:
                self.register_show(t)
        elif isinstance(ty, ref.TRec):
            for _, ft in ty.fields:
                self.register_show(ft)
        elif isinstance(ty, ref.TTag):
            self.used_tags.add(ty)
            for _, arg_tys in ty.variants:
                for at in arg_tys:
                    self.register_show(at)
        name = f"show_t{len(self.show_order)}"
        self.show_ids[ty] = name
        self.show_order.append(ty)
        return name

    def register_empty_list(self, elem_ty: ref.Ty) -> str:
        if elem_ty in self.empty_ids:
            return self.empty_ids[elem_ty]
        self._register_ty_tags(elem_ty)
        name = f"empty_l{len(self.empty_order)}"
        self.empty_ids[elem_ty] = name
        self.empty_order.append(elem_ty)
        return name

    def _register_ty_tags(self, ty: ref.Ty) -> None:
        if isinstance(ty, ref.TTag):
            self.used_tags.add(ty)
            for _, args in ty.variants:
                for a in args:
                    self._register_ty_tags(a)
        elif isinstance(ty, ref.TList):
            self._register_ty_tags(ty.elem)
        elif isinstance(ty, ref.TTuple):
            for e in ty.elems:
                self._register_ty_tags(e)
        elif isinstance(ty, ref.TRec):
            for _, ft in ty.fields:
                self._register_ty_tags(ft)
        elif isinstance(ty, ref.TFn):
            for p in ty.params:
                self._register_ty_tags(p)
            self._register_ty_tags(ty.ret)

    def emit_expr(self, expr: ref.Expr, indent: int = 0) -> str:
        if isinstance(expr, ref.EU8):
            return f"{expr.val}.U8"
        if isinstance(expr, ref.EU64):
            if expr.runtime_z:
                return f"({expr.val}.U64 + z)"
            return f"{expr.val}.U64"
        if isinstance(expr, ref.EBool):
            return "Bool.True" if expr.val else "Bool.False"
        if isinstance(expr, ref.EStr):
            if self.in_helper:
                return f"Str.concat({esc_str(expr.val)}, \"\")"
            self.uses_mk_str = True
            return f"mk_str({esc_str(expr.val)})"
        if isinstance(expr, ref.EVar):
            return f"${expr.name}" if expr.is_mut else expr.name
        if isinstance(expr, ref.EBinOp):
            ls = self.emit_expr(expr.left, indent)
            rs = self.emit_expr(expr.right, indent)
            return f"({ls} {expr.op} {rs})"
        if isinstance(expr, ref.ESubSat):
            ls = self.emit_expr(expr.left, indent)
            rs = self.emit_expr(expr.right, indent)
            return f"(if ({ls} >= {rs}) ({ls} - {rs}) else 0.U64)"
        if isinstance(expr, ref.EAddU8Safe):
            ls = self.emit_expr(expr.left, indent)
            rs = self.emit_expr(expr.right, indent)
            return f"(({ls}).to_u64() + ({rs}).to_u64()).to_u8_wrap()"
        if isinstance(expr, ref.ENot):
            return f"!({self.emit_expr(expr.expr, indent)})"
        if isinstance(expr, ref.EStrConcat):
            return f"Str.concat({self.emit_expr(expr.left, indent)}, {self.emit_expr(expr.right, indent)})"
        if isinstance(expr, ref.EStrLen):
            return f"({self.emit_expr(expr.expr, indent)}).count_utf8_bytes()"
        if isinstance(expr, ref.EU64ToStr):
            return f"({self.emit_expr(expr.expr, indent)}).to_str()"
        if isinstance(expr, ref.EU8ToStr):
            return f"({self.emit_expr(expr.expr, indent)}).to_str()"
        if isinstance(expr, ref.EU8ToU64):
            return f"({self.emit_expr(expr.expr, indent)}).to_u64()"
        if isinstance(expr, ref.EListLit):
            if not expr.items:
                if self.in_helper:
                    return "[]"
                return self.register_empty_list(expr.elem_ty)
            inner = ", ".join(self.emit_expr(it, indent) for it in expr.items)
            return f"[{inner}]"
        if isinstance(expr, ref.EListAppend):
            return f"({self.emit_expr(expr.lst, indent)}).append({self.emit_expr(expr.item, indent)})"
        if isinstance(expr, ref.EListConcat):
            return f"({self.emit_expr(expr.left, indent)}).concat({self.emit_expr(expr.right, indent)})"
        if isinstance(expr, ref.EListLen):
            return f"({self.emit_expr(expr.lst, indent)}).len()"
        if isinstance(expr, ref.ERecLit):
            inner = ", ".join(f"{k}: {self.emit_expr(v, indent)}" for k, v in expr.fields)
            return "{ " + inner + " }" if inner else "{}"
        if isinstance(expr, ref.ERecField):
            base_s = self.emit_expr(expr.rec, indent)
            if isinstance(expr.rec, ref.EVar):
                return f"{base_s}.{expr.field}"
            return f"({base_s}).{expr.field}"
        if isinstance(expr, ref.ERecUpdate):
            base_s = self.emit_expr(expr.base, indent)
            if not isinstance(expr.base, (ref.EVar, ref.ERecField)):
                base_s = f"({base_s})"
            upds = ", ".join(f"{k}: {self.emit_expr(v, indent)}" for k, v in expr.updates)
            return "{ .." + base_s + ", " + upds + " }"
        if isinstance(expr, ref.ETupLit):
            inner = ", ".join(self.emit_expr(e, indent) for e in expr.elems)
            return f"({inner})"
        if isinstance(expr, ref.ETupIdx):
            base_s = self.emit_expr(expr.tup, indent)
            if isinstance(expr.tup, ref.EVar):
                return f"{base_s}.{expr.idx}"
            return f"({base_s}).{expr.idx}"
        if isinstance(expr, ref.ETagLit):
            self.used_tags.add(expr.tag_ty)
            cname = f"mk_{expr.tag_ty.alias}_{expr.tag}"
            if not expr.args:
                return cname
            inner = ", ".join(self.emit_expr(a, indent) for a in expr.args)
            return f"{cname}({inner})"
        if isinstance(expr, ref.ELambda):
            ps = ", ".join(p for p, _ in expr.params)
            body_s = self.emit_expr(expr.body, indent)
            return f"(|{ps}| {body_s})"
        if isinstance(expr, ref.ECall):
            fn_s = self.emit_expr(expr.fn_expr, indent)
            if not isinstance(expr.fn_expr, (ref.EVar, ref.ERecField)):
                fn_s = f"({fn_s})"
            args_s = ", ".join(self.emit_expr(a, indent) for a in expr.args)
            return f"{fn_s}({args_s})"
        if isinstance(expr, ref.EHelperCall):
            args_s = ", ".join(self.emit_expr(a, indent) for a in expr.args)
            qual = f"{expr.mod}.{expr.name}" if expr.mod else expr.name
            return f"{qual}({args_s})"
        if isinstance(expr, ref.EIf):
            pad = "\t" * indent
            pad1 = "\t" * (indent + 1)
            cs = self.emit_expr(expr.cond, indent)
            ts = self.emit_expr(expr.then_br, indent + 1)
            es = self.emit_expr(expr.else_br, indent + 1)
            return f"if {cs} {{\n{pad1}{ts}\n{pad}}} else {{\n{pad1}{es}\n{pad}}}"
        if isinstance(expr, ref.EMatch):
            pad = "\t" * indent
            pad1 = "\t" * (indent + 1)
            sc = self.emit_expr(expr.scrutinee, indent)
            lines = [f"match {sc} {{"]
            for arm in expr.arms:
                ps = emit_pat(arm.pat)
                gs = f" if {self.emit_expr(arm.guard, indent + 1)}" if arm.guard is not None else ""
                bs = self.emit_expr(arm.body, indent + 1)
                lines.append(f"{pad1}{ps}{gs} => {bs}")
            lines.append(f"{pad}}}")
            return "\n".join(lines)
        if isinstance(expr, ref.EBlock):
            pad = "\t" * indent
            pad1 = "\t" * (indent + 1)
            lines = ["{"]
            for st in expr.stmts:
                lines.extend(self.emit_stmt(st, indent + 1))
            lines.append(f"{pad1}{self.emit_expr(expr.result, indent + 1)}")
            lines.append(f"{pad}}}")
            return "\n".join(lines)
        if isinstance(expr, ref.EShow):
            fn = self.register_show(expr.ty)
            return f"{fn}({self.emit_expr(expr.expr, indent)})"
        raise TypeError(f"cannot emit expr {expr!r}")

    def emit_stmt_block(self, stmts: tuple[ref.Stmt, ...], indent: int) -> list[str]:
        pad = "\t" * indent
        lines: list[str] = []
        for st in stmts:
            lines.extend(self.emit_stmt(st, indent))
        if not stmts or isinstance(stmts[-1], (ref.SLet, ref.SVarDecl, ref.SPatReassign)):
            lines.append(f"{pad}{{}}")
        return lines

    def emit_stmt(self, st: ref.Stmt, indent: int) -> list[str]:
        pad = "\t" * indent
        if isinstance(st, ref.SLet):
            lines: list[str] = []
            if st.ty_annot is not None and isinstance(st.pat, ref.PVar) and not st.pat.is_mut:
                self._register_ty_tags(st.ty_annot)
                lines.append(f"{pad}{st.pat.name} : {emit_ty(st.ty_annot)}")
            lines.append(f"{pad}{emit_pat(st.pat)} = {self.emit_expr(st.rhs, indent)}")
            return lines
        if isinstance(st, ref.SVarDecl):
            if st.ty_annot is not None:
                self._register_ty_tags(st.ty_annot)
                self.tmp_counter += 1
                tmp = f"init_{st.name}_{self.tmp_counter}"
                return [
                    f"{pad}{tmp} : {emit_ty(st.ty_annot)}",
                    f"{pad}{tmp} = {self.emit_expr(st.rhs, indent)}",
                    f"{pad}var ${st.name} = {tmp}",
                ]
            return [f"{pad}var ${st.name} = {self.emit_expr(st.rhs, indent)}"]
        if isinstance(st, ref.SVarAssign):
            return [f"{pad}${st.name} = {self.emit_expr(st.rhs, indent)}"]
        if isinstance(st, ref.SPatReassign):
            return [f"{pad}{emit_pat(st.pat)} = {self.emit_expr(st.rhs, indent)}"]
        if isinstance(st, ref.SWhile):
            lines = [f"{pad}while {self.emit_expr(st.cond, indent)} {{"]
            lines.extend(self.emit_stmt_block(st.body, indent + 1))
            lines.append(f"{pad}}}")
            return lines
        if isinstance(st, ref.SFor):
            lines = [f"{pad}for {emit_pat(st.binder)} in {self.emit_expr(st.iterable, indent)} {{"]
            lines.extend(self.emit_stmt_block(st.body, indent + 1))
            lines.append(f"{pad}}}")
            return lines
        if isinstance(st, ref.SIfStmt):
            lines = [f"{pad}if {self.emit_expr(st.cond, indent)} {{"]
            lines.extend(self.emit_stmt_block(st.then_body, indent + 1))
            lines.append(f"{pad}}} else {{")
            lines.extend(self.emit_stmt_block(st.else_body, indent + 1))
            lines.append(f"{pad}}}")
            return lines
        if isinstance(st, ref.SMatchStmt):
            lines = [f"{pad}match {self.emit_expr(st.scrutinee, indent)} {{"]
            pad1 = "\t" * (indent + 1)
            for arm in st.arms:
                ps = emit_pat(arm.pat)
                gs = f" if {self.emit_expr(arm.guard, indent + 1)}" if arm.guard is not None else ""
                lines.append(f"{pad1}{ps}{gs} => {{")
                lines.extend(self.emit_stmt_block(arm.body, indent + 2))
                lines.append(f"{pad1}}}")
            lines.append(f"{pad}}}")
            return lines
        if isinstance(st, ref.SBreak):
            return [f"{pad}break"]
        if isinstance(st, ref.SReturn):
            return [f"{pad}return {self.emit_expr(st.expr, indent)}"]
        raise TypeError(f"cannot emit stmt {st!r}")

    def emit_show_defs(self) -> list[str]:
        out: list[str] = []
        for ty in self.show_order:
            name = self.show_ids[ty]
            out.append(f"{name} : {emit_ty(ty)} -> Str")
            if isinstance(ty, (ref.TU8, ref.TU64)):
                out.append(f"{name} = |v| v.to_str()")
            elif isinstance(ty, ref.TBool):
                out.append(f'{name} = |v| if v "T" else "F"')
            elif isinstance(ty, ref.TStr):
                out.append(f"{name} = |v| v")
            elif isinstance(ty, ref.TList):
                child = self.show_ids[ty.elem]
                out.append(
                    f'{name} = |xs| Str.concat("[", Str.concat(Str.join_with(xs.map({child}), ","), "]"))'
                )
            elif isinstance(ty, ref.TTuple):
                parts = ", ".join(f"{self.show_ids[t]}(v.{i})" for i, t in enumerate(ty.elems))
                out.append(
                    f'{name} = |v| Str.concat("(", Str.concat(Str.join_with([{parts}], ","), ")"))'
                )
            elif isinstance(ty, ref.TRec):
                parts = ", ".join(
                    f'Str.concat("{k}=", {self.show_ids[ft]}(v.{k}))' for k, ft in ty.fields
                )
                out.append(
                    f'{name} = |v| Str.concat("{{", Str.concat(Str.join_with([{parts}], ","), "}}"))'
                )
            elif isinstance(ty, ref.TTag):
                out.append(f"{name} = |v| match v {{")
                for vname, arg_tys in ty.variants:
                    if not arg_tys:
                        out.append(f'\t{vname} => "{vname}"')
                    else:
                        bnames = [f"a{i}" for i in range(len(arg_tys))]
                        pats = ", ".join(bnames)
                        shown = ", ".join(f"{self.show_ids[t]}({b})" for b, t in zip(bnames, arg_tys))
                        out.append(
                            f'\t{vname}({pats}) => Str.concat("{vname}(", Str.concat(Str.join_with([{shown}], ","), ")"))'
                        )
                out.append("}")
            else:
                raise TypeError(f"cannot emit show for {ty!r}")
            out.append("")
        return out

    def emit_empty_list_defs(self) -> list[str]:
        out: list[str] = []
        for elem_ty in self.empty_order:
            name = self.empty_ids[elem_ty]
            out.append(f"{name} : List({emit_ty(elem_ty)})")
            out.append(f"{name} = []")
            out.append("")
        return out

    def emit_tag_defs(self, tag_aliases: list[ref.TTag]) -> list[str]:
        out: list[str] = []
        emitted: set[str] = set()
        for t in tag_aliases:
            if t not in self.used_tags or t.alias in emitted:
                continue
            emitted.add(t.alias)
            vparts = []
            for vname, arg_tys in t.variants:
                if not arg_tys:
                    vparts.append(vname)
                else:
                    vparts.append(f"{vname}(" + ", ".join(emit_ty(a) for a in arg_tys) + ")")
            out.append(f"{t.alias} : [" + ", ".join(vparts) + "]")
            out.append("")
            for vname, arg_tys in t.variants:
                cname = f"mk_{t.alias}_{vname}"
                if not arg_tys:
                    out.append(f"{cname} : {t.alias}")
                    out.append(f"{cname} = {vname}")
                else:
                    sig = ", ".join(emit_ty(a) for a in arg_tys) + f" -> {t.alias}"
                    ps = ", ".join(f"x{i}" for i in range(len(arg_tys)))
                    out.append(f"{cname} : {sig}")
                    out.append(f"{cname} = |{ps}| {vname}({ps})")
                out.append("")
        return out


def _emit_func_def(fn: ref.FuncDef, ctx: _EmitCtx, indent: int) -> list[str]:
    pad = "\t" * indent
    sig = emit_sig_params(fn.param_tys, fn.ret_ty)
    pats = ", ".join(emit_pat(p) for p in fn.param_pats)
    body_s = ctx.emit_expr(fn.body, indent)
    return [
        f"{pad}{fn.name} : {sig}",
        f"{pad}{fn.name} = |{pats}| {body_s}",
        "",
    ]


def emit_modules(prog: ref.Prog) -> tuple[str, str]:
    """Emit `(Helper.roc, app.roc)` for `prog`."""
    # 1. Helper.roc
    hctx = _EmitCtx(in_helper=True)
    hlines = [f"# Generated by record-pattern-mut (seed {prog.seed})", "", "Helper :: [].{"]
    for fn in prog.helper_funcs:
        hlines.extend(_emit_func_def(fn, hctx, indent=1))
    hlines.append("}")
    helper_src = "\n".join(hlines) + "\n"

    # 2. app.roc (emit cases and local funcs first so ctx collects all needed show/empty/tag helpers)
    actx = _EmitCtx(in_helper=False)
    local_blocks: list[str] = []
    for fn in prog.local_funcs:
        local_blocks.extend(_emit_func_def(fn, actx, indent=0))

    case_blocks: list[str] = []
    for c in prog.cases:
        case_blocks.append(f"case_{c.case_id} : U64 -> Str")
        case_blocks.append(f"case_{c.case_id} = |z| {{")
        for st in c.stmts:
            case_blocks.extend(actx.emit_stmt(st, indent=1))
        res_s = actx.emit_expr(c.result, indent=1)
        case_blocks.append(f"\t{res_s}")
        case_blocks.append("}")
        case_blocks.append("")

    header: list[str] = [f"# Generated by record-pattern-mut (seed {prog.seed})", ""]
    if prog.helper_funcs:
        header.append("import Helper")
        header.append("")

    if actx.uses_mk_str:
        header.extend(["mk_str : Str -> Str", "mk_str = |s| s", ""])

    # Register tag types referenced by tag aliases even if only via nested record/list fields.
    all_tags = list(prog.tag_aliases)
    for t in list(actx.used_tags):
        if t not in all_tags:
            all_tags.append(t)

    header.extend(actx.emit_tag_defs(all_tags))
    header.extend(actx.emit_empty_list_defs())
    header.extend(actx.emit_show_defs())

    main_lines = [
        "main! = |args| {",
        "\tz = args.len() * 0.U64",
        "\tlines = [",
    ]
    for c in prog.cases:
        main_lines.append(f'\t\tStr.concat("c{c.case_id} ", case_{c.case_id}(z)),')
    main_lines.extend([
        "\t]",
        '\techo!(Str.join_with(lines, "\\n"))',
        "\tOk({})",
        "}",
    ])

    app_src = "\n".join(header + local_blocks + case_blocks + main_lines) + "\n"
    return helper_src, app_src


# --------------------------------------------------------------------------------------------- Compositional Generator

SHORT_STRS = ["a", "ok", "hi", "go", "xy", "q7", "m1", "k2"]
LONG_STRS = [
    "heap_alpha_0123456789_abcdef_long",
    "heap_beta_9876543210_zyxwvu_payload",
    "heap_gamma_record_update_refcount_01",
    "heap_delta_pattern_guard_binding_02",
    "heap_omega_closure_capture_state_03",
    "heap_sigma_loop_mutation_snapshot_04",
]
SUFFIXES = ["_x", "_ok", "_heap_suffix_0123456789abcdef", "_m", "_upd_9999999999999999"]


def _rand_str(rng: random.Random) -> str:
    # Mix short SSO strings and long heap-allocated RC strings.
    if rng.random() < 0.45:
        return rng.choice(SHORT_STRS) + str(rng.randint(0, 9))
    return rng.choice(LONG_STRS) + "_" + str(rng.randint(10, 99))


def _make_tag_aliases(rng: random.Random) -> list[ref.TTag]:
    """Randomly generate 2 closed tag union types per seed mixing scalars, RC values, and records."""
    sub_rec = ref.make_rec_ty([
        ("p", ref.U8_TY),
        ("q", ref.STR_TY),
        ("n", ref.U64_TY),
    ])
    # Tag0 always has the classic [A(U64), B(Str, List(U64)), C] shape or a slight variant
    # plus a 4th randomized variant on half the seeds.
    variants0: list[tuple[str, tuple[ref.Ty, ...]]] = [
        ("A", (ref.U64_TY,)),
        ("B", (ref.STR_TY, ref.TList(ref.U64_TY))),
        ("C", ()),
    ]
    if rng.random() < 0.6:
        extra_payload = rng.choice([
            (sub_rec,),
            (ref.TTuple((ref.U8_TY, ref.STR_TY)),),
            (ref.BOOL_TY, ref.U64_TY),
        ])
        variants0.append(("D", extra_payload))
    tag0 = ref.TTag("Tag0", tuple(variants0))

    # Tag1 mixes tuple, record, list, and unit variants.
    variants1: list[tuple[str, tuple[ref.Ty, ...]]] = [
        ("Left", (ref.U64_TY, ref.STR_TY)),
        ("Right", (ref.STR_TY, ref.U64_TY)),
        ("Boxed", (sub_rec,)),
        ("Empty", ()),
    ]
    tag1 = ref.TTag("Tag1", tuple(variants1))
    return [tag0, tag1]


def _make_rec_schemas(rng: random.Random, tag0: ref.TTag, tag1: ref.TTag) -> list[ref.TRec]:
    """Generate 3–4 distinct multi-field record schemas sharing core open-row fields
    and differing in extra fields sorting before, between, and after the core fields."""
    sub_rec = ref.make_rec_ty([
        ("p", ref.U8_TY),
        ("q", ref.STR_TY),
        ("n", ref.U64_TY),
    ])
    core = {
        "b": ref.U8_TY,
        "flag": ref.BOOL_TY,
        "k": ref.U64_TY,
        "lbl": ref.STR_TY,
        "nums": ref.TList(ref.U64_TY),
    }
    extra_pool: list[tuple[str, ref.Ty]] = [
        ("a_pad", ref.U8_TY),
        ("a_txt", ref.STR_TY),
        ("c_sub", sub_rec),
        ("e_pair", ref.TTuple((ref.U8_TY, ref.STR_TY))),
        ("m_tag", tag0),
        ("t_alt", tag1),
        ("z_flag", ref.BOOL_TY),
        ("z_nums", ref.TList(ref.U64_TY)),
        ("z_tag", tag0),
    ]
    schemas: list[ref.TRec] = []
    seen: set[ref.TRec] = set()
    # Ensure at least one schema has nested record + nested tag + leading U8/Str + trailing List/Bool.
    for idx in range(4):
        fields = dict(core)
        if idx == 0:
            picks = rng.sample(extra_pool, k=3)
            # Guarantee at least one nested record or tag
            if not any(k in ("c_sub", "m_tag", "z_tag") for k, _ in picks):
                picks[0] = ("c_sub", sub_rec)
            if not any(k in ("m_tag", "z_tag") for k, _ in picks):
                picks[1] = ("m_tag", tag0)
        else:
            picks = rng.sample(extra_pool, k=rng.randint(2, 4))
        for k, ft in picks:
            fields[k] = ft
        rec_ty = ref.make_rec_ty(fields)
        if rec_ty not in seen:
            seen.add(rec_ty)
            schemas.append(rec_ty)
    return schemas


def _make_helper_funcs(rng: random.Random) -> list[ref.FuncDef]:
    """Generate cross-module row-polymorphic, generic HOF, match, and loop helpers in `Helper.roc`."""
    r_var = ref.TRowVar("r")
    a_var = ref.TTyVar("a")

    open_k = ref.TRowRec((("k", ref.U64_TY),), "r")
    open_lbl = ref.TRowRec((("lbl", ref.STR_TY),), "r")
    open_nums = ref.TRowRec((("nums", ref.TList(ref.U64_TY)),), "r")
    open_kl = ref.TRowRec((("k", ref.U64_TY), ("lbl", ref.STR_TY)), "r")
    open_multi = ref.TRowRec(
        (("b", ref.U8_TY), ("flag", ref.BOOL_TY), ("k", ref.U64_TY), ("lbl", ref.STR_TY)),
        "r",
    )

    u8_step = rng.randint(1, 7)
    bonus = rng.randint(2, 9)
    probe_thresh = rng.randint(5, 18)

    funcs: list[ref.FuncDef] = [
        # 1. Row-polymorphic scalar field update
        ref.FuncDef(
            name="upd_k",
            mod="Helper",
            param_pats=(ref.PVar("rec", open_k), ref.PVar("delta", ref.U64_TY)),
            param_tys=(open_k, ref.U64_TY),
            ret_ty=open_k,
            body=ref.ERecUpdate(
                ref.EVar("rec"),
                (("k", ref.EBinOp("+", ref.ERecField(ref.EVar("rec"), "k"), ref.EVar("delta"))),),
            ),
        ),
        # 2. Row-polymorphic RC Str field update
        ref.FuncDef(
            name="upd_lbl",
            mod="Helper",
            param_pats=(ref.PVar("rec", open_lbl), ref.PVar("suf", ref.STR_TY)),
            param_tys=(open_lbl, ref.STR_TY),
            ret_ty=open_lbl,
            body=ref.ERecUpdate(
                ref.EVar("rec"),
                (("lbl", ref.EStrConcat(ref.ERecField(ref.EVar("rec"), "lbl"), ref.EVar("suf"))),),
            ),
        ),
        # 3. Row-polymorphic RC List(U64) field update
        ref.FuncDef(
            name="upd_nums",
            mod="Helper",
            param_pats=(ref.PVar("rec", open_nums), ref.PVar("v", ref.U64_TY)),
            param_tys=(open_nums, ref.U64_TY),
            ret_ty=open_nums,
            body=ref.ERecUpdate(
                ref.EVar("rec"),
                (("nums", ref.EListAppend(ref.ERecField(ref.EVar("rec"), "nums"), ref.EVar("v"))),),
            ),
        ),
        # 4. Row-polymorphic multi-field update mixing U8, Bool, U64, Str
        ref.FuncDef(
            name="upd_multi",
            mod="Helper",
            param_pats=(
                ref.PVar("rec", open_multi),
                ref.PVar("delta", ref.U64_TY),
                ref.PVar("suf", ref.STR_TY),
            ),
            param_tys=(open_multi, ref.U64_TY, ref.STR_TY),
            ret_ty=open_multi,
            body=ref.ERecUpdate(
                ref.EVar("rec"),
                (
                    ("b", ref.EAddU8Safe(ref.ERecField(ref.EVar("rec"), "b"), ref.EU8(u8_step))),
                    ("flag", ref.ENot(ref.ERecField(ref.EVar("rec"), "flag"))),
                    ("k", ref.EBinOp("+", ref.ERecField(ref.EVar("rec"), "k"), ref.EVar("delta"))),
                    ("lbl", ref.EStrConcat(ref.ERecField(ref.EVar("rec"), "lbl"), ref.EVar("suf"))),
                ),
            ),
        ),
        # 5. Row-polymorphic rest-record extraction (`{ k: _, ..rest } -> r`)
        ref.FuncDef(
            name="drop_k",
            mod="Helper",
            param_pats=(
                ref.PRec((("k", ref.PWild()),), has_rest=True, rest_name="rest", rest_ty=r_var),
            ),
            param_tys=(open_k,),
            ret_ty=r_var,
            body=ref.EVar("rest"),
        ),
        # 6. Row-polymorphic split returning fields + rest record
        ref.FuncDef(
            name="split_kl",
            mod="Helper",
            param_pats=(
                ref.PRec(
                    (("k", ref.PVar("k", ref.U64_TY)), ("lbl", ref.PVar("lbl", ref.STR_TY))),
                    has_rest=True,
                    rest_name="rest",
                    rest_ty=r_var,
                ),
            ),
            param_tys=(open_kl,),
            ret_ty=ref.TTuple((ref.U64_TY, ref.STR_TY, r_var)),
            body=ref.ETupLit((ref.EVar("k"), ref.EVar("lbl"), ref.EVar("rest"))),
        ),
        # 7. Generic HOF applying a closure once
        ref.FuncDef(
            name="apply_poly",
            mod="Helper",
            param_pats=(ref.PVar("x", a_var), ref.PVar("f", ref.TFn((a_var,), a_var))),
            param_tys=(a_var, ref.TFn((a_var,), a_var)),
            ret_ty=a_var,
            body=ref.ECall(ref.EVar("f"), (ref.EVar("x"),)),
        ),
        # 8. Generic HOF applying a closure twice (tests closure RC reuse & chained updates)
        ref.FuncDef(
            name="apply_twice",
            mod="Helper",
            param_pats=(ref.PVar("x", a_var), ref.PVar("f", ref.TFn((a_var,), a_var))),
            param_tys=(a_var, ref.TFn((a_var,), a_var)),
            ret_ty=a_var,
            body=ref.ECall(ref.EVar("f"), (ref.ECall(ref.EVar("f"), (ref.EVar("x"),)),)),
        ),
        # 9. Row-polymorphic HOF taking a record updater closure
        ref.FuncDef(
            name="apply_rec",
            mod="Helper",
            param_pats=(ref.PVar("rec", open_k), ref.PVar("f", ref.TFn((open_k,), open_k))),
            param_tys=(open_k, ref.TFn((open_k,), open_k)),
            ret_ty=open_k,
            body=ref.ECall(ref.EVar("f"), (ref.EVar("rec"),)),
        ),
        # 10. Row-polymorphic fold with mutable `$acc` and `for` loop across module boundary
        ref.FuncDef(
            name="fold_rec",
            mod="Helper",
            param_pats=(
                ref.PVar("init", open_k),
                ref.PVar("xs", ref.TList(ref.U64_TY)),
                ref.PVar("step", ref.TFn((open_k, ref.U64_TY), open_k)),
            ),
            param_tys=(open_k, ref.TList(ref.U64_TY), ref.TFn((open_k, ref.U64_TY), open_k)),
            ret_ty=open_k,
            body=ref.EBlock(
                stmts=(
                    ref.SVarDecl("acc", ref.EVar("init")),
                    ref.SFor(
                        binder=ref.PVar("x", ref.U64_TY),
                        iterable=ref.EVar("xs"),
                        body=(
                            ref.SVarAssign(
                                "acc",
                                ref.ECall(ref.EVar("step"), (ref.EVar("acc", is_mut=True), ref.EVar("x"))),
                            ),
                        ),
                    ),
                ),
                result=ref.EVar("acc", is_mut=True),
            ),
        ),
        # 11. Cross-module closure factory returning a row-polymorphic record updater
        ref.FuncDef(
            name="make_updater",
            mod="Helper",
            param_pats=(ref.PVar("delta", ref.U64_TY), ref.PVar("suf", ref.STR_TY)),
            param_tys=(ref.U64_TY, ref.STR_TY),
            ret_ty=ref.TFn((open_kl,), open_kl),
            body=ref.ELambda(
                params=(("rec", open_kl),),
                body=ref.ERecUpdate(
                    ref.EVar("rec"),
                    (
                        ("k", ref.EBinOp("+", ref.ERecField(ref.EVar("rec"), "k"), ref.EVar("delta"))),
                        ("lbl", ref.EStrConcat(ref.ERecField(ref.EVar("rec"), "lbl"), ref.EVar("suf"))),
                    ),
                ),
            ),
        ),
        # 12. Cross-module list rest + `as` + `if` guard match helper
        ref.FuncDef(
            name="list_probe",
            mod="Helper",
            param_pats=(ref.PVar("xs", ref.TList(ref.U64_TY)), ref.PVar("bias", ref.U64_TY)),
            param_tys=(ref.TList(ref.U64_TY), ref.U64_TY),
            ret_ty=ref.TTuple((ref.U64_TY, ref.TList(ref.U64_TY))),
            body=ref.EMatch(
                scrutinee=ref.EVar("xs"),
                arms=(
                    ref.MatchArm(
                        pat=ref.PAs(
                            ref.PList(
                                prefix=(ref.PVar("first", ref.U64_TY),),
                                has_rest=True,
                                rest_name="mid",
                                suffix=(ref.PVar("last", ref.U64_TY),),
                                elem_ty=ref.U64_TY,
                            ),
                            name="whole",
                            ty=ref.TList(ref.U64_TY),
                        ),
                        guard=ref.EBinOp(
                            ">",
                            ref.EBinOp("+", ref.EVar("first"), ref.EVar("last")),
                            ref.EU64(probe_thresh),
                        ),
                        body=ref.ETupLit((
                            ref.EBinOp(
                                "+",
                                ref.EBinOp("+", ref.EVar("first"), ref.EVar("last")),
                                ref.EBinOp("+", ref.EListLen(ref.EVar("whole")), ref.EVar("bias")),
                            ),
                            ref.EVar("mid"),
                        )),
                    ),
                    ref.MatchArm(
                        pat=ref.PList(
                            prefix=(),
                            has_rest=True,
                            rest_name="init",
                            suffix=(ref.PVar("last", ref.U64_TY),),
                            elem_ty=ref.U64_TY,
                        ),
                        guard=None,
                        body=ref.ETupLit((
                            ref.EBinOp("+", ref.EVar("last"), ref.EU64(bonus)),
                            ref.EVar("init"),
                        )),
                    ),
                    ref.MatchArm(
                        pat=ref.PList(prefix=(), has_rest=False, elem_ty=ref.U64_TY),
                        guard=None,
                        body=ref.ETupLit((ref.EVar("bias"), ref.EListLit((), ref.U64_TY))),
                    ),
                ),
            ),
        ),
        # 13. Cross-module `for` loop with `var $sum`, `var $kept`, `break`, and early `return`
        ref.FuncDef(
            name="loop_scan",
            mod="Helper",
            param_pats=(
                ref.PVar("xs", ref.TList(ref.U64_TY)),
                ref.PVar("brk_at", ref.U64_TY),
                ref.PVar("ret_at", ref.U64_TY),
            ),
            param_tys=(ref.TList(ref.U64_TY), ref.U64_TY, ref.U64_TY),
            ret_ty=ref.TTuple((ref.U64_TY, ref.TList(ref.U64_TY))),
            body=ref.EBlock(
                stmts=(
                    ref.SVarDecl("sum", ref.EU64(0)),
                    ref.SVarDecl("kept", ref.EListLit((), ref.U64_TY), ty_annot=ref.TList(ref.U64_TY)),
                    ref.SFor(
                        binder=ref.PVar("item", ref.U64_TY),
                        iterable=ref.EVar("xs"),
                        body=(
                            ref.SIfStmt(
                                cond=ref.EBinOp("==", ref.EVar("item"), ref.EVar("ret_at")),
                                then_body=(
                                    ref.SReturn(
                                        ref.ETupLit((
                                            ref.EBinOp("+", ref.EVar("sum", is_mut=True), ref.EU64(100)),
                                            ref.EVar("kept", is_mut=True),
                                        ))
                                    ),
                                ),
                                else_body=(
                                    ref.SIfStmt(
                                        cond=ref.EBinOp(">=", ref.EVar("item"), ref.EVar("brk_at")),
                                        then_body=(ref.SBreak(),),
                                        else_body=(
                                            ref.SVarAssign(
                                                "sum",
                                                ref.EBinOp("+", ref.EVar("sum", is_mut=True), ref.EVar("item")),
                                            ),
                                            ref.SVarAssign(
                                                "kept",
                                                ref.EListAppend(ref.EVar("kept", is_mut=True), ref.EVar("item")),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
                result=ref.ETupLit((ref.EVar("sum", is_mut=True), ref.EVar("kept", is_mut=True))),
            ),
        ),
    ]
    return funcs


class _CaseBuilder:
    """Compositionally builds one typed `CaseDef` by growing a live typed scope."""

    def __init__(
        self,
        rng: random.Random,
        case_id: int,
        rec_schemas: list[ref.TRec],
        tag0: ref.TTag,
        tag1: ref.TTag,
    ) -> None:
        self.rng = rng
        self.case_id = case_id
        self.rec_schemas = rec_schemas
        self.tag0 = tag0
        self.tag1 = tag1
        self.counter = 0
        self.stmts: list[ref.Stmt] = []
        # Scope entries: (name, ty, is_mut)
        self.imm: list[tuple[str, ref.Ty]] = [("z", ref.U64_TY)]
        self.mut: list[tuple[str, ref.Ty]] = []
        # Observed expressions `(name, ty, is_mut)` checked at case end
        self.watched: list[tuple[str, ref.Ty, bool]] = []

    def fresh(self, prefix: str) -> str:
        self.counter += 1
        return f"{prefix}_{self.counter}"

    def vars_of_ty(self, ty: ref.Ty, include_mut: bool = True) -> list[tuple[str, bool]]:
        res: list[tuple[str, bool]] = [(n, False) for n, t in self.imm if t == ty]
        if include_mut:
            res.extend((n, True) for n, t in self.mut if t == ty)
        return res

    def rec_vars(self, include_mut: bool = True) -> list[tuple[str, ref.TRec, bool]]:
        res: list[tuple[str, ref.TRec, bool]] = [
            (n, t, False) for n, t in self.imm if isinstance(t, ref.TRec)
        ]
        if include_mut:
            res.extend((n, t, True) for n, t in self.mut if isinstance(t, ref.TRec))
        return res

    def core_rec_vars(self, include_mut: bool = True) -> list[tuple[str, ref.TRec, bool]]:
        core_keys = {"b", "flag", "k", "lbl", "nums"}
        return [
            (n, t, m)
            for n, t, m in self.rec_vars(include_mut=include_mut)
            if core_keys.issubset(t.field_map().keys())
        ]

    def list_u64_vars(self, include_mut: bool = True) -> list[tuple[str, bool]]:
        return self.vars_of_ty(ref.TList(ref.U64_TY), include_mut=include_mut)

    def tag_vars(self, tag_ty: ref.TTag | None = None, include_mut: bool = True) -> list[tuple[str, ref.TTag, bool]]:
        res: list[tuple[str, ref.TTag, bool]] = []
        for n, t in self.imm:
            if isinstance(t, ref.TTag) and (tag_ty is None or t == tag_ty):
                res.append((n, t, False))
        if include_mut:
            for n, t in self.mut:
                if isinstance(t, ref.TTag) and (tag_ty is None or t == tag_ty):
                    res.append((n, t, True))
        return res

    def add_let(
        self,
        name: str,
        ty: ref.Ty,
        rhs: ref.Expr,
        watch: bool = False,
        annotate: bool = False,
    ) -> str:
        self.stmts.append(
            ref.SLet(ref.PVar(name, ty), rhs, ty_annot=ty if annotate else None)
        )
        self.imm.append((name, ty))
        if watch:
            self.watched.append((name, ty, False))
        return name

    def add_var(
        self,
        name: str,
        ty: ref.Ty,
        rhs: ref.Expr,
        watch: bool = False,
        annotate: bool = False,
    ) -> str:
        self.stmts.append(
            ref.SVarDecl(name, rhs, ty_annot=ty if annotate else None)
        )
        self.mut.append((name, ty))
        if watch:
            self.watched.append((name, ty, True))
        return name

    # ----------------------------------------------------------------- Recursive typed expression builder

    def gen_expr(self, ty: ref.Ty, depth: int = 2, extra_env: list[tuple[str, ref.Ty]] | None = None) -> ref.Expr:
        """Compositionally build a well-typed expression of type `ty`."""
        pool: list[tuple[str, bool]] = [(n, m) for n, m in self.vars_of_ty(ty) if n != "z"]
        if extra_env:
            pool = [(n, False) for n, t in extra_env if t == ty and n != "z"] + pool

        # Reuse an existing variable from scope when available.
        if pool and (depth <= 0 or self.rng.random() < 0.35):
            vname, is_mut = self.rng.choice(pool)
            return ref.EVar(vname, is_mut=is_mut)

        if isinstance(ty, ref.TU8):
            if depth > 0 and pool and self.rng.random() < 0.5:
                vname, is_mut = self.rng.choice(pool)
                return ref.EAddU8Safe(ref.EVar(vname, is_mut=is_mut), ref.EU8(self.rng.randint(1, 15)))
            return ref.EU8(self.rng.randint(1, 200))

        if isinstance(ty, ref.TU64):
            if depth > 0:
                kind = self.rng.choice(["lit", "add", "len", "u8", "field"])
                if kind == "add":
                    l = self.gen_expr(ref.U64_TY, depth - 1, extra_env)
                    r = ref.EU64(self.rng.randint(1, 12), runtime_z=self.rng.random() < 0.3)
                    return ref.EBinOp("+", l, r)
                if kind == "len":
                    str_pool = self.vars_of_ty(ref.STR_TY) + (
                        [(n, False) for n, t in extra_env if t == ref.STR_TY] if extra_env else []
                    )
                    if str_pool:
                        sn, sm = self.rng.choice(str_pool)
                        return ref.EStrLen(ref.EVar(sn, is_mut=sm))
                if kind == "u8":
                    u8_pool = self.vars_of_ty(ref.U8_TY) + (
                        [(n, False) for n, t in extra_env if t == ref.U8_TY] if extra_env else []
                    )
                    if u8_pool:
                        un, um = self.rng.choice(u8_pool)
                        return ref.EU8ToU64(ref.EVar(un, is_mut=um))
                if kind == "field":
                    recs = self.core_rec_vars()
                    if recs:
                        rn, _, rm = self.rng.choice(recs)
                        return ref.ERecField(ref.EVar(rn, is_mut=rm), "k")
            return ref.EU64(self.rng.randint(1, 25), runtime_z=self.rng.random() < 0.5)

        if isinstance(ty, ref.TBool):
            if depth > 0 and self.rng.random() < 0.5:
                u = self.gen_expr(ref.U64_TY, depth - 1, extra_env)
                thresh = ref.EU64(self.rng.randint(3, 20))
                op = self.rng.choice([">", "<=", "==", "!="])
                return ref.EBinOp(op, u, thresh)
            return ref.EBool(self.rng.choice([True, False]))

        if isinstance(ty, ref.TStr):
            if depth > 0 and self.rng.random() < 0.55:
                str_pool = self.vars_of_ty(ref.STR_TY) + (
                    [(n, False) for n, t in extra_env if t == ref.STR_TY] if extra_env else []
                )
                if str_pool:
                    sn, sm = self.rng.choice(str_pool)
                    return ref.EStrConcat(ref.EVar(sn, is_mut=sm), ref.EStr(self.rng.choice(SUFFIXES)))
                u = self.gen_expr(ref.U64_TY, depth - 1, extra_env)
                return ref.EStrConcat(ref.EStr(_rand_str(self.rng)), ref.EU64ToStr(u))
            return ref.EStr(_rand_str(self.rng))

        if isinstance(ty, ref.TList):
            n = self.rng.randint(0, 4) if depth > 0 else self.rng.randint(0, 2)
            items = tuple(self.gen_expr(ty.elem, max(0, depth - 1), extra_env) for _ in range(n))
            return ref.EListLit(items, ty.elem)

        if isinstance(ty, ref.TTuple):
            return ref.ETupLit(tuple(self.gen_expr(e, max(0, depth - 1), extra_env) for e in ty.elems))

        if isinstance(ty, ref.TRec):
            fexprs = tuple((k, self.gen_expr(ft, max(0, depth - 1), extra_env)) for k, ft in ty.fields)
            return ref.ERecLit(fexprs)

        if isinstance(ty, ref.TTag):
            vname, arg_tys = self.rng.choice(ty.variants)
            args = tuple(self.gen_expr(at, max(0, depth - 1), extra_env) for at in arg_tys)
            return ref.ETagLit(vname, args, ty)

        raise TypeError(f"cannot generate expr for type {ty!r}")

    # ----------------------------------------------------------------- Compositional operations

    def op_make_rec(self) -> None:
        schema = self.rng.choice(self.rec_schemas)
        # Build a fresh record with runtime `z`-tainted fields.
        fexprs: list[tuple[str, ref.Expr]] = []
        for k, ft in schema.fields:
            if k == "k":
                fexprs.append((k, ref.EU64(self.rng.randint(2, 20), runtime_z=True)))
            else:
                fexprs.append((k, self.gen_expr(ft, depth=1)))
        name = self.fresh("rec")
        self.add_let(name, schema, ref.ERecLit(tuple(fexprs)), watch=True)

    def op_local_rec_update(self) -> None:
        recs = self.rec_vars()
        if not recs:
            self.op_make_rec()
            recs = self.rec_vars()
        rname, rty, rmut = self.rng.choice(recs)
        fmap = rty.field_map()
        fnames = list(fmap.keys())
        k_upd = self.rng.randint(1, min(3, len(fnames)))
        chosen = self.rng.sample(fnames, k=k_upd)

        def build_updates(base_expr: ref.Expr, fields_to_upd: list[str]) -> ref.Expr:
            upds: list[tuple[str, ref.Expr]] = []
            for fn in fields_to_upd:
                ft = fmap[fn]
                if isinstance(ft, ref.TRec) and self.rng.random() < 0.7:
                    # Nested record update `{ ..r, c_sub: { ..r.c_sub, ... } }`!
                    sub_fields = list(ft.field_map().keys())
                    sub_pick = self.rng.sample(sub_fields, k=self.rng.randint(1, len(sub_fields)))
                    sub_upds = tuple((sf, self.gen_expr(ft.field_map()[sf], depth=1)) for sf in sub_pick)
                    upds.append((fn, ref.ERecUpdate(ref.ERecField(base_expr, fn), sub_upds)))
                elif ft == ref.STR_TY and self.rng.random() < 0.7:
                    upds.append((fn, ref.EStrConcat(ref.ERecField(base_expr, fn), ref.EStr(self.rng.choice(SUFFIXES)))))
                elif ft == ref.TList(ref.U64_TY) and self.rng.random() < 0.7:
                    upds.append((fn, ref.EListAppend(ref.ERecField(base_expr, fn), self.gen_expr(ref.U64_TY, depth=1))))
                else:
                    upds.append((fn, self.gen_expr(ft, depth=1)))
            return ref.ERecUpdate(base_expr, tuple(upds))

        expr = build_updates(ref.EVar(rname, is_mut=rmut), chosen)
        # 50% chance to chain a second record update directly onto the first!
        if self.rng.random() < 0.5:
            chosen2 = self.rng.sample(fnames, k=self.rng.randint(1, min(2, len(fnames))))
            upds2 = tuple((fn, self.gen_expr(fmap[fn], depth=1)) for fn in chosen2)
            expr = ref.ERecUpdate(expr, upds2)

        out = self.fresh("rupd")
        self.add_let(out, rty, expr, watch=True)

    def op_cross_module_poly_update(self) -> None:
        recs = self.core_rec_vars()
        if not recs:
            self.op_make_rec()
            recs = self.core_rec_vars()
        rname, rty, rmut = self.rng.choice(recs)
        base = ref.EVar(rname, is_mut=rmut)

        variant = self.rng.choice([
            "upd_k",
            "upd_lbl",
            "upd_nums",
            "upd_multi",
            "make_updater",
            "apply_poly_clo",
            "apply_twice_clo",
            "apply_rec_clo",
            "fold_rec_clo",
        ])

        if variant == "upd_k":
            expr: ref.Expr = ref.EHelperCall("Helper", "upd_k", (base, self.gen_expr(ref.U64_TY, depth=1)))
        elif variant == "upd_lbl":
            expr = ref.EHelperCall("Helper", "upd_lbl", (base, ref.EStr(self.rng.choice(SUFFIXES))))
        elif variant == "upd_nums":
            expr = ref.EHelperCall("Helper", "upd_nums", (base, self.gen_expr(ref.U64_TY, depth=1)))
        elif variant == "upd_multi":
            expr = ref.EHelperCall(
                "Helper",
                "upd_multi",
                (base, self.gen_expr(ref.U64_TY, depth=1), ref.EStr(self.rng.choice(SUFFIXES))),
            )
        elif variant == "make_updater":
            u_call = ref.EHelperCall(
                "Helper",
                "make_updater",
                (self.gen_expr(ref.U64_TY, depth=1), ref.EStr(self.rng.choice(SUFFIXES))),
            )
            expr = ref.ECall(u_call, (base,))
        elif variant in ("apply_poly_clo", "apply_twice_clo", "apply_rec_clo"):
            # Build a closure that captures a live Str/U64 from scope and updates the record!
            cap_str = self.gen_expr(ref.STR_TY, depth=1)
            cap_s_var = self.fresh("cap_s")
            self.add_let(cap_s_var, ref.STR_TY, cap_str, watch=False)
            cap_n = self.gen_expr(ref.U64_TY, depth=1)
            cap_n_var = self.fresh("cap_n")
            self.add_let(cap_n_var, ref.U64_TY, cap_n, watch=False)

            p = self.fresh("rx")
            updates: list[tuple[str, ref.Expr]] = [
                ("k", ref.EBinOp("+", ref.ERecField(ref.EVar(p), "k"), ref.EVar(cap_n_var))),
                ("lbl", ref.EStrConcat(ref.ERecField(ref.EVar(p), "lbl"), ref.EVar(cap_s_var))),
            ]
            # For `apply_poly` / `apply_twice`, also update a schema-specific non-core field if present!
            if variant != "apply_rec_clo":
                extra_fields = [k for k in rty.field_map() if k not in ("b", "flag", "k", "lbl", "nums")]
                if extra_fields:
                    ef = self.rng.choice(extra_fields)
                    updates.append((ef, self.gen_expr(rty.field_map()[ef], depth=1)))
            clo = ref.ELambda(((p, rty),), ref.ERecUpdate(ref.EVar(p), tuple(updates)))
            hname = {
                "apply_poly_clo": "apply_poly",
                "apply_twice_clo": "apply_twice",
                "apply_rec_clo": "apply_rec",
            }[variant]
            expr = ref.EHelperCall("Helper", hname, (base, clo))
        else:
            # fold_rec with a closure capturing heap Str + updating open record inside Helper's `for` loop!
            xs_expr = self.gen_expr(ref.TList(ref.U64_TY), depth=1)
            cap_s_var = self.fresh("fold_s")
            self.add_let(cap_s_var, ref.STR_TY, ref.EStr(self.rng.choice(SUFFIXES)), watch=False)
            pa = self.fresh("ra")
            pv = self.fresh("rv")
            clo = ref.ELambda(
                ((pa, rty), (pv, ref.U64_TY)),
                ref.ERecUpdate(
                    ref.EVar(pa),
                    (
                        ("k", ref.EBinOp("+", ref.ERecField(ref.EVar(pa), "k"), ref.EVar(pv))),
                        ("lbl", ref.EStrConcat(ref.ERecField(ref.EVar(pa), "lbl"), ref.EVar(cap_s_var))),
                        ("nums", ref.EListAppend(ref.ERecField(ref.EVar(pa), "nums"), ref.EVar(pv))),
                    ),
                ),
            )
            expr = ref.EHelperCall("Helper", "fold_rec", (base, xs_expr, clo))

        out = self.fresh("hrec")
        self.add_let(out, rty, expr, watch=True)

    def op_row_rest_destructure(self) -> None:
        recs = self.core_rec_vars()
        if not recs:
            self.op_make_rec()
            recs = self.core_rec_vars()
        rname, rty, rmut = self.rng.choice(recs)
        fmap = rty.field_map()
        choice = self.rng.choice(["local_rest", "helper_drop_k", "helper_split_kl"])

        if choice == "local_rest":
            drop_fields = self.rng.sample(list(fmap.keys()), k=self.rng.randint(1, 2))
            rest_fields = {k: v for k, v in fmap.items() if k not in drop_fields}
            rest_ty = ref.make_rec_ty(rest_fields)
            rest_name = self.fresh("rest")
            pat_fields: list[tuple[str, ref.Pat]] = []
            bound_locals: list[tuple[str, ref.Ty]] = []
            for df in drop_fields:
                v = self.fresh(f"d_{df}")
                pat_fields.append((df, ref.PVar(v, fmap[df])))
                bound_locals.append((v, fmap[df]))
            pat = ref.PRec(tuple(pat_fields), has_rest=True, rest_name=rest_name, rest_ty=rest_ty)
            self.stmts.append(ref.SLet(pat, ref.EVar(rname, is_mut=rmut)))
            for bn, bt in bound_locals:
                self.imm.append((bn, bt))
            self.imm.append((rest_name, rest_ty))
            self.watched.append((rest_name, rest_ty, False))
        elif choice == "helper_drop_k":
            rest_ty = ref.make_rec_ty({k: v for k, v in fmap.items() if k != "k"})
            rest_name = self.fresh("dropk")
            self.add_let(
                rest_name,
                rest_ty,
                ref.EHelperCall("Helper", "drop_k", (ref.EVar(rname, is_mut=rmut),)),
                watch=True,
            )
        else:
            rest_ty = ref.make_rec_ty({k: v for k, v in fmap.items() if k not in ("k", "lbl")})
            vk = self.fresh("sk")
            vl = self.fresh("sl")
            vr = self.fresh("srest")
            pat = ref.PTup((ref.PVar(vk, ref.U64_TY), ref.PVar(vl, ref.STR_TY), ref.PVar(vr, rest_ty)))
            self.stmts.append(
                ref.SLet(pat, ref.EHelperCall("Helper", "split_kl", (ref.EVar(rname, is_mut=rmut),)))
            )
            self.imm.extend([(vk, ref.U64_TY), (vl, ref.STR_TY), (vr, rest_ty)])
            self.watched.append((vr, rest_ty, False))

    def _build_nested_match_expr(self, ret_ty: ref.Ty = ref.STR_TY) -> ref.Expr:
        """Compositionally synthesize a rich nested `EMatch` combining records with `..`/`..rest`,
        tuples, tags, list rest patterns, `as`-patterns, `|` or-patterns, and failing/passing `if` guards."""
        recs = self.core_rec_vars()
        if not recs:
            self.op_make_rec()
            recs = self.core_rec_vars()
        rname, rty, rmut = self.rng.choice(recs)
        rec_expr = ref.EVar(rname, is_mut=rmut)
        rec_fmap = rty.field_map()

        t_expr = self.gen_expr(self.tag0, depth=1)
        l_expr = self.gen_expr(ref.TList(ref.U64_TY), depth=1)

        shape = self.rng.choice(["tag_rec_list", "rec_list_or", "tag1_or_guard", "list_rest_nested"])

        if shape == "tag_rec_list":
            scrut = ref.ETupLit((t_expr, rec_expr, l_expr))
            arms: list[ref.MatchArm] = []

            # Arm 1: Tag A + record with `..` + `as` whole + list `[first, .. as mid, last]` + guard (can fail after binding heap `whole_rec` & `mid`!)
            n1 = self.fresh("mn")
            tv1 = self.fresh("mtv")
            k1 = self.fresh("mk")
            rv1 = self.fresh("mrv")
            hd1 = self.fresh("mhd")
            mid1 = self.fresh("mmid")
            tl1 = self.fresh("mtl")
            wl1 = self.fresh("mwl")
            thresh1 = self.rng.randint(3, 25)
            pat1 = ref.PTup((
                ref.PAs(ref.PTag("A", (ref.PVar(n1, ref.U64_TY),)), tv1, self.tag0),
                ref.PAs(
                    ref.PRec(
                        (("flag", ref.PBoolLit(self.rng.choice([True, False]))), ("k", ref.PVar(k1, ref.U64_TY))),
                        has_rest=True,
                    ),
                    rv1,
                    rty,
                ),
                ref.PAs(
                    ref.PList(
                        prefix=(ref.PVar(hd1, ref.U64_TY),),
                        has_rest=True,
                        rest_name=mid1,
                        suffix=(ref.PVar(tl1, ref.U64_TY),),
                        elem_ty=ref.U64_TY,
                    ),
                    wl1,
                    ref.TList(ref.U64_TY),
                ),
            ))
            guard1 = ref.EBinOp(
                ">",
                ref.EBinOp("+", ref.EVar(n1), ref.EBinOp("+", ref.EVar(k1), ref.EVar(hd1))),
                ref.EU64(thresh1),
            )
            body1 = ref.EStrConcat(
                ref.EStr("M1:"),
                ref.EStrConcat(
                    ref.EShow(ref.EVar(tv1), self.tag0),
                    ref.EStrConcat(
                        ref.EStr(":"),
                        ref.EStrConcat(
                            ref.ERecField(ref.EVar(rv1), "lbl"),
                            ref.EStrConcat(
                                ref.EStr(":"),
                                ref.EStrConcat(
                                    ref.EShow(ref.EVar(mid1), ref.TList(ref.U64_TY)),
                                    ref.EStrConcat(
                                        ref.EStr(":"),
                                        ref.EStrConcat(
                                            ref.EU64ToStr(ref.EVar(tl1)),
                                            ref.EStrConcat(ref.EStr(":"), ref.EU64ToStr(ref.EListLen(ref.EVar(wl1)))),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            )
            arms.append(ref.MatchArm(pat1, guard1, body1))

            # Arm 2: Disjoint `|` or-pattern binding identical `(ms, mn, mrest)` across Tag A vs Tag B + `if` guard on heap Str length!
            ms2 = self.fresh("ms")
            mn2 = self.fresh("mn")
            mr2 = self.fresh("mrest")
            rest_ty2 = ref.make_rec_ty({k: v for k, v in rec_fmap.items() if k not in ("k", "lbl")})
            pat2 = ref.POr((
                ref.PTup((
                    ref.PTag("A", (ref.PVar(mn2, ref.U64_TY),)),
                    ref.PRec(
                        (("k", ref.PWild()), ("lbl", ref.PVar(ms2, ref.STR_TY))),
                        has_rest=True,
                        rest_name=mr2,
                        rest_ty=rest_ty2,
                    ),
                    ref.PWild(),
                )),
                ref.PTup((
                    ref.PTag(
                        "B",
                        (
                            ref.PVar(ms2, ref.STR_TY),
                            ref.PList(prefix=(ref.PVar(mn2, ref.U64_TY),), has_rest=True, elem_ty=ref.U64_TY),
                        ),
                    ),
                    ref.PRec(
                        (("k", ref.PWild()), ("lbl", ref.PWild())),
                        has_rest=True,
                        rest_name=mr2,
                        rest_ty=rest_ty2,
                    ),
                    ref.PWild(),
                )),
            ))
            guard2 = ref.EBinOp(">", ref.EStrLen(ref.EVar(ms2)), ref.EU64(self.rng.randint(2, 20)))
            body2 = ref.EStrConcat(
                ref.EStr("M2:"),
                ref.EStrConcat(
                    ref.EVar(ms2),
                    ref.EStrConcat(
                        ref.EStr(":"),
                        ref.EStrConcat(ref.EU64ToStr(ref.EVar(mn2)), ref.EShow(ref.EVar(mr2), rest_ty2)),
                    ),
                ),
            )
            arms.append(ref.MatchArm(pat2, guard2, body2))

            # Arm 3: Tag B with `[.. as init, last]` + record rest
            bs3 = self.fresh("bs")
            init3 = self.fresh("init")
            last3 = self.fresh("last")
            lbl3 = self.fresh("lbl")
            pat3 = ref.PTup((
                ref.PTag(
                    "B",
                    (
                        ref.PVar(bs3, ref.STR_TY),
                        ref.PList(
                            prefix=(),
                            has_rest=True,
                            rest_name=init3,
                            suffix=(ref.PVar(last3, ref.U64_TY),),
                            elem_ty=ref.U64_TY,
                        ),
                    ),
                ),
                ref.PRec((("lbl", ref.PVar(lbl3, ref.STR_TY)),), has_rest=True),
                ref.PWild(),
            ))
            body3 = ref.EStrConcat(
                ref.EStr("M3:"),
                ref.EStrConcat(
                    ref.EVar(bs3),
                    ref.EStrConcat(
                        ref.EStr(":"),
                        ref.EStrConcat(
                            ref.EVar(lbl3),
                            ref.EStrConcat(
                                ref.EStr(":"),
                                ref.EStrConcat(
                                    ref.EShow(ref.EVar(init3), ref.TList(ref.U64_TY)),
                                    ref.EU64ToStr(ref.EVar(last3)),
                                ),
                            ),
                        ),
                    ),
                ),
            )
            arms.append(ref.MatchArm(pat3, None, body3))

            # Arm 4: Tag C + single-element or empty list top-level or-pattern
            lbl4 = self.fresh("clbl")
            pat4 = ref.POr((
                ref.PTup((
                    ref.PTag("C"),
                    ref.PRec((("lbl", ref.PVar(lbl4, ref.STR_TY)),), has_rest=True),
                    ref.PList(prefix=(), has_rest=False, elem_ty=ref.U64_TY),
                )),
                ref.PTup((
                    ref.PTag("C"),
                    ref.PRec((("lbl", ref.PVar(lbl4, ref.STR_TY)),), has_rest=True),
                    ref.PList(prefix=(ref.PWild(),), has_rest=False, elem_ty=ref.U64_TY),
                )),
            ))
            body4 = ref.EStrConcat(ref.EStr("M4:"), ref.EVar(lbl4))
            arms.append(ref.MatchArm(pat4, None, body4))

            # Catch-all arm binding the whole scrutinee via `as` or var
            w5 = self.fresh("mfall")
            scrut_ty = ref.TTuple((self.tag0, rty, ref.TList(ref.U64_TY)))
            arms.append(
                ref.MatchArm(
                    ref.PVar(w5, scrut_ty),
                    None,
                    ref.EStrConcat(ref.EStr("MF:"), ref.EShow(ref.EVar(w5), scrut_ty)),
                )
            )
            return ref.EMatch(scrut, tuple(arms))

        if shape == "rec_list_or":
            scrut = ref.ETupLit((rec_expr, l_expr))
            # Or-pattern swapping which list (`rec.nums` vs `l_expr`) supplies `[first, .. as tail]`!
            hd = self.fresh("ohd")
            tl = self.fresh("otl")
            lbl = self.fresh("olbl")
            b_u8 = self.fresh("ob")
            guard_lim = self.rng.randint(2, 18)
            pat1 = ref.POr((
                ref.PTup((
                    ref.PRec(
                        (
                            ("b", ref.PVar(b_u8, ref.U8_TY)),
                            ("lbl", ref.PVar(lbl, ref.STR_TY)),
                            (
                                "nums",
                                ref.PList(
                                    prefix=(ref.PVar(hd, ref.U64_TY),),
                                    has_rest=True,
                                    rest_name=tl,
                                    elem_ty=ref.U64_TY,
                                ),
                            ),
                        ),
                        has_rest=True,
                    ),
                    ref.PList(prefix=(), has_rest=False, elem_ty=ref.U64_TY),
                )),
                ref.PTup((
                    ref.PRec(
                        (("b", ref.PVar(b_u8, ref.U8_TY)), ("lbl", ref.PVar(lbl, ref.STR_TY))),
                        has_rest=True,
                    ),
                    ref.PList(
                        prefix=(ref.PVar(hd, ref.U64_TY),),
                        has_rest=True,
                        rest_name=tl,
                        elem_ty=ref.U64_TY,
                    ),
                )),
            ))
            guard1 = ref.EBinOp(
                ">=",
                ref.EBinOp("+", ref.EVar(hd), ref.EU8ToU64(ref.EVar(b_u8))),
                ref.EU64(guard_lim),
            )
            body1 = ref.EStrConcat(
                ref.EStr("RL1:"),
                ref.EStrConcat(
                    ref.EVar(lbl),
                    ref.EStrConcat(
                        ref.EStr(":"),
                        ref.EStrConcat(
                            ref.EU64ToStr(ref.EVar(hd)),
                            ref.EShow(ref.EVar(tl), ref.TList(ref.U64_TY)),
                        ),
                    ),
                ),
            )
            # Arm 2: record with `..rest` + `as whole`
            rest_ty = ref.make_rec_ty({k: v for k, v in rec_fmap.items() if k != "flag"})
            rr = self.fresh("rlrest")
            rw = self.fresh("rlwhole")
            pat2 = ref.PTup((
                ref.PAs(
                    ref.PRec((("flag", ref.PBoolLit(True)),), has_rest=True, rest_name=rr, rest_ty=rest_ty),
                    rw,
                    rty,
                ),
                ref.PWild(),
            ))
            body2 = ref.EStrConcat(
                ref.EStr("RL2:"),
                ref.EStrConcat(ref.EShow(ref.EVar(rr), rest_ty), ref.ERecField(ref.EVar(rw), "lbl")),
            )
            # Arm 3: catch-all
            wf = self.fresh("rlf")
            st = ref.TTuple((rty, ref.TList(ref.U64_TY)))
            return ref.EMatch(
                scrut,
                (
                    ref.MatchArm(pat1, guard1, body1),
                    ref.MatchArm(pat2, None, body2),
                    ref.MatchArm(ref.PVar(wf, st), None, ref.EStrConcat(ref.EStr("RLF:"), ref.EShow(ref.EVar(wf), st))),
                ),
            )

        if shape == "tag1_or_guard":
            t1_expr = self.gen_expr(self.tag1, depth=1)
            n = self.fresh("tn")
            s = self.fresh("ts")
            pat1 = ref.POr((
                ref.PTag("Left", (ref.PVar(n, ref.U64_TY), ref.PVar(s, ref.STR_TY))),
                ref.PTag("Right", (ref.PVar(s, ref.STR_TY), ref.PVar(n, ref.U64_TY))),
                ref.PTag(
                    "Boxed",
                    (ref.PRec((("n", ref.PVar(n, ref.U64_TY)), ("q", ref.PVar(s, ref.STR_TY))), has_rest=True),),
                ),
            ))
            guard1 = ref.EBinOp(
                ">",
                ref.EBinOp("+", ref.EVar(n), ref.EStrLen(ref.EVar(s))),
                ref.EU64(self.rng.randint(5, 35)),
            )
            body1 = ref.EStrConcat(ref.EStr("T1G:"), ref.EStrConcat(ref.EVar(s), ref.EU64ToStr(ref.EVar(n))))

            n2 = self.fresh("tn2")
            s2 = self.fresh("ts2")
            pat2 = ref.POr((
                ref.PTag("Left", (ref.PVar(n2, ref.U64_TY), ref.PVar(s2, ref.STR_TY))),
                ref.PTag("Right", (ref.PVar(s2, ref.STR_TY), ref.PVar(n2, ref.U64_TY))),
            ))
            body2 = ref.EStrConcat(ref.EStr("T1LR:"), ref.EStrConcat(ref.EVar(s2), ref.EU64ToStr(ref.EVar(n2))))

            w3 = self.fresh("t1f")
            return ref.EMatch(
                t1_expr,
                (
                    ref.MatchArm(pat1, guard1, body1),
                    ref.MatchArm(pat2, None, body2),
                    ref.MatchArm(
                        ref.PVar(w3, self.tag1),
                        None,
                        ref.EStrConcat(ref.EStr("T1F:"), ref.EShow(ref.EVar(w3), self.tag1)),
                    ),
                ),
            )

        # shape == "list_rest_nested": match a List(Rec) or List(U64) with multiple list-rest patterns + guards
        r_elem_ty = rty
        r_list = ref.EListLit(
            tuple(self.gen_expr(r_elem_ty, depth=1) for _ in range(self.rng.randint(0, 4))),
            r_elem_ty,
        )
        hd_k = self.fresh("lhk")
        hd_s = self.fresh("lhs")
        mid_r = self.fresh("lmid")
        tl_r = self.fresh("ltl")
        pat1 = ref.PList(
            prefix=(ref.PRec((("k", ref.PVar(hd_k, ref.U64_TY)), ("lbl", ref.PVar(hd_s, ref.STR_TY))), has_rest=True),),
            has_rest=True,
            rest_name=mid_r,
            suffix=(ref.PVar(tl_r, r_elem_ty),),
            elem_ty=r_elem_ty,
        )
        guard1 = ref.EBinOp(
            ">=",
            ref.EBinOp("+", ref.EVar(hd_k), ref.ERecField(ref.EVar(tl_r), "k")),
            ref.EU64(self.rng.randint(4, 24)),
        )
        body1 = ref.EStrConcat(
            ref.EStr("LR1:"),
            ref.EStrConcat(
                ref.EVar(hd_s),
                ref.EStrConcat(
                    ref.EStr(":"),
                    ref.EStrConcat(
                        ref.EU64ToStr(ref.EListLen(ref.EVar(mid_r))),
                        ref.ERecField(ref.EVar(tl_r), "lbl"),
                    ),
                ),
            ),
        )
        init_r = self.fresh("linit")
        last_r = self.fresh("llast")
        pat2 = ref.PList(
            prefix=(),
            has_rest=True,
            rest_name=init_r,
            suffix=(ref.PVar(last_r, r_elem_ty),),
            elem_ty=r_elem_ty,
        )
        body2 = ref.EStrConcat(
            ref.EStr("LR2:"),
            ref.EStrConcat(
                ref.EU64ToStr(ref.EListLen(ref.EVar(init_r))),
                ref.EShow(ref.EVar(last_r), r_elem_ty),
            ),
        )
        return ref.EMatch(
            r_list,
            (
                ref.MatchArm(pat1, guard1, body1),
                ref.MatchArm(pat2, None, body2),
                ref.MatchArm(ref.PList(prefix=(), has_rest=False, elem_ty=r_elem_ty), None, ref.EStr("LR0")),
            ),
        )

    def op_nested_match(self) -> None:
        expr = self._build_nested_match_expr()
        out = self.fresh("mres")
        self.add_let(out, ref.STR_TY, expr, watch=True)

    def op_while_mut_closures(self, allow_return: bool = False) -> None:
        """Emit a `while` loop mutating `$var`s (record, counter, list, closure list),
        mixed structural reassignment, nested `SMatchStmt` / `SIfStmt` with `break`/`return`,
        and invoking closures that captured loop `$var` snapshots & destructured heap values!"""
        recs = self.core_rec_vars()
        if not recs:
            self.op_make_rec()
            recs = self.core_rec_vars()
        rname, rty, rmut = self.rng.choice(recs)

        vi = self.fresh("wi")
        vrec = self.fresh("wrec")
        vk = self.fresh("wk")
        vfns = self.fresh("wfns")
        limit = self.rng.randint(2, 5)
        brk_at = self.rng.randint(2, limit + 1)

        self.add_var(vi, ref.U64_TY, ref.EU64(0, runtime_z=True))
        self.add_var(vrec, rty, ref.EVar(rname, is_mut=rmut), watch=True)
        self.add_var(vk, ref.U64_TY, ref.ERecField(ref.EVar(rname, is_mut=rmut), "k"), watch=True)
        fn_ty = ref.TFn((ref.U64_TY,), ref.STR_TY)
        self.add_var(vfns, ref.TList(fn_ty), ref.EListLit((), fn_ty), annotate=True)

        # Build loop body; increment `$vi` FIRST to guarantee 100% termination!
        body: list[ref.Stmt] = [
            ref.SVarAssign(vi, ref.EBinOp("+", ref.EVar(vi, is_mut=True), ref.EU64(1))),
        ]

        # Destructure `$vrec` via mixed structural reassignment (`{ k: $vk, lbl: snap_s, .. } = $vrec`)!
        snap_s = self.fresh("wsnap")
        body.append(
            ref.SPatReassign(
                ref.PRec(
                    (
                        ("k", ref.PVar(vk, ref.U64_TY, is_mut=True)),
                        ("lbl", ref.PVar(snap_s, ref.STR_TY)),
                    ),
                    has_rest=True,
                ),
                ref.EVar(vrec, is_mut=True),
            )
        )

        # Append a closure capturing BOTH `$vi` (mutable snapshot!), `$vk`, `$vrec` AND destructured `snap_s`!
        arg_p = self.fresh("ca")
        clo = ref.ELambda(
            ((arg_p, ref.U64_TY),),
            ref.EStrConcat(
                ref.EVar(snap_s),
                ref.EStrConcat(
                    ref.EStr("#"),
                    ref.EU64ToStr(
                        ref.EBinOp(
                            "+",
                            ref.EBinOp("+", ref.EVar(vi, is_mut=True), ref.EVar(vk, is_mut=True)),
                            ref.EBinOp("+", ref.EVar(arg_p), ref.EListLen(ref.ERecField(ref.EVar(vrec, is_mut=True), "nums"))),
                        )
                    ),
                ),
            ),
        )
        body.append(ref.SVarAssign(vfns, ref.EListAppend(ref.EVar(vfns, is_mut=True), clo)))

        # Mutate `$vrec` either via local update or cross-module `Helper.upd_multi`!
        if self.rng.random() < 0.5:
            body.append(
                ref.SVarAssign(
                    vrec,
                    ref.EHelperCall(
                        "Helper",
                        "upd_multi",
                        (
                            ref.EVar(vrec, is_mut=True),
                            ref.EVar(vi, is_mut=True),
                            ref.EStr(self.rng.choice(SUFFIXES)),
                        ),
                    ),
                )
            )
        else:
            body.append(
                ref.SVarAssign(
                    vrec,
                    ref.ERecUpdate(
                        ref.EVar(vrec, is_mut=True),
                        (
                            ("k", ref.EBinOp("+", ref.ERecField(ref.EVar(vrec, is_mut=True), "k"), ref.EVar(vi, is_mut=True))),
                            ("nums", ref.EListAppend(ref.ERecField(ref.EVar(vrec, is_mut=True), "nums"), ref.EVar(vi, is_mut=True))),
                            ("flag", ref.ENot(ref.ERecField(ref.EVar(vrec, is_mut=True), "flag"))),
                        ),
                    ),
                )
            )

        # Conditional match-stmt inside the loop with list-rest pattern + guard + break (or optional early return)!
        hd_m = self.fresh("wmhd")
        rst_m = self.fresh("wmrst")
        early_exit_stmt: ref.Stmt = (
            ref.SReturn(
                ref.EStrConcat(
                    ref.EStr("WRET:"),
                    ref.EShow(ref.EVar(vrec, is_mut=True), rty),
                )
            )
            if (allow_return and self.rng.random() < 0.35)
            else ref.SBreak()
        )
        body.append(
            ref.SMatchStmt(
                scrutinee=ref.ERecField(ref.EVar(vrec, is_mut=True), "nums"),
                arms=(
                    ref.MatchStmtArm(
                        pat=ref.PList(
                            prefix=(ref.PVar(hd_m, ref.U64_TY),),
                            has_rest=True,
                            rest_name=rst_m,
                            elem_ty=ref.U64_TY,
                        ),
                        guard=ref.EBinOp(">=", ref.EVar(vi, is_mut=True), ref.EU64(brk_at)),
                        body=(
                            ref.SVarAssign(
                                vk,
                                ref.EBinOp("+", ref.EVar(vk, is_mut=True), ref.EBinOp("+", ref.EVar(hd_m), ref.EListLen(ref.EVar(rst_m)))),
                            ),
                            early_exit_stmt,
                        ),
                    ),
                    ref.MatchStmtArm(
                        pat=ref.PWild(),
                        guard=None,
                        body=(
                            ref.SVarAssign(vk, ref.EBinOp("+", ref.EVar(vk, is_mut=True), ref.EU64(1))),
                        ),
                    ),
                ),
            )
        )

        self.stmts.append(
            ref.SWhile(
                cond=ref.EBinOp("<", ref.EVar(vi, is_mut=True), ref.EU64(limit)),
                body=tuple(body),
            )
        )

        # Mutate `$vi` and `$vk` AFTER the loop, then invoke every captured closure to verify snapshot semantics!
        self.stmts.append(ref.SVarAssign(vi, ref.EBinOp("+", ref.EVar(vi, is_mut=True), ref.EU64(50))))
        self.stmts.append(ref.SVarAssign(vk, ref.EBinOp("+", ref.EVar(vk, is_mut=True), ref.EU64(7))))

        vout = self.fresh("wclo_out")
        self.add_var(vout, ref.TList(ref.STR_TY), ref.EListLit((), ref.STR_TY), watch=True, annotate=True)
        cf = self.fresh("cf")
        self.stmts.append(
            ref.SFor(
                binder=ref.PVar(cf, fn_ty),
                iterable=ref.EVar(vfns, is_mut=True),
                body=(
                    ref.SVarAssign(
                        vout,
                        ref.EListAppend(
                            ref.EVar(vout, is_mut=True),
                            ref.ECall(ref.EVar(cf), (ref.EU64(3),)),
                        ),
                    ),
                ),
            )
        )

    def op_for_loop_destructure(self, allow_return: bool = False) -> None:
        """Emit a `for` loop with destructuring binder (`{ k, b, lbl, .. }` or `(a, b)`)
        mutating `$acc` / `$rec` / `$log`, with nested `if`/`match` + `break` / `return`."""
        recs = self.core_rec_vars()
        if not recs:
            self.op_make_rec()
            recs = self.core_rec_vars()
        rname, rty, rmut = self.rng.choice(recs)

        # Build a small List(rty) combining existing record(s) and freshly updated copies!
        items: list[ref.Expr] = [ref.EVar(rname, is_mut=rmut)]
        for j in range(self.rng.randint(2, 3)):
            items.append(
                ref.ERecUpdate(
                    ref.EVar(rname, is_mut=rmut),
                    (
                        ("k", ref.EBinOp("+", ref.ERecField(ref.EVar(rname, is_mut=rmut), "k"), ref.EU64(j + 2))),
                        ("lbl", ref.EStrConcat(ref.ERecField(ref.EVar(rname, is_mut=rmut), "lbl"), ref.EStr(f"_{j}"))),
                    ),
                )
            )
        vsum = self.fresh("fsum")
        vlog = self.fresh("flog")
        self.add_var(vsum, ref.U64_TY, ref.EU64(0, runtime_z=True), watch=True)
        self.add_var(vlog, ref.TList(ref.STR_TY), ref.EListLit((), ref.STR_TY), watch=True, annotate=True)

        fk = self.fresh("fk")
        fb = self.fresh("fb")
        flbl = self.fresh("flbl")
        frest = self.fresh("frest")
        rest_ty = ref.make_rec_ty({k: v for k, v in rty.field_map().items() if k not in ("k", "b", "lbl")})
        binder = ref.PRec(
            (
                ("k", ref.PVar(fk, ref.U64_TY)),
                ("b", ref.PVar(fb, ref.U8_TY)),
                ("lbl", ref.PVar(flbl, ref.STR_TY)),
            ),
            has_rest=True,
            rest_name=frest,
            rest_ty=rest_ty,
        )

        # Build a closure capturing destructured fields + `$vsum` snapshot, invoke after mutating `$vsum`!
        fclo = self.fresh("fclo")
        cp = self.fresh("fp")
        stop_lim = self.rng.randint(15, 45)
        exit_stmt: ref.Stmt = (
            ref.SReturn(
                ref.EStrConcat(
                    ref.EStr("FRET:"),
                    ref.EStrConcat(ref.EU64ToStr(ref.EVar(vsum, is_mut=True)), ref.EVar(flbl)),
                )
            )
            if (allow_return and self.rng.random() < 0.35)
            else ref.SBreak()
        )
        loop_body: tuple[ref.Stmt, ...] = (
            ref.SLet(
                ref.PVar(fclo, ref.TFn((ref.U64_TY,), ref.STR_TY)),
                ref.ELambda(
                    ((cp, ref.U64_TY),),
                    ref.EStrConcat(
                        ref.EVar(flbl),
                        ref.EStrConcat(
                            ref.EStr(":"),
                            ref.EU64ToStr(
                                ref.EBinOp(
                                    "+",
                                    ref.EVar(vsum, is_mut=True),
                                    ref.EBinOp("+", ref.EVar(cp), ref.EListLen(ref.ERecField(ref.EVar(frest), "nums"))),
                                )
                            ),
                        ),
                    ),
                ),
            ),
            ref.SVarAssign(
                vsum,
                ref.EBinOp("+", ref.EVar(vsum, is_mut=True), ref.EBinOp("+", ref.EVar(fk), ref.EU8ToU64(ref.EVar(fb)))),
            ),
            ref.SVarAssign(
                vlog,
                ref.EListAppend(
                    ref.EVar(vlog, is_mut=True),
                    ref.ECall(ref.EVar(fclo), (ref.EU64(1),)),
                ),
            ),
            ref.SIfStmt(
                cond=ref.EBinOp(">", ref.EVar(vsum, is_mut=True), ref.EU64(stop_lim)),
                then_body=(exit_stmt,),
                else_body=(),
            ),
        )
        self.stmts.append(ref.SFor(binder=binder, iterable=ref.EListLit(tuple(items), rty), body=loop_body))

    def op_helper_list_and_loop(self) -> None:
        xs = self.gen_expr(ref.TList(ref.U64_TY), depth=1)
        if self.rng.random() < 0.5:
            res = self.fresh("hprobe")
            ty = ref.TTuple((ref.U64_TY, ref.TList(ref.U64_TY)))
            self.add_let(
                res,
                ty,
                ref.EHelperCall("Helper", "list_probe", (xs, self.gen_expr(ref.U64_TY, depth=1))),
                watch=True,
            )
        else:
            res = self.fresh("hscan")
            ty = ref.TTuple((ref.U64_TY, ref.TList(ref.U64_TY)))
            self.add_let(
                res,
                ty,
                ref.EHelperCall(
                    "Helper",
                    "loop_scan",
                    (
                        xs,
                        ref.EU64(self.rng.randint(8, 22)),
                        ref.EU64(self.rng.randint(1, 15)),
                    ),
                ),
                watch=True,
            )

    def build(self) -> ref.CaseDef:
        # Start with 1–2 fresh multi-field records so every case has live snapshots to update & observe.
        self.op_make_rec()
        if self.rng.random() < 0.65:
            self.op_make_rec()

        # Compositionally sequence 5–8 randomly chosen operations!
        n_ops = self.rng.randint(5, 8)
        ops = [
            "local_upd",
            "cross_poly",
            "row_rest",
            "nested_match",
            "while_mut",
            "for_mut",
            "helper_ll",
        ]
        # Guarantee broad feature mixing across each case while staying compositional.
        picked = [
            self.rng.choice(["local_upd", "cross_poly"]),
            self.rng.choice(["nested_match", "row_rest"]),
            self.rng.choice(["while_mut", "for_mut"]),
        ]
        while len(picked) < n_ops:
            picked.append(self.rng.choice(ops))
        self.rng.shuffle(picked)

        # Allow early `return` only on the last loop op (so earlier ops aren't dead code) on ~25% of cases.
        allow_ret = self.rng.random() < 0.25
        for idx, op in enumerate(picked):
            is_late = idx >= len(picked) - 2
            if op == "local_upd":
                self.op_local_rec_update()
            elif op == "cross_poly":
                self.op_cross_module_poly_update()
            elif op == "row_rest":
                self.op_row_rest_destructure()
            elif op == "nested_match":
                self.op_nested_match()
            elif op == "while_mut":
                self.op_while_mut_closures(allow_return=(allow_ret and is_late))
            elif op == "for_mut":
                self.op_for_loop_destructure(allow_return=(allow_ret and is_late))
            elif op == "helper_ll":
                self.op_helper_list_and_loop()

        # Observe watched values (always keep earliest snapshot(s) + latest results, cap at 8 to keep stdout readable).
        watch = list(self.watched)
        if len(watch) > 8:
            watch = watch[:2] + watch[-6:]
        if not watch:
            watch = [("z", ref.U64_TY, False)]

        shown_exprs = [ref.EShow(ref.EVar(n, is_mut=m), t) for n, t, m in watch]
        # Join with `Str.concat` tree (clean, zero extra helpers needed).
        acc = shown_exprs[0]
        for se in shown_exprs[1:]:
            acc = ref.EStrConcat(acc, ref.EStrConcat(ref.EStr(" | "), se))

        return ref.CaseDef(case_id=self.case_id, stmts=tuple(self.stmts), result=acc)


def generate(seed: int, cases: int = 8) -> ref.Prog:
    """Compositionally generate a random well-typed 2-module Roc program for `seed`."""
    rng = random.Random(seed)
    tag_aliases = _make_tag_aliases(rng)
    tag0, tag1 = tag_aliases[0], tag_aliases[1]
    rec_schemas = _make_rec_schemas(rng, tag0, tag1)
    helper_funcs = _make_helper_funcs(rng)

    case_defs: list[ref.CaseDef] = []
    for cid in range(cases):
        cb = _CaseBuilder(rng, cid, rec_schemas, tag0, tag1)
        case_defs.append(cb.build())

    return ref.Prog(
        seed=seed,
        tag_aliases=tag_aliases,
        helper_funcs=helper_funcs,
        local_funcs=[],
        cases=case_defs,
    )
