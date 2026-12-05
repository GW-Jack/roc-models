"""Compositional generator of typed Roc platforms and companion probe modules
for the `glue-layout` formal model.

Generates small typed language constructs (scalars, ZSTs, records, tuples,
tag unions, `Try`, `List`, `Box`, and plain/generic/recursive/mutually-recursive
nominals) and composes them randomly into valid Roc platforms plus companion
`roc test` probe modules.
"""

from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Mapping


# ---------------------------------------------------------------------------
# Type AST
# ---------------------------------------------------------------------------

PRIMS: tuple[str, ...] = (
    "Bool",
    "U8",
    "I8",
    "U16",
    "I16",
    "U32",
    "I32",
    "U64",
    "I64",
    "U128",
    "I128",
    "F32",
    "F64",
    "Dec",
    "Str",
    "Unit",
)


@dataclass(frozen=True)
class Prim:
    name: str  # member of PRIMS


@dataclass(frozen=True)
class ListT:
    elem: TypeExpr


@dataclass(frozen=True)
class BoxT:
    inner: TypeExpr


@dataclass(frozen=True)
class TupleT:
    elems: tuple[TypeExpr, ...]


@dataclass(frozen=True)
class RecordT:
    # Unordered or declared-order fields; Roc sorts structural records by field name.
    fields: tuple[tuple[str, TypeExpr], ...]


@dataclass(frozen=True)
class TagVariant:
    name: str
    payloads: tuple[TypeExpr, ...]


@dataclass(frozen=True)
class TagUnionT:
    tags: tuple[TagVariant, ...]


@dataclass(frozen=True)
class TryT:
    ok: TypeExpr
    err: TypeExpr


@dataclass(frozen=True)
class VarT:
    name: str


@dataclass(frozen=True)
class NomApp:
    name: str
    args: tuple[TypeExpr, ...] = ()


TypeExpr = Prim | ListT | BoxT | TupleT | RecordT | TagUnionT | TryT | VarT | NomApp


@dataclass(frozen=True)
class NominalDecl:
    name: str
    params: tuple[str, ...]
    backing: TypeExpr


@dataclass(frozen=True)
class ProvidesEntry:
    name: str
    ffi_symbol: str
    args: tuple[TypeExpr, ...]
    ret: TypeExpr


@dataclass(frozen=True)
class HostedEntry:
    name: str
    ffi_symbol: str
    args: tuple[TypeExpr, ...]
    ret: TypeExpr


@dataclass(frozen=True)
class Prog:
    nominals: tuple[NominalDecl, ...]
    provides: tuple[ProvidesEntry, ...]
    hosted: tuple[HostedEntry, ...] = ()
    platform_name: str = "glue-model"

    def nominal_map(self) -> dict[str, NominalDecl]:
        return {d.name: d for d in self.nominals}


# ---------------------------------------------------------------------------
# True simultaneous substitution
# ---------------------------------------------------------------------------

def subst_type(ty: TypeExpr, env: Mapping[str, TypeExpr]) -> TypeExpr:
    """Simultaneously substitute every free `VarT(p)` using `env`."""
    if not env:
        return ty
    if isinstance(ty, VarT):
        return env.get(ty.name, ty)
    if isinstance(ty, Prim):
        return ty
    if isinstance(ty, ListT):
        return ListT(subst_type(ty.elem, env))
    if isinstance(ty, BoxT):
        return BoxT(subst_type(ty.inner, env))
    if isinstance(ty, TupleT):
        return TupleT(tuple(subst_type(e, env) for e in ty.elems))
    if isinstance(ty, RecordT):
        return RecordT(tuple((k, subst_type(v, env)) for k, v in ty.fields))
    if isinstance(ty, TagUnionT):
        return TagUnionT(
            tuple(
                TagVariant(t.name, tuple(subst_type(p, env) for p in t.payloads))
                for t in ty.tags
            )
        )
    if isinstance(ty, TryT):
        return TryT(subst_type(ty.ok, env), subst_type(ty.err, env))
    if isinstance(ty, NomApp):
        return NomApp(ty.name, tuple(subst_type(a, env) for a in ty.args))
    raise TypeError(f"unexpected TypeExpr: {ty!r}")


# ---------------------------------------------------------------------------
# Roc source formatting
# ---------------------------------------------------------------------------

def render_type(ty: TypeExpr, *, qual_prefix: str = "") -> str:
    """Render a `TypeExpr` as Roc type syntax.

    When `qual_prefix` is non-empty (e.g. `"Types."` or `"Probe."`), non-builtin
    nominal references are qualified with it.
    """
    if isinstance(ty, Prim):
        return "{}" if ty.name == "Unit" else ty.name
    if isinstance(ty, VarT):
        return ty.name
    if isinstance(ty, ListT):
        return f"List({render_type(ty.elem, qual_prefix=qual_prefix)})"
    if isinstance(ty, BoxT):
        return f"Box({render_type(ty.inner, qual_prefix=qual_prefix)})"
    if isinstance(ty, TupleT):
        inner = ", ".join(render_type(e, qual_prefix=qual_prefix) for e in ty.elems)
        return f"({inner})"
    if isinstance(ty, RecordT):
        if not ty.fields:
            return "{}"
        inner = ", ".join(
            f"{k} : {render_type(v, qual_prefix=qual_prefix)}" for k, v in ty.fields
        )
        return f"{{ {inner} }}"
    if isinstance(ty, TagUnionT):
        parts = []
        for t in ty.tags:
            if t.payloads:
                ps = ", ".join(render_type(p, qual_prefix=qual_prefix) for p in t.payloads)
                parts.append(f"{t.name}({ps})")
            else:
                parts.append(t.name)
        return "[" + ", ".join(parts) + "]"
    if isinstance(ty, TryT):
        return (
            f"Try({render_type(ty.ok, qual_prefix=qual_prefix)}, "
            f"{render_type(ty.err, qual_prefix=qual_prefix)})"
        )
    if isinstance(ty, NomApp):
        head = f"{qual_prefix}{ty.name}"
        if not ty.args:
            return head
        inner = ", ".join(render_type(a, qual_prefix=qual_prefix) for a in ty.args)
        return f"{head}({inner})"
    raise TypeError(f"unexpected TypeExpr: {ty!r}")


def _can_inhabit(
    ty: TypeExpr,
    nom_map: Mapping[str, NominalDecl],
    active: frozenset[NomApp],
) -> bool:
    """Return True if a finite value expression can be constructed without
    re-entering any nominal application in `active`."""
    if isinstance(ty, (Prim, VarT)):
        return True
    if isinstance(ty, ListT):
        # Empty list `[]` always inhabits List(T).
        return True
    if isinstance(ty, BoxT):
        return _can_inhabit(ty.inner, nom_map, active)
    if isinstance(ty, TupleT):
        return all(_can_inhabit(e, nom_map, active) for e in ty.elems)
    if isinstance(ty, RecordT):
        return all(_can_inhabit(v, nom_map, active) for _, v in ty.fields)
    if isinstance(ty, TryT):
        return _can_inhabit(ty.ok, nom_map, active) or _can_inhabit(ty.err, nom_map, active)
    if isinstance(ty, TagUnionT):
        return any(
            all(_can_inhabit(p, nom_map, active) for p in t.payloads) for t in ty.tags
        )
    if isinstance(ty, NomApp):
        if ty in active:
            return False
        decl = nom_map[ty.name]
        env = dict(zip(decl.params, ty.args))
        backing = subst_type(decl.backing, env)
        return _can_inhabit(backing, nom_map, active | {ty})
    return False


def render_value(
    ty: TypeExpr,
    nom_map: Mapping[str, NominalDecl],
    *,
    qual_prefix: str = "",
    active: frozenset[NomApp] = frozenset(),
    depth_budget: int = 2,
) -> str:
    """Construct a valid, well-typed Roc value expression for `ty`.

    Preferentially exercises non-trivial variants up to `depth_budget`, then
    falls back to a guaranteed terminating base case.
    """
    if isinstance(ty, Prim):
        return {
            "Bool": "True",
            "U8": "7",
            "I8": "-3",
            "U16": "513",
            "I16": "-513",
            "U32": "100001",
            "I32": "-100001",
            "U64": "42",
            "I64": "-42",
            "U128": "123456789",
            "I128": "-123456789",
            "F32": "1.5",
            "F64": "2.5",
            "Dec": "3.25",
            "Str": '"roc"',
            "Unit": "{}",
        }[ty.name]
    if isinstance(ty, ListT):
        if depth_budget > 0 and _can_inhabit(ty.elem, nom_map, active):
            elem_v = render_value(
                ty.elem,
                nom_map,
                qual_prefix=qual_prefix,
                active=active,
                depth_budget=depth_budget - 1,
            )
            return f"[{elem_v}]"
        return "[]"
    if isinstance(ty, BoxT):
        inner_v = render_value(
            ty.inner,
            nom_map,
            qual_prefix=qual_prefix,
            active=active,
            depth_budget=max(0, depth_budget - 1),
        )
        return f"Box.box({inner_v})"
    if isinstance(ty, TupleT):
        inner = ", ".join(
            render_value(
                e,
                nom_map,
                qual_prefix=qual_prefix,
                active=active,
                depth_budget=depth_budget,
            )
            for e in ty.elems
        )
        return f"({inner})"
    if isinstance(ty, RecordT):
        if not ty.fields:
            return "{}"
        inner = ", ".join(
            f"{k}: {render_value(v, nom_map, qual_prefix=qual_prefix, active=active, depth_budget=depth_budget)}"
            for k, v in ty.fields
        )
        return f"{{ {inner} }}"
    if isinstance(ty, TryT):
        if _can_inhabit(ty.ok, nom_map, active):
            v = render_value(
                ty.ok,
                nom_map,
                qual_prefix=qual_prefix,
                active=active,
                depth_budget=depth_budget,
            )
            return f"Ok({v})"
        v = render_value(
            ty.err,
            nom_map,
            qual_prefix=qual_prefix,
            active=active,
            depth_budget=depth_budget,
        )
        return f"Err({v})"
    if isinstance(ty, TagUnionT):
        # Pick an inhabitable tag; prefer payload-bearing tags when budget allows.
        candidates = [
            t
            for t in ty.tags
            if all(_can_inhabit(p, nom_map, active) for p in t.payloads)
        ]
        if not candidates:
            raise ValueError(f"no inhabitable tag in {ty!r} with active={active}")
        chosen = candidates[0]
        if depth_budget > 0:
            for t in candidates:
                if t.payloads:
                    chosen = t
                    break
        else:
            for t in candidates:
                if not t.payloads:
                    chosen = t
                    break
        if not chosen.payloads:
            return chosen.name
        ps = ", ".join(
            render_value(
                p,
                nom_map,
                qual_prefix=qual_prefix,
                active=active,
                depth_budget=max(0, depth_budget - 1),
            )
            for p in chosen.payloads
        )
        return f"{chosen.name}({ps})"
    if isinstance(ty, NomApp):
        decl = nom_map[ty.name]
        env = dict(zip(decl.params, ty.args))
        backing = subst_type(decl.backing, env)
        next_active = active | {ty}
        head = f"{qual_prefix}{ty.name}"
        if isinstance(backing, RecordT):
            if not backing.fields:
                return f"{head}.({{}})"
            inner = ", ".join(
                f"{k}: {render_value(v, nom_map, qual_prefix=qual_prefix, active=next_active, depth_budget=depth_budget)}"
                for k, v in backing.fields
            )
            return f"{head}.{{ {inner} }}"
        if isinstance(backing, TagUnionT):
            # Choose an inhabitable variant under next_active.
            candidates = [
                t
                for t in backing.tags
                if all(_can_inhabit(p, nom_map, next_active) for p in t.payloads)
            ]
            if not candidates:
                raise ValueError(f"nominal {ty.name} has no inhabitable variant")
            chosen = candidates[0]
            if depth_budget > 0:
                for t in candidates:
                    if t.payloads:
                        chosen = t
                        break
            else:
                for t in candidates:
                    if not t.payloads:
                        chosen = t
                        break
            if not chosen.payloads:
                return f"{head}.{chosen.name}"
            ps = ", ".join(
                render_value(
                    p,
                    nom_map,
                    qual_prefix=qual_prefix,
                    active=next_active,
                    depth_budget=max(0, depth_budget - 1),
                )
                for p in chosen.payloads
            )
            return f"{head}.{chosen.name}({ps})"
        inner_v = render_value(
            backing,
            nom_map,
            qual_prefix=qual_prefix,
            active=next_active,
            depth_budget=depth_budget,
        )
        return f"{head}.({inner_v})"
    raise TypeError(f"cannot render value for {ty!r}")


def _emit_nominal_decls(nominals: tuple[NominalDecl, ...], module_name: str) -> str:
    lines = [f"{module_name} := [].{{"]
    for decl in nominals:
        params = f"({', '.join(decl.params)})" if decl.params else ""
        lines.append(f"\t{decl.name}{params} := {render_type(decl.backing)}")
    lines.append("}")
    return "\n".join(lines) + "\n"


def emit_platform_files(prog: Prog) -> dict[str, str]:
    """Emit platform source files (`Types.roc`, optional `Host.roc`, `main.roc`)."""
    nom_map = prog.nominal_map()
    files: dict[str, str] = {}
    files["Types.roc"] = _emit_nominal_decls(prog.nominals, "Types")

    exposes = ["Types"]
    if prog.hosted:
        exposes.append("Host")
        host_lines = ["import Types", "", "Host := [].{"]
        for h in prog.hosted:
            args_str = (
                ", ".join(render_type(a, qual_prefix="Types.") for a in h.args)
                if h.args
                else "{}"
            )
            ret_str = render_type(h.ret, qual_prefix="Types.")
            host_lines.append(f"\t{h.name} : {args_str} => {ret_str}")
        host_lines.append("}")
        files["Host.roc"] = "\n".join(host_lines) + "\n"

    main_lines = [
        f'platform "{prog.platform_name}"',
        "\trequires {",
        "\t\tunused : {} -> {}",
        "\t}",
        f"\texposes [{', '.join(exposes)}]",
        "\tpackages {}",
        "\tprovides {",
    ]
    for p in prog.provides:
        main_lines.append(f'\t\t"{p.ffi_symbol}": {p.name},')
    main_lines.append("\t}")
    if prog.hosted:
        main_lines.append("\thosted {")
        for h in prog.hosted:
            main_lines.append(f'\t\t"{h.ffi_symbol}": Host.{h.name},')
        main_lines.append("\t}")
    main_lines.append("\ttargets: {}")
    main_lines.append("")
    main_lines.append("import Types")
    if prog.hosted:
        main_lines.append("import Host")
    main_lines.append("")

    for p in prog.provides:
        args_str = (
            ", ".join(render_type(a, qual_prefix="Types.") for a in p.args)
            if p.args
            else "{}"
        )
        ret_str = render_type(p.ret, qual_prefix="Types.")
        param_pat = ", ".join("_" for _ in p.args) if p.args else "_"
        val = render_value(p.ret, nom_map, qual_prefix="Types.")
        main_lines.append(f"{p.name} : {args_str} -> {ret_str}")
        main_lines.append(f"{p.name} = |{param_pat}| {val}")
        main_lines.append("")

    files["main.roc"] = "\n".join(main_lines)
    return files


def emit_probe_module(prog: Prog) -> tuple[str, dict[str, tuple[str, TypeExpr]]]:
    """Emit a standalone `Probe.roc` test module containing the exact same
    nominal declarations and one self-recursive probe function per boundary type
    (every `provides` return and argument type, and every `hosted` arg/ret).

    Each probed boundary type is sealed in a local nominal wrapper `Closed_<p> := <T>`
    so open structural tag-union rows close identically to a platform boundary under
    both `--specialize=yes` and `--specialize=no`.

    Returns `(roc_source, probe_map)` where `probe_map[proc_name] = (role_label, TypeExpr)`.
    """
    nom_map = prog.nominal_map()
    probe_entries: list[tuple[str, str, TypeExpr]] = []

    for p in prog.provides:
        probe_entries.append((f"probe_prov_{p.name}_ret", f"provides:{p.ffi_symbol}:ret", p.ret))
        for i, arg in enumerate(p.args):
            probe_entries.append(
                (f"probe_prov_{p.name}_arg{i}", f"provides:{p.ffi_symbol}:arg{i}", arg)
            )

    for h in prog.hosted:
        clean = h.name.rstrip("!")
        probe_entries.append((f"probe_host_{clean}_ret", f"hosted:{h.ffi_symbol}:ret", h.ret))
        for i, arg in enumerate(h.args):
            probe_entries.append(
                (f"probe_host_{clean}_arg{i}", f"hosted:{h.ffi_symbol}:arg{i}", arg)
            )

    closed_decls: list[NominalDecl] = []
    for idx, (_proc_name, _label, ty) in enumerate(probe_entries):
        closed_decls.append(NominalDecl(f"ClosedProbe{idx}", (), ty))

    all_decls = prog.nominals + tuple(closed_decls)
    ext_nom_map = {d.name: d for d in all_decls}
    lines = [_emit_nominal_decls(all_decls, "Probe").rstrip(), ""]
    probe_map: dict[str, tuple[str, TypeExpr]] = {}

    for idx, (proc_name, label, ty) in enumerate(probe_entries):
        wrapper = NomApp(f"ClosedProbe{idx}", ())
        val_str = render_value(wrapper, ext_nom_map, qual_prefix="Probe.")
        lines.append(f"{proc_name} : U64 -> Probe.ClosedProbe{idx}")
        lines.append(f"{proc_name} = |n| if n > 0 {proc_name}(n - 1) else {val_str}")
        lines.append("")
        probe_map[proc_name] = (label, ty)

    lines.append("expect {")
    for proc_name in probe_map:
        lines.append(f"\t_ = {proc_name}(0)")
    lines.append("\tTrue")
    lines.append("}")
    lines.append("")
    return "\n".join(lines), probe_map


# ---------------------------------------------------------------------------
# Compositional random typed-construct generator
# ---------------------------------------------------------------------------

_FIELD_POOL = (
    "alpha",
    "beta",
    "gamma",
    "delta",
    "eps",
    "zeta",
    "eta",
    "theta",
    "count",
    "flag",
    "tag_id",
    "label",
    "next",
    "payload",
    "score",
    "empty",
)

_TAG_POOL = (
    "Alpha",
    "Beta",
    "Gamma",
    "Delta",
    "Empty",
    "Item",
    "Node",
    "Leaf",
    "Wrap",
    "Pair",
    "Branch",
    "Done",
    "Step",
    "Ready",
)

# Weighted scalar pool: emphasizes alignment diversity + ZST + refcounted Str.
_SCALAR_WEIGHTS: tuple[tuple[str, int], ...] = (
    ("U8", 3),
    ("Bool", 2),
    ("U16", 2),
    ("I16", 1),
    ("U32", 2),
    ("I32", 1),
    ("U64", 4),
    ("I64", 2),
    ("U128", 2),
    ("I128", 1),
    ("F32", 1),
    ("F64", 2),
    ("Dec", 2),
    ("Str", 4),
    ("Unit", 3),
)


def _pick_scalar(rng: random.Random) -> Prim:
    names = [n for n, _ in _SCALAR_WEIGHTS]
    weights = [w for _, w in _SCALAR_WEIGHTS]
    return Prim(rng.choices(names, weights=weights, k=1)[0])


def gen_prog(seed: int) -> Prog:
    """Randomly compose small typed constructs into a valid Roc platform."""
    rng = random.Random(seed)
    n_noms = rng.randint(2, 6)
    nom_names = [f"N{i}" for i in range(n_noms)]

    # Decide arities (0, 1, or 2 type params) for each nominal.
    arities: dict[str, int] = {}
    params_by_nom: dict[str, tuple[str, ...]] = {}
    for name in nom_names:
        ar = rng.choices([0, 1, 2], weights=[5, 3, 2], k=1)[0]
        arities[name] = ar
        params_by_nom[name] = tuple(f"p{j}" for j in range(ar))

    # Optionally form one recursive SCC over the last 1 or 2 nominals so earlier
    # nominals remain acyclic and can be freely instantiated/permuted inside it.
    rec_mode = rng.choices(
        ["none", "self", "mutual_record_union", "mutual_generic"],
        weights=[3, 3, 2, 2],
        k=1,
    )[0]
    rec_group: list[str] = []
    if rec_mode == "self" and n_noms >= 1:
        rec_group = [nom_names[-1]]
    elif rec_mode in ("mutual_record_union", "mutual_generic") and n_noms >= 2:
        rec_group = [nom_names[-2], nom_names[-1]]
        if rec_mode == "mutual_record_union":
            # Mutual record + tag-union group: share arity (0 or 1).
            shared_ar = rng.choices([0, 1], weights=[3, 1], k=1)[0]
            for nm in rec_group:
                arities[nm] = shared_ar
                params_by_nom[nm] = tuple(f"p{j}" for j in range(shared_ar))
        elif rec_mode == "mutual_generic":
            # Mutually recursive generic group with arity 2 (supports involutive swap).
            for nm in rec_group:
                arities[nm] = 2
                params_by_nom[nm] = ("p0", "p1")

    rec_set = set(rec_group)
    decls_so_far: list[NominalDecl] = []

    def gen_type(
        depth: int,
        in_scope_params: tuple[str, ...],
        available_acyclic: list[str],
        *,
        allow_large_union: bool = False,
        allow_zst: bool = True,
        rec_refs: list[tuple[str, tuple[TypeExpr, ...]]] | None = None,
    ) -> TypeExpr:
        if depth <= 0:
            choices: list[tuple[str, int]] = [("scalar", 6)]
            if in_scope_params:
                choices.append(("var", 5))
            if available_acyclic:
                choices.append(("nom", 3))
            if rec_refs:
                choices.append(("rec", 4))
            kind = rng.choices(
                [k for k, _ in choices], weights=[w for _, w in choices], k=1
            )[0]
            if kind == "var":
                return VarT(rng.choice(in_scope_params))
            if kind == "rec" and rec_refs:
                nm, rargs = rng.choice(rec_refs)
                return NomApp(nm, rargs)
            if kind == "nom" and available_acyclic:
                nm = rng.choice(available_acyclic)
                a = arities[nm]
                args = tuple(
                    gen_type(0, in_scope_params, [], allow_zst=allow_zst)
                    for _ in range(a)
                )
                return NomApp(nm, args)
            s = _pick_scalar(rng)
            if not allow_zst and s.name == "Unit":
                return Prim("U64")
            return s

        kinds = [
            ("scalar", 5),
            ("list", 4),
            ("box", 4),
            ("tuple", 3),
            ("record", 5),
            ("tag_union", 5),
            ("try", 3),
        ]
        if in_scope_params:
            kinds.append(("var", 5))
        if available_acyclic:
            kinds.append(("nom", 5))
        if rec_refs:
            kinds.append(("rec", 4))

        kind = rng.choices([k for k, _ in kinds], weights=[w for _, w in kinds], k=1)[0]

        if kind == "scalar":
            s = _pick_scalar(rng)
            if not allow_zst and s.name == "Unit":
                return Prim("U64")
            return s
        if kind == "var":
            return VarT(rng.choice(in_scope_params))
        if kind == "rec" and rec_refs:
            nm, rargs = rng.choice(rec_refs)
            return NomApp(nm, rargs)
        if kind == "list":
            elem = gen_type(
                depth - 1,
                in_scope_params,
                available_acyclic,
                rec_refs=rec_refs,
            )
            return ListT(elem)
        if kind == "box":
            inner = gen_type(
                depth - 1,
                in_scope_params,
                available_acyclic,
                rec_refs=rec_refs,
            )
            return BoxT(inner)
        if kind == "tuple":
            arity = rng.randint(2, 3)
            elems = tuple(
                gen_type(depth - 1, in_scope_params, available_acyclic, rec_refs=rec_refs)
                for _ in range(arity)
            )
            return TupleT(elems)
        if kind == "record":
            n_fields = rng.choices([0, 1, 2, 3, 4], weights=[1, 2, 4, 4, 2], k=1)[0]
            if not allow_zst and n_fields == 0:
                n_fields = 2
            fnames = rng.sample(_FIELD_POOL, k=n_fields)
            fields = tuple(
                (
                    fn,
                    gen_type(
                        depth - 1, in_scope_params, available_acyclic, rec_refs=rec_refs
                    ),
                )
                for fn in fnames
            )
            return RecordT(fields)
        if kind == "try":
            ok_t = gen_type(
                depth - 1, in_scope_params, available_acyclic, rec_refs=rec_refs
            )
            err_t = gen_type(depth - 1, in_scope_params, available_acyclic)
            return TryT(ok_t, err_t)
        if kind == "nom" and available_acyclic:
            nm = rng.choice(available_acyclic)
            a = arities[nm]
            if a == 2 and len(in_scope_params) == 2 and rng.random() < 0.65:
                # Exercise parameter swapping / permutation / nesting!
                perm = rng.choice(
                    [
                        (VarT(in_scope_params[1]), VarT(in_scope_params[0])),
                        (
                            ListT(VarT(in_scope_params[1])),
                            BoxT(VarT(in_scope_params[0])),
                        ),
                        (VarT(in_scope_params[1]), VarT(in_scope_params[1])),
                    ]
                )
                return NomApp(nm, perm)
            args = tuple(
                gen_type(depth - 1, in_scope_params, available_acyclic)
                for _ in range(a)
            )
            return NomApp(nm, args)
        # tag_union
        return gen_tag_union(
            depth - 1,
            in_scope_params,
            available_acyclic,
            allow_large=allow_large_union,
            rec_refs=rec_refs,
        )

    def gen_tag_union(
        depth: int,
        in_scope_params: tuple[str, ...],
        available_acyclic: list[str],
        *,
        allow_large: bool = False,
        min_tags: int = 1,
        rec_refs: list[tuple[str, tuple[TypeExpr, ...]]] | None = None,
    ) -> TagUnionT:
        if allow_large and min_tags <= 2 and rng.random() < 0.10:
            n_tags = rng.randint(257, 264)
            tags: list[TagVariant] = []
            # Make most tags payload-free and optionally 1-2 with payloads.
            with_payload = rng.random() < 0.45
            for i in range(n_tags):
                tname = f"T{i:03d}"
                if with_payload and i in (0, n_tags - 1):
                    p = gen_type(0, in_scope_params, available_acyclic)
                    tags.append(TagVariant(tname, (p,)))
                else:
                    tags.append(TagVariant(tname, ()))
            return TagUnionT(tuple(tags))

        count_choices = [c for c in (1, 2, 3, 4) if c >= min_tags]
        count_weights = {1: 4, 2: 5, 3: 4, 4: 2}
        n_tags = rng.choices(
            count_choices, weights=[count_weights[c] for c in count_choices], k=1
        )[0]
        tnames = rng.sample(_TAG_POOL, k=n_tags)
        tags_out: list[TagVariant] = []
        for idx, tn in enumerate(tnames):
            # When rec_refs is active, keep tag 0 as a guaranteed non-recursive base case.
            use_rec = rec_refs if (rec_refs and idx > 0) else None
            if n_tags == 1:
                p_arity = rng.choices([0, 1, 2], weights=[2, 6, 3], k=1)[0]
            else:
                p_arity = rng.choices([0, 1, 2], weights=[4, 5, 2], k=1)[0]
            if use_rec and idx == n_tags - 1:
                # Ensure at least one payload references the recursive group.
                p_arity = max(1, p_arity)
            payloads: list[TypeExpr] = []
            for pi in range(p_arity):
                if use_rec and idx == n_tags - 1 and pi == 0:
                    nm, rargs = rng.choice(use_rec)
                    # Either direct recursive nominal, List(rec), Box(rec), or record containing rec.
                    wrap = rng.choices(
                        ["direct", "box", "list", "rec_field"],
                        weights=[4, 2, 2, 2],
                        k=1,
                    )[0]
                    ref_t: TypeExpr = NomApp(nm, rargs)
                    if wrap == "box":
                        ref_t = BoxT(ref_t)
                    elif wrap == "list":
                        ref_t = ListT(ref_t)
                    elif wrap == "rec_field":
                        extra = gen_type(0, in_scope_params, available_acyclic)
                        ref_t = RecordT((("item", extra), ("next", ref_t)))
                    payloads.append(ref_t)
                else:
                    payloads.append(
                        gen_type(
                            depth,
                            in_scope_params,
                            available_acyclic,
                            rec_refs=use_rec,
                        )
                    )
            tags_out.append(TagVariant(tn, tuple(payloads)))
        return TagUnionT(tuple(tags_out))

    # 1. Build acyclic nominals first.
    acyclic_names = [nm for nm in nom_names if nm not in rec_set]
    available_acyclic: list[str] = []
    for nm in acyclic_names:
        ps = params_by_nom[nm]
        # Compositional backing: record, tag_union, tuple, list, box, try, or nominal app.
        backing_kind = rng.choices(
            ["record", "tag_union", "tuple", "list", "box", "try", "nom_wrap"],
            weights=[5, 6, 2, 2, 2, 2, 2 if available_acyclic else 0],
            k=1,
        )[0]
        if backing_kind == "record":
            n_fields = rng.choices([0, 1, 2, 3, 4], weights=[1, 2, 4, 4, 2], k=1)[0]
            fnames = rng.sample(_FIELD_POOL, k=n_fields)
            backing: TypeExpr = RecordT(
                tuple(
                    (fn, gen_type(1, ps, available_acyclic)) for fn in fnames
                )
            )
        elif backing_kind == "tag_union":
            backing = gen_tag_union(1, ps, available_acyclic, allow_large=True)
        elif backing_kind == "tuple":
            backing = TupleT(
                tuple(gen_type(1, ps, available_acyclic) for _ in range(rng.randint(2, 3)))
            )
        elif backing_kind == "list":
            backing = ListT(gen_type(1, ps, available_acyclic))
        elif backing_kind == "box":
            backing = BoxT(gen_type(1, ps, available_acyclic))
        elif backing_kind == "try":
            backing = TryT(
                gen_type(1, ps, available_acyclic),
                gen_type(1, ps, available_acyclic),
            )
        else:
            target = rng.choice(available_acyclic)
            ta = arities[target]
            if ta == 2 and len(ps) == 2:
                backing = NomApp(target, (VarT(ps[1]), VarT(ps[0])))
            else:
                backing = NomApp(
                    target, tuple(gen_type(1, ps, available_acyclic) for _ in range(ta))
                )
        decls_so_far.append(NominalDecl(nm, ps, backing))
        available_acyclic.append(nm)

    # 2. Build optional recursive SCC.
    if rec_mode == "self" and rec_group:
        nm = rec_group[0]
        ps = params_by_nom[nm]
        self_args = tuple(VarT(p) for p in ps)
        # Either a recursive tag union (>=2 tags, base + recursive) or a record with List(Self).
        if rng.random() < 0.75:
            rec_refs = [(nm, self_args)]
            if ps and rng.random() < 0.35:
                # Also allow ground recursive call e.g. Chain(Str)
                ground_args = tuple(_pick_scalar(rng) for _ in ps)
                rec_refs.append((nm, ground_args))
            backing = gen_tag_union(
                1, ps, available_acyclic, min_tags=2, rec_refs=rec_refs
            )
        else:
            extra_fields = rng.sample(_FIELD_POOL, k=rng.randint(1, 3))
            fields = [(fn, gen_type(1, ps, available_acyclic)) for fn in extra_fields]
            fields.append(("children", ListT(NomApp(nm, self_args))))
            backing = RecordT(tuple(fields))
        decls_so_far.append(NominalDecl(nm, ps, backing))

    elif rec_mode == "mutual_record_union" and len(rec_group) == 2:
        rec_nm, tu_nm = rec_group
        ps = params_by_nom[rec_nm]
        p_args = tuple(VarT(p) for p in ps)
        # Record nominal referencing tag-union nominal + extra fields
        extra_fnames = rng.sample(
            [f for f in _FIELD_POOL if f != "next"], k=rng.randint(1, 3)
        )
        rfields: list[tuple[str, TypeExpr]] = [
            ("next", NomApp(tu_nm, p_args)),
        ]
        for fn in extra_fnames:
            rfields.append((fn, gen_type(1, ps, available_acyclic)))
        decls_so_far.append(NominalDecl(rec_nm, ps, RecordT(tuple(rfields))))
        # Tag union nominal referencing record nominal (with a non-recursive base tag!)
        base_tag = TagVariant(
            "Base",
            () if rng.random() < 0.6 else (gen_type(0, ps, available_acyclic),),
        )
        branch_payload: TypeExpr = NomApp(rec_nm, p_args)
        if rng.random() < 0.25:
            branch_payload = BoxT(branch_payload)
        rec_tag = TagVariant("Branch", (branch_payload,))
        extra_tags = []
        if rng.random() < 0.4:
            extra_tags.append(TagVariant("Alt", (gen_type(0, ps, available_acyclic),)))
        decls_so_far.append(
            NominalDecl(tu_nm, ps, TagUnionT((base_tag, rec_tag, *extra_tags)))
        )

    elif rec_mode == "mutual_generic" and len(rec_group) == 2:
        a_nm, b_nm = rec_group
        # Involutive parameter swap: A(p0, p1) -> B(p1, p0) -> A(p1, p0) = A(p0, p1)
        # Valid under Roc's regularity checker while exercising generic mutual recursion!
        swap_args = (VarT("p1"), VarT("p0"))
        a_base = TagVariant("DoneA", (VarT("p0"),))
        a_step = TagVariant("StepA", (NomApp(b_nm, swap_args),))
        b_base = TagVariant("DoneB", (VarT("p0"),))
        b_step = TagVariant("StepB", (NomApp(a_nm, swap_args),))
        decls_so_far.append(NominalDecl(a_nm, ("p0", "p1"), TagUnionT((a_base, a_step))))
        decls_so_far.append(NominalDecl(b_nm, ("p0", "p1"), TagUnionT((b_base, b_step))))

    all_nom_names = [d.name for d in decls_so_far]

    def gen_concrete_type(depth: int) -> TypeExpr:
        return gen_type(depth, (), all_nom_names, allow_large_union=True)

    # 3. Generate provides entries covering every declared nominal at least once
    # (and instantiating generic nominals at 2 distinct concrete types when possible).
    provides: list[ProvidesEntry] = []
    entry_idx = 0

    for decl in decls_so_far:
        inst_count = 2 if decl.params and rng.random() < 0.6 else 1
        for k in range(inst_count):
            if decl.params:
                # Pick distinct concrete args for k=0 vs k=1 to test shape_id disambiguation!
                if k == 0:
                    cargs = tuple(
                        gen_concrete_type(1 if rng.random() < 0.5 else 0)
                        for _ in decl.params
                    )
                else:
                    alt_prims = [Prim("Str"), Prim("U128"), Prim("U8"), Prim("F64")]
                    cargs = tuple(
                        rng.choice(alt_prims) for _ in decl.params
                    )
            else:
                cargs = ()
            ret_ty: TypeExpr = NomApp(decl.name, cargs)
            if rng.random() < 0.25:
                ret_ty = rng.choice(
                    [ListT(ret_ty), BoxT(ret_ty), TryT(ret_ty, Prim("Str"))]
                )
            n_args = rng.choices([0, 1, 2], weights=[4, 4, 2], k=1)[0]
            arg_tys = tuple(gen_concrete_type(1) for _ in range(n_args))
            name = f"entry_{entry_idx}"
            provides.append(ProvidesEntry(name, f"roc_{name}", arg_tys, ret_ty))
            entry_idx += 1

    # Add 1-2 extra composed structural entrypoints.
    for _ in range(rng.randint(1, 2)):
        ret_ty = gen_concrete_type(2)
        n_args = rng.choices([0, 1], weights=[5, 5], k=1)[0]
        arg_tys = tuple(gen_concrete_type(1) for _ in range(n_args))
        name = f"entry_{entry_idx}"
        provides.append(ProvidesEntry(name, f"roc_{name}", arg_tys, ret_ty))
        entry_idx += 1

    # Optionally add 1 hosted function.
    hosted: list[HostedEntry] = []
    if rng.random() < 0.5:
        h_arg = gen_concrete_type(1)
        h_ret = gen_concrete_type(1)
        hosted.append(HostedEntry("roundtrip!", "roc_host_roundtrip", (h_arg,), h_ret))

    return Prog(
        nominals=tuple(decls_so_far),
        provides=tuple(provides),
        hosted=tuple(hosted),
        platform_name=f"glue-fuzz-{seed}",
    )
