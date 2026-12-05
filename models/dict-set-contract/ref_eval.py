"""Pure Python reference model and IR dataclasses for dict-set-contract.

Models Roc's `Dict(k, v)` and `Set(k)` strictly via Python's built-in `dict` and `set`
under pure value semantics (copy-on-every-operation, zero aliasing side effects).
All rendered outputs are canonically sorted by UTF-8 byte order so hash/bucket iteration
order never causes false positives.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any


# --------------------------------------------------------------------------------------------- Type descriptors

DICT_KEY_VAL_TYPES: list[tuple[str, str]] = [
    ("U64", "U64"),
    ("Str", "List(U64)"),
    ("Str", "Str"),
    ("List(U64)", "Str"),
    ("DerKey", "Str"),
    ("CollKey", "List(U64)"),
    ("TupleKey", "U64"),
    ("RecKey", "Str"),
]

SET_ELEM_TYPES: list[str] = [
    "U64",
    "Str",
    "List(U64)",
    "DerKey",
    "CollKey",
    "TupleKey",
    "RecKey",
]


def roc_type_name(ty: str) -> str:
    if ty == "TupleKey":
        return "(U64, Str)"
    if ty == "RecKey":
        return "{ id : U64, tag : Str }"
    return ty


# --------------------------------------------------------------------------------------------- IR dataclasses

@dataclass
class StaticDict:
    name: str
    k_ty: str
    v_ty: str
    pairs: list[tuple[Any, Any]]


@dataclass
class StaticSet:
    name: str
    k_ty: str
    items: list[Any]


@dataclass
class DictStep:
    out_var: str
    op: str
    args: tuple[Any, ...]


@dataclass
class DictCase:
    k_ty: str
    v_ty: str
    steps: list[DictStep]
    watch_vars: list[str]
    probe_keys: list[Any]
    static_refs: list[str] = field(default_factory=list)
    eq_pairs: list[tuple[str, str]] = field(default_factory=list)
    fold_vars: list[str] = field(default_factory=list)
    kv_proj_vars: list[str] = field(default_factory=list)


@dataclass
class SetStep:
    out_var: str
    op: str
    args: tuple[Any, ...]


@dataclass
class SetCase:
    k_ty: str
    steps: list[SetStep]
    watch_vars: list[str]
    probe_keys: list[Any]
    static_refs: list[str] = field(default_factory=list)
    eq_pairs: list[tuple[str, str]] = field(default_factory=list)
    fold_vars: list[str] = field(default_factory=list)


@dataclass
class Prog:
    static_dicts: list[StaticDict] = field(default_factory=list)
    static_sets: list[StaticSet] = field(default_factory=list)
    dict_cases: list[DictCase] = field(default_factory=list)
    set_cases: list[SetCase] = field(default_factory=list)


# --------------------------------------------------------------------------------------------- Canonical formatting

def esc_str(s: str) -> str:
    s = s.replace("\\", "\\\\")
    s = s.replace("\n", "\\n")
    s = s.replace("\r", "\\r")
    s = s.replace("\t", "\\t")
    s = s.replace('"', '\\"')
    return f'"{s}"'


def fmt_val(ty: str, v: Any) -> str:
    if ty == "U64":
        return str(v)
    if ty == "Str":
        return esc_str(v)
    if ty == "List(U64)":
        return "[" + ",".join(str(x) for x in v) + "]"
    if ty == "DerKey":
        return f"DK({v[0]},{esc_str(v[1])})"
    if ty == "CollKey":
        return f"CK({v[0]},{esc_str(v[1])})"
    if ty == "TupleKey":
        return f"({v[0]},{esc_str(v[1])})"
    if ty == "RecKey":
        return f"R({v[0]},{esc_str(v[1])})"
    raise ValueError(f"unknown type: {ty}")


def sort_utf8(strs: list[str]) -> list[str]:
    return sorted(strs, key=lambda s: s.encode("utf-8"))


def fmt_dict_canonical(k_ty: str, v_ty: str, d: dict[Any, Any]) -> str:
    items = sort_utf8([f"{fmt_val(k_ty, k)}=>{fmt_val(v_ty, v)}" for k, v in d.items()])
    return "{" + ",".join(items) + "}"


def fmt_set_canonical(k_ty: str, s: set[Any]) -> str:
    items = sort_utf8([fmt_val(k_ty, k) for k in s])
    return "{" + ",".join(items) + "}"


def fmt_sorted_list(ty: str, xs: list[Any]) -> str:
    items = sort_utf8([fmt_val(ty, x) for x in xs])
    return "[" + ",".join(items) + "]"


def fmt_bool(b: bool) -> str:
    return "True" if b else "False"


def fmt_try(v_ty: str, present: bool, val: Any) -> str:
    if present:
        return f"Ok({fmt_val(v_ty, val)})"
    return "Err"


# --------------------------------------------------------------------------------------------- Weights, predicates, transforms

def ascii_upper(s: str) -> str:
    return "".join(chr(ord(c) - 32) if "a" <= c <= "z" else c for c in s)


def ascii_lower(s: str) -> str:
    return "".join(chr(ord(c) + 32) if "A" <= c <= "Z" else c for c in s)


def weight_str(s: str) -> int:
    b = s.encode("utf-8")
    return len(b) * 17 + (b[0] if b else 0)


def weight_val(ty: str, v: Any) -> int:
    if ty == "U64":
        return (v % 10000) * 31 + 7
    if ty == "Str":
        return weight_str(v)
    if ty == "List(U64)":
        return len(v) * 13 + sum(x % 10000 for x in v)
    if ty in ("DerKey", "CollKey", "TupleKey", "RecKey"):
        return (v[0] % 10000) * 29 + weight_str(v[1]) + 3
    raise ValueError(f"unknown type: {ty}")


def pred_key(k_ty: str, pred: str, k: Any) -> bool:
    if pred == "all_true":
        return True
    if pred == "all_false":
        return False
    if pred == "k_mod2":
        if k_ty == "U64":
            return k % 2 == 0
        if k_ty == "Str":
            return len(k.encode("utf-8")) % 2 == 0
        if k_ty == "List(U64)":
            return len(k) % 2 == 0
        return k[0] % 2 == 0
    if pred == "k_mod3":
        if k_ty == "U64":
            return k % 3 == 0
        if k_ty == "Str":
            return len(k.encode("utf-8")) % 3 == 0
        if k_ty == "List(U64)":
            return len(k) % 3 == 0
        return k[0] % 3 == 0
    if pred == "k_nonempty":
        if k_ty == "U64":
            return k > 0
        if k_ty == "Str":
            return len(k) > 0
        if k_ty == "List(U64)":
            return len(k) > 0
        return len(k[1]) > 0
    raise ValueError(f"unknown key pred: {pred}")


def pred_val(v_ty: str, pred: str, v: Any) -> bool:
    if pred == "v_mod2":
        if v_ty == "U64":
            return v % 2 == 0
        if v_ty == "Str":
            return len(v.encode("utf-8")) % 2 == 0
        if v_ty == "List(U64)":
            return len(v) % 2 == 0
        raise ValueError(v_ty)
    if pred == "v_nonempty":
        if v_ty == "U64":
            return v > 0
        if v_ty == "Str":
            return len(v) > 0
        if v_ty == "List(U64)":
            return len(v) > 0
        raise ValueError(v_ty)
    raise ValueError(f"unknown val pred: {pred}")


def pred_pair(k_ty: str, v_ty: str, pred: str, k: Any, v: Any) -> bool:
    if pred in ("all_true", "all_false", "k_mod2", "k_mod3", "k_nonempty"):
        return pred_key(k_ty, pred, k)
    if pred in ("v_mod2", "v_nonempty"):
        return pred_val(v_ty, pred, v)
    if pred == "both_mod2":
        return pred_key(k_ty, "k_mod2", k) and pred_val(v_ty, "v_mod2", v)
    raise ValueError(f"unknown pair pred: {pred}")


def transform_val(k_ty: str, v_ty: str, xform: str, k: Any, v: Any) -> Any:
    if v_ty == "U64":
        if xform == "inc":
            return (v % 1000) + 1
        if xform == "add_kw":
            return (v % 1000) + (weight_val(k_ty, k) % 97)
        if xform == "const0":
            return 0
    elif v_ty == "Str":
        if xform == "upper":
            return ascii_upper(v)
        if xform == "grow_heap":
            if len(v.encode("utf-8")) > 40:
                return ascii_lower(v)
            return v + "_heap_seg_0123456789"
        if xform == "tag_k":
            if len(v.encode("utf-8")) > 40:
                return ascii_upper(v)
            return v + ("_E" if pred_key(k_ty, "k_mod2", k) else "_O")
    elif v_ty == "List(U64)":
        if xform == "append_7":
            if len(v) >= 8:
                return v[1:]
            return v + (7,)
        if xform == "rev":
            return tuple(reversed(v))
        if xform == "inc_elems":
            return tuple((x % 1000) + 1 for x in v)
    raise ValueError(f"unknown val transform {xform} for {v_ty}")


def transform_val_only(v_ty: str, xform: str, v: Any) -> Any:
    """Transform depending only on `v` (used in Dict.update)."""
    if v_ty == "U64":
        if xform == "inc":
            return (v % 1000) + 1
        if xform == "double":
            return (v % 500) * 2
        if xform == "const0":
            return 0
    elif v_ty == "Str":
        if xform == "upper":
            return ascii_upper(v)
        if xform == "grow_heap":
            if len(v.encode("utf-8")) > 40:
                return ascii_lower(v)
            return v + "_heap_seg_0123456789"
    elif v_ty == "List(U64)":
        if xform == "append_7":
            if len(v) >= 8:
                return v[1:]
            return v + (7,)
        if xform == "rev":
            return tuple(reversed(v))
        if xform == "inc_elems":
            return tuple((x % 1000) + 1 for x in v)
    raise ValueError(f"unknown val-only transform {xform} for {v_ty}")


def transform_set_elem(k_ty: str, xform: str, k: Any) -> Any:
    if k_ty == "U64":
        if xform == "inc":
            return (k % 50) + 1
        if xform == "mod4":
            return k % 4
        if xform == "double":
            return (k % 25) * 2
    elif k_ty == "Str":
        if xform == "upper":
            return ascii_upper(k)
        if xform == "grow_heap":
            if len(k.encode("utf-8")) > 40:
                return ascii_lower(k)
            return k + "_heap_seg_0123456789"
        if xform == "collapse":
            return "even_heap_bucket_0123456789" if len(k.encode("utf-8")) % 2 == 0 else "odd"
    elif k_ty == "List(U64)":
        if xform == "rev":
            return tuple(reversed(k))
        if xform == "append_7":
            return k[1:] if len(k) >= 8 else k + (7,)
        if xform == "collapse":
            return (len(k),)
    elif k_ty in ("DerKey", "CollKey", "TupleKey", "RecKey"):
        if xform == "bump_id":
            return ((k[0] % 12) + 1, k[1])
        if xform == "upper_tag":
            return (k[0], ascii_upper(k[1]))
        if xform == "collapse":
            return (k[0] % 3, "c")
    raise ValueError(f"unknown set transform {xform} for {k_ty}")


# --------------------------------------------------------------------------------------------- Pure Python Dict/Set evaluation

def eval_static_dict(sd: StaticDict) -> dict[Any, Any]:
    out: dict[Any, Any] = {}
    for k, v in sd.pairs:
        out[k] = v
    return out


def eval_static_set(ss: StaticSet) -> set[Any]:
    return set(ss.items)


def eval_dict_step(
    env: dict[str, dict[Any, Any]],
    statics: dict[str, dict[Any, Any]],
    k_ty: str,
    v_ty: str,
    step: DictStep,
) -> tuple[dict[Any, Any], list[str]]:
    """Evaluate one DictStep purely, returning (new_dict, expected_note_tokens)."""
    op = step.op
    a = step.args
    notes: list[str] = []

    def get_d(name: str) -> dict[Any, Any]:
        if name in env:
            return env[name]
        return statics[name]

    if op == "static":
        return dict(statics[a[0]]), notes
    if op == "empty":
        return {}, notes
    if op == "with_capacity":
        notes.append("cap_ok")
        return {}, notes
    if op == "single":
        k, v = a
        return {k: v}, notes
    if op == "from_list":
        (pairs,) = a
        d: dict[Any, Any] = {}
        for k, v in pairs:
            d[k] = v
        return d, notes
    if op == "insert":
        src, k, v = a
        d = dict(get_d(src))
        d[k] = v
        return d, notes
    if op == "remove":
        src, k = a
        d = dict(get_d(src))
        d.pop(k, None)
        return d, notes
    if op == "update":
        src, k, alter_kind, xform, default_v = a
        d = dict(get_d(src))
        present = k in d
        if alter_kind == "upsert":
            if present:
                d[k] = transform_val_only(v_ty, xform, d[k])
            else:
                d[k] = default_v
        elif alter_kind == "toggle":
            if present:
                del d[k]
            else:
                d[k] = default_v
        elif alter_kind == "only_remove":
            if present:
                del d[k]
        elif alter_kind == "only_update":
            if present:
                d[k] = transform_val_only(v_ty, xform, d[k])
        elif alter_kind == "noop":
            pass
        else:
            raise ValueError(f"unknown alter_kind: {alter_kind}")
        return d, notes
    if op == "clear":
        notes.append("clr_ok")
        return {}, notes
    if op == "reserve":
        src, _extra = a
        notes.append("res_ok")
        return dict(get_d(src)), notes
    if op == "release_excess_capacity":
        src = a[0]
        notes.append("rel_ok")
        return dict(get_d(src)), notes
    if op == "insert_all":
        src1, src2 = a
        d = dict(get_d(src1))
        d.update(get_d(src2))
        return d, notes
    if op == "remove_all":
        src1, src2 = a
        d = dict(get_d(src1))
        for k in get_d(src2):
            d.pop(k, None)
        return d, notes
    if op == "keep_shared":
        src1, src2 = a
        d1 = get_d(src1)
        d2 = get_d(src2)
        return {k: v for k, v in d1.items() if k in d2 and d2[k] == v}, notes
    if op == "keep_if":
        src, pred = a
        return {k: v for k, v in get_d(src).items() if pred_pair(k_ty, v_ty, pred, k, v)}, notes
    if op == "drop_if":
        src, pred = a
        return {k: v for k, v in get_d(src).items() if not pred_pair(k_ty, v_ty, pred, k, v)}, notes
    if op == "map":
        src, xform = a
        return {k: transform_val(k_ty, v_ty, xform, k, v) for k, v in get_d(src).items()}, notes
    if op == "churn":
        src, ins1, rems1, ins2, rems2 = a
        d = dict(get_d(src))
        for k, v in ins1:
            d[k] = v
        for k in rems1:
            d.pop(k, None)
        for k, v in ins2:
            d[k] = v
        for k in rems2:
            d.pop(k, None)
        return d, notes
    raise ValueError(f"unknown DictStep op: {op}")


def eval_set_step(
    env: dict[str, set[Any]],
    statics: dict[str, set[Any]],
    k_ty: str,
    step: SetStep,
) -> tuple[set[Any], list[str]]:
    """Evaluate one SetStep purely, returning (new_set, expected_note_tokens)."""
    op = step.op
    a = step.args
    notes: list[str] = []

    def get_s(name: str) -> set[Any]:
        if name in env:
            return env[name]
        return statics[name]

    if op == "static":
        return set(statics[a[0]]), notes
    if op == "empty":
        return set(), notes
    if op == "with_capacity":
        notes.append("cap_ok")
        return set(), notes
    if op == "single":
        (k,) = a
        return {k}, notes
    if op == "from_list":
        (items,) = a
        return set(items), notes
    if op == "insert":
        src, k = a
        s = set(get_s(src))
        s.add(k)
        return s, notes
    if op == "remove":
        src, k = a
        s = set(get_s(src))
        s.discard(k)
        return s, notes
    if op == "clear":
        notes.append("clr_ok")
        return set(), notes
    if op == "reserve":
        src, _extra = a
        notes.append("res_ok")
        return set(get_s(src)), notes
    if op == "release_excess_capacity":
        src = a[0]
        notes.append("rel_ok")
        return set(get_s(src)), notes
    if op == "union":
        src1, src2 = a
        return set(get_s(src1)) | set(get_s(src2)), notes
    if op == "intersection":
        src1, src2 = a
        return set(get_s(src1)) & set(get_s(src2)), notes
    if op == "difference":
        src1, src2 = a
        return set(get_s(src1)) - set(get_s(src2)), notes
    if op == "keep_if":
        src, pred = a
        return {k for k in get_s(src) if pred_key(k_ty, pred, k)}, notes
    if op == "drop_if":
        src, pred = a
        return {k for k in get_s(src) if not pred_key(k_ty, pred, k)}, notes
    if op == "map":
        src, xform = a
        return {transform_set_elem(k_ty, xform, k) for k in get_s(src)}, notes
    if op == "churn":
        src, ins1, rems1, ins2, rems2 = a
        s = set(get_s(src))
        for k in ins1:
            s.add(k)
        for k in rems1:
            s.discard(k)
        for k in ins2:
            s.add(k)
        for k in rems2:
            s.discard(k)
        return s, notes
    raise ValueError(f"unknown SetStep op: {op}")


def eval_dict_case(idx: int, c: DictCase, static_dicts: dict[str, dict[Any, Any]]) -> str:
    env: dict[str, dict[Any, Any]] = {}
    notes: list[str] = []
    for step in c.steps:
        val, step_notes = eval_dict_step(env, static_dicts, c.k_ty, c.v_ty, step)
        env[step.out_var] = val
        notes.extend(step_notes)

    def lookup(name: str) -> dict[Any, Any]:
        return env[name] if name in env else static_dicts[name]

    parts: list[str] = [f"d{idx}"]
    parts.append("notes=" + (",".join(notes) if notes else "-"))

    # Observe every watched snapshot + referenced static constant AFTER all mutations.
    observed = list(c.watch_vars) + [s for s in c.static_refs if s not in c.watch_vars]
    for w in observed:
        d = lookup(w)
        canon = fmt_dict_canonical(c.k_ty, c.v_ty, d)
        probes = []
        for pk in c.probe_keys:
            present = pk in d
            probes.append(f"{fmt_bool(present)}:{fmt_try(c.v_ty, present, d.get(pk))}")
        parts.append(
            f"{w}=len:{len(d)}/emp:{fmt_bool(len(d) == 0)}/cap:ok/"
            f"rt:True/items:{canon}/probes:[{','.join(probes)}]"
        )

    for w in c.kv_proj_vars:
        d = lookup(w)
        ks = fmt_sorted_list(c.k_ty, list(d.keys()))
        vs = fmt_sorted_list(c.v_ty, list(d.values()))
        parts.append(f"kv({w})={ks}|{vs}")

    for w in c.fold_vars:
        d = lookup(w)
        total = sum(weight_val(c.k_ty, k) * 3 + weight_val(c.v_ty, v) + 1 for k, v in d.items())
        parts.append(f"fold({w})={total}")

    for w1, w2 in c.eq_pairs:
        eq = lookup(w1) == lookup(w2)
        parts.append(f"eq({w1},{w2})={fmt_bool(eq)}")

    return " ".join(parts)


def eval_set_case(idx: int, c: SetCase, static_sets: dict[str, set[Any]]) -> str:
    env: dict[str, set[Any]] = {}
    notes: list[str] = []
    for step in c.steps:
        val, step_notes = eval_set_step(env, static_sets, c.k_ty, step)
        env[step.out_var] = val
        notes.extend(step_notes)

    def lookup(name: str) -> set[Any]:
        return env[name] if name in env else static_sets[name]

    parts: list[str] = [f"s{idx}"]
    parts.append("notes=" + (",".join(notes) if notes else "-"))

    observed = list(c.watch_vars) + [s for s in c.static_refs if s not in c.watch_vars]
    for w in observed:
        s = lookup(w)
        canon = fmt_set_canonical(c.k_ty, s)
        probes = [fmt_bool(pk in s) for pk in c.probe_keys]
        parts.append(
            f"{w}=len:{len(s)}/emp:{fmt_bool(len(s) == 0)}/cap:ok/"
            f"rt:True/items:{canon}/probes:[{','.join(probes)}]"
        )

    for w in c.fold_vars:
        s = lookup(w)
        total = sum(weight_val(c.k_ty, k) + 1 for k in s)
        parts.append(f"fold({w})={total}")

    for w1, w2 in c.eq_pairs:
        eq = lookup(w1) == lookup(w2)
        parts.append(f"eq({w1},{w2})={fmt_bool(eq)}")

    return " ".join(parts)


def expected_lines(prog: Prog) -> list[str]:
    static_dicts = {sd.name: eval_static_dict(sd) for sd in prog.static_dicts}
    static_sets = {ss.name: eval_static_set(ss) for ss in prog.static_sets}
    lines: list[str] = []
    for i, c in enumerate(prog.dict_cases):
        lines.append(eval_dict_case(i, c, static_dicts))
    for i, c in enumerate(prog.set_cases):
        lines.append(eval_set_case(i, c, static_sets))
    return lines
