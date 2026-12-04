"""Compositional typed random program generator and Roc emitter for builtins-contract.

Generates small typed Roc programs from two suites by composing language constructs recursively
(never catalog-style handwritten scenario emitters):
  - `alias`: List and Str values across ownership states (immortal, unique, shared, pre-reserved,
             self-aliased), random chains of builtin ops, capacity checks, and post-chain
             in-place mutation probes that expose `result_unique` / aliasing bugs.
  - `dec`:   Recursive typed Dec expression trees covering exact arithmetic, saturated ops,
             try ops, rounding, comparisons, to_str, and compositionally built from_str inputs.
"""
from __future__ import annotations

import random
from typing import Any

import ref_eval as ref
from ref_eval import AliasCase, AliasStep, DecCase, DecExpr, Prog


# --------------------------------------------------------------------------------------------- Roc literal helpers

def roc_string(s: str) -> str:
    """Emit a Roc string literal; printable ASCII (except quote, backslash, $) as-is, else \\u(..)."""
    out = ['"']
    for ch in s:
        c = ord(ch)
        if ch in '"\\$' or c < 0x20 or c >= 0x7F:
            out.append(f"\\u({c:x})")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def roc_i128(v: int) -> str:
    if v == ref.DEC_MIN:
        return "I128.lowest"
    if v < 0:
        return f"-{-v}.I128"
    return f"{v}.I128"


def roc_u64(v: int) -> str:
    return f"{v}.U64"


def roc_const_val(ty: str, val: Any) -> str:
    if ty == "U64":
        return roc_u64(val)
    if ty == "Str":
        return roc_string(val)
    if ty == "List(U64)":
        return "[" + ", ".join(roc_u64(x) for x in val) + "]"
    if ty == "List(Str)":
        return "[" + ", ".join(roc_string(x) for x in val) + "]"
    if ty == "List(List(U64))":
        return "[" + ", ".join(roc_const_val("List(U64)", x) for x in val) + "]"
    raise ValueError(f"unknown type: {ty}")


def roc_runtime_val(ty: str, val: Any) -> str:
    """Emit a runtime-constructed value depending on `z : U64` (runtime 0) so it is NOT immortal."""
    if ty == "U64":
        return f"({roc_u64(val)} + z)"
    if ty == "Str":
        if not val:
            return "Str.with_capacity(z)"
        if len(val.encode("utf-8")) <= 2:
            return f"Str.concat({roc_string(val)}, if z == 0 \"\" else \"!\")"
        mid = len(val) // 2
        left, right = val[:mid], val[mid:]
        return f"Str.concat({roc_string(left)}, if z == 0 {roc_string(right)} else \"!\")"
    if ty == "List(U64)":
        if not val:
            return "List.with_capacity(z)"
        elems = [f"({roc_u64(x)} + z)" for x in val]
        return "[" + ", ".join(elems) + "]"
    if ty == "List(Str)":
        if not val:
            return "List.with_capacity(z)"
        elems = [roc_runtime_val("Str", x) for x in val]
        return "[" + ", ".join(elems) + "]"
    if ty == "List(List(U64))":
        if not val:
            return "List.with_capacity(z)"
        elems = [roc_runtime_val("List(U64)", x) for x in val]
        return "[" + ", ".join(elems) + "]"
    raise ValueError(f"unknown type: {ty}")


# --------------------------------------------------------------------------------------------- Suite 1: alias generator

STR_ATOMS = [
    "a", "B", "z", "0", "9", "_", "-", ":", "/", ".",
    "foo", "BAR", "Roc", "AbC", "xyz",
    " ", "  ", "\t", "\n", "\u00a0", "\u3000",
    "café", "CAFÉ", "中", "😀",
    "long_heap_chunk_0123456789",
    "ANOTHER_HEAP_SEGMENT_ABCDEF",
]

LIST_TYPES = ["Str", "List(U64)", "List(Str)", "List(List(U64))"]
OWNERSHIPS = ["immortal", "unique", "shared", "pre_reserved", "self_aliased"]


def _rand_str(rng: random.Random, *, allow_long: bool = True) -> str:
    mode = rng.choices(["empty", "short", "ws", "heap", "utf8"], weights=[12, 28, 18, 28 if allow_long else 4, 14])[0]
    if mode == "empty":
        return ""
    if mode == "short":
        return "".join(rng.choices(STR_ATOMS[:15], k=rng.randint(1, 3)))
    if mode == "ws":
        lead = "".join(rng.choices([" ", "\t", "\n", "\u00a0", ""], k=rng.randint(0, 2)))
        core = "".join(rng.choices(["abc", "XYZ", "café", "", "123_456_789_012_345_678_901"], k=1))
        trail = "".join(rng.choices([" ", "\t", "\n", "\u3000", ""], k=rng.randint(0, 2)))
        return lead + core + trail
    if mode == "heap":
        # Guarantee > 23 UTF-8 bytes so Roc uses heap allocation instead of SSO.
        parts = [rng.choice(STR_ATOMS[-2:])] + rng.choices(STR_ATOMS[:18], k=rng.randint(1, 3))
        s = "".join(parts)
        if len(s.encode("utf-8")) < 26:
            s += "_heap_padding_0123456789"
        return s
    # utf8
    return "".join(rng.choices(["café", "CAFÉ", "中", "😀", "AbC", " "], k=rng.randint(1, 4)))


def _rand_u64(rng: random.Random) -> int:
    return rng.choice([0, 1, 2, 3, 4, 5, 7, 10, 42, 99, rng.randint(0, 500)])


def _rand_elem(rng: random.Random, ety: str) -> Any:
    if ety == "U64":
        return _rand_u64(rng)
    if ety == "Str":
        return _rand_str(rng)
    if ety == "List(U64)":
        n = rng.choices([0, 1, 2, 3, 4], weights=[20, 25, 25, 20, 10])[0]
        return [_rand_u64(rng) for _ in range(n)]
    raise ValueError(ety)


def _rand_container(rng: random.Random, ty: str, ownership: str) -> Any:
    if ty == "Str":
        return _rand_str(rng, allow_long=True)
    ety = ref._elem_ty(ty)
    if ownership == "self_aliased":
        # Prefer 1..3 elements with repeated identical inner elements to stress inner sharing.
        elem = _rand_elem(rng, ety)
        n = rng.choice([1, 2, 3])
        return [ref._deep_copy_val(ety, elem) for _ in range(n)]
    n = rng.choices([0, 1, 2, 3, 4, 5], weights=[16, 22, 22, 18, 12, 10])[0]
    return [_rand_elem(rng, ety) for _ in range(n)]


def _pick_index(rng: random.Random, length: int) -> int:
    cands = [0]
    if length > 0:
        cands.extend([0, length - 1, rng.randrange(length)])
    # Also include boundary / out-of-bounds indices to hit no-op early returns!
    cands.extend([length, length + 1, length + 5])
    return rng.choice(cands)


def _pick_pred(rng: random.Random, ety: str) -> str:
    if ety == "U64":
        return rng.choice(["even", "gt5", "all_true", "all_false"])
    if ety == "Str":
        return rng.choice(["nonempty", "long", "all_true", "all_false"])
    if ety == "List(U64)":
        return rng.choice(["nonempty", "len_gt1", "all_true", "all_false"])
    raise ValueError(ety)


def _pick_transform(rng: random.Random, ety: str) -> str:
    if ety == "U64":
        return rng.choice(["inc", "double", "add7"])
    if ety == "Str":
        return rng.choice(["bang", "upper", "trim"])
    if ety == "List(U64)":
        return rng.choice(["append9", "rev", "drop1"])
    raise ValueError(ety)


def _gen_str_step(rng: random.Random, out_var: str, src_var: str, cur: str, live_vars: list[str]) -> AliasStep:
    ops = [
        "str_concat", "str_trim", "str_trim_start", "str_trim_end",
        "str_drop_prefix", "str_drop_suffix", "str_with_prefix",
        "str_repeat", "str_lower", "str_upper", "str_reserve",
        "str_release_excess", "str_replace_each", "str_replace_first", "str_replace_last",
    ]
    op = rng.choice(ops)
    if op == "str_concat":
        # Bias toward empty string (no-op early return!), self-concat, and heap-growing suffix.
        kind = rng.choice(["empty", "lit", "var", "self"])
        if kind == "empty":
            rhs: Any = ""
        elif kind == "self":
            rhs = ("var", src_var)
        elif kind == "var":
            rhs = ("var", rng.choice(live_vars))
        else:
            rhs = _rand_str(rng)
        return AliasStep(out_var, op, (src_var, rhs))
    if op in ("str_trim", "str_trim_start", "str_trim_end", "str_lower", "str_upper", "str_release_excess"):
        return AliasStep(out_var, op, (src_var,))
    if op == "str_drop_prefix":
        if cur and rng.random() < 0.45:
            p = cur[: rng.randint(0, min(len(cur), 6))]
        else:
            p = rng.choice(["", "foo", "no_match", cur[:1] if cur else ""])
        return AliasStep(out_var, op, (src_var, p))
    if op == "str_drop_suffix":
        if cur and rng.random() < 0.45:
            k = rng.randint(0, min(len(cur), 6))
            p = cur[len(cur) - k:] if k else ""
        else:
            p = rng.choice(["", "BAR", "no_match", cur[-1:] if cur else ""])
        return AliasStep(out_var, op, (src_var, p))
    if op == "str_with_prefix":
        return AliasStep(out_var, op, (src_var, rng.choice(["", "pre_", _rand_str(rng, allow_long=False)])))
    if op == "str_repeat":
        # Keep output bounded while hitting n=0, n=1 (no-op!), n=2, n=3.
        max_n = 2 if len(cur) > 25 else 3
        n = rng.choice([0, 1, 1, rng.randint(1, max_n)])
        return AliasStep(out_var, op, (src_var, n))
    if op == "str_reserve":
        extra = rng.choice([0, 0, 1, 8, 32, 64])
        return AliasStep(out_var, op, (src_var, extra))
    if op in ("str_replace_each", "str_replace_first", "str_replace_last"):
        if cur and rng.random() < 0.4:
            i = rng.randrange(len(cur))
            delim = cur[i: min(len(cur), i + rng.randint(1, 3))]
        else:
            delim = rng.choice(["", "a", "foo", "ZZZ", " "])
        repl = rng.choice(["", "X", "REPL", "_long_replacement_string_"])
        return AliasStep(out_var, op, (src_var, delim, repl))
    raise AssertionError(op)


def _gen_list_step(rng: random.Random, ty: str, out_var: str, src_var: str, cur: list, live_vars: list[str]) -> AliasStep:
    ety = ref._elem_ty(ty)
    ops = [
        "list_set", "list_replace", "list_swap", "list_append", "list_prepend",
        "list_concat", "list_drop_first", "list_drop_last", "list_drop_at",
        "list_drop_swap", "list_sublist", "list_take_first", "list_take_last",
        "list_rev", "list_insert", "list_update", "list_keep_if", "list_drop_if",
        "list_map", "list_reserve", "list_release_excess", "list_clear",
        "list_append_sublist", "list_append_range_within", "list_copy_range_within",
    ]
    if ty == "List(U64)":
        ops.append("list_sort")

    op = rng.choice(ops)
    n = len(cur)

    if op in ("list_set", "list_replace", "list_insert"):
        idx = _pick_index(rng, n)
        return AliasStep(out_var, op, (src_var, idx, _rand_elem(rng, ety)))
    if op == "list_swap":
        if n > 0 and rng.random() < 0.4:
            # Deliberately test i == j (no-op early return on shared/immortal list!).
            i = rng.randrange(n)
            j = i
        else:
            i = _pick_index(rng, n)
            j = _pick_index(rng, n)
        return AliasStep(out_var, op, (src_var, i, j))
    if op in ("list_append", "list_prepend"):
        return AliasStep(out_var, op, (src_var, _rand_elem(rng, ety)))
    if op == "list_concat":
        kind = rng.choice(["empty", "lit", "var", "self"])
        if kind == "empty":
            rhs: Any = []
        elif kind == "self":
            rhs = ("var", src_var)
        elif kind == "var":
            rhs = ("var", rng.choice(live_vars))
        else:
            rhs = [_rand_elem(rng, ety) for _ in range(rng.randint(0, 3))]
        return AliasStep(out_var, op, (src_var, rhs))
    if op in ("list_drop_first", "list_drop_last", "list_take_first", "list_take_last"):
        k = rng.choice([0, 0, 1, n, n + 2] + ([rng.randrange(n)] if n > 0 else []))
        return AliasStep(out_var, op, (src_var, k))
    if op in ("list_drop_at", "list_drop_swap"):
        return AliasStep(out_var, op, (src_var, _pick_index(rng, n)))
    if op == "list_sublist":
        mode = rng.choice(["full", "empty", "partial", "oob"])
        if mode == "full":
            start, ln = 0, n
        elif mode == "empty":
            start, ln = rng.choice([0, n]), 0
        elif mode == "oob":
            start, ln = n + rng.randint(0, 3), rng.randint(0, 4)
        else:
            start = rng.randrange(n) if n > 0 else 0
            ln = rng.randint(0, max(1, n - start + 2))
        return AliasStep(out_var, op, (src_var, start, ln))
    if op in ("list_rev", "list_release_excess", "list_clear", "list_sort"):
        return AliasStep(out_var, op, (src_var,))
    if op == "list_update":
        return AliasStep(out_var, op, (src_var, _pick_index(rng, n), _pick_transform(rng, ety)))
    if op in ("list_keep_if", "list_drop_if"):
        return AliasStep(out_var, op, (src_var, _pick_pred(rng, ety)))
    if op == "list_map":
        return AliasStep(out_var, op, (src_var, _pick_transform(rng, ety)))
    if op == "list_reserve":
        extra = rng.choice([0, 0, 1, 4, 16, 32])
        return AliasStep(out_var, op, (src_var, extra))
    if op == "list_append_sublist":
        kind = rng.choice(["empty", "lit", "var", "self"])
        if kind == "empty":
            rhs = []
        elif kind == "self":
            rhs = ("var", src_var)
        elif kind == "var":
            rhs = ("var", rng.choice(live_vars))
        else:
            rhs = [_rand_elem(rng, ety) for _ in range(rng.randint(1, 3))]
        start = rng.choice([0, 1, 5])
        ln = rng.choice([0, 1, 2, 10])
        return AliasStep(out_var, op, (src_var, rhs, start, ln))
    if op == "list_append_range_within":
        start = _pick_index(rng, n)
        count = rng.choice([0, 0, 1, 2, 3])
        return AliasStep(out_var, op, (src_var, start, count))
    if op == "list_copy_range_within":
        count = rng.choice([0, 0, 1, 2, min(3, n)])
        dest = _pick_index(rng, n)
        src = _pick_index(rng, n)
        return AliasStep(out_var, op, (src_var, dest, src, count))
    raise AssertionError(op)


def _gen_mutation_probes(rng: random.Random, ty: str, target_var: str, cur_val: Any) -> list[AliasStep]:
    """Emit 1..3 aggressive in-place mutation probes on `target_var` to catch `result_unique` bugs."""
    probes: list[AliasStep] = []
    cur = target_var
    if ty == "Str":
        # Concatenate a long suffix (triggers heap realloc or in-place append if ARC thinks unique),
        # plus ASCII upper/lowercasing (mutates bytes in place when unique!).
        p0_op = rng.choice(["str_upper", "str_lower", "str_concat"])
        if p0_op == "str_concat":
            probes.append(AliasStep("p0", "str_concat", (cur, "!!MUT_PROBE_0123456789ABCDEF!!")))
        else:
            probes.append(AliasStep("p0", p0_op, (cur,)))
        probes.append(AliasStep("p1", "str_concat", ("p0", "_MUTATED_HEAP_TAIL_0123456789")))
        probes.append(AliasStep("p2", "str_upper", ("p1",)))
        return probes

    ety = ref._elem_ty(ty)
    sentinel = 99999 if ety == "U64" else ("!!MUTATED_ELEM_0123456789!!" if ety == "Str" else [888, 999])
    # First mutate index 0 in place (if non-empty) or set/replace/update, then append & reverse.
    p0_op = rng.choice(["list_set", "list_replace", "list_update", "list_map"])
    if p0_op in ("list_set", "list_replace"):
        probes.append(AliasStep("p0", p0_op, (cur, 0, sentinel)))
    elif p0_op == "list_update":
        probes.append(AliasStep("p0", "list_update", (cur, 0, _pick_transform(rng, ety))))
    else:
        probes.append(AliasStep("p0", "list_map", (cur, _pick_transform(rng, ety))))
    probes.append(AliasStep("p1", "list_append", ("p0", sentinel)))
    if rng.random() < 0.6:
        probes.append(AliasStep("p2", "list_set", ("p1", 0, sentinel)))
    else:
        probes.append(AliasStep("p2", "list_rev", ("p1",)))
    return probes


def gen_alias_case(rng: random.Random, case_idx: int, immortals: list[tuple[str, str, Any]]) -> AliasCase:
    ty = rng.choice(LIST_TYPES)
    ownership = rng.choice(OWNERSHIPS)
    init_val = _rand_container(rng, ty, ownership)

    immortal_name = None
    if ownership == "immortal":
        immortal_name = f"imm_{case_idx}"
        immortals.append((immortal_name, ty, ref._deep_copy_val(ty, init_val)))

    pre_reserve = rng.choice([0, 4, 16, 40]) if ownership == "pre_reserved" else 0

    env: dict[str, Any] = {"v0": ref._deep_copy_val(ty, init_val)}
    live_vars = ["v0"]
    steps: list[AliasStep] = []
    n_steps = rng.randint(2, 5)
    notes_dummy: list[str] = []

    for si in range(1, n_steps + 1):
        out_var = f"v{si}"
        # Bias toward chaining off the latest variable, while sometimes branching off an earlier binding.
        src_var = live_vars[-1] if (len(live_vars) == 1 or rng.random() < 0.65) else rng.choice(live_vars)
        if ty == "Str":
            step = _gen_str_step(rng, out_var, src_var, env[src_var], live_vars)
        else:
            step = _gen_list_step(rng, ty, out_var, src_var, env[src_var], live_vars)
        val = ref._eval_alias_step(ty, env, step, notes_dummy)
        # Keep container sizes reasonable so generated apps stay fast.
        if (ty == "Str" and len(val) > 400) or (ty != "Str" and len(val) > 32):
            # Fallback to a non-growing op on src_var
            if ty == "Str":
                step = AliasStep(out_var, rng.choice(["str_trim", "str_lower", "str_reserve"]),
                                 (src_var, 0) if False else (src_var,))
                if step.op == "str_reserve":
                    step = AliasStep(out_var, "str_reserve", (src_var, 0))
            else:
                step = AliasStep(out_var, rng.choice(["list_rev", "list_release_excess", "list_drop_at"]),
                                 (src_var, len(env[src_var])) if False else (src_var,))
                if step.op == "list_drop_at":
                    step = AliasStep(out_var, "list_drop_at", (src_var, len(env[src_var])))
            val = ref._eval_alias_step(ty, env, step, notes_dummy)
        steps.append(step)
        env[out_var] = val
        live_vars.append(out_var)

    final_var = live_vars[-1]
    probe_steps = _gen_mutation_probes(rng, ty, final_var, env[final_var])
    last_probe = probe_steps[-1].out_var

    # Watch variables: always inspect the mutated probe output; in shared/immortal/self_aliased/pre_reserved
    # modes (and randomly in unique mode), ALSO keep v0 and/or an intermediate alias alive past all probes!
    watch_vars: list[str] = []
    if ownership in ("shared", "immortal", "self_aliased", "pre_reserved"):
        watch_vars.append("v0")
        if len(live_vars) > 2 and rng.random() < 0.6:
            mid = rng.choice(live_vars[1:-1])
            if mid not in watch_vars:
                watch_vars.append(mid)
    elif rng.random() < 0.35:
        # Even when starting unique, aliasing an intermediate result tests mid-chain uniqueness!
        watch_vars.append(rng.choice(live_vars[:-1]))
    watch_vars.append(last_probe)

    return AliasCase(
        ty=ty,
        ownership=ownership,
        init_val=init_val,
        immortal_name=immortal_name,
        pre_reserve=pre_reserve,
        steps=steps,
        probe_steps=probe_steps,
        watch_vars=watch_vars,
    )


# --------------------------------------------------------------------------------------------- Suite 2: Dec generator

DEC_BOUNDARIES = [
    0,
    1,
    -1,
    2,
    -2,
    5,
    -5,
    ref.DEC_SCALE // 2,
    -ref.DEC_SCALE // 2,
    ref.DEC_SCALE,
    -ref.DEC_SCALE,
    ref.DEC_SCALE + 1,
    -(ref.DEC_SCALE + 1),
    2 * ref.DEC_SCALE,
    -2 * ref.DEC_SCALE,
    3 * ref.DEC_SCALE,
    -3 * ref.DEC_SCALE,
    7 * ref.DEC_SCALE + ref.DEC_SCALE // 2,
    -(7 * ref.DEC_SCALE + ref.DEC_SCALE // 2),
    10 * ref.DEC_SCALE,
    -10 * ref.DEC_SCALE,
    10**24,
    -10**24,
    ref.DEC_MAX // 2,
    ref.DEC_MIN // 2,
    ref.DEC_MAX - ref.DEC_SCALE,
    ref.DEC_MIN + ref.DEC_SCALE,
    ref.DEC_MAX - 1,
    ref.DEC_MIN + 1,
    ref.DEC_MAX,
    ref.DEC_MIN,
]


def _rand_dec_attos(rng: random.Random, *, small: bool = False) -> int:
    if small:
        return rng.choice([
            0, 1, -1, 2, -2, 3, -3,
            ref.DEC_SCALE // 4, -ref.DEC_SCALE // 4,
            ref.DEC_SCALE // 2, -ref.DEC_SCALE // 2,
            ref.DEC_SCALE, -ref.DEC_SCALE,
            ref.DEC_SCALE + 1, -(ref.DEC_SCALE + 1),
            2 * ref.DEC_SCALE, -2 * ref.DEC_SCALE,
            3 * ref.DEC_SCALE, -3 * ref.DEC_SCALE,
            7 * ref.DEC_SCALE + ref.DEC_SCALE // 2,
            -(7 * ref.DEC_SCALE + ref.DEC_SCALE // 2),
            rng.randint(-1000, 1000) * (10 ** rng.choice([0, 6, 12, 15, 18])),
        ])
    mode = rng.choices(["boundary", "small_frac", "log_scale", "near_extreme"], weights=[35, 25, 30, 10])[0]
    if mode == "boundary":
        return rng.choice(DEC_BOUNDARIES)
    if mode == "small_frac":
        whole = rng.randint(-50, 50)
        frac = rng.choice([0, 1, 2, 5, 10**9, ref.DEC_SCALE // 4, ref.DEC_SCALE // 2, ref.DEC_SCALE - 1])
        val = whole * ref.DEC_SCALE + (frac if whole >= 0 else -frac)
        return max(ref.DEC_MIN, min(ref.DEC_MAX, val))
    if mode == "log_scale":
        exp = rng.randint(0, 36)
        mag = rng.randint(1, min(10 ** (exp + 1), (1 << 126)))
        return -mag if rng.random() < 0.5 else mag
    # near_extreme
    delta = rng.choice([0, 1, 2, ref.DEC_SCALE // 2, ref.DEC_SCALE, ref.DEC_SCALE + 1, 10**20])
    if rng.random() < 0.5:
        return ref.DEC_MAX - delta
    return ref.DEC_MIN + delta


def _gen_from_str_input(rng: random.Random) -> str:
    """Compositionally assemble valid and adversarial Dec.from_str candidate strings."""
    kind = rng.choices(["valid_composed", "boundary", "extra_frac", "adversarial"], weights=[40, 20, 15, 25])[0]
    if kind == "valid_composed":
        sign = rng.choice(["", "+", "-"])
        form = rng.choice(["int", "int_frac", "dot_frac", "int_dot"])
        digits = lambda k: "".join(rng.choices("0123456789", k=k))
        if form == "int":
            mant = digits(rng.randint(1, 8))
            if len(mant) >= 3 and rng.random() < 0.35:
                i = rng.randint(1, len(mant) - 1)
                mant = mant[:i] + "_" + mant[i:]
        elif form == "int_frac":
            mant = digits(rng.randint(1, 6)) + "." + digits(rng.randint(1, 12))
            if rng.random() < 0.3:
                mant += "0" * rng.randint(1, 6)
        elif form == "dot_frac":
            mant = "." + digits(rng.randint(1, 10))
        else:
            mant = digits(rng.randint(1, 6)) + "."
        exp = ""
        if rng.random() < 0.45:
            echar = rng.choice(["e", "E"])
            esign = rng.choice(["", "+", "-"])
            eval_n = rng.choice([0, 1, 2, 3, 6, 12, 18, 19, 25, 38, 40])
            exp = f"{echar}{esign}{eval_n}"
        return sign + mant + exp

    if kind == "boundary":
        return rng.choice([
            "0", "-0", "+0", "0.0", "-0.0", "0e999999999999999999999", "0.0e-999999",
            "0.000000000000000001", "-0.000000000000000001",
            "0.0000000000000000010000", "10e-19", "-10e-19",
            "170141183460469231731.687303715884105727",  # Dec.highest
            "170141183460469231731.687303715884105728",  # Dec.highest + 1 atto (overflow!)
            "-170141183460469231731.687303715884105728",  # Dec.lowest
            "-170141183460469231731.687303715884105729",  # Dec.lowest - 1 atto (overflow!)
            "1_000_000.25", "+1_2.3_4e+1_0",
        ])

    if kind == "extra_frac":
        # Non-exact past 18 decimal places vs trailing zeros past 18 decimal places!
        sign = rng.choice(["", "-"])
        tail = rng.choice(["1", "5", "0", "000", "01"])
        return f"{sign}0." + ("0" * 18) + tail

    # adversarial: hex (#13614!), binary, octal, inf, nan, whitespace, bad underscores, broken syntax
    prefix = rng.choice(["", "+", "-", " ", "\t"])
    body = rng.choice([
        "0x10", "0Xff", "0x1.5", "0b101", "0o77",
        "inf", "Inf", "INFINITY", "nan", "NaN",
        "", ".", "+.", "-.", "1..2", "1.2.3",
        "_1", "1_", "1__2", "1_.2", "1._2",
        "1e", "1e+", "1e-", "1e_2", "1e2_",
        "12.34 ", "12.34x", "abc", "1e99999999999999999999",
    ])
    return prefix + body


def _gen_dec_expr(rng: random.Random, depth: int, *, allow_known_13689: bool) -> DecExpr:
    """Recursively compose a crash-free `Dec`-typed expression tree."""
    if depth <= 0 or rng.random() < 0.25:
        attos = _rand_dec_attos(rng)
        return DecExpr("lit", "lit", (attos,), ty="Dec", runtime_offset=(rng.random() < 0.78))

    for _ in range(12):
        choice = rng.choices(["binop", "unop", "rt"], weights=[68, 22, 10])[0]
        if choice == "rt":
            sub = _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
            return DecExpr("attos_rt", "attos_rt", (sub,), ty="Dec")

        if choice == "unop":
            op = rng.choice(["negate", "abs", "trunc", "floor", "ceiling", "round"])
            sub = _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
            cand = DecExpr("unop", op, (sub,), ty="Dec")
            try:
                ref.eval_dec_expr(cand)
                return cand
            except ref.DecCrash:
                continue

        op = rng.choice([
            "plus", "minus", "times", "div_by", "div_trunc_by", "div_floor_by",
            "rem_by", "abs_diff", "min", "max",
            "plus_saturated", "minus_saturated", "times_saturated",
        ])
        lhs = _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
        if op in ("div_by", "div_trunc_by", "div_floor_by", "rem_by") and rng.random() < 0.45:
            # Small divisors stress fractional truncation & negative floor boundaries!
            rhs = DecExpr("lit", "lit", (_rand_dec_attos(rng, small=True),), ty="Dec", runtime_offset=True)
        else:
            rhs = _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
        cand = DecExpr("binop", op, (lhs, rhs), ty="Dec")
        try:
            exact = ref.eval_dec_expr(cand, buggy_13689=False)
            if not allow_known_13689:
                buggy = ref.eval_dec_expr(cand, buggy_13689=True)
                if exact != buggy:
                    continue
            return cand
        except ref.DecCrash:
            # Switch overflowing arithmetic to saturated variant so extreme values still get tested!
            if op in ("plus", "minus", "times"):
                sat = DecExpr("binop", op + "_saturated", (lhs, rhs), ty="Dec")
                return sat
            continue

    return DecExpr("lit", "lit", (_rand_dec_attos(rng, small=True),), ty="Dec", runtime_offset=True)


def gen_dec_case(rng: random.Random, *, allow_known_13689: bool = True) -> DecCase:
    top_kind = rng.choices(
        ["dec_expr", "try_binop", "try_unop", "from_str", "str_rt", "cmp", "order", "pred"],
        weights=[36, 10, 8, 16, 8, 10, 6, 6],
    )[0]
    depth = rng.randint(1, 3)

    if top_kind == "dec_expr":
        return DecCase(_gen_dec_expr(rng, depth, allow_known_13689=allow_known_13689))

    if top_kind == "try_binop":
        op = rng.choice(["plus_try", "minus_try"])
        lhs = _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
        rhs = _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
        return DecCase(DecExpr("try_binop", op, (lhs, rhs), ty="TryDec"))

    if top_kind == "try_unop":
        op = rng.choice(["floor_try", "ceiling_try", "round_try"])
        sub = _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
        return DecCase(DecExpr("try_unop", op, (sub,), ty="TryDec"))

    if top_kind == "from_str":
        s = _gen_from_str_input(rng)
        return DecCase(DecExpr("from_str", "from_str", (s,), ty="TryDec", runtime_offset=(rng.random() < 0.7)))

    if top_kind == "str_rt":
        sub = _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
        return DecCase(DecExpr("str_rt", "str_rt", (sub,), ty="TryDec"))

    if top_kind == "cmp":
        op = rng.choice(["eq", "neq", "lt", "lte", "gt", "gte"])
        lhs = _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
        rhs = lhs if rng.random() < 0.2 else _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
        return DecCase(DecExpr("cmp", op, (lhs, rhs), ty="Bool"))

    if top_kind == "order":
        lhs = _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
        rhs = lhs if rng.random() < 0.2 else _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
        return DecCase(DecExpr("order", "order_relative_to", (lhs, rhs), ty="Order"))

    # pred
    op = rng.choice(["is_zero", "is_negative", "is_positive"])
    sub = _gen_dec_expr(rng, depth - 1, allow_known_13689=allow_known_13689)
    return DecCase(DecExpr("pred", op, (sub,), ty="Bool"))


# --------------------------------------------------------------------------------------------- Program generator

def generate(seed: int, *, suite: str = "all", cases: int = 8, allow_known_13689: bool = True) -> Prog:
    rng = random.Random(seed)
    prog = Prog()
    if suite == "alias":
        n_alias, n_dec = cases, 0
    elif suite == "dec":
        n_alias, n_dec = 0, cases
    elif suite == "all":
        n_alias = (cases + 1) // 2
        n_dec = cases - n_alias
    else:
        raise ValueError(f"unknown suite: {suite}")

    for i in range(n_alias):
        prog.alias_cases.append(gen_alias_case(rng, i, prog.immortals))
    for _ in range(n_dec):
        prog.dec_cases.append(gen_dec_case(rng, allow_known_13689=allow_known_13689))
    return prog


# --------------------------------------------------------------------------------------------- Roc emitter

def _emit_pred(ety: str, pred_kind: str) -> str:
    if pred_kind == "all_true":
        return "|_| Bool.True"
    if pred_kind == "all_false":
        return "|_| Bool.False"
    if ety == "U64":
        return "|x| x % 2 == 0" if pred_kind == "even" else "|x| x > 5"
    if ety == "Str":
        return "|s| Str.count_utf8_bytes(s) > 0" if pred_kind == "nonempty" else "|s| Str.count_utf8_bytes(s) > 4"
    if ety == "List(U64)":
        return "|l| List.len(l) > 0" if pred_kind == "nonempty" else "|l| List.len(l) > 1"
    raise ValueError((ety, pred_kind))


def _emit_transform(ety: str, fn_kind: str) -> str:
    if ety == "U64":
        return {"inc": "|x| x + 1", "double": "|x| x * 2", "add7": "|x| x + 7"}[fn_kind]
    if ety == "Str":
        return {
            "bang": '|s| Str.concat(s, "!")',
            "upper": "|s| Str.with_ascii_uppercased(s)",
            "trim": "|s| Str.trim(s)",
        }[fn_kind]
    if ety == "List(U64)":
        return {
            "append9": "|l| List.append(l, 9.U64)",
            "rev": "|l| List.rev(l)",
            "drop1": "|l| List.drop_first(l, 1.U64)",
        }[fn_kind]
    raise ValueError((ety, fn_kind))


def _fmt_helper_name(ty: str) -> str:
    return {
        "U64": "fmt_u64",
        "Str": "esc_str",
        "List(U64)": "fmt_u64_list",
        "List(Str)": "fmt_str_list",
        "List(List(U64))": "fmt_nested_list",
    }[ty]


def _emit_alias_step(ty: str, step: AliasStep, lines: list[str], note_vars: list[str]) -> None:
    op = step.op
    a = step.args
    v = step.out_var

    if ty == "Str":
        if op == "str_concat":
            rhs = a[1][1] if isinstance(a[1], tuple) and a[1][0] == "var" else roc_string(a[1])
            lines.append(f"\t{v} = Str.concat({a[0]}, {rhs})")
        elif op == "str_trim":
            lines.append(f"\t{v} = Str.trim({a[0]})")
        elif op == "str_trim_start":
            lines.append(f"\t{v} = Str.trim_start({a[0]})")
        elif op == "str_trim_end":
            lines.append(f"\t{v} = Str.trim_end({a[0]})")
        elif op == "str_drop_prefix":
            lines.append(f"\t{v} = Str.drop_prefix({a[0]}, {roc_string(a[1])})")
        elif op == "str_drop_suffix":
            lines.append(f"\t{v} = Str.drop_suffix({a[0]}, {roc_string(a[1])})")
        elif op == "str_with_prefix":
            lines.append(f"\t{v} = Str.with_prefix({a[0]}, {roc_string(a[1])})")
        elif op == "str_repeat":
            lines.append(f"\t{v} = Str.repeat({a[0]}, {roc_u64(a[1])})")
        elif op == "str_lower":
            lines.append(f"\t{v} = Str.with_ascii_lowercased({a[0]})")
        elif op == "str_upper":
            lines.append(f"\t{v} = Str.with_ascii_uppercased({a[0]})")
        elif op == "str_reserve":
            lines.append(f"\t{v} = Str.reserve({a[0]}, {roc_u64(a[1])})")
        elif op == "str_release_excess":
            lines.append(f"\t{v} = Str.release_excess_capacity({a[0]})")
        elif op == "str_replace_each":
            lines.append(f"\t{v} = Str.replace_each({a[0]}, {roc_string(a[1])}, {roc_string(a[2])})")
        elif op == "str_replace_first":
            lines.append(f"\t{v} = Str.replace_first({a[0]}, {roc_string(a[1])}, {roc_string(a[2])})")
        elif op == "str_replace_last":
            lines.append(f"\t{v} = Str.replace_last({a[0]}, {roc_string(a[1])}, {roc_string(a[2])})")
        else:
            raise ValueError(f"unknown Str op: {op}")
        return

    ety = ref._elem_ty(ty)
    nv = f"n_{v}"

    if op == "list_set":
        lines += [
            f"\t({v}, {nv}) = match List.set({a[0]}, {roc_u64(a[1])}, {roc_runtime_val(ety, a[2])}) {{",
            '\t\tOk(x) => (x, "ok")',
            f'\t\tErr(_) => ({a[0]}, "oob")',
            "\t}",
        ]
        note_vars.append(nv)
    elif op == "list_replace":
        fmt_e = _fmt_helper_name(ety)
        lines += [
            f"\t({v}, {nv}) = match List.replace({a[0]}, {roc_u64(a[1])}, {roc_runtime_val(ety, a[2])}) {{",
            f'\t\tOk(rec) => (rec.list, Str.concat("ok:", {fmt_e}(rec.prev)))',
            f'\t\tErr(_) => ({a[0]}, "oob")',
            "\t}",
        ]
        note_vars.append(nv)
    elif op == "list_swap":
        lines += [
            f"\t({v}, {nv}) = match List.swap({a[0]}, {roc_u64(a[1])}, {roc_u64(a[2])}) {{",
            '\t\tOk(x) => (x, "ok")',
            f'\t\tErr(_) => ({a[0]}, "oob")',
            "\t}",
        ]
        note_vars.append(nv)
    elif op == "list_append":
        lines.append(f"\t{v} = List.append({a[0]}, {roc_runtime_val(ety, a[1])})")
    elif op == "list_prepend":
        lines.append(f"\t{v} = List.prepend({a[0]}, {roc_runtime_val(ety, a[1])})")
    elif op == "list_concat":
        rhs = a[1][1] if isinstance(a[1], tuple) and a[1][0] == "var" else roc_runtime_val(ty, a[1])
        lines.append(f"\t{v} = List.concat({a[0]}, {rhs})")
    elif op == "list_drop_first":
        lines.append(f"\t{v} = List.drop_first({a[0]}, {roc_u64(a[1])})")
    elif op == "list_drop_last":
        lines.append(f"\t{v} = List.drop_last({a[0]}, {roc_u64(a[1])})")
    elif op == "list_drop_at":
        lines.append(f"\t{v} = List.drop_at({a[0]}, {roc_u64(a[1])})")
    elif op == "list_drop_swap":
        lines.append(f"\t{v} = List.drop_swap({a[0]}, {roc_u64(a[1])})")
    elif op == "list_sublist":
        lines.append(f"\t{v} = List.sublist({a[0]}, {{ start: {roc_u64(a[1])}, len: {roc_u64(a[2])} }})")
    elif op == "list_take_first":
        lines.append(f"\t{v} = List.take_first({a[0]}, {roc_u64(a[1])})")
    elif op == "list_take_last":
        lines.append(f"\t{v} = List.take_last({a[0]}, {roc_u64(a[1])})")
    elif op == "list_rev":
        lines.append(f"\t{v} = List.rev({a[0]})")
    elif op == "list_insert":
        lines += [
            f"\t({v}, {nv}) = match List.insert({a[0]}, {roc_u64(a[1])}, {roc_runtime_val(ety, a[2])}) {{",
            '\t\tOk(x) => (x, "ok")',
            f'\t\tErr(_) => ({a[0]}, "oob")',
            "\t}",
        ]
        note_vars.append(nv)
    elif op == "list_update":
        lines += [
            f"\t({v}, {nv}) = match List.update({a[0]}, {roc_u64(a[1])}, {_emit_transform(ety, a[2])}) {{",
            '\t\tOk(x) => (x, "ok")',
            f'\t\tErr(_) => ({a[0]}, "oob")',
            "\t}",
        ]
        note_vars.append(nv)
    elif op == "list_keep_if":
        lines.append(f"\t{v} = List.keep_if({a[0]}, {_emit_pred(ety, a[1])})")
    elif op == "list_drop_if":
        lines.append(f"\t{v} = List.drop_if({a[0]}, {_emit_pred(ety, a[1])})")
    elif op == "list_map":
        lines.append(f"\t{v} = List.map({a[0]}, {_emit_transform(ety, a[1])})")
    elif op == "list_reserve":
        lines += [
            f"\tneed_{v} = List.len({a[0]}) + {roc_u64(a[1])}",
            f"\t{v} = List.reserve({a[0]}, {roc_u64(a[1])})",
            f'\t{nv} = if List.capacity({v}) >= need_{v} "cap_ok" else "cap_low"',
        ]
        note_vars.append(nv)
    elif op == "list_release_excess":
        lines += [
            f"\t{v} = List.release_excess_capacity({a[0]})",
            f'\t{nv} = if List.capacity({v}) >= List.len({v}) "cap_ok" else "cap_low"',
        ]
        note_vars.append(nv)
    elif op == "list_clear":
        lines.append(f"\t{v} = List.clear({a[0]})")
    elif op == "list_append_sublist":
        rhs = a[1][1] if isinstance(a[1], tuple) and a[1][0] == "var" else roc_runtime_val(ty, a[1])
        lines.append(f"\t{v} = List.append_sublist({a[0]}, {rhs}, {{ start: {roc_u64(a[2])}, len: {roc_u64(a[3])} }})")
    elif op == "list_append_range_within":
        lines += [
            f"\t({v}, {nv}) = match List.append_range_within({a[0]}, {roc_u64(a[1])}, {roc_u64(a[2])}) {{",
            '\t\tOk(x) => (x, "ok")',
            f'\t\tErr(_) => ({a[0]}, "oob")',
            "\t}",
        ]
        note_vars.append(nv)
    elif op == "list_copy_range_within":
        lines += [
            f"\t({v}, {nv}) = match List.copy_range_within({a[0]}, {roc_u64(a[1])}, {roc_u64(a[2])}, {roc_u64(a[3])}) {{",
            '\t\tOk(x) => (x, "ok")',
            f'\t\tErr(_) => ({a[0]}, "oob")',
            "\t}",
        ]
        note_vars.append(nv)
    elif op == "list_sort":
        lines.append(f"\t{v} = List.sort({a[0]})")
    else:
        raise ValueError(f"unknown List op: {op}")


def _emit_dec_expr(expr: DecExpr) -> str:
    k = expr.kind
    op = expr.op
    a = expr.args

    if k == "lit":
        v = a[0]
        if expr.runtime_offset:
            if v == ref.DEC_MIN:
                return "Dec.from_attos(I128.lowest + z_i128)"
            return f"Dec.from_attos({roc_i128(v)} + z_i128)"
        if v == ref.DEC_MIN:
            return "Dec.lowest"
        if v == ref.DEC_MAX:
            return "Dec.highest"
        return f"Dec.from_attos({roc_i128(v)})"

    if k == "from_str":
        s = roc_string(a[0])
        if expr.runtime_offset:
            return f"Dec.from_str(if z == 0 {s} else \"0\")"
        return f"Dec.from_str({s})"

    if k == "str_rt":
        return f"Dec.from_str(Dec.to_str({_emit_dec_expr(a[0])}))"

    if k == "attos_rt":
        return f"Dec.from_attos(Dec.to_attos({_emit_dec_expr(a[0])}))"

    if k in ("unop", "try_unop", "pred"):
        return f"Dec.{op}({_emit_dec_expr(a[0])})"

    if k in ("binop", "try_binop", "order"):
        return f"Dec.{op}({_emit_dec_expr(a[0])}, {_emit_dec_expr(a[1])})"

    if k == "cmp":
        sym = {"eq": "==", "neq": "!=", "lt": "<", "lte": "<=", "gt": ">", "gte": ">="}[op]
        return f"({_emit_dec_expr(a[0])} {sym} {_emit_dec_expr(a[1])})"

    raise ValueError(f"unknown DecExpr kind: {k}")


def emit_app(prog: Prog) -> str:
    """Emit a self-contained headerless Roc app printing one canonical line per case."""
    lines = [
        'esc_str : Str -> Str',
        'esc_str = |s| {',
        '\ts1 = Str.replace_each(s, "\\u(5c)", "\\u(5c)\\u(5c)")',
        '\ts2 = Str.replace_each(s1, "\\u(a)", "\\u(5c)n")',
        '\ts3 = Str.replace_each(s2, "\\u(d)", "\\u(5c)r")',
        '\ts4 = Str.replace_each(s3, "\\u(9)", "\\u(5c)t")',
        '\ts5 = Str.replace_each(s4, "\\u(22)", "\\u(5c)\\u(22)")',
        '\tStr.concat(Str.with_prefix(s5, "\\u(22)"), "\\u(22)")',
        '}',
        '',
        'fmt_u64 : U64 -> Str',
        'fmt_u64 = |x| x.to_str()',
        '',
        'fmt_u64_list : List(U64) -> Str',
        'fmt_u64_list = |xs| Str.concat("[", Str.concat(Str.join_with(List.map(xs, fmt_u64), ","), "]"))',
        '',
        'fmt_str_list : List(Str) -> Str',
        'fmt_str_list = |xs| Str.concat("[", Str.concat(Str.join_with(List.map(xs, esc_str), ","), "]"))',
        '',
        'fmt_nested_list : List(List(U64)) -> Str',
        'fmt_nested_list = |xs| Str.concat("[", Str.concat(Str.join_with(List.map(xs, fmt_u64_list), ","), "]"))',
        '',
        'fmt_dec : Dec -> Str',
        'fmt_dec = |d| Str.concat(Dec.to_str(d), Str.concat("/", Dec.to_attos(d).to_str()))',
        '',
        'fmt_bool : Bool -> Str',
        'fmt_bool = |b| if b "True" else "False"',
        '',
        'fmt_order : [Before, Same, After] -> Str',
        'fmt_order = |o| match o { Before => "Before", Same => "Same", After => "After" }',
        '',
        'fmt_try_dec : Try(Dec, _err) -> Str',
        'fmt_try_dec = |r| match r { Ok(d) => Str.concat("Ok(", Str.concat(fmt_dec(d), ")")), Err(_) => "Err" }',
        '',
    ]

    for name, ty, val in prog.immortals:
        lines += [
            f"{name} : {ty}",
            f"{name} = {roc_const_val(ty, val)}",
            "",
        ]

    for i, c in enumerate(prog.alias_cases):
        body_lines: list[str] = []
        note_vars: list[str] = []

        if c.ownership == "immortal":
            assert c.immortal_name is not None
            body_lines.append(f"\tv0 : {c.ty}")
            body_lines.append(f"\tv0 = {c.immortal_name}")
        elif c.ownership == "pre_reserved":
            body_lines.append(f"\tbase0 : {c.ty}")
            body_lines.append(f"\tbase0 = {roc_runtime_val(c.ty, c.init_val)}")
            if c.ty == "Str":
                body_lines.append(f"\tv0 = Str.reserve(base0, {roc_u64(c.pre_reserve)})")
            else:
                body_lines.append(f"\tneed0 = List.len(base0) + {roc_u64(c.pre_reserve)}")
                body_lines.append(f"\tv0 = List.reserve(base0, {roc_u64(c.pre_reserve)})")
                body_lines.append('\tn_pre = if List.capacity(v0) >= need0 "cap_ok" else "cap_low"')
                note_vars.append("n_pre")
        else:
            body_lines.append(f"\tv0 : {c.ty}")
            body_lines.append(f"\tv0 = {roc_runtime_val(c.ty, c.init_val)}")

        for step in c.steps:
            _emit_alias_step(c.ty, step, body_lines, note_vars)
        for step in c.probe_steps:
            _emit_alias_step(c.ty, step, body_lines, note_vars)

        fmt = _fmt_helper_name(c.ty)
        if note_vars:
            notes_expr = f'Str.concat("notes=", Str.join_with([{", ".join(note_vars)}], ","))'
        else:
            notes_expr = '"notes=-"'

        parts = [f'"a{i}"', notes_expr]
        for w in c.watch_vars:
            parts.append(f'Str.concat("{w}=", {fmt}({w}))')
        if c.immortal_name is not None:
            parts.append(f'Str.concat("imm=", {fmt}({c.immortal_name}))')
        body_lines.append(f'\tStr.join_with([{", ".join(parts)}], " ")')
        uses_z = any(" z)" in ln or "(z)" in ln or " z " in ln or "+ z" in ln for ln in body_lines)
        param = "z" if uses_z else "_z"
        lines += [f"alias_{i} : U64 -> Str", f"alias_{i} = |{param}| {{"] + body_lines + ["}", ""]

    for i, c in enumerate(prog.dec_cases):
        fmt_fn = {
            "Dec": "fmt_dec",
            "Bool": "fmt_bool",
            "Order": "fmt_order",
            "TryDec": "fmt_try_dec",
        }[c.expr.ty]
        expr_src = _emit_dec_expr(c.expr)
        uses_i128 = "z_i128" in expr_src
        uses_z = uses_i128 or ("z == 0" in expr_src)
        param = "z" if uses_z else "_z"
        dec_lines = [f"dec_{i} : U64 -> Str", f"dec_{i} = |{param}| {{"]
        if uses_i128:
            dec_lines += ["\tz_i128 : I128", "\tz_i128 = z.to_i128()"]
        dec_lines += [
            f"\tval = {expr_src}",
            f'\tStr.concat("d{i} ", {fmt_fn}(val))',
            "}",
            "",
        ]
        lines.extend(dec_lines)

    calls = [f"alias_{i}(z)" for i in range(len(prog.alias_cases))] + [
        f"dec_{i}(z)" for i in range(len(prog.dec_cases))
    ]
    lines += [
        "main! = |args| {",
        "\tz : U64",
        "\tz = args.len() * 0",
        f'\techo!(Str.join_with([{", ".join(calls)}], "\\n"))',
        "\tOk({})",
        "}",
    ]
    return "\n".join(lines) + "\n"
