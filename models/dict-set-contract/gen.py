"""Compositional typed random DAG generator and Roc app emitter for dict-set-contract.

Generates well-typed Roc programs by composing small typed Dict and Set operations into
random DAGs (with shared live snapshots, static top-level compile-time constants, nested
refcounted keys/values, custom derived & colliding hash keys, no-op early returns, and
rehash/backward-shift churn) without any handwritten catalog scenarios.
"""
from __future__ import annotations

import random
from typing import Any

import ref_eval as ref
from ref_eval import (
    DICT_KEY_VAL_TYPES,
    SET_ELEM_TYPES,
    DictCase,
    DictStep,
    Prog,
    SetCase,
    SetStep,
    StaticDict,
    StaticSet,
    roc_type_name,
)


# --------------------------------------------------------------------------------------------- Roc literal emitters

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


def roc_u64(v: int) -> str:
    return f"{v}.U64"


def roc_const_val(ty: str, v: Any) -> str:
    if ty == "U64":
        return roc_u64(v)
    if ty == "Str":
        return roc_string(v)
    if ty == "List(U64)":
        return "[" + ", ".join(roc_u64(x) for x in v) + "]"
    if ty == "DerKey":
        return f"DerKey.{{ id: {roc_u64(v[0])}, tag: {roc_string(v[1])} }}"
    if ty == "CollKey":
        return f"CollKey.{{ id: {roc_u64(v[0])}, tag: {roc_string(v[1])} }}"
    if ty == "TupleKey":
        return f"({roc_u64(v[0])}, {roc_string(v[1])})"
    if ty == "RecKey":
        return f"{{ id: {roc_u64(v[0])}, tag: {roc_string(v[1])} }}"
    raise ValueError(f"unknown type: {ty}")


def roc_runtime_val(ty: str, v: Any) -> str:
    """Emit a runtime-constructed value depending on `z : U64` (runtime 0) so it is NOT immortal."""
    if ty == "U64":
        return f"({roc_u64(v)} + z)"
    if ty == "Str":
        if not v:
            return "Str.with_capacity(z)"
        if len(v.encode("utf-8")) <= 2:
            return f'Str.concat({roc_string(v)}, if z == 0 "" else "!")'
        mid = len(v) // 2
        return f'Str.concat({roc_string(v[:mid])}, if z == 0 {roc_string(v[mid:])} else "!")'
    if ty == "List(U64)":
        if not v:
            return "List.with_capacity(z)"
        return "[" + ", ".join(f"({roc_u64(x)} + z)" for x in v) + "]"
    if ty == "DerKey":
        return f"DerKey.{{ id: ({roc_u64(v[0])} + z), tag: {roc_runtime_val('Str', v[1])} }}"
    if ty == "CollKey":
        return f"CollKey.{{ id: ({roc_u64(v[0])} + z), tag: {roc_runtime_val('Str', v[1])} }}"
    if ty == "TupleKey":
        return f"(({roc_u64(v[0])} + z), {roc_runtime_val('Str', v[1])})"
    if ty == "RecKey":
        return f"{{ id: ({roc_u64(v[0])} + z), tag: {roc_runtime_val('Str', v[1])} }}"
    raise ValueError(f"unknown type: {ty}")


# --------------------------------------------------------------------------------------------- Compositional value generators

STR_SHORT = ["a", "b", "c", "k0", "k1", "foo", "BAR", "Roc", "x_y", "0", "9", "café", "中"]
STR_HEAP = [
    "heap_alpha_0123456789_abcdef",
    "heap_bravo_9876543210_fedcba",
    "heap_charlie_roc_dict_set_key",
    "heap_delta_café_unicode_012345",
    "heap_echo_refcounted_payload_9",
]


def _rand_str(rng: random.Random) -> str:
    mode = rng.choices(["empty", "short", "heap", "mix"], weights=[10, 38, 34, 18])[0]
    if mode == "empty":
        return ""
    if mode == "short":
        return rng.choice(STR_SHORT) + rng.choice(["", "1", "2", "_"])
    if mode == "heap":
        return rng.choice(STR_HEAP) + f"_{rng.randint(0, 19)}"
    return rng.choice(STR_SHORT) + "_" + rng.choice(STR_HEAP)


def _rand_u64(rng: random.Random, hi: int = 30) -> int:
    return rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, rng.randint(0, hi)])


def _rand_val(rng: random.Random, ty: str) -> Any:
    if ty == "U64":
        return _rand_u64(rng, hi=40)
    if ty == "Str":
        return _rand_str(rng)
    if ty == "List(U64)":
        n = rng.choices([0, 1, 2, 3, 4], weights=[22, 26, 24, 18, 10])[0]
        return tuple(_rand_u64(rng, hi=20) for _ in range(n))
    if ty in ("DerKey", "CollKey", "TupleKey", "RecKey"):
        # For CollKey, ids share id % 3 to produce heavy Robin Hood collisions.
        uid = rng.randint(0, 17)
        tag_mode = rng.choices(["empty", "short", "heap"], weights=[12, 50, 38])[0]
        if tag_mode == "empty":
            tag = ""
        elif tag_mode == "short":
            tag = rng.choice(["a", "b", "c", "x", "café", f"t{rng.randint(0, 7)}"])
        else:
            tag = rng.choice(STR_HEAP) + f"_{rng.randint(0, 9)}"
        return (uid, tag)
    raise ValueError(f"unknown type: {ty}")


def _build_key_pool(rng: random.Random, k_ty: str, size: int) -> list[Any]:
    pool: list[Any] = []
    seen: set[Any] = set()
    # Always seed boundary elements into the pool when possible.
    if k_ty == "U64":
        seeds: list[Any] = [0, 1, 2, 3, 4, 5, 6, 7]
    elif k_ty == "Str":
        seeds = ["", "a", "b", "café", "heap_alpha_0123456789_abcdef", "heap_bravo_9876543210_fedcba"]
    elif k_ty == "List(U64)":
        seeds = [(), (0,), (1, 2), (2, 1), (1, 2, 3)]
    else:
        seeds = [
            (0, ""),
            (3, "a"),
            (6, "heap_alpha_0123456789_abcdef"),
            (1, "b"),
            (4, "café"),
            (2, "heap_bravo_9876543210_fedcba"),
        ]
    for s in seeds:
        if len(pool) < size and s not in seen:
            pool.append(s)
            seen.add(s)
    attempts = 0
    while len(pool) < size and attempts < size * 20:
        attempts += 1
        cand = _rand_val(rng, k_ty)
        if cand not in seen:
            pool.append(cand)
            seen.add(cand)
    return pool


def _build_val_pool(rng: random.Random, v_ty: str, size: int) -> list[Any]:
    pool: list[Any] = []
    if v_ty == "U64":
        pool.extend([0, 1, 2, 7, 42])
    elif v_ty == "Str":
        pool.extend(["", "v", "café", "heap_alpha_0123456789_abcdef"])
    elif v_ty == "List(U64)":
        pool.extend([(), (0,), (1, 2), (3, 4, 5)])
    while len(pool) < size:
        pool.append(_rand_val(rng, v_ty))
    return pool[:size]


def _pick_key(rng: random.Random, pool: list[Any], cur_keys: list[Any], prefer: str) -> Any:
    """Pick a key from the pool biased toward present ('hit'), absent ('miss'), or uniform ('any')."""
    cur_set = set(cur_keys)
    absent = [k for k in pool if k not in cur_set]
    if prefer == "hit" and cur_keys:
        return rng.choice(cur_keys)
    if prefer == "miss" and absent:
        return rng.choice(absent)
    return rng.choice(pool)


# --------------------------------------------------------------------------------------------- Compositional Dict DAG generator

PAIR_PREDS = ["all_true", "all_false", "k_mod2", "k_mod3", "k_nonempty", "v_mod2", "v_nonempty", "both_mod2"]
KEY_PREDS = ["all_true", "all_false", "k_mod2", "k_mod3", "k_nonempty"]
ALTER_KINDS = ["upsert", "toggle", "only_remove", "only_update", "noop"]


def _val_xforms(v_ty: str) -> list[str]:
    if v_ty == "U64":
        return ["inc", "add_kw", "const0"]
    if v_ty == "Str":
        return ["upper", "grow_heap", "tag_k"]
    if v_ty == "List(U64)":
        return ["append_7", "rev", "inc_elems"]
    raise ValueError(v_ty)


def _val_only_xforms(v_ty: str) -> list[str]:
    if v_ty == "U64":
        return ["inc", "double", "const0"]
    if v_ty == "Str":
        return ["upper", "grow_heap"]
    if v_ty == "List(U64)":
        return ["append_7", "rev", "inc_elems"]
    raise ValueError(v_ty)


def _set_xforms(k_ty: str) -> list[str]:
    if k_ty == "U64":
        return ["inc", "mod4", "double"]
    if k_ty == "Str":
        return ["upper", "grow_heap", "collapse"]
    if k_ty == "List(U64)":
        return ["rev", "append_7", "collapse"]
    return ["bump_id", "upper_tag", "collapse"]


def gen_dict_case(
    rng: random.Random,
    k_ty: str,
    v_ty: str,
    static_pool: list[StaticDict],
    static_counter: list[int],
) -> DictCase:
    pool_size = rng.randint(12, 20)
    k_pool = _build_key_pool(rng, k_ty, pool_size)
    v_pool = _build_val_pool(rng, v_ty, 10)

    # Optionally create 1 or 2 static compile-time top-level Dict constants for this (k_ty, v_ty).
    local_statics: list[StaticDict] = []
    n_static = rng.choices([0, 1, 2], weights=[20, 55, 25])[0]
    for _ in range(n_static):
        sname = f"sd{static_counter[0]}"
        static_counter[0] += 1
        # Include empty, small, and >6-entry static dicts to cross bucket growth at CTFE!
        sz = rng.choices([0, 1, rng.randint(2, 5), rng.randint(7, min(13, len(k_pool)))], weights=[15, 15, 35, 35])[0]
        pairs = [(k, rng.choice(v_pool)) for k in rng.sample(k_pool, sz)]
        # Sometimes add a duplicate key to exercise Dict.from_list overwrite at CTFE.
        if pairs and rng.random() < 0.35:
            dup_k = rng.choice(pairs)[0]
            pairs.append((dup_k, rng.choice(v_pool)))
        sd = StaticDict(name=sname, k_ty=k_ty, v_ty=v_ty, pairs=pairs)
        static_pool.append(sd)
        local_statics.append(sd)

    static_map = {sd.name: ref.eval_static_dict(sd) for sd in local_statics}
    env: dict[str, dict[Any, Any]] = {}
    steps: list[DictStep] = []
    live_vars: list[str] = []
    static_refs: list[str] = []
    touched_keys: list[Any] = []

    def add_step(op: str, args: tuple[Any, ...]) -> str:
        out_var = f"d{len(steps)}"
        st = DictStep(out_var=out_var, op=op, args=args)
        val, _ = ref.eval_dict_step(env, static_map, k_ty, v_ty, st)
        env[out_var] = val
        steps.append(st)
        live_vars.append(out_var)
        return out_var

    # 1..3 root nodes (creating multiple independent/static starting snapshots).
    n_roots = rng.randint(1, 3)
    for r_idx in range(n_roots):
        root_choices = ["empty", "with_capacity", "single", "from_list"]
        if local_statics:
            root_choices.append("static")
            if r_idx == 0:
                root_choices.append("static")
        kind = rng.choice(root_choices)
        if kind == "static":
            sd = rng.choice(local_statics)
            if sd.name not in static_refs:
                static_refs.append(sd.name)
            add_step("static", (sd.name,))
            touched_keys.extend(k for k, _ in sd.pairs)
        elif kind == "empty":
            add_step("empty", ())
        elif kind == "with_capacity":
            cap = rng.choice([0, 1, 4, 8, 16, 24])
            add_step("with_capacity", (cap,))
        elif kind == "single":
            k = rng.choice(k_pool)
            v = rng.choice(v_pool)
            touched_keys.append(k)
            add_step("single", (k, v))
        else:
            sz = rng.choices([0, 1, rng.randint(2, 6), rng.randint(7, min(12, len(k_pool)))], weights=[15, 15, 40, 30])[0]
            pairs = [(k, rng.choice(v_pool)) for k in rng.sample(k_pool, sz)]
            if pairs and rng.random() < 0.45:
                # Duplicate key in from_list to verify last-wins overwrite.
                dup_k = rng.choice(pairs)[0]
                pairs.append((dup_k, rng.choice(v_pool)))
            touched_keys.extend(k for k, _ in pairs)
            add_step("from_list", (pairs,))

    # Compositional DAG body: 8..15 steps branching off earlier snapshots or extending the frontier.
    n_ops = rng.randint(8, 15)
    dict_ops = [
        "insert", "insert", "insert",
        "remove", "remove", "remove",
        "update", "update", "update",
        "churn", "churn",
        "insert_all", "remove_all", "keep_shared",
        "keep_if", "drop_if", "map",
        "clear", "reserve", "release_excess_capacity",
        "from_list", "single", "with_capacity", "empty",
    ]

    def pick_src() -> str:
        # 45% latest (allows linear unique paths), 55% any earlier binding (forces aliasing/CoW!).
        if rng.random() < 0.45:
            return live_vars[-1]
        return rng.choice(live_vars)

    for _ in range(n_ops):
        op = rng.choice(dict_ops)
        if op == "empty":
            add_step("empty", ())
        elif op == "with_capacity":
            add_step("with_capacity", (rng.choice([0, 1, 5, 12, 20]),))
        elif op == "single":
            k = rng.choice(k_pool)
            v = rng.choice(v_pool)
            touched_keys.append(k)
            add_step("single", (k, v))
        elif op == "from_list":
            sz = rng.randint(0, min(8, len(k_pool)))
            pairs = [(k, rng.choice(v_pool)) for k in rng.sample(k_pool, sz)]
            if pairs and rng.random() < 0.4:
                pairs.append((rng.choice(pairs)[0], rng.choice(v_pool)))
            touched_keys.extend(k for k, _ in pairs)
            add_step("from_list", (pairs,))
        elif op == "insert":
            src = pick_src()
            cur_keys = list(env[src].keys())
            prefer = rng.choice(["hit", "miss", "miss", "any"])
            k = _pick_key(rng, k_pool, cur_keys, prefer)
            v = rng.choice(v_pool)
            touched_keys.append(k)
            add_step("insert", (src, k, v))
        elif op == "remove":
            src = pick_src()
            cur_keys = list(env[src].keys())
            # Explicitly exercise BOTH existing removal (middle/last/singleton) AND missing no-op!
            prefer = rng.choice(["hit", "hit", "miss"])
            k = _pick_key(rng, k_pool, cur_keys, prefer)
            touched_keys.append(k)
            add_step("remove", (src, k))
        elif op == "update":
            src = pick_src()
            cur_keys = list(env[src].keys())
            prefer = rng.choice(["hit", "miss"])
            k = _pick_key(rng, k_pool, cur_keys, prefer)
            alter = rng.choice(ALTER_KINDS)
            xform = rng.choice(_val_only_xforms(v_ty))
            default_v = rng.choice(v_pool)
            touched_keys.append(k)
            add_step("update", (src, k, alter, xform, default_v))
        elif op == "clear":
            src = pick_src()
            add_step("clear", (src,))
        elif op == "reserve":
            src = pick_src()
            extra = rng.choice([0, 1, 4, 10, 20])
            add_step("reserve", (src, extra))
        elif op == "release_excess_capacity":
            src = pick_src()
            add_step("release_excess_capacity", (src,))
        elif op in ("insert_all", "remove_all", "keep_shared"):
            src1 = pick_src()
            # Sometimes self-combine (src1, src1), sometimes distinct snapshots!
            src2 = src1 if rng.random() < 0.2 else rng.choice(live_vars)
            add_step(op, (src1, src2))
        elif op in ("keep_if", "drop_if"):
            src = pick_src()
            pred = rng.choice(PAIR_PREDS)
            add_step(op, (src, pred))
        elif op == "map":
            src = pick_src()
            xform = rng.choice(_val_xforms(v_ty))
            add_step("map", (src, xform))
        elif op == "churn":
            # Random multi-entry insert -> remove -> reinsert -> remove burst crossing growth thresholds.
            src = pick_src()
            n_ins1 = rng.randint(6, min(14, len(k_pool)))
            ins1_keys = rng.sample(k_pool, n_ins1)
            ins1 = [(k, rng.choice(v_pool)) for k in ins1_keys]
            # Remove a mix of inserted keys + existing keys + missing keys.
            rem_cands = list(ins1_keys) + list(env[src].keys())
            n_rem1 = rng.randint(3, max(3, min(10, len(rem_cands))))
            rems1 = [rng.choice(rem_cands) for _ in range(n_rem1)]
            if rng.random() < 0.5:
                rems1.append(rng.choice(k_pool))
            # Reinsert overlapping / colliding keys!
            n_ins2 = rng.randint(3, min(9, len(k_pool)))
            ins2 = [(k, rng.choice(v_pool)) for k in rng.sample(k_pool, n_ins2)]
            # Optional final remove burst (sometimes emptying almost everything).
            n_rem2 = rng.randint(0, min(5, len(k_pool)))
            rems2 = [rng.choice(k_pool) for _ in range(n_rem2)]
            touched_keys.extend(ins1_keys)
            touched_keys.extend(rems1)
            add_step("churn", (src, ins1, rems1, ins2, rems2))

    # Pick watched snapshots: always include roots, final binding, and 2..4 intermediate snapshots!
    watch_set: list[str] = []
    for cand in [live_vars[0], live_vars[-1]]:
        if cand not in watch_set:
            watch_set.append(cand)
    mid_cands = [v for v in live_vars if v not in watch_set]
    if mid_cands:
        k_mid = min(len(mid_cands), rng.randint(2, 4))
        for v in sorted(rng.sample(mid_cands, k_mid), key=lambda x: int(x[1:])):
            watch_set.append(v)
    watch_vars = sorted(watch_set, key=lambda x: int(x[1:]))

    # Pick probe keys: mix of keys present in watched dicts, removed keys, and missing keys.
    probe_keys: list[Any] = []
    seen_p: set[Any] = set()
    # Add some keys from watched dicts and touched keys first.
    all_present: list[Any] = []
    for w in watch_vars:
        all_present.extend(env[w].keys())
    for pool_src in (all_present, touched_keys, k_pool):
        if not pool_src:
            continue
        for k in rng.sample(pool_src, min(len(pool_src), 4)):
            if k not in seen_p and len(probe_keys) < 8:
                probe_keys.append(k)
                seen_p.add(k)
    for k in k_pool:
        if len(probe_keys) >= 8:
            break
        if k not in seen_p:
            probe_keys.append(k)
            seen_p.add(k)

    # Fold, keys/values projection, and is_eq checks on watched vars + static refs.
    obs_all = list(watch_vars) + [s for s in static_refs if s not in watch_vars]
    fold_vars = rng.sample(obs_all, min(len(obs_all), 3))
    kv_proj_vars = rng.sample(obs_all, min(len(obs_all), 2))
    eq_pairs: list[tuple[str, str]] = []
    if obs_all:
        eq_pairs.append((obs_all[0], obs_all[-1]))
        eq_pairs.append((obs_all[-1], obs_all[-1]))
        if len(obs_all) >= 2:
            a, b = rng.sample(obs_all, 2)
            if (a, b) not in eq_pairs:
                eq_pairs.append((a, b))

    return DictCase(
        k_ty=k_ty,
        v_ty=v_ty,
        steps=steps,
        watch_vars=watch_vars,
        probe_keys=probe_keys,
        static_refs=static_refs,
        eq_pairs=eq_pairs,
        fold_vars=fold_vars,
        kv_proj_vars=kv_proj_vars,
    )


# --------------------------------------------------------------------------------------------- Compositional Set DAG generator

def gen_set_case(
    rng: random.Random,
    k_ty: str,
    static_pool: list[StaticSet],
    static_counter: list[int],
) -> SetCase:
    pool_size = rng.randint(12, 20)
    k_pool = _build_key_pool(rng, k_ty, pool_size)

    local_statics: list[StaticSet] = []
    n_static = rng.choices([0, 1, 2], weights=[20, 55, 25])[0]
    for _ in range(n_static):
        sname = f"ss{static_counter[0]}"
        static_counter[0] += 1
        sz = rng.choices([0, 1, rng.randint(2, 5), rng.randint(7, min(13, len(k_pool)))], weights=[15, 15, 35, 35])[0]
        items = rng.sample(k_pool, sz)
        if items and rng.random() < 0.35:
            items.append(rng.choice(items))
        ss = StaticSet(name=sname, k_ty=k_ty, items=items)
        static_pool.append(ss)
        local_statics.append(ss)

    static_map = {ss.name: ref.eval_static_set(ss) for ss in local_statics}
    env: dict[str, set[Any]] = {}
    steps: list[SetStep] = []
    live_vars: list[str] = []
    static_refs: list[str] = []
    touched_keys: list[Any] = []

    def add_step(op: str, args: tuple[Any, ...]) -> str:
        out_var = f"s{len(steps)}"
        st = SetStep(out_var=out_var, op=op, args=args)
        val, _ = ref.eval_set_step(env, static_map, k_ty, st)
        env[out_var] = val
        steps.append(st)
        live_vars.append(out_var)
        return out_var

    n_roots = rng.randint(1, 3)
    for r_idx in range(n_roots):
        root_choices = ["empty", "with_capacity", "single", "from_list"]
        if local_statics:
            root_choices.append("static")
            if r_idx == 0:
                root_choices.append("static")
        kind = rng.choice(root_choices)
        if kind == "static":
            ss = rng.choice(local_statics)
            if ss.name not in static_refs:
                static_refs.append(ss.name)
            add_step("static", (ss.name,))
            touched_keys.extend(ss.items)
        elif kind == "empty":
            add_step("empty", ())
        elif kind == "with_capacity":
            add_step("with_capacity", (rng.choice([0, 1, 4, 8, 16, 24]),))
        elif kind == "single":
            k = rng.choice(k_pool)
            touched_keys.append(k)
            add_step("single", (k,))
        else:
            sz = rng.choices([0, 1, rng.randint(2, 6), rng.randint(7, min(12, len(k_pool)))], weights=[15, 15, 40, 30])[0]
            items = rng.sample(k_pool, sz)
            if items and rng.random() < 0.45:
                items.append(rng.choice(items))
            touched_keys.extend(items)
            add_step("from_list", (items,))

    n_ops = rng.randint(8, 15)
    set_ops = [
        "insert", "insert", "insert",
        "remove", "remove", "remove",
        "churn", "churn",
        "union", "union", "intersection", "difference",
        "keep_if", "drop_if", "map",
        "clear", "reserve", "release_excess_capacity",
        "from_list", "single", "with_capacity", "empty",
    ]

    def pick_src() -> str:
        if rng.random() < 0.45:
            return live_vars[-1]
        return rng.choice(live_vars)

    for _ in range(n_ops):
        op = rng.choice(set_ops)
        if op == "empty":
            add_step("empty", ())
        elif op == "with_capacity":
            add_step("with_capacity", (rng.choice([0, 1, 5, 12, 20]),))
        elif op == "single":
            k = rng.choice(k_pool)
            touched_keys.append(k)
            add_step("single", (k,))
        elif op == "from_list":
            sz = rng.randint(0, min(8, len(k_pool)))
            items = rng.sample(k_pool, sz)
            if items and rng.random() < 0.4:
                items.append(rng.choice(items))
            touched_keys.extend(items)
            add_step("from_list", (items,))
        elif op == "insert":
            src = pick_src()
            cur_keys = list(env[src])
            prefer = rng.choice(["hit", "miss", "miss", "any"])
            k = _pick_key(rng, k_pool, cur_keys, prefer)
            touched_keys.append(k)
            add_step("insert", (src, k))
        elif op == "remove":
            src = pick_src()
            cur_keys = list(env[src])
            prefer = rng.choice(["hit", "hit", "miss"])
            k = _pick_key(rng, k_pool, cur_keys, prefer)
            touched_keys.append(k)
            add_step("remove", (src, k))
        elif op == "clear":
            add_step("clear", (pick_src(),))
        elif op == "reserve":
            add_step("reserve", (pick_src(), rng.choice([0, 1, 4, 10, 20])))
        elif op == "release_excess_capacity":
            add_step("release_excess_capacity", (pick_src(),))
        elif op in ("union", "intersection", "difference"):
            src1 = pick_src()
            src2 = src1 if rng.random() < 0.2 else rng.choice(live_vars)
            add_step(op, (src1, src2))
        elif op in ("keep_if", "drop_if"):
            add_step(op, (pick_src(), rng.choice(KEY_PREDS)))
        elif op == "map":
            add_step("map", (pick_src(), rng.choice(_set_xforms(k_ty))))
        elif op == "churn":
            src = pick_src()
            n_ins1 = rng.randint(6, min(14, len(k_pool)))
            ins1 = rng.sample(k_pool, n_ins1)
            rem_cands = list(ins1) + list(env[src])
            n_rem1 = rng.randint(3, max(3, min(10, len(rem_cands))))
            rems1 = [rng.choice(rem_cands) for _ in range(n_rem1)]
            if rng.random() < 0.5:
                rems1.append(rng.choice(k_pool))
            n_ins2 = rng.randint(3, min(9, len(k_pool)))
            ins2 = rng.sample(k_pool, n_ins2)
            n_rem2 = rng.randint(0, min(5, len(k_pool)))
            rems2 = [rng.choice(k_pool) for _ in range(n_rem2)]
            touched_keys.extend(ins1)
            touched_keys.extend(rems1)
            add_step("churn", (src, ins1, rems1, ins2, rems2))

    watch_set: list[str] = []
    for cand in [live_vars[0], live_vars[-1]]:
        if cand not in watch_set:
            watch_set.append(cand)
    mid_cands = [v for v in live_vars if v not in watch_set]
    if mid_cands:
        k_mid = min(len(mid_cands), rng.randint(2, 4))
        for v in sorted(rng.sample(mid_cands, k_mid), key=lambda x: int(x[1:])):
            watch_set.append(v)
    watch_vars = sorted(watch_set, key=lambda x: int(x[1:]))

    probe_keys: list[Any] = []
    seen_p: set[Any] = set()
    all_present: list[Any] = []
    for w in watch_vars:
        all_present.extend(env[w])
    for pool_src in (all_present, touched_keys, k_pool):
        if not pool_src:
            continue
        for k in rng.sample(pool_src, min(len(pool_src), 4)):
            if k not in seen_p and len(probe_keys) < 8:
                probe_keys.append(k)
                seen_p.add(k)
    for k in k_pool:
        if len(probe_keys) >= 8:
            break
        if k not in seen_p:
            probe_keys.append(k)
            seen_p.add(k)

    obs_all = list(watch_vars) + [s for s in static_refs if s not in watch_vars]
    fold_vars = rng.sample(obs_all, min(len(obs_all), 3))
    eq_pairs: list[tuple[str, str]] = []
    if obs_all:
        eq_pairs.append((obs_all[0], obs_all[-1]))
        eq_pairs.append((obs_all[-1], obs_all[-1]))
        if len(obs_all) >= 2:
            a, b = rng.sample(obs_all, 2)
            if (a, b) not in eq_pairs:
                eq_pairs.append((a, b))

    return SetCase(
        k_ty=k_ty,
        steps=steps,
        watch_vars=watch_vars,
        probe_keys=probe_keys,
        static_refs=static_refs,
        eq_pairs=eq_pairs,
        fold_vars=fold_vars,
    )


def generate(seed: int, suite: str = "all", cases: int = 6) -> Prog:
    rng = random.Random(seed)
    static_dicts: list[StaticDict] = []
    static_sets: list[StaticSet] = []
    dict_cases: list[DictCase] = []
    set_cases: list[SetCase] = []
    sd_counter = [0]
    ss_counter = [0]

    if suite == "dict":
        n_dict, n_set = cases, 0
    elif suite == "set":
        n_dict, n_set = 0, cases
    else:
        n_dict = (cases + 1) // 2
        n_set = cases - n_dict

    # Shuffle type cycles so even small `cases` cover diverse key/value types across seeds.
    dict_types = list(DICT_KEY_VAL_TYPES)
    rng.shuffle(dict_types)
    set_types = list(SET_ELEM_TYPES)
    rng.shuffle(set_types)

    for i in range(n_dict):
        k_ty, v_ty = dict_types[i % len(dict_types)]
        dict_cases.append(gen_dict_case(rng, k_ty, v_ty, static_dicts, sd_counter))

    for i in range(n_set):
        k_ty = set_types[i % len(set_types)]
        set_cases.append(gen_set_case(rng, k_ty, static_sets, ss_counter))

    return Prog(
        static_dicts=static_dicts,
        static_sets=static_sets,
        dict_cases=dict_cases,
        set_cases=set_cases,
    )


# --------------------------------------------------------------------------------------------- Roc code emission

def _fmt_fn(ty: str) -> str:
    return {
        "U64": "fmt_u64",
        "Str": "esc_str",
        "List(U64)": "fmt_u64_list",
        "DerKey": "fmt_der_key",
        "CollKey": "fmt_coll_key",
        "TupleKey": "fmt_tuple_key",
        "RecKey": "fmt_rec_key",
    }[ty]


def _weight_fn(ty: str) -> str:
    return {
        "U64": "w_u64",
        "Str": "w_str",
        "List(U64)": "w_u64_list",
        "DerKey": "w_der_key",
        "CollKey": "w_coll_key",
        "TupleKey": "w_tuple_key",
        "RecKey": "w_rec_key",
    }[ty]


def _roc_pred_key_expr(k_ty: str, pred: str, var: str) -> str:
    if pred == "all_true":
        return "True"
    if pred == "all_false":
        return "False"
    if pred == "k_mod2":
        if k_ty == "U64":
            return f"({var} % 2 == 0)"
        if k_ty == "Str":
            return f"(List.len(Str.to_utf8({var})) % 2 == 0)"
        if k_ty == "List(U64)":
            return f"(List.len({var}) % 2 == 0)"
        if k_ty == "TupleKey":
            return f"(match {var} {{ (id, _) => id % 2 == 0 }})"
        return f"({var}.id % 2 == 0)"
    if pred == "k_mod3":
        if k_ty == "U64":
            return f"({var} % 3 == 0)"
        if k_ty == "Str":
            return f"(List.len(Str.to_utf8({var})) % 3 == 0)"
        if k_ty == "List(U64)":
            return f"(List.len({var}) % 3 == 0)"
        if k_ty == "TupleKey":
            return f"(match {var} {{ (id, _) => id % 3 == 0 }})"
        return f"({var}.id % 3 == 0)"
    if pred == "k_nonempty":
        if k_ty == "U64":
            return f"({var} > 0)"
        if k_ty == "Str":
            return f"(!Str.is_empty({var}))"
        if k_ty == "List(U64)":
            return f"(!List.is_empty({var}))"
        if k_ty == "TupleKey":
            return f"(match {var} {{ (_, tag) => !Str.is_empty(tag) }})"
        return f"(!Str.is_empty({var}.tag))"
    raise ValueError(pred)


def _roc_pred_val_expr(v_ty: str, pred: str, var: str) -> str:
    if pred == "v_mod2":
        if v_ty == "U64":
            return f"({var} % 2 == 0)"
        if v_ty == "Str":
            return f"(List.len(Str.to_utf8({var})) % 2 == 0)"
        if v_ty == "List(U64)":
            return f"(List.len({var}) % 2 == 0)"
        raise ValueError(v_ty)
    if pred == "v_nonempty":
        if v_ty == "U64":
            return f"({var} > 0)"
        if v_ty == "Str":
            return f"(!Str.is_empty({var}))"
        if v_ty == "List(U64)":
            return f"(!List.is_empty({var}))"
        raise ValueError(v_ty)
    raise ValueError(pred)


def _roc_pair_pred_lambda(k_ty: str, v_ty: str, pred: str) -> str:
    if pred in ("all_true", "all_false"):
        return f"|_| {_roc_pred_key_expr(k_ty, pred, '_k')}"
    if pred in ("k_mod2", "k_mod3", "k_nonempty"):
        return f"|(k, _)| {_roc_pred_key_expr(k_ty, pred, 'k')}"
    if pred in ("v_mod2", "v_nonempty"):
        return f"|(_, v)| {_roc_pred_val_expr(v_ty, pred, 'v')}"
    if pred == "both_mod2":
        return f"|(k, v)| ({_roc_pred_key_expr(k_ty, 'k_mod2', 'k')} and {_roc_pred_val_expr(v_ty, 'v_mod2', 'v')})"
    raise ValueError(pred)


def _roc_val_xform_lambda(k_ty: str, v_ty: str, xform: str) -> str:
    if v_ty == "U64":
        if xform == "inc":
            return "|_, v| ((v % 1000.U64) + 1.U64)"
        if xform == "add_kw":
            return f"|k, v| ((v % 1000.U64) + ({_weight_fn(k_ty)}(k) % 97.U64))"
        if xform == "const0":
            return "|_, _| 0.U64"
    elif v_ty == "Str":
        if xform == "upper":
            return "|_, v| Str.with_ascii_uppercased(v)"
        if xform == "grow_heap":
            return '|_, v| if List.len(Str.to_utf8(v)) > 40.U64 Str.with_ascii_lowercased(v) else Str.concat(v, "_heap_seg_0123456789")'
        if xform == "tag_k":
            kcond = _roc_pred_key_expr(k_ty, "k_mod2", "k")
            return f'|k, v| if List.len(Str.to_utf8(v)) > 40.U64 Str.with_ascii_uppercased(v) else Str.concat(v, if {kcond} "_E" else "_O")'
    elif v_ty == "List(U64)":
        if xform == "append_7":
            return "|_, v| if List.len(v) >= 8.U64 List.drop_first(v, 1.U64) else List.append(v, 7.U64)"
        if xform == "rev":
            return "|_, v| List.rev(v)"
        if xform == "inc_elems":
            return "|_, v| List.map(v, |x| (x % 1000.U64) + 1.U64)"
    raise ValueError(f"unknown val xform {xform} for {v_ty}")


def _roc_val_only_xform_expr(v_ty: str, xform: str, var: str) -> str:
    if v_ty == "U64":
        if xform == "inc":
            return f"(({var} % 1000.U64) + 1.U64)"
        if xform == "double":
            return f"(({var} % 500.U64) * 2.U64)"
        if xform == "const0":
            return "0.U64"
    elif v_ty == "Str":
        if xform == "upper":
            return f"Str.with_ascii_uppercased({var})"
        if xform == "grow_heap":
            return f'if List.len(Str.to_utf8({var})) > 40.U64 Str.with_ascii_lowercased({var}) else Str.concat({var}, "_heap_seg_0123456789")'
    elif v_ty == "List(U64)":
        if xform == "append_7":
            return f"if List.len({var}) >= 8.U64 List.drop_first({var}, 1.U64) else List.append({var}, 7.U64)"
        if xform == "rev":
            return f"List.rev({var})"
        if xform == "inc_elems":
            return f"List.map({var}, |x| (x % 1000.U64) + 1.U64)"
    raise ValueError(f"unknown val-only xform {xform} for {v_ty}")


def _roc_set_xform_lambda(k_ty: str, xform: str) -> str:
    if k_ty == "U64":
        if xform == "inc":
            return "|x| ((x % 50.U64) + 1.U64)"
        if xform == "mod4":
            return "|x| (x % 4.U64)"
        if xform == "double":
            return "|x| ((x % 25.U64) * 2.U64)"
    elif k_ty == "Str":
        if xform == "upper":
            return "|x| Str.with_ascii_uppercased(x)"
        if xform == "grow_heap":
            return '|x| if List.len(Str.to_utf8(x)) > 40.U64 Str.with_ascii_lowercased(x) else Str.concat(x, "_heap_seg_0123456789")'
        if xform == "collapse":
            return '|x| if List.len(Str.to_utf8(x)) % 2 == 0 "even_heap_bucket_0123456789" else "odd"'
    elif k_ty == "List(U64)":
        if xform == "rev":
            return "|x| List.rev(x)"
        if xform == "append_7":
            return "|x| if List.len(x) >= 8.U64 List.drop_first(x, 1.U64) else List.append(x, 7.U64)"
        if xform == "collapse":
            return "|x| [List.len(x)]"
    elif k_ty == "DerKey":
        if xform == "bump_id":
            return "|x| DerKey.{ id: (x.id % 12.U64) + 1.U64, tag: x.tag }"
        if xform == "upper_tag":
            return "|x| DerKey.{ id: x.id, tag: Str.with_ascii_uppercased(x.tag) }"
        if xform == "collapse":
            return '|x| DerKey.{ id: x.id % 3.U64, tag: "c" }'
    elif k_ty == "CollKey":
        if xform == "bump_id":
            return "|x| CollKey.{ id: (x.id % 12.U64) + 1.U64, tag: x.tag }"
        if xform == "upper_tag":
            return "|x| CollKey.{ id: x.id, tag: Str.with_ascii_uppercased(x.tag) }"
        if xform == "collapse":
            return '|x| CollKey.{ id: x.id % 3.U64, tag: "c" }'
    elif k_ty == "TupleKey":
        if xform == "bump_id":
            return "|(id, tag)| ((id % 12.U64) + 1.U64, tag)"
        if xform == "upper_tag":
            return "|(id, tag)| (id, Str.with_ascii_uppercased(tag))"
        if xform == "collapse":
            return '|(id, _)| (id % 3.U64, "c")'
    elif k_ty == "RecKey":
        if xform == "bump_id":
            return "|x| { id: (x.id % 12.U64) + 1.U64, tag: x.tag }"
        if xform == "upper_tag":
            return "|x| { id: x.id, tag: Str.with_ascii_uppercased(x.tag) }"
        if xform == "collapse":
            return '|x| { id: x.id % 3.U64, tag: "c" }'
    raise ValueError(f"unknown set xform {xform} for {k_ty}")


def _emit_dict_step(
    k_ty: str,
    v_ty: str,
    step: DictStep,
    body: list[str],
    notes: list[str],
) -> None:
    d_ty = f"Dict({roc_type_name(k_ty)}, {roc_type_name(v_ty)})"
    o = step.out_var
    op = step.op
    a = step.args

    if op == "static":
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = {a[0]}")
    elif op == "empty":
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.empty()")
    elif op == "with_capacity":
        cap = a[0]
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.with_capacity({roc_u64(cap)} + z)")
        n = f"n_{o}"
        body.append(f'\t{n} = if Dict.capacity({o}) >= {roc_u64(cap)} "cap_ok" else "cap_low"')
        notes.append(n)
    elif op == "single":
        k, v = a
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.single({roc_runtime_val(k_ty, k)}, {roc_runtime_val(v_ty, v)})")
    elif op == "from_list":
        (pairs,) = a
        if not pairs:
            list_expr = "List.with_capacity(z)"
        else:
            list_expr = "[" + ", ".join(f"({roc_runtime_val(k_ty, k)}, {roc_runtime_val(v_ty, v)})" for k, v in pairs) + "]"
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.from_list({list_expr})")
    elif op == "insert":
        src, k, v = a
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.insert({src}, {roc_runtime_val(k_ty, k)}, {roc_runtime_val(v_ty, v)})")
    elif op == "remove":
        src, k = a
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.remove({src}, {roc_runtime_val(k_ty, k)})")
    elif op == "update":
        src, k, alter, xform, default_v = a
        k_expr = roc_runtime_val(k_ty, k)
        def_expr = roc_runtime_val(v_ty, default_v)
        if alter == "upsert":
            ok_rhs = f"Ok({_roc_val_only_xform_expr(v_ty, xform, 'old')})"
            err_rhs = f"Ok({def_expr})"
            ok_pat = "Ok(old)"
        elif alter == "toggle":
            ok_rhs = "Err(Missing)"
            err_rhs = f"Ok({def_expr})"
            ok_pat = "Ok(_)"
        elif alter == "only_remove":
            ok_rhs = "Err(Missing)"
            err_rhs = "Err(Missing)"
            ok_pat = "Ok(_)"
        elif alter == "only_update":
            ok_rhs = f"Ok({_roc_val_only_xform_expr(v_ty, xform, 'old')})"
            err_rhs = "Err(Missing)"
            ok_pat = "Ok(old)"
        elif alter == "noop":
            ok_rhs = "Ok(old)"
            err_rhs = "Err(Missing)"
            ok_pat = "Ok(old)"
        else:
            raise ValueError(alter)
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.update({src}, {k_expr}, |m| match m {{ {ok_pat} => {ok_rhs}, Err(Missing) => {err_rhs} }})")
    elif op == "clear":
        src = a[0]
        body.append(f"\tcap_pre_{o} = Dict.capacity({src})")
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.clear({src})")
        n = f"n_{o}"
        body.append(f'\t{n} = if Dict.capacity({o}) == cap_pre_{o} and Dict.is_empty({o}) "clr_ok" else "clr_bad"')
        notes.append(n)
    elif op == "reserve":
        src, extra = a
        body.append(f"\tneed_{o} = Dict.len({src}) + {roc_u64(extra)}")
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.reserve({src}, {roc_u64(extra)} + z)")
        n = f"n_{o}"
        body.append(f'\t{n} = if Dict.capacity({o}) >= need_{o} "res_ok" else "res_low"')
        notes.append(n)
    elif op == "release_excess_capacity":
        src = a[0]
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.release_excess_capacity({src})")
        n = f"n_{o}"
        body.append(f'\t{n} = if Dict.capacity({o}) >= Dict.len({o}) "rel_ok" else "rel_low"')
        notes.append(n)
    elif op in ("insert_all", "remove_all", "keep_shared"):
        src1, src2 = a
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.{op}({src1}, {src2})")
    elif op in ("keep_if", "drop_if"):
        src, pred = a
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.{op}({src}, {_roc_pair_pred_lambda(k_ty, v_ty, pred)})")
    elif op == "map":
        src, xform = a
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = Dict.map({src}, {_roc_val_xform_lambda(k_ty, v_ty, xform)})")
    elif op == "churn":
        src, ins1, rems1, ins2, rems2 = a
        body.append(f"\t{o} : {d_ty}")
        body.append(f"\t{o} = {{")
        body.append(f"\t\tvar $cur = {src}")
        for k, v in ins1:
            body.append(f"\t\t$cur = Dict.insert($cur, {roc_runtime_val(k_ty, k)}, {roc_runtime_val(v_ty, v)})")
        for k in rems1:
            body.append(f"\t\t$cur = Dict.remove($cur, {roc_runtime_val(k_ty, k)})")
        for k, v in ins2:
            body.append(f"\t\t$cur = Dict.insert($cur, {roc_runtime_val(k_ty, k)}, {roc_runtime_val(v_ty, v)})")
        for k in rems2:
            body.append(f"\t\t$cur = Dict.remove($cur, {roc_runtime_val(k_ty, k)})")
        body.append("\t\t$cur")
        body.append("\t}")
    else:
        raise ValueError(f"unknown DictStep op: {op}")


def _emit_set_step(
    k_ty: str,
    step: SetStep,
    body: list[str],
    notes: list[str],
) -> None:
    s_ty = f"Set({roc_type_name(k_ty)})"
    o = step.out_var
    op = step.op
    a = step.args

    if op == "static":
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = {a[0]}")
    elif op == "empty":
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.empty()")
    elif op == "with_capacity":
        cap = a[0]
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.with_capacity({roc_u64(cap)} + z)")
        n = f"n_{o}"
        body.append(f'\t{n} = if Set.capacity({o}) >= {roc_u64(cap)} "cap_ok" else "cap_low"')
        notes.append(n)
    elif op == "single":
        (k,) = a
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.single({roc_runtime_val(k_ty, k)})")
    elif op == "from_list":
        (items,) = a
        if not items:
            list_expr = "List.with_capacity(z)"
        else:
            list_expr = "[" + ", ".join(roc_runtime_val(k_ty, k) for k in items) + "]"
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.from_list({list_expr})")
    elif op == "insert":
        src, k = a
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.insert({src}, {roc_runtime_val(k_ty, k)})")
    elif op == "remove":
        src, k = a
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.remove({src}, {roc_runtime_val(k_ty, k)})")
    elif op == "clear":
        src = a[0]
        body.append(f"\tcap_pre_{o} = Set.capacity({src})")
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.clear({src})")
        n = f"n_{o}"
        body.append(f'\t{n} = if Set.capacity({o}) == cap_pre_{o} and Set.is_empty({o}) "clr_ok" else "clr_bad"')
        notes.append(n)
    elif op == "reserve":
        src, extra = a
        body.append(f"\tneed_{o} = Set.len({src}) + {roc_u64(extra)}")
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.reserve({src}, {roc_u64(extra)} + z)")
        n = f"n_{o}"
        body.append(f'\t{n} = if Set.capacity({o}) >= need_{o} "res_ok" else "res_low"')
        notes.append(n)
    elif op == "release_excess_capacity":
        src = a[0]
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.release_excess_capacity({src})")
        n = f"n_{o}"
        body.append(f'\t{n} = if Set.capacity({o}) >= Set.len({o}) "rel_ok" else "rel_low"')
        notes.append(n)
    elif op in ("union", "intersection", "difference"):
        src1, src2 = a
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.{op}({src1}, {src2})")
    elif op in ("keep_if", "drop_if"):
        src, pred = a
        lam = f"|_| {_roc_pred_key_expr(k_ty, pred, '_k')}" if pred in ("all_true", "all_false") else f"|k| {_roc_pred_key_expr(k_ty, pred, 'k')}"
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.{op}({src}, {lam})")
    elif op == "map":
        src, xform = a
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = Set.map({src}, {_roc_set_xform_lambda(k_ty, xform)})")
    elif op == "churn":
        src, ins1, rems1, ins2, rems2 = a
        body.append(f"\t{o} : {s_ty}")
        body.append(f"\t{o} = {{")
        body.append(f"\t\tvar $cur = {src}")
        for k in ins1:
            body.append(f"\t\t$cur = Set.insert($cur, {roc_runtime_val(k_ty, k)})")
        for k in rems1:
            body.append(f"\t\t$cur = Set.remove($cur, {roc_runtime_val(k_ty, k)})")
        for k in ins2:
            body.append(f"\t\t$cur = Set.insert($cur, {roc_runtime_val(k_ty, k)})")
        for k in rems2:
            body.append(f"\t\t$cur = Set.remove($cur, {roc_runtime_val(k_ty, k)})")
        body.append("\t\t$cur")
        body.append("\t}")
    else:
        raise ValueError(f"unknown SetStep op: {op}")


PRELUDE = """DerKey := { id : U64, tag : Str }.{
\tis_eq : _
\tto_hash : _
}

CollKey := { id : U64, tag : Str }.{
\tis_eq : CollKey, CollKey -> Bool
\tis_eq = |a, b| a.id == b.id and a.tag == b.tag
\tto_hash : CollKey, Hasher -> Hasher
\tto_hash = |v, h| Hasher.write_u64(h, v.id % 3.U64)
}

cmp_bytes : List(U8), List(U8) -> [Before, Same, After]
cmp_bytes = |a, b| {
\tla = List.len(a)
\tlb = List.len(b)
\tn = if la < lb la else lb
\tvar $i = 0.U64
\twhile $i < n {
\t\tba = match List.get(a, $i) { Ok(x) => x, Err(_) => 0.U8 }
\t\tbb = match List.get(b, $i) { Ok(x) => x, Err(_) => 0.U8 }
\t\tif ba < bb {
\t\t\treturn Before
\t\t} else if ba > bb {
\t\t\treturn After
\t\t}
\t\t$i = $i + 1.U64
\t}
\tif la < lb { Before } else if la > lb { After } else { Same }
}

cmp_str : Str, Str -> [Before, Same, After]
cmp_str = |a, b| cmp_bytes(Str.to_utf8(a), Str.to_utf8(b))

sort_strs : List(Str) -> List(Str)
sort_strs = |xs| List.sort_with(xs, cmp_str)

esc_str : Str -> Str
esc_str = |s| {
\ts1 = Str.replace_each(s, "\\u(5c)", "\\u(5c)\\u(5c)")
\ts2 = Str.replace_each(s1, "\\u(a)", "\\u(5c)n")
\ts3 = Str.replace_each(s2, "\\u(d)", "\\u(5c)r")
\ts4 = Str.replace_each(s3, "\\u(9)", "\\u(5c)t")
\ts5 = Str.replace_each(s4, "\\u(22)", "\\u(5c)\\u(22)")
\tStr.concat(Str.with_prefix(s5, "\\u(22)"), "\\u(22)")
}

fmt_bool : Bool -> Str
fmt_bool = |b| if b "True" else "False"

fmt_u64 : U64 -> Str
fmt_u64 = |x| x.to_str()

fmt_u64_list : List(U64) -> Str
fmt_u64_list = |xs| Str.concat("[", Str.concat(Str.join_with(List.map(xs, fmt_u64), ","), "]"))

fmt_der_key : DerKey -> Str
fmt_der_key = |k| Str.concat("DK(", Str.concat(k.id.to_str(), Str.concat(",", Str.concat(esc_str(k.tag), ")"))))

fmt_coll_key : CollKey -> Str
fmt_coll_key = |k| Str.concat("CK(", Str.concat(k.id.to_str(), Str.concat(",", Str.concat(esc_str(k.tag), ")"))))

fmt_tuple_key : (U64, Str) -> Str
fmt_tuple_key = |(id, tag)| Str.concat("(", Str.concat(id.to_str(), Str.concat(",", Str.concat(esc_str(tag), ")"))))

fmt_rec_key : { id : U64, tag : Str } -> Str
fmt_rec_key = |k| Str.concat("R(", Str.concat(k.id.to_str(), Str.concat(",", Str.concat(esc_str(k.tag), ")"))))

w_u64 : U64 -> U64
w_u64 = |x| (x % 10000.U64) * 31.U64 + 7.U64

w_str : Str -> U64
w_str = |s| {
\tbs = Str.to_utf8(s)
\tb0 = match List.get(bs, 0.U64) { Ok(b) => U8.to_u64(b), Err(_) => 0.U64 }
\tList.len(bs) * 17.U64 + b0
}

w_u64_list : List(U64) -> U64
w_u64_list = |xs| List.len(xs) * 13.U64 + List.fold(xs, 0.U64, |acc, x| acc + (x % 10000.U64))

w_der_key : DerKey -> U64
w_der_key = |k| (k.id % 10000.U64) * 29.U64 + w_str(k.tag) + 3.U64

w_coll_key : CollKey -> U64
w_coll_key = |k| (k.id % 10000.U64) * 29.U64 + w_str(k.tag) + 3.U64

w_tuple_key : (U64, Str) -> U64
w_tuple_key = |(id, tag)| (id % 10000.U64) * 29.U64 + w_str(tag) + 3.U64

w_rec_key : { id : U64, tag : Str } -> U64
w_rec_key = |k| (k.id % 10000.U64) * 29.U64 + w_str(k.tag) + 3.U64
"""


def emit_app(prog: Prog) -> str:
    """Emit a self-contained headerless Roc app printing one canonical line per case."""
    lines: list[str] = [PRELUDE]

    for sd in prog.static_dicts:
        d_ty = f"Dict({roc_type_name(sd.k_ty)}, {roc_type_name(sd.v_ty)})"
        if not sd.pairs:
            rhs = "Dict.empty()"
        else:
            pairs_s = ", ".join(f"({roc_const_val(sd.k_ty, k)}, {roc_const_val(sd.v_ty, v)})" for k, v in sd.pairs)
            rhs = f"Dict.from_list([{pairs_s}])"
        lines += [f"{sd.name} : {d_ty}", f"{sd.name} = {rhs}", ""]

    for ss in prog.static_sets:
        s_ty = f"Set({roc_type_name(ss.k_ty)})"
        if not ss.items:
            rhs = "Set.empty()"
        else:
            items_s = ", ".join(roc_const_val(ss.k_ty, k) for k in ss.items)
            rhs = f"Set.from_list([{items_s}])"
        lines += [f"{ss.name} : {s_ty}", f"{ss.name} = {rhs}", ""]

    for i, c in enumerate(prog.dict_cases):
        body: list[str] = []
        note_vars: list[str] = []
        for step in c.steps:
            _emit_dict_step(c.k_ty, c.v_ty, step, body, note_vars)

        fk = _fmt_fn(c.k_ty)
        fv = _fmt_fn(c.v_ty)
        wk = _weight_fn(c.k_ty)
        wv = _weight_fn(c.v_ty)

        body.append(
            f'\tfmt_d = |d| Str.concat("{{", Str.concat(Str.join_with('
            f'sort_strs(List.map(Dict.to_list(d), |(k, v)| Str.concat({fk}(k), Str.concat("=>", {fv}(v))))), ","), "}}"))'
        )
        body.append(
            f'\tfmt_try = |r| match r {{ Ok(v) => Str.concat("Ok(", Str.concat({fv}(v), ")")), Err(_) => "Err" }}'
        )
        if c.probe_keys:
            probe_list = "[" + ", ".join(roc_runtime_val(c.k_ty, pk) for pk in c.probe_keys) + "]"
            body.append(f"\tpks = {probe_list}")
        else:
            body.append(f"\tpks : List({roc_type_name(c.k_ty)})")
            body.append("\tpks = []")

        parts: list[str] = [f'"d{i}"']
        if note_vars:
            parts.append(f'Str.concat("notes=", Str.join_with([{", ".join(note_vars)}], ","))')
        else:
            parts.append('"notes=-"')

        observed = list(c.watch_vars) + [s for s in c.static_refs if s not in c.watch_vars]
        for w in observed:
            obs_v = f"obs_{w}"
            body.append(f"\t{obs_v} = {{")
            body.append(f"\t\treb = Dict.from_list(Dict.to_list({w}))")
            body.append(f"\t\trt_ok = Dict.is_eq({w}, reb) and Dict.is_eq(reb, {w})")
            body.append(f'\t\tcap_s = if Dict.capacity({w}) >= Dict.len({w}) "ok" else "low"')
            body.append(
                f'\t\tps = Str.join_with(List.map(pks, |pk| Str.concat(fmt_bool(Dict.contains({w}, pk)), '
                f'Str.concat(":", fmt_try(Dict.get({w}, pk))))), ",")'
            )
            body.append(
                f'\t\tStr.join_with(["{w}=len:", Dict.len({w}).to_str(), "/emp:", fmt_bool(Dict.is_empty({w})), '
                f'"/cap:", cap_s, "/rt:", fmt_bool(rt_ok), "/items:", fmt_d({w}), "/probes:[", ps, "]"], "")'
            )
            body.append("\t}")
            parts.append(obs_v)

        for w in c.kv_proj_vars:
            kv_v = f"kv_{w}"
            body.append(
                f'\t{kv_v} = Str.join_with(["kv({w})=[", Str.join_with(sort_strs(List.map(Dict.keys({w}), {fk})), ","), '
                f'"]|[", Str.join_with(sort_strs(List.map(Dict.values({w}), {fv})), ","), "]"], "")'
            )
            parts.append(kv_v)

        for w in c.fold_vars:
            fv_name = f"fl_{w}"
            body.append(
                f'\t{fv_name} = Str.concat("fold({w})=", '
                f'Dict.fold({w}, 0.U64, |acc, k, v| acc + {wk}(k) * 3.U64 + {wv}(v) + 1.U64).to_str())'
            )
            parts.append(fv_name)

        for ei, (w1, w2) in enumerate(c.eq_pairs):
            ev = f"eq_{ei}"
            body.append(f'\t{ev} = Str.concat("eq({w1},{w2})=", fmt_bool(Dict.is_eq({w1}, {w2})))')
            parts.append(ev)

        body.append(f'\tStr.join_with([{", ".join(parts)}], " ")')
        uses_z = any(" z)" in ln or "(z)" in ln or " z " in ln or "+ z" in ln for ln in body)
        param = "z" if uses_z else "_z"
        lines += [f"dict_case_{i} : U64 -> Str", f"dict_case_{i} = |{param}| {{"] + body + ["}", ""]

    for i, c in enumerate(prog.set_cases):
        body = []
        note_vars = []
        for step in c.steps:
            _emit_set_step(c.k_ty, step, body, note_vars)

        fk = _fmt_fn(c.k_ty)
        wk = _weight_fn(c.k_ty)

        body.append(
            f'\tfmt_s = |s| Str.concat("{{", Str.concat(Str.join_with('
            f'sort_strs(List.map(Set.to_list(s), {fk})), ","), "}}"))'
        )
        if c.probe_keys:
            probe_list = "[" + ", ".join(roc_runtime_val(c.k_ty, pk) for pk in c.probe_keys) + "]"
            body.append(f"\tpks = {probe_list}")
        else:
            body.append(f"\tpks : List({roc_type_name(c.k_ty)})")
            body.append("\tpks = []")

        parts = [f'"s{i}"']
        if note_vars:
            parts.append(f'Str.concat("notes=", Str.join_with([{", ".join(note_vars)}], ","))')
        else:
            parts.append('"notes=-"')

        observed = list(c.watch_vars) + [s for s in c.static_refs if s not in c.watch_vars]
        for w in observed:
            obs_v = f"obs_{w}"
            body.append(f"\t{obs_v} = {{")
            body.append(f"\t\treb = Set.from_list(Set.to_list({w}))")
            body.append(f"\t\trt_ok = Set.is_eq({w}, reb) and Set.is_eq(reb, {w})")
            body.append(f'\t\tcap_s = if Set.capacity({w}) >= Set.len({w}) "ok" else "low"')
            body.append(f'\t\tps = Str.join_with(List.map(pks, |pk| fmt_bool(Set.contains({w}, pk))), ",")')
            body.append(
                f'\t\tStr.join_with(["{w}=len:", Set.len({w}).to_str(), "/emp:", fmt_bool(Set.is_empty({w})), '
                f'"/cap:", cap_s, "/rt:", fmt_bool(rt_ok), "/items:", fmt_s({w}), "/probes:[", ps, "]"], "")'
            )
            body.append("\t}")
            parts.append(obs_v)

        for w in c.fold_vars:
            fv_name = f"fl_{w}"
            body.append(
                f'\t{fv_name} = Str.concat("fold({w})=", '
                f'Set.fold({w}, 0.U64, |acc, k| acc + {wk}(k) + 1.U64).to_str())'
            )
            parts.append(fv_name)

        for ei, (w1, w2) in enumerate(c.eq_pairs):
            ev = f"eq_{ei}"
            body.append(f'\t{ev} = Str.concat("eq({w1},{w2})=", fmt_bool(Set.is_eq({w1}, {w2})))')
            parts.append(ev)

        body.append(f'\tStr.join_with([{", ".join(parts)}], " ")')
        uses_z = any(" z)" in ln or "(z)" in ln or " z " in ln or "+ z" in ln for ln in body)
        param = "z" if uses_z else "_z"
        lines += [f"set_case_{i} : U64 -> Str", f"set_case_{i} = |{param}| {{"] + body + ["}", ""]

    calls = [f"dict_case_{i}(z)" for i in range(len(prog.dict_cases))] + [
        f"set_case_{i}(z)" for i in range(len(prog.set_cases))
    ]
    lines += [
        "main! = |args| {",
        "\tz : U64",
        "\tz = args.len() * 0.U64",
        f'\techo!(Str.join_with([{", ".join(calls)}], "\\n"))',
        "\tOk({})",
        "}",
    ]
    return "\n".join(lines) + "\n"
