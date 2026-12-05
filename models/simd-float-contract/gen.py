"""Compositional typed random DAG generator and Roc app emitter for simd-float-contract.

Generates well-typed headerless Roc apps by compositionally building random DAGs over:
  - All 8 128-bit SIMD vector types (U8x16, I8x16, U16x8, I16x8, U32x4, I32x4, U64x2, I64x2),
  - IEEE-754 binary32 (F32) and binary64 (F64) with both runtime-barriered and CTFE expressions,
  - 128-bit integers (U128, I128) crossing 64-bit boundaries,
  - ABI / alignment / spilling / Boxy dynamic dispatch pipelines (loops, folds, maps,
    polymorphic higher-order closures, records, tag unions, Box).

No catalog scenarios and no hardcoded paths.
"""
from __future__ import annotations

import random
import struct
from typing import Any

import ref_eval as ref
from ref_eval import (
    F32_CANON_NAN_BITS,
    F32_NEG_INF_BITS,
    F32_NEG_ZERO_BITS,
    F32_POS_INF_BITS,
    F32_POS_ZERO_BITS,
    F64_CANON_NAN_BITS,
    F64_NEG_INF_BITS,
    F64_NEG_ZERO_BITS,
    F64_POS_INF_BITS,
    F64_POS_ZERO_BITS,
    I128_MAX,
    I128_MIN,
    INT_SPECS,
    MASK8,
    MASK16,
    MASK32,
    MASK64,
    MASK128,
    SIMD_KINDS,
    SIMD_SPECS,
    U128_MAX,
    AbiCase,
    AbiItem,
    FloatCase,
    FloatStep,
    Int128Case,
    Int128Step,
    Prog,
    SimdCase,
    SimdStep,
    StaticFloat,
    StaticInt128,
    StaticSimd,
)

# --------------------------------------------------------------------------------------------- Edge-biased value pools

def _lane_edges(lane_bits: int, signed: bool) -> list[int]:
    lo, hi = ref.int_bounds(lane_bits, signed)
    if signed:
        half = 1 << (lane_bits - 2)
        vals = [lo, lo + 1, -half, -2, -1, 0, 1, 2, half - 1, half, hi - 1, hi]
    else:
        mid = 1 << (lane_bits - 1)
        vals = [0, 1, 2, mid - 1, mid, mid + 1, hi - 1, hi]
    if lane_bits == 8 and not signed:
        vals += [15, 16, 17, 0x55, 0xAA]
    elif lane_bits == 16:
        vals += [0x5555 if not signed else 0x5555, 0x7FFF if signed else 0xAAAA]
    elif lane_bits == 32:
        vals += [0x55555555, 0x00010000]
    elif lane_bits == 64:
        vals += [0xFFFFFFFF, 0x100000000, 0x5555555555555555]
    return [v for v in vals if lo <= v <= hi]


def rand_lane(rng: random.Random, kind: str) -> int:
    lane_bits, _, signed, _ = SIMD_SPECS[kind]
    if rng.random() < 0.7:
        return rng.choice(_lane_edges(lane_bits, signed))
    lo, hi = ref.int_bounds(lane_bits, signed)
    return rng.randint(lo, hi)


def rand_simd_bits(rng: random.Random, kind: str) -> int:
    mode = rng.randrange(4)
    lane_bits, lane_count, signed, _ = SIMD_SPECS[kind]
    if mode == 0:
        return ref.simd_splat(kind, rand_lane(rng, kind))
    if mode == 1:
        return ref.simd_pack(kind, [rand_lane(rng, kind) for _ in range(lane_count)])
    if mode == 2:
        return rng.getrandbits(128)
    # Alternating boundary pattern
    a, b = rand_lane(rng, kind), rand_lane(rng, kind)
    return ref.simd_pack(kind, [a if (i & 1) == 0 else b for i in range(lane_count)])


F32_EDGE_BITS: list[int] = [
    F32_POS_ZERO_BITS,
    F32_NEG_ZERO_BITS,
    0x3F800000,  # +1.0
    0xBF800000,  # -1.0
    0x3F000000,  # +0.5
    0xBF000000,  # -0.5
    0x3FC00000,  # +1.5
    0xBFC00000,  # -1.5
    0x40200000,  # +2.5
    0xC0200000,  # -2.5
    0x40400000,  # +3.0
    0xC0400000,  # -3.0
    0x3EFFFFFF,  # 0.5 - 1ulp (critical for f32_round_to_whole!)
    0xBEFFFFFF,  # -(0.5 - 1ulp)
    0x3F7FFFFF,  # 1.0 - 1ulp
    0x3F800001,  # 1.0 + 1ulp
    0x00000001,  # smallest +subnormal
    0x80000001,  # smallest -subnormal
    0x007FFFFF,  # largest +subnormal
    0x807FFFFF,  # largest -subnormal
    0x00800000,  # smallest +normal
    0x7F7FFFFF,  # F32.highest
    0xFF7FFFFF,  # F32.lowest
    F32_POS_INF_BITS,
    F32_NEG_INF_BITS,
    F32_CANON_NAN_BITS,
    0x7F800001,  # non-canonical signaling NaN
    0xFFFFFFFF,  # negative payload NaN
    0x42FE0000,  # 127.0
    0xC3000000,  # -128.0
    0x43000000,  # 128.0
    0x437F0000,  # 255.0
    0x43800000,  # 256.0
    0x4F000000,  # 2^31
    0xCF000000,  # -2^31
    0x5F000000,  # 2^63
    0xDF000000,  # -2^63
    0x5F800000,  # 2^64
    0x7F000000,  # 2^127
    0xFF000000,  # -2^127
]

F64_EDGE_BITS: list[int] = [
    F64_POS_ZERO_BITS,
    F64_NEG_ZERO_BITS,
    0x3FF0000000000000,  # +1.0
    0xBFF0000000000000,  # -1.0
    0x3FE0000000000000,  # +0.5
    0xBFE0000000000000,  # -0.5
    0x3FF8000000000000,  # +1.5
    0xBFF8000000000000,  # -1.5
    0x4004000000000000,  # +2.5
    0xC004000000000000,  # -2.5
    0x3FDFFFFFFFFFFFFF,  # 0.5 - 1ulp
    0xBFDFFFFFFFFFFFFF,  # -(0.5 - 1ulp)
    0x3FEFFFFFFFFFFFFF,  # 1.0 - 1ulp
    0x3FF0000000000001,  # 1.0 + 1ulp
    0x0000000000000001,  # smallest +subnormal
    0x8000000000000001,  # smallest -subnormal
    0x000FFFFFFFFFFFFF,  # largest +subnormal
    0x0010000000000000,  # smallest +normal
    0x47EFFFFFE0000000,  # exact F32.highest as F64
    0x47EFFFFFE0000001,  # F32.highest + 1 F64 ULP (critical for F64.to_f32_try!)
    0x47EFFFFFF0000000,  # halfway past F32.highest
    0xC7EFFFFFE0000001,  # -(F32.highest + 1 F64 ULP)
    0x7FEFFFFFFFFFFFFF,  # F64.highest
    0xFFEFFFFFFFFFFFFF,  # F64.lowest
    F64_POS_INF_BITS,
    F64_NEG_INF_BITS,
    F64_CANON_NAN_BITS,
    0x7FF0000000000001,  # non-canonical signaling NaN
    0xFFFFFFFFFFFFFFFF,  # negative payload NaN
    0x41E0000000000000,  # 2^31
    0xC1E0000000000000,  # -2^31
    0x43E0000000000000,  # 2^63
    0xC3E0000000000000,  # -2^63
    0x43F0000000000000,  # 2^64
    0x47E0000000000000,  # 2^127
    0xC7E0000000000000,  # -2^127
    0x47F0000000000000,  # 2^128
]


def rand_float_bits(rng: random.Random, width: int, finite_only: bool = False) -> int:
    pool = F32_EDGE_BITS if width == 32 else F64_EDGE_BITS
    if finite_only:
        pool = [b for b in pool if ref.f_is_finite(b, width)]
    if rng.random() < 0.72:
        return rng.choice(pool)
    # Random normal/subnormal float
    if width == 32:
        sign = rng.randint(0, 1) << 31
        exp = rng.randint(0, 254) if finite_only else rng.randint(0, 255)
        frac = rng.getrandbits(23)
        return sign | (exp << 23) | frac
    sign = rng.randint(0, 1) << 63
    exp = rng.randint(0, 2046) if finite_only else rng.randint(0, 2047)
    frac = rng.getrandbits(52)
    return sign | (exp << 52) | frac


U128_EDGES: list[int] = [
    0,
    1,
    2,
    3,
    7,
    255,
    256,
    65535,
    65536,
    (1 << 32) - 1,
    1 << 32,
    (1 << 63) - 1,
    1 << 63,
    (1 << 64) - 2,
    (1 << 64) - 1,
    1 << 64,
    (1 << 64) + 1,
    (1 << 65) - 1,
    (1 << 127) - 1,
    1 << 127,
    (1 << 127) + 1,
    U128_MAX - 1,
    U128_MAX,
]

I128_EDGES: list[int] = [
    I128_MIN,
    I128_MIN + 1,
    -(1 << 65),
    -(1 << 64) - 1,
    -(1 << 64),
    -(1 << 64) + 1,
    -(1 << 63) - 1,
    -(1 << 63),
    -(1 << 63) + 1,
    -(1 << 32),
    -129,
    -128,
    -7,
    -2,
    -1,
    0,
    1,
    2,
    7,
    127,
    128,
    (1 << 32) - 1,
    (1 << 63) - 1,
    1 << 63,
    (1 << 64) - 1,
    1 << 64,
    (1 << 64) + 1,
    I128_MAX - 1,
    I128_MAX,
]


def rand_int128(rng: random.Random, signed: bool) -> int:
    if rng.random() < 0.7:
        return rng.choice(I128_EDGES if signed else U128_EDGES)
    mode = rng.randrange(3)
    if mode == 0:
        # Cross 64-bit boundary with random high & low words
        hi = rng.getrandbits(64)
        lo = rng.getrandbits(64)
        raw = (hi << 64) | lo
        return ref.from_unsigned_bits(raw, 128, signed)
    if mode == 1:
        # Small/medium values
        return rng.randint(-1000, 1000) if signed else rng.randint(0, 2000)
    raw = rng.getrandbits(128)
    return ref.from_unsigned_bits(raw, 128, signed)


# --------------------------------------------------------------------------------------------- Compositional DAG Generators

# Supported ops per SIMD kind
_SIMD_SAT_KINDS = {"U8x16", "I8x16", "U16x8", "I16x8"}
_SIMD_SIGNED_KINDS = {"I8x16", "I16x8", "I32x4", "I64x2"}
_SIMD_ABS_KINDS = {"I8x16", "I16x8", "I32x4"}
_SIMD_MINMAX_KINDS = {"U8x16", "I8x16", "U16x8", "I16x8", "U32x4", "I32x4"}
_SIMD_ABSDIFF_KINDS = {"U8x16", "U16x8"}
_SIMD_MUL_KINDS = {"U16x8", "I16x8", "U32x4", "I32x4"}
_SIMD_MULHIGH_KINDS = {"U16x8", "I16x8"}
_SIMD_EVENODD_KINDS = {"U8x16", "I8x16", "U16x8", "I16x8", "U32x4", "I32x4"}
_SIMD_SHR_ROUND_KINDS = {"I16x8", "I32x4"}

# Cross-type widening/narrowing/pairwise/dot maps
_WIDEN_DST: dict[str, str] = {
    "U8x16": "U16x8",
    "I8x16": "I16x8",
    "U16x8": "U32x4",
    "I16x8": "I32x4",
    "U32x4": "U64x2",
    "I32x4": "I64x2",
}
_PAIRWISE_DST: dict[str, str] = {
    "U8x16": "U16x8",
    "I8x16": "I16x8",
    "U16x8": "U32x4",
    "I16x8": "I32x4",
}
_NARROW_WRAP_DST: dict[str, str] = {
    "U16x8": "U8x16",
    "U32x4": "U16x8",
    "U64x2": "U32x4",
}
_NARROW_SAT_DSTS: dict[str, list[str]] = {
    "U16x8": ["U8x16"],
    "I16x8": ["I8x16", "U8x16"],
    "U32x4": ["U16x8"],
    "I32x4": ["I16x8", "U16x8"],
}


def gen_simd_case(rng: random.Random, static_simds: list[StaticSimd]) -> SimdCase:
    steps: list[SimdStep] = []
    by_kind: dict[str, list[str]] = {k: [] for k in SIMD_KINDS}
    all_vars: list[tuple[str, str]] = []
    static_refs: list[str] = []

    def add_var(v: str, k: str) -> None:
        by_kind[k].append(v)
        all_vars.append((v, k))

    # Pick 2-3 primary SIMD kinds to concentrate DAG interactions while allowing cross-type ops
    focus_kinds = rng.sample(list(SIMD_KINDS), k=rng.randint(2, 3))
    n_steps = rng.randint(8, 14)

    for i in range(n_steps):
        v = f"v{i}"
        # Seed initial vectors first
        if i < 3 or rng.random() < 0.22:
            if static_simds and rng.random() < 0.35:
                sd = rng.choice(static_simds)
                steps.append(SimdStep(v, sd.kind, "static", (sd.name,)))
                if sd.name not in static_refs:
                    static_refs.append(sd.name)
                add_var(v, sd.kind)
                continue
            k = rng.choice(focus_kinds) if rng.random() < 0.8 else rng.choice(SIMD_KINDS)
            src_mode = rng.randrange(4)
            if src_mode == 0:
                steps.append(SimdStep(v, k, "splat", (rand_lane(rng, k),)))
            elif src_mode == 1:
                steps.append(SimdStep(v, k, "from_u128_bits", (rand_simd_bits(rng, k),)))
            elif src_mode == 2:
                _, nlanes, _, _ = SIMD_SPECS[k]
                lanes = tuple(rand_lane(rng, k) for _ in range(nlanes))
                steps.append(SimdStep(v, k, "from_list", (lanes,)))
            else:
                steps.append(SimdStep(v, k, "default", ()))
            add_var(v, k)
            continue

        # Compositional step: choose an operation applicable to existing vars in the DAG
        candidates: list[tuple[str, str, tuple[Any, ...]]] = []
        for k, vs in by_kind.items():
            if not vs:
                continue
            lane_bits, lane_count, signed, _ = SIMD_SPECS[k]
            a = rng.choice(vs)
            b = rng.choice(vs)
            c = rng.choice(vs)

            # Same-type unary
            candidates.append((k, "bitwise_not", (a,)))
            candidates.append((k, "reverse_lanes", (a,)))
            if k in _SIMD_SIGNED_KINDS:
                candidates.append((k, "negate_wrap", (a,)))
            if k in _SIMD_ABS_KINDS:
                candidates.append((k, "abs_wrap", (a,)))

            # Shifts (both constant and runtime-barriered flag)
            shift_edges = [0, 1, lane_bits - 1, lane_bits, lane_bits + 1, 255]
            sc = rng.choice(shift_edges) if rng.random() < 0.75 else rng.randint(0, 255)
            is_dyn = rng.random() < 0.5
            for sop in ("shl_wrap", "shr_wrap", "shr_zf_wrap"):
                candidates.append((k, sop, (a, sc, is_dyn)))
            if k in _SIMD_SHR_ROUND_KINDS:
                rsc = rng.choice([0, 1, 2, lane_bits // 2, lane_bits - 1, lane_bits, lane_bits + 5])
                candidates.append((k, "shift_right_rounded_by", (a, rsc, is_dyn)))

            # Lane ops
            candidates.append((k, "with_lane", (a, rng.randrange(lane_count), rand_lane(rng, k))))
            candidates.append((k, "broadcast_lane", (a, rng.randrange(lane_count))))

            # Same-type binary & ternary
            for bop in ("plus_wrap", "minus_wrap", "bitwise_and", "bitwise_or", "bitwise_xor", "eq_lanes", "interleave_lo", "interleave_hi"):
                candidates.append((k, bop, (a, b)))
            candidates.append((k, "bit_select", (a, b, c)))
            if k != "U64x2":
                for cop in ("gt_lanes", "lt_lanes", "gte_lanes", "lte_lanes"):
                    candidates.append((k, cop, (a, b)))
            if k in _SIMD_SAT_KINDS:
                candidates.append((k, "plus_saturated", (a, b)))
                candidates.append((k, "minus_saturated", (a, b)))
            if k in _SIMD_MINMAX_KINDS:
                candidates.append((k, "min", (a, b)))
                candidates.append((k, "max", (a, b)))
            if k in _SIMD_ABSDIFF_KINDS:
                candidates.append((k, "abs_diff", (a, b)))
                candidates.append((k, "avg_rounded", (a, b)))
            if k in _SIMD_MUL_KINDS:
                candidates.append((k, "times_wrap", (a, b)))
            if k in _SIMD_MULHIGH_KINDS:
                candidates.append((k, "times_high", (a, b)))
            if k == "I16x8":
                candidates.append((k, "times_fixed_q15_saturated", (a, b)))
                candidates.append(("I32x4", "dot_pairs", (a, b)))
            if k == "U64x2":
                candidates.append(("U64x2", "carryless_times_lo", (a, b)))
                candidates.append(("U64x2", "carryless_times_hi", (a, b)))
            if k in _SIMD_EVENODD_KINDS:
                candidates.append((k, "even_lanes", (a, b)))
                candidates.append((k, "odd_lanes", (a, b)))
            if k == "U8x16":
                candidates.append(("U8x16", "table_lookup", (a, b)))
                csb_c = rng.choice([0, 1, 3, 7, 8, 15, 16])
                candidates.append(("U8x16", "concat_shift_bytes", (a, b, csb_c, rng.random() < 0.5)))
                candidates.append(("U64x2", "sums_of_abs_diffs", (a, b)))

            # Cross-type bitcast, widen, pairwise, multiply-wide, narrow
            other_k = rng.choice([ok for ok in SIMD_KINDS if ok != k])
            candidates.append((other_k, "bitcast", (a,)))
            if k in _WIDEN_DST:
                wk = _WIDEN_DST[k]
                candidates.append((wk, "widen_lo", (a,)))
                candidates.append((wk, "widen_hi", (a,)))
                candidates.append((wk, "times_wide_lo", (a, b)))
                candidates.append((wk, "times_wide_hi", (a, b)))
            if k in _PAIRWISE_DST:
                candidates.append((_PAIRWISE_DST[k], "pairwise_plus", (a,)))
            if k in _NARROW_WRAP_DST:
                candidates.append((_NARROW_WRAP_DST[k], "narrow_wrap", (a, b)))
            if k in _NARROW_SAT_DSTS:
                for nk in _NARROW_SAT_DSTS[k]:
                    candidates.append((nk, "narrow_sat", (a, b)))

        if by_kind["U8x16"] and by_kind["I8x16"]:
            candidates.append(("I16x8", "dot_pairs_saturated", (rng.choice(by_kind["U8x16"]), rng.choice(by_kind["I8x16"]))))

        dst_k, op, op_args = rng.choice(candidates)
        steps.append(SimdStep(v, dst_k, op, op_args))
        add_var(v, dst_k)

    # Watch last variable plus 2-3 earlier snapshots (keep earlier SSA bindings alive!)
    watch_vars = [steps[-1].out_var]
    if len(steps) >= 3:
        earlier = rng.sample([st.out_var for st in steps[:-1]], k=min(3, len(steps) - 1))
        watch_vars = earlier + watch_vars

    # Lane probes
    lane_probes: list[tuple[str, int]] = []
    for w in watch_vars[:3]:
        k = next(st.kind for st in steps if st.out_var == w)
        _, nlanes, _, _ = SIMD_SPECS[k]
        lane_probes.append((w, rng.randrange(nlanes)))

    # Equality pairs between same-kind variables
    eq_pairs: list[tuple[str, str]] = []
    for k, vs in by_kind.items():
        if len(vs) >= 2 and len(eq_pairs) < 2:
            a, b = rng.sample(vs, 2)
            eq_pairs.append((a, b))
            break
    if watch_vars:
        eq_pairs.append((watch_vars[0], watch_vars[0]))

    # Memory / list checks (load, store, append_to, OOB, from_list WrongLength, iter_list, load_units)
    mem_checks: list[tuple[str, Any]] = []
    target_v = watch_vars[-1]
    buf_len = rng.randint(18, 25)
    init_bytes = [rng.randint(0, 255) for _ in range(buf_len)]
    load_idx = rng.choice([0, 1, 2, buf_len - 16])
    store_idx = rng.choice([0, 1, 3, buf_len - 16])
    oob_idx = buf_len - 15  # exactly 1 byte past bounds!
    mem_checks.append(("load_store", target_v, init_bytes, load_idx, store_idx, oob_idx))

    err_k = rng.choice(SIMD_KINDS)
    _, err_n, _, _ = SIMD_SPECS[err_k]
    bad_len = err_n - 1 if rng.random() < 0.5 else err_n + 1
    mem_checks.append(("from_list_err", err_k, [rand_lane(rng, err_k) for _ in range(bad_len)]))

    if rng.random() < 0.6:
        ib_len = rng.choice([0, 5, 16, 19, 32, 37])
        mem_checks.append(("iter_list", [rng.randint(0, 255) for _ in range(ib_len)]))
    else:
        lu_k = rng.choice(["U16x8", "U32x4"])
        _, lu_n, _, _ = SIMD_SPECS[lu_k]
        units = [rand_lane(rng, lu_k) for _ in range(lu_n + 3)]
        u_idx = rng.choice([0, 1, 3, 4])  # 4 is OOB!
        mem_checks.append(("load_units", lu_k, units, u_idx))

    return SimdCase(
        steps=steps,
        watch_vars=watch_vars,
        static_refs=static_refs,
        lane_probes=lane_probes,
        eq_pairs=eq_pairs,
        mem_checks=mem_checks,
    )


def gen_float_case(rng: random.Random, static_floats: list[StaticFloat]) -> FloatCase:
    steps: list[FloatStep] = []
    by_width: dict[int, list[str]] = {32: [], 64: []}
    static_refs: list[str] = []
    n_steps = rng.randint(8, 13)
    ctfe_check = rng.random() < 0.55

    for i in range(n_steps):
        v = f"f{i}"
        if i < 3 or rng.random() < 0.25:
            if not ctfe_check and static_floats and rng.random() < 0.35:
                sf = rng.choice(static_floats)
                steps.append(FloatStep(v, sf.width, "static", (sf.name,)))
                if sf.name not in static_refs:
                    static_refs.append(sf.name)
                by_width[sf.width].append(v)
                continue
            w = 32 if (i == 0 or (i > 1 and rng.random() < 0.5)) else 64
            if rng.random() < 0.2:
                sp = rng.choice(["highest", "lowest", "nan", "infinity", "e", "pi", "tau"])
                steps.append(FloatStep(v, w, "const_special", (sp,)))
            else:
                steps.append(FloatStep(v, w, "from_bits", (rand_float_bits(rng, w),)))
            by_width[w].append(v)
            continue

        candidates: list[tuple[int, str, tuple[Any, ...]]] = []
        for w in (32, 64):
            vs = by_width[w]
            if not vs:
                continue
            a = rng.choice(vs)
            b = rng.choice(vs)
            for uop in ("negate", "abs", "sqrt_or", "sqrt_safe"):
                candidates.append((w, uop, (a,)))
            for bop in ("plus", "minus", "times", "div_by", "div_trunc_by", "div_floor_by", "rem_by", "abs_diff", "min", "max"):
                candidates.append((w, bop, (a, b)))
            if w == 32:
                candidates.append((64, "to_f64", (a,)))
            else:
                candidates.append((32, "to_f32_wrap", (a,)))
                candidates.append((32, "to_f32_try_or", (a,)))

        w, op, op_args = rng.choice(candidates)
        steps.append(FloatStep(v, w, op, op_args))
        by_width[w].append(v)

    watch_vars = [steps[-1].out_var]
    if len(steps) >= 3:
        earlier = rng.sample([st.out_var for st in steps[:-1]], k=min(3, len(steps) - 1))
        watch_vars = earlier + watch_vars

    cmp_pairs: list[tuple[str, str]] = []
    for w in (32, 64):
        vs = by_width[w]
        if len(vs) >= 2:
            a, b = rng.sample(vs, 2)
            cmp_pairs.append((a, b))
        elif len(vs) == 1:
            cmp_pairs.append((vs[0], vs[0]))

    approx_checks: list[tuple[str, str, int, int]] = []
    for w in (32, 64):
        vs = by_width[w]
        if len(vs) >= 2:
            a, b = rng.sample(vs, 2)
            rel_b = 0x3A83126F if w == 32 else 0x3EB0C6F7A0B5ED8D  # ~1e-3 / ~1e-6
            abs_b = 0x3727C5AC if w == 32 else 0x3E112E0BE826D695  # ~1e-5 / ~1e-9
            if rng.random() < 0.3:
                rel_b = 0  # exact rel=0
            approx_checks.append((a, b, rel_b, abs_b))

    conv_checks: list[tuple[str, str, str]] = []
    dst_ints = ["I8", "U8", "I16", "U16", "I32", "U32", "I64", "U64", "I128", "U128"]
    for _ in range(4):
        v = rng.choice([st.out_var for st in steps])
        w = next(st.width for st in steps if st.out_var == v)
        if w == 64 and rng.random() < 0.25:
            conv_checks.append((v, "f64_to_f32_try", "F32"))
        else:
            mode = rng.choice(["wrap", "try", "round", "floor", "ceiling"])
            dst = rng.choice(dst_ints)
            conv_checks.append((v, mode, dst))

    str_pool = [
        "0", "-0", "0.0", "-0.0", "1.5", "-3.25", "42.75", "1e-40", "1e-310",
        "3.40282347e38", "3.5e38", "1.7976931348623157e308", "1e400",
        "inf", "-inf", "Infinity", "-Infinity", "nan", "NaN", "", "abc", "1.2.3", " 1.0",
    ]
    str_checks = [(rng.choice([32, 64]), rng.choice(str_pool)) for _ in range(3)]
    str_roundtrip_vars = watch_vars[:2]

    return FloatCase(
        steps=steps,
        watch_vars=watch_vars,
        static_refs=static_refs,
        cmp_pairs=cmp_pairs,
        approx_checks=approx_checks,
        conv_checks=conv_checks,
        str_checks=str_checks,
        str_roundtrip_vars=str_roundtrip_vars,
        ctfe_check=ctfe_check,
    )


def gen_int128_case(rng: random.Random, static_ints: list[StaticInt128]) -> Int128Case:
    steps: list[Int128Step] = []
    by_signed: dict[bool, list[str]] = {False: [], True: []}
    vals: dict[str, tuple[bool, int]] = {s.name: (s.signed, s.val) for s in static_ints}
    static_refs: list[str] = []
    n_steps = rng.randint(8, 13)

    for i in range(n_steps):
        v = f"n{i}"
        if i < 3 or rng.random() < 0.25:
            if static_ints and rng.random() < 0.35:
                si = rng.choice(static_ints)
                steps.append(Int128Step(v, si.signed, "static", (si.name,)))
                if si.name not in static_refs:
                    static_refs.append(si.name)
                by_signed[si.signed].append(v)
                vals[v] = (si.signed, si.val)
                continue
            sg = (i == 1) or (i > 1 and rng.random() < 0.5)
            val = rand_int128(rng, sg)
            steps.append(Int128Step(v, sg, "const", (val,)))
            by_signed[sg].append(v)
            vals[v] = (sg, val)
            continue

        candidates: list[tuple[bool, str, tuple[Any, ...], int]] = []
        for sg in (False, True):
            vs = by_signed[sg]
            if not vs:
                continue
            a = rng.choice(vs)
            b = rng.choice(vs)
            va = vals[a][1]
            vb = vals[b][1]

            candidates.append((sg, "plus_wrap", (a, b), ref.wrap_int(va + vb, 128, sg)))
            candidates.append((sg, "minus_wrap", (a, b), ref.wrap_int(va - vb, 128, sg)))
            candidates.append((sg, "times_wrap", (a, b), ref.wrap_int(va * vb, 128, sg)))
            candidates.append((sg, "plus_saturated", (a, b), ref.clamp_int(va + vb, 128, sg)))
            candidates.append((sg, "minus_saturated", (a, b), ref.clamp_int(va - vb, 128, sg)))
            candidates.append((sg, "times_saturated", (a, b), ref.clamp_int(va * vb, 128, sg)))
            candidates.append((sg, "bitwise_and", (a, b), ref.from_unsigned_bits((va & vb) & MASK128, 128, sg)))
            candidates.append((sg, "bitwise_or", (a, b), ref.from_unsigned_bits((va | vb) & MASK128, 128, sg)))
            candidates.append((sg, "bitwise_xor", (a, b), ref.from_unsigned_bits((va ^ vb) & MASK128, 128, sg)))
            candidates.append((sg, "bitwise_not", (a,), ref.from_unsigned_bits((~va) & MASK128, 128, sg)))
            candidates.append((sg, "min", (a, b), min(va, vb)))
            candidates.append((sg, "max", (a, b), max(va, vb)))
            candidates.append((False, "abs_diff", (a, b), abs(va - vb)))

            sc = rng.choice([0, 1, 31, 63, 64, 65, 126, 127, 128, 129, 255])
            is_dyn = rng.random() < 0.5
            candidates.append((sg, "shl_wrap", (a, sc, is_dyn), ref.int128_shl_wrap(va, sc, sg)))
            candidates.append((sg, "shr_wrap", (a, sc, is_dyn), ref.int128_shr_wrap(va, sc, sg)))
            candidates.append((sg, "shr_zf_wrap", (a, sc, is_dyn), ref.int128_shr_zf_wrap(va, sc, sg)))

            if sg:
                candidates.append((False, "to_u128_wrap", (a,), ref.wrap_int(va, 128, False)))
                if va != I128_MIN:
                    candidates.append((True, "negate", (a,), -va))
                    candidates.append((True, "abs", (a,), abs(va)))
            else:
                candidates.append((True, "to_i128_wrap", (a,), ref.wrap_int(va, 128, True)))

            # Safe non-crashing division/remainder/mod (avoid div-by-0 and I128.lowest / -1)
            if vb != 0 and not (sg and va == I128_MIN and vb == -1):
                candidates.append((sg, "div_trunc_by", (a, b), ref.i128_div_trunc(va, vb) if sg else (va // vb)))
                candidates.append((sg, "div_floor_by", (a, b), ref.i128_div_floor(va, vb) if sg else (va // vb)))
                candidates.append((sg, "rem_by", (a, b), ref.i128_rem(va, vb) if sg else (va % vb)))
                candidates.append((sg, "mod_by", (a, b), va % vb))
                ctag, cval = ref.i128_div_ceil_try(va, vb, sg)
                if ctag == "Ok":
                    candidates.append((sg, "div_ceil_by", (a, b), cval))

        sg, op, op_args, res_val = rng.choice(candidates)
        steps.append(Int128Step(v, sg, op, op_args))
        by_signed[sg].append(v)
        vals[v] = (sg, res_val)

    watch_vars = [steps[-1].out_var]
    if len(steps) >= 3:
        earlier = rng.sample([st.out_var for st in steps[:-1]], k=min(3, len(steps) - 1))
        watch_vars = earlier + watch_vars

    # Checked/try/overflows/div_try/pow_try/is_multiple_of checks
    try_checks: list[tuple[str, str, str, Any]] = []
    for sg in (False, True):
        vs = by_signed[sg]
        if not vs:
            continue
        for op in ("plus_try", "minus_try", "times_try", "div_try", "div_ceil_try", "is_multiple_of"):
            a = rng.choice(vs)
            b = rng.choice(vs)
            try_checks.append((op, a, b, None))
        exp = rng.choice([-2, -1, 0, 1, 2, 3, 64, 127, 128] if sg else [0, 1, 2, 3, 64, 127, 128])
        try_checks.append(("pow_try", rng.choice(vs), "", exp))
    rng.shuffle(try_checks)
    try_checks = try_checks[:6]

    cmp_pairs: list[tuple[str, str]] = []
    for sg in (False, True):
        vs = by_signed[sg]
        if len(vs) >= 2:
            a, b = rng.sample(vs, 2)
            cmp_pairs.append((a, b))

    conv_checks: list[tuple[str, str]] = []
    conv_methods = [
        "to_u8_wrap", "to_u8_try", "to_i8_wrap", "to_i8_try",
        "to_u32_wrap", "to_u32_try", "to_i32_wrap", "to_i32_try",
        "to_u64_wrap", "to_u64_try", "to_i64_wrap", "to_i64_try",
        "to_u128_try", "to_i128_try", "to_f32", "to_f64",
    ]
    for _ in range(5):
        v = rng.choice([st.out_var for st in steps])
        sg = vals[v][0]
        # Avoid trivial self-same *_try with _never_fails polymorphic err type
        pool = [m for m in conv_methods if not (m == "to_u128_try" and not sg) and not (m == "to_i128_try" and sg)]
        conv_checks.append((v, rng.choice(pool)))

    str_pool = [
        "0", "-0", "1", "-1", "+42", "1_000_000",
        "18446744073709551615", "18446744073709551616",
        "170141183460469231731687303715884105727",
        "170141183460469231731687303715884105728",
        "-170141183460469231731687303715884105728",
        "-170141183460469231731687303715884105729",
        "340282366920938463463374607431768211455",
        "340282366920938463463374607431768211456",
        "", "abc", "12.3", "--1", "_1", "1__0",
    ]
    str_checks = [(rng.choice([False, True]), rng.choice(str_pool)) for _ in range(3)]

    bs = [rng.randint(0, 255) for _ in range(rng.randint(17, 22))]
    le_bytes_checks = [
        (False, bs, rng.choice([0, 1, len(bs) - 16])),
        (True, bs, len(bs) - 15),  # OOB
    ]

    return Int128Case(
        steps=steps,
        watch_vars=watch_vars,
        static_refs=static_refs,
        try_checks=try_checks,
        cmp_pairs=cmp_pairs,
        conv_checks=conv_checks,
        str_checks=str_checks,
        le_bytes_checks=le_bytes_checks,
    )


def gen_abi_case(rng: random.Random) -> AbiCase:
    n_items = rng.randint(4, 7)
    notes = ["", "a", "hi", "roc-simd-128", "0123456789abcdef0123456789"]
    items = [
        AbiItem(
            tag=rng.randint(0, 255),
            v_u8=rand_simd_bits(rng, "U8x16"),
            v_i32=rand_simd_bits(rng, "I32x4"),
            big_u=rand_int128(rng, False),
            big_i=rand_int128(rng, True),
            flt32=rand_float_bits(rng, 32),
            flt64=rand_float_bits(rng, 64),
            note=rng.choice(notes),
        )
        for _ in range(n_items)
    ]
    return AbiCase(
        items=items,
        cap_vec=rand_simd_bits(rng, "U8x16"),
        cap_big=rand_int128(rng, False),
        cap_f64=rand_float_bits(rng, 64),
        cap_tag=rng.randint(0, 255),
        cap_note=rng.choice(notes),
        shift_amt=rng.choice([0, 1, 7, 15, 31, 32, 33]),
        use_box=rng.random() < 0.65,
        use_tag_union=rng.random() < 0.5,
    )


def generate(seed: int, suite: str = "all", cases: int = 8) -> Prog:
    rng = random.Random(seed)
    prog = Prog()

    if suite in ("all", "simd"):
        for i in range(4):
            k = rng.choice(SIMD_KINDS)
            prog.static_simds.append(StaticSimd(f"sv{i}", k, rand_simd_bits(rng, k)))
    if suite in ("all", "float"):
        for i in range(4):
            w = 32 if i % 2 == 0 else 64
            prog.static_floats.append(StaticFloat(f"sf{i}", w, rand_float_bits(rng, w)))
    if suite in ("all", "int128"):
        for i in range(4):
            sg = (i % 2 == 1)
            prog.static_int128s.append(StaticInt128(f"si{i}", sg, rand_int128(rng, sg)))

    if suite == "all":
        kinds = ["simd", "float", "int128", "abi"]
        for i in range(cases):
            k = kinds[i % 4] if i < 4 else rng.choice(kinds)
            if k == "simd":
                prog.simd_cases.append(gen_simd_case(rng, prog.static_simds))
            elif k == "float":
                prog.float_cases.append(gen_float_case(rng, prog.static_floats))
            elif k == "int128":
                prog.int128_cases.append(gen_int128_case(rng, prog.static_int128s))
            else:
                prog.abi_cases.append(gen_abi_case(rng))
    elif suite == "simd":
        for _ in range(cases):
            prog.simd_cases.append(gen_simd_case(rng, prog.static_simds))
    elif suite == "float":
        for _ in range(cases):
            prog.float_cases.append(gen_float_case(rng, prog.static_floats))
    elif suite == "int128":
        for _ in range(cases):
            prog.int128_cases.append(gen_int128_case(rng, prog.static_int128s))
    elif suite == "abi":
        for _ in range(cases):
            prog.abi_cases.append(gen_abi_case(rng))
    else:
        raise ValueError(f"unknown suite: {suite}")

    return prog


# --------------------------------------------------------------------------------------------- Roc Code Emitter

def roc_string(s: str) -> str:
    out = ['"']
    for ch in s:
        c = ord(ch)
        if ch in '"\\$' or c < 0x20 or c >= 0x7F:
            out.append(f"\\u({c:x})")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def roc_int_lit(ty: str, val: int) -> str:
    bits, signed = INT_SPECS[ty]
    lo, _ = ref.int_bounds(bits, signed)
    if signed and val == lo:
        return f"{ty}.lowest"
    if val < 0:
        return f"({val}.{ty})"
    return f"{val}.{ty}"


def roc_int_rt(ty: str, val: int) -> str:
    """Runtime-barriered integer literal using `z : U64` (always 0 at runtime)."""
    lit = roc_int_lit(ty, val)
    if ty == "U64":
        return f"U64.plus_wrap({lit}, z)"
    if ty == "U128":
        return f"U128.plus_wrap({lit}, U64.to_u128(z))"
    if ty == "I128":
        return f"I128.plus_wrap({lit}, U64.to_i128(z))"
    if ty == "U32":
        return f"U32.plus_wrap({lit}, U64.to_u32_wrap(z))"
    if ty == "I32":
        return f"I32.plus_wrap({lit}, U64.to_i32_wrap(z))"
    if ty == "U16":
        return f"U16.plus_wrap({lit}, U64.to_u16_wrap(z))"
    if ty == "I16":
        return f"I16.plus_wrap({lit}, U64.to_i16_wrap(z))"
    if ty == "U8":
        return f"U8.plus_wrap({lit}, U64.to_u8_wrap(z))"
    if ty == "I8":
        return f"I8.plus_wrap({lit}, U64.to_i8_wrap(z))"
    if ty == "I64":
        return f"I64.plus_wrap({lit}, U64.to_i64_wrap(z))"
    raise ValueError(ty)


def _simd_bitcast_method(dst_kind: str) -> str:
    return f"to_{dst_kind.lower()}_bits"


def _simd_widen_method(dst_kind: str, hi: bool) -> str:
    return f"to_{dst_kind.lower()}_{'hi' if hi else 'lo'}"


def _simd_pairwise_method(dst_kind: str) -> str:
    return f"pairwise_plus_to_{dst_kind.lower()}"


def _simd_narrow_method(dst_kind: str, sat: bool) -> str:
    return f"narrow_to_{dst_kind.lower()}_{'saturated' if sat else 'wrap'}"


def _emit_simd_step(st: SimdStep, var_kinds: dict[str, str]) -> str:
    v, k, op, args = st.out_var, st.kind, st.op, st.args
    _, _, _, elem_ty = SIMD_SPECS[k]
    if op == "static":
        return f"\t{v} = {args[0]}"
    if op == "default":
        return f"\t{v} = {k}.default()"
    if op == "splat":
        return f"\t{v} = {k}.splat({roc_int_rt(elem_ty, args[0])})"
    if op == "from_u128_bits":
        return f"\t{v} = {k}.from_u128_bits({roc_int_rt('U128', args[0])})"
    if op == "from_list":
        els = ", ".join(roc_int_rt(elem_ty, x) for x in args[0])
        return f"\t{v} = match {k}.from_list([{els}]) {{ Ok(x) => x, Err(WrongLength) => {k}.default() }}"
    if op == "bitcast":
        src_k = var_kinds[args[0]]
        return f"\t{v} = {src_k}.{_simd_bitcast_method(k)}({args[0]})"
    if op in ("negate_wrap", "abs_wrap", "bitwise_not", "reverse_lanes"):
        return f"\t{v} = {k}.{op}({args[0]})"
    if op in ("widen_lo", "widen_hi"):
        src_k = var_kinds[args[0]]
        return f"\t{v} = {src_k}.{_simd_widen_method(k, op == 'widen_hi')}({args[0]})"
    if op == "pairwise_plus":
        src_k = var_kinds[args[0]]
        return f"\t{v} = {src_k}.{_simd_pairwise_method(k)}({args[0]})"
    if op in ("shl_wrap", "shr_wrap", "shr_zf_wrap", "shift_right_rounded_by"):
        c_expr = roc_int_rt("U8", args[1]) if args[2] else roc_int_lit("U8", args[1])
        return f"\t{v} = {k}.{op}({args[0]}, {c_expr})"
    if op == "broadcast_lane":
        return f"\t{v} = {k}.broadcast_lane({args[0]}, {args[1]}.U64)"
    if op == "with_lane":
        return f"\t{v} = {k}.with_lane({args[0]}, {args[1]}.U64, {roc_int_rt(elem_ty, args[2])})"
    if op == "bit_select":
        return f"\t{v} = {k}.bit_select({args[0]}, {args[1]}, {args[2]})"
    if op == "concat_shift_bytes":
        c_expr = roc_int_rt("U8", args[2]) if args[3] else roc_int_lit("U8", args[2])
        return f"\t{v} = U8x16.concat_shift_bytes({args[0]}, {args[1]}, {c_expr})"
    if op in ("times_wide_lo", "times_wide_hi"):
        src_k = var_kinds[args[0]]
        return f"\t{v} = {src_k}.{op}({args[0]}, {args[1]})"
    if op in ("narrow_wrap", "narrow_sat"):
        src_k = var_kinds[args[0]]
        return f"\t{v} = {src_k}.{_simd_narrow_method(k, op == 'narrow_sat')}({args[0]}, {args[1]})"
    if op in ("dot_pairs_saturated", "dot_pairs", "sums_of_abs_diffs"):
        src_k = var_kinds[args[0]]
        return f"\t{v} = {src_k}.{op}({args[0]}, {args[1]})"
    # Same-kind binary op
    return f"\t{v} = {k}.{op}({args[0]}, {args[1]})"


def _emit_float_step(st: FloatStep, runtime: bool) -> str:
    v, w, op, args = st.out_var, st.width, st.op, st.args
    mod = "F32" if w == 32 else "F64"
    bits_ty = "U32" if w == 32 else "U64"
    if op == "static":
        return f"\t{v} = {args[0]}"
    if op == "from_bits":
        bexpr = roc_int_rt(bits_ty, args[0]) if runtime else roc_int_lit(bits_ty, args[0])
        return f"\t{v} = {mod}.from_bits({bexpr})"
    if op == "const_special":
        return f"\t{v} = {mod}.{args[0]}"
    if op == "plus":
        return f"\t{v} = {args[0]} + {args[1]}"
    if op == "minus":
        return f"\t{v} = {args[0]} - {args[1]}"
    if op == "times":
        return f"\t{v} = {args[0]} * {args[1]}"
    if op == "div_by":
        return f"\t{v} = {args[0]} / {args[1]}"
    if op in ("div_trunc_by", "div_floor_by", "rem_by", "abs_diff", "min", "max"):
        return f"\t{v} = {mod}.{op}({args[0]}, {args[1]})"
    if op in ("negate", "abs"):
        return f"\t{v} = {mod}.{op}({args[0]})"
    if op == "sqrt_or":
        neg_zero = f"{mod}.negate(0.0.{mod})"
        return f"\t{v} = match {mod}.sqrt_try({args[0]}) {{ Ok(x) => x, Err(SqrtOfNegative) => {neg_zero} }}"
    if op == "sqrt_safe":
        return f"\t{v} = {mod}.sqrt({mod}.abs({args[0]}))"
    if op == "to_f64":
        return f"\t{v} = F32.to_f64({args[0]})"
    if op == "to_f32_wrap":
        return f"\t{v} = F64.to_f32_wrap({args[0]})"
    if op == "to_f32_try_or":
        return f"\t{v} = match F64.to_f32_try({args[0]}) {{ Ok(x) => x, Err(OutOfRange) => F32.nan }}"
    raise ValueError(f"unknown float op: {op}")


def _emit_int128_step(st: Int128Step, var_signed: dict[str, bool]) -> str:
    v, sg, op, args = st.out_var, st.signed, st.op, st.args
    mod = "I128" if sg else "U128"
    if op == "static":
        return f"\t{v} = {args[0]}"
    if op == "const":
        return f"\t{v} = {roc_int_rt(mod, args[0])}"
    if op in ("shl_wrap", "shr_wrap", "shr_zf_wrap"):
        c_expr = roc_int_rt("U8", args[1]) if args[2] else roc_int_lit("U8", args[1])
        return f"\t{v} = {mod}.{op}({args[0]}, {c_expr})"
    if op in ("bitwise_not", "negate", "abs"):
        return f"\t{v} = {mod}.{op}({args[0]})"
    if op == "to_u128_wrap":
        return f"\t{v} = I128.to_u128_wrap({args[0]})"
    if op == "to_i128_wrap":
        return f"\t{v} = U128.to_i128_wrap({args[0]})"
    if op == "abs_diff":
        src_mod = "I128" if var_signed[args[0]] else "U128"
        return f"\t{v} = {src_mod}.abs_diff({args[0]}, {args[1]})"
    return f"\t{v} = {mod}.{op}({args[0]}, {args[1]})"


def emit_app(prog: Prog) -> str:
    lines: list[str] = [
        "# Generated by simd-float-contract",
        "",
        "fmt_bool : Bool -> Str",
        'fmt_bool = |b| if b "T" else "F"',
        "",
        "fmt_ord : [Before, Same, After] -> Str",
        'fmt_ord = |o| match o { Before => "B", Same => "S", After => "A" }',
        "",
        "fmt_f32_bits : F32 -> Str",
        "fmt_f32_bits = |x| U32.to_str(F32.to_bits(x))",
        "",
        "fmt_f64_bits : F64 -> Str",
        "fmt_f64_bits = |x| U64.to_str(F64.to_bits(x))",
        "",
        "fmt_u8s : List(U8) -> Str",
        'fmt_u8s = |xs| Str.join_with(List.map(xs, U8.to_str), ",")',
        "",
        "fmt_i8s : List(I8) -> Str",
        'fmt_i8s = |xs| Str.join_with(List.map(xs, I8.to_str), ",")',
        "",
        "fmt_u16s : List(U16) -> Str",
        'fmt_u16s = |xs| Str.join_with(List.map(xs, U16.to_str), ",")',
        "",
        "fmt_i16s : List(I16) -> Str",
        'fmt_i16s = |xs| Str.join_with(List.map(xs, I16.to_str), ",")',
        "",
        "fmt_u32s : List(U32) -> Str",
        'fmt_u32s = |xs| Str.join_with(List.map(xs, U32.to_str), ",")',
        "",
        "fmt_i32s : List(I32) -> Str",
        'fmt_i32s = |xs| Str.join_with(List.map(xs, I32.to_str), ",")',
        "",
        "fmt_u64s : List(U64) -> Str",
        'fmt_u64s = |xs| Str.join_with(List.map(xs, U64.to_str), ",")',
        "",
        "fmt_i64s : List(I64) -> Str",
        'fmt_i64s = |xs| Str.join_with(List.map(xs, I64.to_str), ",")',
        "",
        "rt_str : Str, U64 -> Str",
        'rt_str = |s, z| if z == 0 s else ""',
        "",
    ]

    if prog.abi_cases:
        lines += [
            "apply_twice : (a -> a), a -> a",
            "apply_twice = |f, x| f(f(x))",
            "",
            "AbiRec : { tag : U8, v_u8 : U8x16, v_i32 : I32x4, big_u : U128, big_i : I128, flt32 : F32, flt64 : F64, note : Str }",
            "",
        ]

    # Top-level static constants
    for sd in prog.static_simds:
        lines.append(f"{sd.name} : {sd.kind}")
        lines.append(f"{sd.name} = {sd.kind}.from_u128_bits({roc_int_lit('U128', sd.bits)})")
        lines.append("")

    for sf in prog.static_floats:
        mod = "F32" if sf.width == 32 else "F64"
        bty = "U32" if sf.width == 32 else "U64"
        lines.append(f"{sf.name} : {mod}")
        lines.append(f"{sf.name} = {mod}.from_bits({roc_int_lit(bty, sf.bits)})")
        lines.append("")

    for si in prog.static_int128s:
        mod = "I128" if si.signed else "U128"
        lines.append(f"{si.name} : {mod}")
        lines.append(f"{si.name} = {roc_int_lit(mod, si.val)}")
        lines.append("")

    # Top-level CTFE constant blocks for float cases with ctfe_check=True
    for i, c in enumerate(prog.float_cases):
        if c.ctfe_check and c.watch_vars:
            lines.append(f"ctfe_flt_{i} : Str")
            lines.append(f"ctfe_flt_{i} = {{")
            for st in c.steps:
                lines.append(_emit_float_step(st, runtime=False))
            w_strs = []
            for w in c.watch_vars:
                ww = next(st.width for st in c.steps if st.out_var == w)
                fn = "fmt_f32_bits" if ww == 32 else "fmt_f64_bits"
                w_strs.append(f"{fn}({w})")
            lines.append(f'\tStr.join_with([{", ".join(w_strs)}], ",")')
            lines.append("}")
            lines.append("")

    # Emit SIMD cases
    for i, c in enumerate(prog.simd_cases):
        body: list[str] = []
        var_kinds: dict[str, str] = {s.name: s.kind for s in prog.static_simds}
        for st in c.steps:
            body.append(_emit_simd_step(st, var_kinds))
            var_kinds[st.out_var] = st.kind

        parts: list[str] = [f'"simd{i}"']
        observed = list(c.watch_vars) + [s for s in c.static_refs if s not in c.watch_vars]
        for w in observed:
            k = var_kinds[w]
            _, _, _, elem_ty = SIMD_SPECS[k]
            fmt_list_fn = f"fmt_{elem_ty.lower()}s"
            bm_ty = "U16" if k in ("U8x16", "I8x16") else "U8"
            sum_method = "sum_lanes_wrap" if k in ("U64x2", "I64x2") else "sum_lanes"
            sum_ty = {
                "U8x16": "U32", "I8x16": "I32",
                "U16x8": "U32", "I16x8": "I32",
                "U32x4": "U64", "I32x4": "I64",
                "U64x2": "U64", "I64x2": "I64",
            }[k]
            ov = f"obs_{w}"
            body.append(
                f'\t{ov} = Str.join_with(["{w}=b:", U128.to_str({k}.to_u128_bits({w})), '
                f'"/l:[", {fmt_list_fn}({k}.to_list({w})), "]/m:", {bm_ty}.to_str({k}.to_bitmask({w})), '
                f'"/a:", fmt_bool({k}.any_lanes_set({w})), fmt_bool({k}.all_lanes_set({w})), '
                f'"/s:", {sum_ty}.to_str({k}.{sum_method}({w}))], "")'
            )
            parts.append(ov)

        for pi, (w, lane_i) in enumerate(c.lane_probes):
            k = var_kinds[w]
            _, _, _, elem_ty = SIMD_SPECS[k]
            pv = f"gl_{pi}"
            body.append(f'\t{pv} = Str.concat("gl({w},{lane_i})=", {elem_ty}.to_str({k}.get_lane({w}, {lane_i}.U64)))')
            parts.append(pv)

        for ei, (w1, w2) in enumerate(c.eq_pairs):
            k = var_kinds[w1]
            ev = f"eq_{ei}"
            body.append(f'\t{ev} = Str.concat("eq({w1},{w2})=", fmt_bool({k}.is_eq({w1}, {w2})))')
            parts.append(ev)

        for mi, mc in enumerate(c.mem_checks):
            tag = mc[0]
            mv = f"mc_{mi}"
            if tag == "load_store":
                _, var_name, init_bytes, load_idx, store_idx, oob_idx = mc
                k = var_kinds[var_name]
                bs_lit = "[" + ", ".join(roc_int_rt("U8", b) for b in init_bytes) + "]"
                body.append(f"\t{mv} = {{")
                body.append(f"\t\tbuf = {bs_lit}")
                body.append(f'\t\tld_s = match {k}.load(buf, {load_idx}.U64 + z) {{ Ok(x) => Str.join_with(["Ok(", U128.to_str({k}.to_u128_bits(x)), ")"], ""), Err(OutOfBounds) => "Err" }}')
                body.append(f'\t\toob_s = match {k}.load(buf, {oob_idx}.U64 + z) {{ Ok(_) => "Ok", Err(OutOfBounds) => "Err" }}')
                body.append(f'\t\tst_s = match {k}.store({var_name}, buf, {store_idx}.U64 + z) {{ Ok(b2) => Str.join_with(["Ok(", fmt_u8s(b2), ")"], ""), Err(OutOfBounds) => "Err" }}')
                body.append(f"\t\tapp_buf = {k}.append_to({var_name}, buf)")
                body.append(
                    f'\t\tStr.join_with(["mem({var_name})=ld:", ld_s, "/oob:", oob_s, "/st:", st_s, "/app:", fmt_u8s(app_buf), "/orig:", fmt_u8s(buf)], "")'
                )
                body.append("\t}")
            elif tag == "from_list_err":
                _, err_k, bad_lanes = mc
                _, _, _, elem_ty = SIMD_SPECS[err_k]
                els = "[" + ", ".join(roc_int_rt(elem_ty, x) for x in bad_lanes) + "]"
                body.append(f'\t{mv} = Str.concat("fle({err_k})=", match {err_k}.from_list({els}) {{ Ok(_) => "Ok", Err(WrongLength) => "Err" }})')
            elif tag == "iter_list":
                _, init_bytes = mc
                if init_bytes:
                    bs_lit = "[" + ", ".join(roc_int_rt("U8", b) for b in init_bytes) + "]"
                else:
                    bs_lit = "List.with_capacity(z)"
                body.append(f"\t{mv} = {{")
                body.append(f"\t\tbuf : List(U8)")
                body.append(f"\t\tbuf = {bs_lit}")
                body.append(f"\t\tit = U8x16.iter_list(buf)")
                body.append(f"\t\tacc = Iter.fold(it.chunks, (0.U64, 0.U128), |(cnt, x), ch| (cnt + 1.U64, U128.bitwise_xor(x, U8x16.to_u128_bits(ch))))")
                body.append(f'\t\tStr.join_with(["iter=c:", U64.to_str(acc.0), "/x:", U128.to_str(acc.1), "/t:[", fmt_u8s(it.tail), "]"], "")')
                body.append("\t}")
            elif tag == "load_units":
                _, lu_k, units, u_idx = mc
                _, _, _, elem_ty = SIMD_SPECS[lu_k]
                us_lit = "[" + ", ".join(roc_int_rt(elem_ty, u) for u in units) + "]"
                body.append(
                    f'\t{mv} = Str.concat("lu({lu_k})=", match {lu_k}.load_units({us_lit}, {u_idx}.U64 + z) '
                    f'{{ Ok(x) => U128.to_str({lu_k}.to_u128_bits(x)), Err(OutOfBounds) => "Err" }})'
                )
            parts.append(mv)

        body.append(f'\tStr.join_with([{", ".join(parts)}], " ")')
        uses_z = any(" z)" in ln or "(z)" in ln or "+ z" in ln or ", z)" in ln for ln in body)
        param = "z" if uses_z else "_z"
        lines += [f"simd_case_{i} : U64 -> Str", f"simd_case_{i} = |{param}| {{"] + body + ["}", ""]

    # Emit Float cases
    for i, c in enumerate(prog.float_cases):
        body = []
        var_widths: dict[str, int] = {s.name: s.width for s in prog.static_floats}
        for st in c.steps:
            body.append(_emit_float_step(st, runtime=True))
            var_widths[st.out_var] = st.width

        parts = [f'"flt{i}"']
        observed = list(c.watch_vars) + [s for s in c.static_refs if s not in c.watch_vars]
        for v in observed:
            w = var_widths[v]
            mod = "F32" if w == 32 else "F64"
            fmt_b = "fmt_f32_bits" if w == 32 else "fmt_f64_bits"
            ov = f"obs_{v}"
            body.append(f"\t{ov} = {{")
            body.append(
                f'\t\tsq_s = match {mod}.sqrt_try({v}) {{ Ok(x) => Str.join_with(["Ok(", {fmt_b}(x), ")"], ""), Err(SqrtOfNegative) => "Err" }}'
            )
            body.append(
                f'\t\tStr.join_with(["{v}=b:", {fmt_b}({v}), "/f:", '
                f'fmt_bool({mod}.is_nan({v})), fmt_bool({mod}.is_infinite({v})), '
                f'fmt_bool({mod}.is_finite({v})), fmt_bool({mod}.is_zero({v})), '
                f'fmt_bool({mod}.is_negative({v})), fmt_bool({mod}.is_positive({v})), '
                f'"/sq:", sq_s], "")'
            )
            body.append("\t}")
            parts.append(ov)

        if c.ctfe_check and c.watch_vars:
            parts.append(f'Str.join_with(["ctfe=[", ctfe_flt_{i}, "]"], "")')

        for ci, (a, b) in enumerate(c.cmp_pairs):
            w = var_widths[a]
            mod = "F32" if w == 32 else "F64"
            cv = f"cmp_{ci}"
            body.append(
                f'\t{cv} = Str.join_with(["cmp({a},{b})=", '
                f'fmt_bool({mod}.is_float_eq({a}, {b})), '
                f'fmt_bool({a} < {b}), fmt_bool({a} <= {b}), '
                f'fmt_bool({a} > {b}), fmt_bool({a} >= {b})], "")'
            )
            parts.append(cv)

        for ai, (a, b, rel_b, abs_b) in enumerate(c.approx_checks):
            w = var_widths[a]
            mod = "F32" if w == 32 else "F64"
            bty = "U32" if w == 32 else "U64"
            av = f"apx_{ai}"
            body.append(
                f'\t{av} = Str.concat("apx({a},{b})=", fmt_bool({mod}.is_approx_eq({a}, {b}, '
                f'{{ rel: {mod}.from_bits({roc_int_rt(bty, rel_b)}), abs: {mod}.from_bits({roc_int_rt(bty, abs_b)}) }})))'
            )
            parts.append(av)

        for cvi, (v, mode, dst_ty) in enumerate(c.conv_checks):
            w = var_widths[v]
            mod = "F32" if w == 32 else "F64"
            cv = f"cv_{cvi}"
            if mode == "wrap":
                meth = f"to_{dst_ty.lower()}_wrap"
                body.append(f'\t{cv} = Str.concat("cv({v},wrap,{dst_ty})=", {dst_ty}.to_str({mod}.{meth}({v})))')
            elif mode == "try":
                meth = f"to_{dst_ty.lower()}_try"
                body.append(
                    f'\t{cv} = Str.concat("cv({v},try,{dst_ty})=", match {mod}.{meth}({v}) '
                    f'{{ Ok(x) => Str.join_with(["Ok(", {dst_ty}.to_str(x), ")"], ""), Err(OutOfRange) => "Err" }})'
                )
            elif mode in ("round", "floor", "ceiling"):
                meth = f"{mode}_to_{dst_ty.lower()}_try"
                body.append(
                    f'\t{cv} = Str.concat("cv({v},{mode},{dst_ty})=", match {mod}.{meth}({v}) '
                    f'{{ Ok(x) => Str.join_with(["Ok(", {dst_ty}.to_str(x), ")"], ""), Err(OutOfRange) => "Err" }})'
                )
            elif mode == "f64_to_f32_try":
                body.append(
                    f'\t{cv} = Str.concat("cv({v},f32try)=", match F64.to_f32_try({v}) '
                    f'{{ Ok(x) => Str.join_with(["Ok(", fmt_f32_bits(x), ")"], ""), Err(OutOfRange) => "Err" }})'
                )
            parts.append(cv)

        for si, (sw, s) in enumerate(c.str_checks):
            mod = "F32" if sw == 32 else "F64"
            fmt_b = "fmt_f32_bits" if sw == 32 else "fmt_f64_bits"
            sv = f"fs_{si}"
            label = f"fs({sw},{s!r})="
            body.append(
                f'\t{sv} = Str.concat({roc_string(label)}, match {mod}.from_str(rt_str({roc_string(s)}, z)) '
                f'{{ Ok(x) => Str.join_with(["Ok(", {fmt_b}(x), ")"], ""), Err(BadNumStr) => "Err" }})'
            )
            parts.append(sv)

        for ri, v in enumerate(c.str_roundtrip_vars):
            w = var_widths[v]
            mod = "F32" if w == 32 else "F64"
            fmt_b = "fmt_f32_bits" if w == 32 else "fmt_f64_bits"
            rv = f"rt_{ri}"
            body.append(
                f'\t{rv} = Str.concat("rt({v})=", match {mod}.from_str({mod}.to_str({v})) '
                f'{{ Ok(x) => Str.join_with(["Ok(", {fmt_b}(x), ")"], ""), Err(BadNumStr) => "Err" }})'
            )
            parts.append(rv)

        body.append(f'\tStr.join_with([{", ".join(parts)}], " ")')
        uses_z = any(" z)" in ln or "(z)" in ln or "+ z" in ln or ", z)" in ln for ln in body)
        param = "z" if uses_z else "_z"
        lines += [f"float_case_{i} : U64 -> Str", f"float_case_{i} = |{param}| {{"] + body + ["}", ""]

    # Emit Int128 cases
    for i, c in enumerate(prog.int128_cases):
        body = []
        var_signed: dict[str, bool] = {s.name: s.signed for s in prog.static_int128s}
        for st in c.steps:
            body.append(_emit_int128_step(st, var_signed))
            var_signed[st.out_var] = st.signed

        parts = [f'"i128_{i}"']
        observed = list(c.watch_vars) + [s for s in c.static_refs if s not in c.watch_vars]
        for v in observed:
            sg = var_signed[v]
            mod = "I128" if sg else "U128"
            ov = f"obs_{v}"
            extra_fl = f', fmt_bool({mod}.is_negative({v})), fmt_bool({mod}.is_positive({v}))' if sg else ""
            body.append(
                f'\t{ov} = Str.join_with(["{v}=", {mod}.to_str({v}), "/b:", '
                f'U8.to_str({mod}.count_leading_zero_bits({v})), ",", '
                f'U8.to_str({mod}.count_trailing_zero_bits({v})), ",", '
                f'U8.to_str({mod}.count_one_bits({v})), "/f:", '
                f'fmt_bool({mod}.is_zero({v})), fmt_bool({mod}.is_even({v})), fmt_bool({mod}.is_odd({v})){extra_fl}], "")'
            )
            parts.append(ov)

        for ti, (op, av, bv, extra) in enumerate(c.try_checks):
            sg = var_signed[av]
            mod = "I128" if sg else "U128"
            tv = f"tr_{ti}"
            if op in ("plus_try", "minus_try", "times_try"):
                ov_m = op.replace("_try", "_overflows")
                body.append(
                    f'\t{tv} = Str.join_with(["t({op},{av},{bv})=", '
                    f'match {mod}.{op}({av}, {bv}) {{ Ok(x) => Str.join_with(["Ok(", {mod}.to_str(x), ")"], ""), Err(Overflow) => "Err" }}, '
                    f'"/", fmt_bool({mod}.{ov_m}({av}, {bv}))], "")'
                )
            elif op in ("div_try", "div_ceil_try"):
                if sg:
                    body.append(
                        f'\t{tv} = Str.concat("t({op},{av},{bv})=", match I128.{op}({av}, {bv}) '
                        f'{{ Ok(x) => Str.join_with(["Ok(", I128.to_str(x), ")"], ""), Err(DivByZero) => "DivByZero", Err(Overflow) => "Overflow" }})'
                    )
                else:
                    body.append(
                        f'\t{tv} = Str.concat("t({op},{av},{bv})=", match U128.{op}({av}, {bv}) '
                        f'{{ Ok(x) => Str.join_with(["Ok(", U128.to_str(x), ")"], ""), Err(DivByZero) => "DivByZero" }})'
                    )
            elif op == "pow_try":
                exp_e = roc_int_rt(mod, extra)
                if sg:
                    body.append(
                        f'\t{tv} = Str.concat("t({op},{av},{extra})=", match I128.pow_try({av}, {exp_e}) '
                        f'{{ Ok(x) => Str.join_with(["Ok(", I128.to_str(x), ")"], ""), Err(Overflow) => "Overflow", Err(Underflow) => "Underflow" }})'
                    )
                else:
                    body.append(
                        f'\t{tv} = Str.concat("t({op},{av},{extra})=", match U128.pow_try({av}, {exp_e}) '
                        f'{{ Ok(x) => Str.join_with(["Ok(", U128.to_str(x), ")"], ""), Err(Overflow) => "Overflow" }})'
                    )
            elif op == "is_multiple_of":
                body.append(f'\t{tv} = Str.concat("m({av},{bv})=", fmt_bool({mod}.is_multiple_of({av}, {bv})))')
            parts.append(tv)

        for ci, (a, b) in enumerate(c.cmp_pairs):
            mod = "I128" if var_signed[a] else "U128"
            cv = f"cmp_{ci}"
            body.append(
                f'\t{cv} = Str.join_with(["cmp({a},{b})=", '
                f'fmt_bool({a} == {b}), fmt_bool({a} < {b}), fmt_bool({a} <= {b}), '
                f'fmt_bool({a} > {b}), fmt_bool({a} >= {b}), '
                f'fmt_ord({mod}.order_relative_to({a}, {b}))], "")'
            )
            parts.append(cv)

        for cvi, (v, meth) in enumerate(c.conv_checks):
            mod = "I128" if var_signed[v] else "U128"
            cv = f"cv_{cvi}"
            if meth == "to_f32":
                body.append(f'\t{cv} = Str.concat("cv({v},f32)=", fmt_f32_bits({mod}.to_f32({v})))')
            elif meth == "to_f64":
                body.append(f'\t{cv} = Str.concat("cv({v},f64)=", fmt_f64_bits({mod}.to_f64({v})))')
            elif meth.endswith("_wrap"):
                dst = meth[3:-5].upper()
                body.append(f'\t{cv} = Str.concat("cv({v},{meth})=", {dst}.to_str({mod}.{meth}({v})))')
            elif meth.endswith("_try"):
                dst = meth[3:-4].upper()
                body.append(
                    f'\t{cv} = Str.concat("cv({v},{meth})=", match {mod}.{meth}({v}) '
                    f'{{ Ok(x) => Str.join_with(["Ok(", {dst}.to_str(x), ")"], ""), Err(OutOfRange) => "Err" }})'
                )
            parts.append(cv)

        for si, (sg_s, s) in enumerate(c.str_checks):
            mod = "I128" if sg_s else "U128"
            sv = f"fs_{si}"
            label = f"fs({'I' if sg_s else 'U'},{s!r})="
            body.append(
                f'\t{sv} = Str.concat({roc_string(label)}, match {mod}.from_str(rt_str({roc_string(s)}, z)) '
                f'{{ Ok(x) => Str.join_with(["Ok(", {mod}.to_str(x), ")"], ""), Err(BadNumStr) => "Err" }})'
            )
            parts.append(sv)

        for li, (sg_b, bs, off) in enumerate(c.le_bytes_checks):
            mod = "I128" if sg_b else "U128"
            sg_ch = "I" if sg_b else "U"
            lv = f"le_{li}"
            bs_lit = "[" + ", ".join(roc_int_rt("U8", b) for b in bs) + "]"
            body.append(
                f'\t{lv} = Str.concat("le({sg_ch},{off})=", match {mod}.from_le_bytes({bs_lit}, {off}.U64 + z) '
                f'{{ Ok(x) => Str.join_with(["Ok(", {mod}.to_str(x), ")"], ""), Err(OutOfBounds) => "Err" }})'
            )
            parts.append(lv)

        body.append(f'\tStr.join_with([{", ".join(parts)}], " ")')
        uses_z = any(" z)" in ln or "(z)" in ln or "+ z" in ln or ", z)" in ln for ln in body)
        param = "z" if uses_z else "_z"
        lines += [f"int128_case_{i} : U64 -> Str", f"int128_case_{i} = |{param}| {{"] + body + ["}", ""]

    # Emit ABI cases
    for i, c in enumerate(prog.abi_cases):
        body = []
        body.append(f"\tcap_vec = U8x16.from_u128_bits({roc_int_rt('U128', c.cap_vec)})")
        body.append(f"\tcap_big = {roc_int_rt('U128', c.cap_big)}")
        body.append(f"\tcap_f64 = F64.from_bits({roc_int_rt('U64', c.cap_f64)})")
        body.append(f"\tcap_tag = {roc_int_rt('U8', c.cap_tag)}")
        body.append(f"\tcap_note = rt_str({roc_string(c.cap_note)}, z)")
        body.append(f"\tshift_amt = {roc_int_rt('U8', c.shift_amt)}")
        body.append("\tstep_fn : AbiRec -> AbiRec")
        body.append("\tstep_fn = |it| {")
        body.append("\t\tv1 = U8x16.plus_wrap(it.v_u8, cap_vec)")
        body.append("\t\tv2 = U8x16.bitwise_xor(v1, U8x16.splat(U8.plus_wrap(it.tag, cap_tag)))")
        body.append("\t\ti1 = I32x4.shl_wrap(it.v_i32, shift_amt)")
        body.append("\t\ti2 = I32x4.plus_wrap(i1, I32x4.splat(U8.to_i32(it.tag)))")
        body.append("\t\tnu = U128.plus_wrap(it.big_u, cap_big)")
        body.append("\t\tni = I128.minus_wrap(it.big_i, U128.to_i128_wrap(cap_big))")
        body.append("\t\tnf32 = it.flt32 + F64.to_f32_wrap(cap_f64)")
        body.append("\t\tnf64 = it.flt64 + cap_f64")
        body.append("\t\tnt = U8.plus_wrap(U8.plus_wrap(it.tag, cap_tag), U64.to_u8_wrap(Str.count_utf8_bytes(cap_note)))")
        body.append("\t\t{ tag: nt, v_u8: v2, v_i32: i2, big_u: nu, big_i: ni, flt32: nf32, flt64: nf64, note: it.note }")
        body.append("\t}")

        item_exprs = []
        for it in c.items:
            item_exprs.append(
                "{ "
                f"tag: {roc_int_rt('U8', it.tag)}, "
                f"v_u8: U8x16.from_u128_bits({roc_int_rt('U128', it.v_u8)}), "
                f"v_i32: I32x4.from_u128_bits({roc_int_rt('U128', it.v_i32)}), "
                f"big_u: {roc_int_rt('U128', it.big_u)}, "
                f"big_i: {roc_int_rt('I128', it.big_i)}, "
                f"flt32: F32.from_bits({roc_int_rt('U32', it.flt32)}), "
                f"flt64: F64.from_bits({roc_int_rt('U64', it.flt64)}), "
                f"note: rt_str({roc_string(it.note)}, z)"
                " }"
            )
        body.append(f"\titems : List(AbiRec)")
        body.append(f"\titems = [{', '.join(item_exprs)}]")
        if c.use_box:
            body.append("\tmapped = List.map(items, |it| Box.unbox(apply_twice(|bx| Box.box(step_fn(Box.unbox(bx))), Box.box(it))))")
        else:
            body.append("\tmapped = List.map(items, |it| apply_twice(step_fn, it))")

        body.append("\tvar $acc_u8 = U8x16.splat(0.U8)")
        body.append("\tvar $acc_i32 = I32x4.splat(0.I32)")
        body.append("\tvar $acc_u128 = 0.U128")
        body.append("\tvar $acc_i128 = 0.I128")
        body.append("\tvar $acc_f32 = F32.from_bits(0.U32)")
        body.append("\tvar $acc_f64 = F64.from_bits(0.U64)")
        body.append("\tvar $acc_tag = 0.U8")
        body.append("\tvar $acc_len = 0.U64")
        body.append("\tvar $idx = 0.U64")
        body.append("\tfor it in mapped {")
        if c.use_tag_union:
            body.append("\t\tentry = match U64.rem_by($idx, 3.U64) {")
            body.append("\t\t\t0 => KindA(it.v_u8, it.big_u)")
            body.append("\t\t\t1 => KindB(it.v_i32, it.big_i)")
            body.append("\t\t\t_ => KindC(it.flt32, it.flt64)")
            body.append("\t\t}")
            body.append("\t\tmatch entry {")
            body.append("\t\t\tKindA(vu, bu) => {")
            body.append("\t\t\t\t$acc_u8 = U8x16.bitwise_xor($acc_u8, vu)")
            body.append("\t\t\t\t$acc_u128 = U128.plus_wrap($acc_u128, bu)")
            body.append("\t\t\t}")
            body.append("\t\t\tKindB(vi, bi) => {")
            body.append("\t\t\t\t$acc_i32 = I32x4.plus_wrap($acc_i32, vi)")
            body.append("\t\t\t\t$acc_i128 = I128.plus_wrap($acc_i128, bi)")
            body.append("\t\t\t}")
            body.append("\t\t\tKindC(f32v, f64v) => {")
            body.append("\t\t\t\t$acc_f32 = $acc_f32 + f32v")
            body.append("\t\t\t\t$acc_f64 = $acc_f64 + f64v")
            body.append("\t\t\t}")
            body.append("\t\t}")
        else:
            body.append("\t\t$acc_u8 = U8x16.bitwise_xor($acc_u8, it.v_u8)")
            body.append("\t\t$acc_i32 = I32x4.plus_wrap($acc_i32, it.v_i32)")
            body.append("\t\t$acc_u128 = U128.plus_wrap($acc_u128, it.big_u)")
            body.append("\t\t$acc_i128 = I128.plus_wrap($acc_i128, it.big_i)")
            body.append("\t\t$acc_f32 = $acc_f32 + it.flt32")
            body.append("\t\t$acc_f64 = $acc_f64 + it.flt64")
        body.append("\t\t$acc_tag = U8.plus_wrap($acc_tag, it.tag)")
        body.append("\t\t$acc_len = $acc_len + Str.count_utf8_bytes(it.note)")
        body.append("\t\t$idx = $idx + 1.U64")
        body.append("\t}")
        body.append(
            f'\tStr.join_with(["abi{i} u8:", U128.to_str(U8x16.to_u128_bits($acc_u8)), '
            f'" i32:", U128.to_str(I32x4.to_u128_bits($acc_i32)), '
            f'" u128:", U128.to_str($acc_u128), '
            f'" i128:", I128.to_str($acc_i128), '
            f'" f32:", fmt_f32_bits($acc_f32), '
            f'" f64:", fmt_f64_bits($acc_f64), '
            f'" tag:", U8.to_str($acc_tag), '
            f'" len:", U64.to_str($acc_len)], "")'
        )
        lines += [f"abi_case_{i} : U64 -> Str", f"abi_case_{i} = |z| {{"] + body + ["}", ""]

    calls = (
        [f"simd_case_{i}(z)" for i in range(len(prog.simd_cases))]
        + [f"float_case_{i}(z)" for i in range(len(prog.float_cases))]
        + [f"int128_case_{i}(z)" for i in range(len(prog.int128_cases))]
        + [f"abi_case_{i}(z)" for i in range(len(prog.abi_cases))]
    )
    lines += [
        "main! = |args| {",
        "\tz : U64",
        "\tz = args.len() * 0.U64",
        f'\techo!(Str.join_with([{", ".join(calls)}], "\\n"))',
        "\tOk({})",
        "}",
    ]
    return "\n".join(lines) + "\n"
