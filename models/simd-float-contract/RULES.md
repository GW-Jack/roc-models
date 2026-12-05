# Rules

Each rule is a black-box judgment checked by `simd-float-contract` on every generated DAG program and fixture, mapped to `design.md` and the compiler/builtin implementation in the `roc` repository. Paths are relative to the `roc` repository root; `design.md` sections are named rather than numbered.

Every program is checked with `roc check --no-cache` and executed across five compiler configurations:
`run-interp` (`--opt=interpreter --specialize=no`), `dev` (`--opt=dev --specialize=no`), `dev-spec` (`--opt=dev --specialize=yes`), `speed` (`--opt=speed --specialize=yes`), and `speed-boxy` (`--opt=speed --specialize=no`).

## SIMD-LANE-EXACT: exact lane-by-lane 128-bit integer SIMD semantics

Every operation across all eight 128-bit integer vector types (`U8x16`, `I8x16`, `U16x8`, `I16x8`, `U32x4`, `I32x4`, `U64x2`, `I64x2`) — construction (`default`, `splat`, `from_list`, `from_u128_bits`, `load`, `load_units`), wrapping and saturating arithmetic (`plus_wrap`, `minus_wrap`, `plus_saturated`, `minus_saturated`, `negate_wrap`, `abs_wrap`, `min`, `max`, `abs_diff`, `avg_rounded`, `times_wrap`, `times_high`, `times_fixed_q15_saturated`, `times_wide_lo`/`hi`, `dot_pairs_saturated`, `dot_pairs`, `sums_of_abs_diffs`, `carryless_times_lo`/`hi`), bitwise and branchless select (`bitwise_and`/`or`/`xor`/`not`, `bit_select`), comparisons and masks (`eq_lanes`, `gt_lanes`, `lt_lanes`, `gte_lanes`, `lte_lanes`, `to_bitmask`, `any_lanes_set`, `all_lanes_set`), shifts (`shl_wrap`, `shr_wrap`, `shr_zf_wrap` modulo lane width, `shift_right_rounded_by`), shuffles (`get_lane`, `with_lane`, `broadcast_lane`, `interleave_lo`/`hi`, `even_lanes`/`odd_lanes`, `reverse_lanes`, `concat_shift_bytes`, `table_lookup`), cross-type bitcasts/widenings/narrowings/pairwise sums, reductions (`sum_lanes`, `sum_lanes_wrap`), and memory/list operations (`store`, `append_to`, `iter_list`) — must produce the exact 128-bit little-endian lane result modeled by `ref_eval.py`.

- `src/build/roc/Builtin.roc`: `U8x16`, `I8x16`, `U16x8`, `I16x8`, `U32x4`, `I32x4`, `U64x2`, `I64x2`.
- `src/builtins/simd.zig`: lane-wise semantic reference and vector lowerings.

## FLOAT-IEEE754-BITS: bit-exact IEEE-754 binary32 (`F32`) and binary64 (`F64`) semantics

Every `F32` and `F64` expression — arithmetic (`+`, `-`, `*`, `/`, `div_trunc_by`, `div_floor_by`, `rem_by`, `abs_diff`, `negate`, `abs`, `min`, `max`, `sqrt`, `sqrt_try`), predicates (`is_nan`, `is_infinite`, `is_finite`, `is_zero`, `is_negative`, `is_positive`), comparisons (`is_float_eq`, `<`, `<=`, `>`, `>=`, `is_approx_eq`), float-width conversions (`F32.to_f64`, `F64.to_f32_wrap`, `F64.to_f32_try`), float-to-integer conversions (`to_*_wrap`, `to_*_try`, `round_to_*_try`, `floor_to_*_try`, `ceiling_to_*_try`), and string parsing/round-trips (`from_str`, `to_str` -> `from_str`) — must match `ref_eval.py` by exact IEEE-754 bit pattern via `to_bits` (distinguishing `-0.0` from `+0.0`, preserving subnormals, exact ULP rounding, signed infinities, and canonical quiet-NaN collapse to `2143289344` for `F32` and `9221120237041090560` for `F64`).

- `src/build/roc/Builtin.roc`: `F32`, `F64`, `f32_round_to_whole`, `f64_round_to_whole`.
- `src/builtins/numeric_conversions.zig`, `src/builtins/float_bits.zig`.

## FLOAT-CTFE-PARITY: compile-time evaluation matches runtime bit-for-bit

Top-level compile-time constant `F32` and `F64` expression DAGs (evaluated via CTFE) and top-level static SIMD / 128-bit constants must agree bit-for-bit with runtime-barriered evaluation of the exact same DAG across all five configurations.

- `design.md` "CTFE" and "Checked Modules".

## INT128-EXACT: exact 128-bit integer (`U128`, `I128`) arithmetic, shifts, and conversions

Every `U128` and `I128` operation — wrapping/saturating/checked/try/overflow arithmetic (`plus_*`, `minus_*`, `times_*`, `pow_try`), division and remainders (`div_try`, `div_ceil_by`, `div_ceil_try`, `div_floor_by`, `div_trunc_by`, `rem_by`, `mod_by`), shifts modulo 128 (`shl_wrap`, `shr_wrap`, `shr_zf_wrap`), bitwise ops, bit counts (`count_leading_zero_bits`, `count_trailing_zero_bits`, `count_one_bits`), `abs_diff`, `negate`, `abs`, `min`, `max`, comparisons and `order_relative_to`, `from_le_bytes`, integer narrowing/widening (`to_*_wrap`, `to_*_try`), exact single-rounding integer-to-float conversions (`to_f32`, `to_f64`, including `U128.highest` rounding to `+Inf` in `F32`), and `to_str`/`from_str` — must match arbitrary-precision Python integer arithmetic in `ref_eval.py`.

- `src/build/roc/Builtin.roc`: `U128`, `I128`.
- `src/builtins/numeric_conversions.zig`, `src/builtins/compiler_rt_128.zig`.

## ABI-ALIGN-BOXY: 16-byte alignment, register spilling, and dynamic Boxy boxing

Records, tag unions, `List(...)`, `Box(...)`, `for` loops, `List.map`, and polymorphic higher-order closures (`apply_twice : (a -> a), a -> a`) carrying 16-byte SIMD vectors (`U8x16`, `I32x4`), 128-bit integers (`U128`, `I128`), floats (`F32`, `F64`), misaligned `U8` prefixes, and refcounted `Str` payloads must pass, capture, spill, box, and unbox without alignment faults, register clobbering, or RC corruption under both specialized (`--specialize=yes`) and Boxy dynamic (`--specialize=no`) compilation.

- `design.md` "Dynamic Values In LIR", "Specialization", and "Backend ABI".

## BACKEND-AGREE and NOPANIC

Every configuration (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`) must agree with `ref_eval.py` and with every other configuration, with zero compiler panics, zero invariant failures, and zero runtime crashes/UB.

- `design.md` "Every Rejection Is Explicit Recovery".
