# Simd-float-contract model

A pure black-box property-based differential formal model checking Roc's 128-bit integer SIMD vector types (`U8x16`, `I8x16`, `U16x8`, `I16x8`, `U32x4`, `I32x4`, `U64x2`, `I64x2`), IEEE-754 floating-point numbers (`F32`, `F64`), and 128-bit integers (`U128`, `I128`) end-to-end against an exact Python mathematical reference oracle (`ref_eval.py`). It talks to the compiler only as a compositional program generator: it builds random typed expression DAGs and ABI/alignment/Boxy pipelines in headerless Roc apps, executes them across `--opt=interpreter`, `--opt=dev`, `--opt=speed`, `--specialize=yes`, and `--specialize=no`, and verifies exact lane bits, exact IEEE-754 bit patterns (`to_bits`, with canonical NaN collapse and signed-zero preservation), CTFE-vs-runtime parity, and arbitrary-precision 128-bit integer arithmetic.

## Requirements

- Python 3.10 or later, standard library only.
- A `roc` binary (`zig build roc` in a `roc` checkout). No `dev_diagnostics` variable is read; a Debug build turns compiler invariants into panics that the model catches directly.

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check tests/simd-edges
./run.sh check path/to/program.roc
```

```bash
./run.sh fuzz 15 --seed 1
```

```bash
./run.sh gen 1
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). `JOBS` (default 3) controls how many compiler configs run in parallel per program. Output goes to `out/`.

`fuzz` accepts `N` (default 10), `--seed S` (program `i` uses seed `S + i`), `--suite all|simd|float|int128|abi`, `--cases K` (default 6), `--configs a,b,...`, `--keep`, and `--no-reduce`. It exits nonzero when a new disagreement (or generator error) is found.

## How it works

1. `gen.py` compositionally constructs random typed DAGs and pipelines (never handwritten catalog scenarios):
   - **`simd` suite**: builds multi-type SIMD DAGs across all 8 verified vector types (`U8x16`, `I8x16`, `U16x8`, `I16x8`, `U32x4`, `I32x4`, `U64x2`, `I64x2`) from top-level static constants, `default`, `splat`, `from_list`, `from_u128_bits`, `load`, and `load_units`, composing wrapping/saturating arithmetic, `negate_wrap`, `abs_wrap`, `min`/`max`, `abs_diff`, `avg_rounded`, `times_wrap`, `times_high`, `times_fixed_q15_saturated`, `dot_pairs_saturated`, `dot_pairs`, `sums_of_abs_diffs`, `carryless_times_lo`/`hi`, bitwise ops, `bit_select`, lane comparisons (`eq`/`gt`/`lt`/`gte`/`lte_lanes`), `to_bitmask`/`any_lanes_set`/`all_lanes_set`, static & dynamic shifts (`shl_wrap`, `shr_wrap`, `shr_zf_wrap`, `shift_right_rounded_by`), shuffles (`get_lane`, `with_lane`, `broadcast_lane`, `interleave_lo`/`hi`, `even_lanes`/`odd_lanes`, `reverse_lanes`, `concat_shift_bytes`, `table_lookup`), cross-type bitcasts/widenings/narrowings/pairwise ops, `sum_lanes`/`sum_lanes_wrap`, `store`, `append_to`, and `U8x16.iter_list`.
   - **`float` suite**: builds `F32` and `F64` expression DAGs from edge bit patterns (`±0.0`, smallest/largest subnormals, `0.5 - 1ulp`, `1.0 ± 1ulp`, `highest`/`lowest`, `±Inf`, canonical & non-canonical payload `NaN`, `e`/`pi`/`tau`, `F32.highest + 1 F64 ULP`, integer boundary values) evaluated both runtime-barriered (`z = args.len() * 0`) and as top-level CTFE constants, observing exact IEEE-754 bit patterns (`to_bits`), predicates, comparisons, `is_approx_eq`, `F32 <-> F64` conversions, integer `wrap`/`try`/`round`/`floor`/`ceiling` conversions, `from_str`, and `to_str -> from_str` bit round-trips.
   - **`int128` suite**: builds `U128` and `I128` expression DAGs combining 64-bit boundary crossings (`2^64 - 1`, `2^64`, `2^64 + 1`, `lowest`, `highest`, `-1`, `0`, `1`), wrapping/saturating/try/overflows/pow_try arithmetic, `div_try`/`div_ceil_try`/`div_trunc_by`/`div_floor_by`/`rem_by`/`mod_by`, static & dynamic shifts modulo 128 (`0, 1, 63, 64, 65, 127, 128, 129, 255`), bitwise ops, `count_leading_zero_bits`/`count_trailing_zero_bits`/`count_one_bits`, `abs_diff`, `from_le_bytes`, integer narrowing/widening, exact single-rounding `to_f32`/`to_f64`, and `to_str`/`from_str`.
   - **`abi` suite**: passes `U8x16`, `I32x4`, `U128`, `I128`, `F32`, `F64`, misaligned `U8` prefixes, and refcounted `Str` values through records, tag unions, `List.map`, `for` loops, `Box.box`/`Box.unbox`, and polymorphic higher-order closures (`apply_twice : (a -> a), a -> a`) to stress 16-byte alignment, register spilling, and Boxy dynamic boxing.
2. `ref_eval.py` evaluates every case using exact rational-to-IEEE-754 single rounding (zero double-rounding for `F32` and `int128 -> float`), exact arbitrary-precision Python integers, and exact 128-bit lane-by-lane SIMD evaluation.
3. `driver.py` runs `roc check --no-cache` and all five native configs (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`), diffs every output line against `ref_eval.py`, and automatically reduces any failing seed (isolating one case, dropping unused DAG steps and extra checks, shrinking ABI item lists) into `out/fuzz/<seed>/min/`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | entry point (`selftest`, `check`, `fuzz`, `gen`, `reduce`) |
| `ref_eval.py` | pure Python mathematical reference oracle and IR dataclasses |
| `gen.py` | compositional typed random DAG generator and Roc app emitter |
| `driver.py` | 5-config differential oracle, DAG reducer, unit checks, CLI commands |
| `tests/*/` | selftest fixtures covering SIMD edges, IEEE-754/CTFE, 128-bit boundaries, and ABI/Boxy alignment |
| `RULES.md` | rules checked by the model, mapped to `design.md` and `src/` |

## Rules and format

- `RULES.md`: all rules checked (`SIMD-LANE-EXACT`, `FLOAT-IEEE754-BITS`, `FLOAT-CTFE-PARITY`, `INT128-EXACT`, `ABI-ALIGN-BOXY`, `BACKEND-AGREE`, `NOPANIC`).
- There is no `FORMAT.md`: the model is purely black-box and reads no compiler dump.

## Limits

- Native configs only (no wasm32 target).
- Floating-point SIMD types (`F32x4`, `F64x2`) do not currently exist in `Builtin.roc` and are not modeled.
- Transcendental float builtins (`pow`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`) are outside the bit-exact IEEE-754 rational contract and are not modeled here.
- Deliberate crash paths (integer division by zero, `I128.lowest / -1`, `F32.sqrt` of negative numbers, out-of-range `get_lane`/`with_lane`/`concat_shift_bytes`, checked integer overflow) are avoided in value steps and tested via their non-crashing `_try` / `_wrap` / `_saturated` counterparts.

## Bugs found

No compiler disagreements found in the initial 15-seed sweep (`./run.sh fuzz 15 --seed 1`: 15/15 programs passed across all 5 configs).
