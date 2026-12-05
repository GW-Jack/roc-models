# Builtins-contract model

A pure black-box property-based differential formal model checking two critical Roc runtime builtin contracts:
(1) `result_unique`, aliasing, capacity, and value-semantics safety across `List` and `Str` builtins under shared, immortal, unique, pre-reserved, and nested container states, and
(2) exact 18-decimal-place fixed-point rational arithmetic, saturated ops, rounding, comparisons, `to_str`, and `from_str` for `Dec`.
It talks to the compiler only as a generator: it composes small typed Roc constructs into headerless apps, executes them across `--opt=interpreter`, `--opt=dev`, `--opt=speed`, `--specialize=yes`, and `--specialize=no`, and compares every output line against a pure Python reference evaluator (`ref_eval.py`).

## Requirements

- Python 3.10 or later, standard library only.
- A `roc` binary (`zig build roc` in a `roc` checkout). No `dev_diagnostics` variable is read; a Debug build turns compiler invariants into panics that the model catches directly.

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check tests/list-alias-noop
```

```bash
./run.sh fuzz 20 --seed 1 --suite all
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). `JOBS` (default 3) controls how many compiler configs run in parallel per program. Output goes to `out/`.

`fuzz` accepts `--seed S` (program `i` uses seed `S + i`), `--suite all|alias|dec`, `--cases K` (default 8), `--configs a,b,...`, `--keep`, and `--no-reduce`. It exits nonzero when a new disagreement (or generator error) is found; known open issues (currently `#13689`) are classified precisely and reported separately.

## How it works

1. `gen.py` compositionally builds small typed programs without handwritten scenario catalogs:
   - **`alias` suite**: picks a container type (`Str`, `List(U64)`, `List(Str)`, `List(List(U64))`) and an ownership state (`immortal` top-level constant, runtime `unique`, `shared` live alias, `pre_reserved` with excess capacity, or `self_aliased`), chains 2–5 random builtin operations branching off live SSA bindings, checks capacity lower bounds, then applies 1–3 aggressive in-place mutation probes (`List.set`, `List.replace`, `List.append`, `List.rev`, `List.update`, `List.map`, `Str.concat`, `Str.with_ascii_uppercased`) while keeping every original alias and immortal constant alive until after the mutations.
   - **`dec` suite**: recursively composes typed expression trees over `Dec`, `Bool`, `[Before, Same, After]`, and `Try(Dec, _)` using boundary/extreme/atto/log-scale values (both runtime-offset and compile-time constants), arithmetic/saturated/try/rounding/comparison ops, `to_attos`/`from_attos` and `to_str`/`from_str` round-trips, and compositionally assembled valid and adversarial `Dec.from_str` strings.
2. `ref_eval.py` evaluates every `alias` case under pure value semantics and every `dec` case using exact Python `fractions.Fraction` and arbitrary-precision integers scaled by `10^18`.
3. `driver.py` runs `roc check --no-cache` and all five native configs (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`), diffs every output line against `ref_eval.py`, classifies exact `#13689` hits, and reduces any new disagreement to a minimal case in `out/fuzz/<seed>/min/`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | entry point (`selftest`, `check`, `fuzz`, `gen`, `reduce`) |
| `ref_eval.py` | pure Python reference evaluator and IR dataclasses for `alias` and `dec` suites |
| `gen.py` | compositional typed random program generator and Roc app emitter |
| `driver.py` | compiler runner, differential oracle, `#13689` classifier, reducer, CLI commands |
| `tests/*/` | fixtures (`case.py` + optional `known.txt`) covering both suites and regression guards |

## Rules and format

- `RULES.md`: all rules checked (`ALIAS-VALUE`, `ALIAS-UNIQUE`, `ALIAS-IMMORTAL`, `CAP-BOUND`, `DEC-ARITH`, `DEC-SAT`, `DEC-ROUND`, `DEC-STR`, `DEC-CMP`, `BACKEND-AGREE`, `NOPANIC`), mapped to `design.md` and `src/`.
- There is no `FORMAT.md`: the model is purely black-box and reads no compiler dump.

## Limits

- Native configs only (no wasm32 target).
- Non-saturated `Dec` crash paths (division by zero, arithmetic overflow crashes) are avoided during generation rather than compared across backends; overflow behavior is tested via `_try` and `_saturated` methods and `Dec.from_str`.
- Transcendental `Dec` operations (`pow`, `sqrt`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`) are outside the exact fixed-point rational contract and are not modeled here.
- Capacity checks verify the lower-bound contract (`capacity >= len + extra`, `capacity >= len`) rather than allocator-specific growth curves.
- `List` element types tested are `U64`, `Str`, and `List(U64)`; arbitrary user-defined nominal/record/tag layouts are covered by other models (`codec-roundtrip`, `backend-diff`).

## Bugs found / tracked

- **NEW (found on seed 8, `--opt=speed --specialize=no`)**: `src/lir/str_append.zig:164` (`cloneJoinReturn`) panics with `guarded list invalidated: LirStore.local_ids: span element access` because it holds a borrowed `GuardedList` slice (`args`) into `LirStore.local_ids` across a mutation that reallocates `local_ids`.
- [roc-lang/roc#13689](https://github.com/roc-lang/roc/issues/13689) (`tests/dec-div-floor-13689`, also reproduced on fuzz seed 103): `Dec.div_floor_by(a, b)` is implemented as `dec_floor_to_whole(Dec.div_by(a, b))`, which truncates `a / b` toward zero at 18 decimal places before flooring; for negative quotients strictly between `-k - 10^-18` and `-k` (such as `-0.000000000000000001 / 2.0`), it returns `-k` instead of `-k - 1`.
- Regression guards included for [roc-lang/roc#13532](https://github.com/roc-lang/roc/issues/13532) (`tests/list-alias-noop`), [roc-lang/roc#13607](https://github.com/roc-lang/roc/issues/13607) (`tests/list-alias-noop`), [roc-lang/roc#13614](https://github.com/roc-lang/roc/issues/13614) (`tests/dec-exact-arith`), and commit `78da49a62f` (`tests/dec-exact-arith`).
- Independently reproduced open [roc-lang/roc#13424](https://github.com/roc-lang/roc/issues/13424) (`str_append.zig:164` `guarded list invalidated`) on `fuzz` seed 8 (`--opt=speed --specialize=no`) and [roc-lang/roc#13689](https://github.com/roc-lang/roc/issues/13689) (`Dec.div_floor_by`) on `fuzz` seed 103.
