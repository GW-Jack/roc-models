# `trmc-tailcall` model

A hybrid **differential + white-box** formal model checking Roc's Tail Recursion Modulo Cons (TRMC), self and mutual tail-call elimination / frame-replacing calls, `.boxy` `tail_carry` and `tail_drive` pending-call contracts, and imperative `while`/`for` loops with mutating `$var` accumulators, closures, `break`, `return`, `dbg`, and `Str.inspect`. It compositionally generates typed Roc programs paired with an independent Python reference evaluator, runs every program across five execution/optimization configurations (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`), and inspects `ROC_OBSERVE="lir.final@..."` streams via `../../transport/structural.py` to check structural LIR invariants directly.

## Requirements

- Python 3.10 or later (standard library only; zero external dependencies).
- A Debug `roc` binary (`zig build roc` in a `roc` checkout) or one built with `-Ddev-diagnostics`. The white-box oracle uses `../../transport/env.sh`, `../../transport/roc_env.py`, and `../../transport/structural.py` to consume `ROC_OBSERVE="lir.final@..."` streams. (Pass `--no-obs` to run purely black-box against a ReleaseFast compiler without `-Ddev-diagnostics`.)

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check path/to/program.roc
```

```bash
./run.sh fuzz 15 --seed 1
```

```bash
./run.sh gen 1
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). `JOBS` (default `3`) controls how many compiler configurations run in parallel per program. Output goes to `out/`.

## How it works

1. **`gen.py`** compositionally synthesizes typed Roc programs from small grammar productions (zero handwritten scenario catalogs):
   - Fresh recursive nominal tag unions (`list`, `nested_rec`, `nested_tup`, `tree`, `rose`) with recursive `is_eq` methods (`==` + `and` in tail position).
   - Self-tail-recursive functions (`self_tail_*`) with diverse accumulator types (`U64`, `Bool`, `Str`, `List(U64)`, records, tuples) and optional inline loops.
   - TRMC builders and structural transformers (`build_*`, `map_*`) mixing TRMC constructor contexts (direct tag constructors, nested record/tuple payloads, double constructors) with plain self-tail skip branches in the same procedure.
   - Monomorphic 2- and 3-function mutual tail-recursion cycles (`mut_*`) with distinct aggregate parameter lists, plus polymorphic mutual tail-call pairs (`poly_a`/`poly_b`) with closure arguments that exercise `.boxy` `tail_carry`, `relocate`/`transfer` edges, and `deferred` erased calls (`tail_drive`).
   - `==`/`!=`/`and`/`or` combinators wrapping and flanking self-tail calls.
   - Compositional nested `while` and `for` loops mutating `$var` accumulators, closures capturing loop variables and `$var` snapshots, conditional `break`, early `return`, `dbg`, and `Str.inspect`.
   - Deep-recursion probes (`n = 2000` by default; `n = 50000` in `selftest` native stress test) verifying constant-stack execution.
   - An independent trampolined Python reference evaluator (`RefEvaluator`) computes exact expected output lines for every generated program.
2. **`driver.py`** runs `roc check --no-cache` and all five configurations (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`), diffs every output line against `gen.expected_lines(prog)`, and runs the white-box `lir.final` verifier over the captured `dev` and `dev-spec` `.obs` streams.
3. Any disagreement, panic, crash, stack overflow, or white-box violation is automatically reduced via delta debugging + numeric/statement shrinking into `out/fuzz/<seed>/min/`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | executable entry point (`selftest`, `fuzz`, `check`, `gen`, `reduce`) |
| `gen.py` | compositional typed AST, random generator, Roc emitter, AST pruner, and independent Python reference evaluator |
| `driver.py` | 5-config differential runner, `lir.final` white-box verifier, automatic AST reducer, and `selftest` |
| `RULES.md` | all differential, deep-stack, and white-box LIR rules mapped to `design.md` and `src/lir/` |

## Rules and format

- [RULES.md](RULES.md): the exact differential, stack-safety, and white-box `lir.final` structural rules checked by this model, mapped to `design.md` and compiler source files.
- White-box observations use the standard `ROC_OBSERVE="lir.final@..."` schema decoded by `../../transport/structural.py` (documented in `../boxy-arc/FORMAT.md`).

## Limits

- Native execution configurations only (no `wasm32` target).
- `dbg` output goes to `stderr` and is checked for crash/corruption freedom rather than exact formatting; exact semantic verification is performed on canonical `stdout` lines.
- Non-canonical `Str.inspect` values on complex records/nominals are exercised for crash-freedom and non-emptiness (`Str.count_utf8_bytes(Str.inspect(x)) > 0`), while `U64`, `Bool`, `Str`, and `List(U64)` `Str.inspect` outputs are verified byte-for-byte.
- Generated arithmetic stays within crash-free `U64` bounds so runtime traps indicate genuine compiler bugs rather than intentional arithmetic overflow.

## Bugs found

No compiler bugs were surfaced in the initial 15-seed sweep (`seeds 1..15`, 8 cases per seed including `n = 2000` deep TRMC/tail/mutual/polymorphic probes, plus `n = 50000` native deep-stack stress test in `selftest`); all 15 seeds passed across all 5 configurations (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`) with zero `lir.final` white-box violations.
