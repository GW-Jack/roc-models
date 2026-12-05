# `lambda-solve-term` model

Formal differential and termination-budget model for **`lambda_solve` and Monotype
instantiation convergence** across `.lss` (`--specialize=yes`), `.boxy`
(`--specialize=no`), and `--opt=interpreter`. It combines a compositional typed
higher-order Roc generator paired with a pure-Python reference evaluator (`gen.py`)
and an oracle driver (`driver.py`) that checks convergence/crash-freedom (T1),
cross-strategy and reference semantic equivalence (S1, S2), and white-box
`lambda_sets.solved` structural sanity (W1) via `ROC_OBSERVE`.

Motivated by convergence hangs, specialization blowups, and monotype/instantiation
crashes such as `#13686`, `#13560`, `#13627`, `#13605`, `#13510`, and `#13429`.

## Requirements

- Python 3.11+ (stdlib only; zero external dependencies).
- A `roc` compiler binary (Debug `zig build roc` or `-Ddev-diagnostics` enables
  white-box `lambda_sets.solved` checks via `transport/hooks.py` and
  `transport/structural.py`; release binaries still run all black-box T1/S1/S2
  checks).

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check path/to/Program.roc
```

```bash
./run.sh fuzz 20 --seed 1
```

```bash
./run.sh gen 1
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to
`../roc/zig-out/bin/roc`). `TIMEOUT` sets the per-invocation termination guard in
seconds (default `45`); `JOBS` sets per-program strategy parallelism (default `4`).
Fuzz reproducers are saved under `out/`.

## How it works

1. `gen.py` builds a layered DAG of small typed declarations (generic nominals with
   `where`-constrained methods and wildcard `Wrap(_) -> Str` helpers, recursive
   nominals with derived `is_eq : _`, recursive nominals holding functions,
   polymorphic top-level constants and dependent polymorphic constants, non-recursive
   and bounded-recursive record-of-closures lifts, curried higher-order combinators,
   and mixed annotated/unannotated helpers) and recursively composes typed
   expressions into `expect` roots.
2. `gen.eval_program` interprets the exact same AST in Python under strict
   call-by-value semantics to obtain expected `[dbg]` outputs.
3. `driver.py` runs `roc check`, `roc test --opt=dev --specialize=yes` (with
   `ROC_OBSERVE="lambda_sets.solved@..."` via `transport/hooks.observe_structural`),
   `roc test --opt=speed`, `roc test --opt=dev --specialize=no`, and
   `roc test --opt=interpreter`, then checks T1, S1, S2, and W1.
4. Any disagreement, crash, timeout, or white-box violation is a compiler finding
   (or, for `fuzz`, a saved self-contained `.roc` reproducer in `out/`).

## Layout

| Path | What it is |
|---|---|
| `run.sh` | Entry point (`selftest`, `check`, `fuzz`, `gen`), sourcing `../../transport/env.sh` and `../../transport/hooks.sh` |
| `gen.py` | Compositional typed higher-order Roc generator and pure-Python reference evaluator |
| `driver.py` | Multi-strategy runner, semantic oracle, and `lambda_sets.solved` white-box checker |
| `RULES.md` | Formal rules (T1, S1, S2, W1a–W1c) mapped to `design.md` and compiler source |
| `tests/` | Curated passing fixtures and `.expected` sidecars exercised by `selftest` |

## Rules and format

- `RULES.md`: the rules the model checks, each mapped to `design.md` and to the
  compiler code that enforces it.
- White-box observation uses the unified `ROC_OBSERVE` S-expression stream
  (`lambda_sets.solved` point, schema defined by
  `src/postcheck/monotype_lifted/observe.zig`) decoded by `../../transport/structural.py`.

## Limits

- `gen.py` generates pure type modules (`expect` roots with `I64`, `Str`, `Bool`,
  records of closures, curried functions, generic nominals, and recursive nominals);
  it does not generate effectful hosted apps, multi-module packages, or arbitrary
  platform ABIs.
- Integer leaf operations in generated closures stay additive/bounded so iterated
  composition cannot overflow `I64`, and string closures stay bounded-length so
  generated programs themselves cannot OOM.
- W1c erasure detection inspects the Roc source text for explicit `Box`, `app`,
  `platform`, `hosted`, or `=>` boundaries; unusual macro-free code that hides an
  erasure boundary behind an imported type alias would need to be checked with an
  appropriate fixture.
- Timeouts in T1 are wall-clock termination guards only and must never be used to
  measure or report compiler performance.

## Bugs found

- [roc-lang/roc#13708](https://github.com/roc-lang/roc/issues/13708) (`fuzz` seed 13):
  `roc check` / `--specialize=no` / `--opt=interpreter` Boxy CTFE crash
  (`boxy runtime invariant violated: adapted descriptors describe different kinds of value`)
  when evaluating a polymorphic constant rebuilt by an unannotated polymorphic lift over a
  2-field record of closures (`c_lifted = lift(c_pair)`).
