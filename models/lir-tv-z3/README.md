# `lir-tv-z3` model

Alive2-style Z3 `QF_ABV` translation validator for Roc statement-only LIR (`CFStmt`), paired with an executable K Framework operational semantics (`roc-lir.k`).

Consumes bespoke S-expression `(pass-pair ...)` snapshots (no JSON) emitted by `src/lir/verify_snapshot.zig` and proves semantic refinement under Roc's 3-region uniqueness memory model (Immortal, Shared, Unique, Freed).

## Requirements

- Python 3.10+
- `z3-solver` (`pip install z3-solver`; verified with Z3 5.1.0)
- Optional: K Framework (`kompile` / `krun`) if executing `roc-lir.k` directly.

## Quick start

```bash
./run.sh selftest
```

Validate a `(pass-pair ...)` S-expression snapshot file emitted by the compiler:

```bash
./run.sh check path/to/pass_pairs.sexp
```

## How it works

For each `(pass-pair (phase ...) (proc-id ...) (before ...) (after ...))`, `verify_lir.py` symbolically executes both `before` and `after` in Z3 `QF_ABV` over Roc's 3-region heap (`rc = 0xFFFF_FFFF_FFFF_FFFF` immortal, `rc >= 2` shared/immutable, `rc = 1` unique/mutable, `rc = 0` freed/UB) and checks that whenever `before` is UB-free, `after` is also UB-free, traps iff `before` traps, returns the same value, and preserves net RC deltas on surviving heap pointers.

`--self-test` exercises both sound optimizations (must prove `unsat`) and deliberately unsound mutations (must be rejected with a concrete `sat` counterexample).

## Layout

| Path | What it is |
|---|---|
| `run.sh` | Entry point (`selftest`, `check`) |
| `verify_lir.py` | Alive2-style Z3 `QF_ABV` LIR translation validator + built-in positive/negative self-test suite |
| `roc-lir.k` | Executable K Framework operational semantics for statement-only Roc LIR (`CFStmt`) |
| `RULES.md` | Memory model and refinement rules |

## Limits

- Loops / cyclic joins are bounded during symbolic execution of `CFStmt` snapshots; full multi-pass execution equivalence on concrete programs is also checked dynamically by `models/lir-passes/`.
