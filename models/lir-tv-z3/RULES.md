# Rules — `lir-tv-z3`

This model checks statement-only Roc LIR (`CFStmt`) pass refinement with an Alive2-style Z3 `QF_ABV` translation validator (`verify_lir.py`) and records the companion executable K Framework operational semantics (`roc-lir.k`).

## 1. 3-Region Uniqueness Memory Model

Every heap block has a region and reference count (`rc`):

| Region | `rc` | Semantics |
|---|---|---|
| Immortal | `0xFFFF_FFFF_FFFF_FFFF` (`-1` in `roc-lir.k`) | Static compile-time data; deeply immutable; `incref`/`decref` are no-ops. |
| Shared | `>= 2` | Deeply immutable heap block; in-place `store_field` is UB. |
| Unique | `== 1` | Uniquely owned heap block; provably disjoint from live Shared/Immortal refs; mutable in place. |
| Freed | `== 0` | Any payload read, store, or second `decref` is UB. |

## 2. Refinement Judgment (`verify_lir.py`)

Given a `(pass-pair (phase ...) (proc-id ...) (before ...) (after ...))` S-expression snapshot (bespoke format, no JSON), `verify_pass_pair` proves via Z3 `unsat` that for every input state where `before` is well-defined (no UB):

1. **No new UB**: `after` does not trigger UB (use-after-free, uninitialized read, illegal write to non-unique block, `runtime_error`).
2. **Exact trap equivalence**: `after` traps (e.g., checked arithmetic overflow, `crash`) if and only if `before` traps.
3. **Exact value equivalence**: whenever neither traps, `after` returns the exact same value as `before`.
4. **RC balance preservation**: net refcount deltas on surviving heap pointers agree between `before` and `after`.

## 3. Built-in Positive & Negative Self-Tests (`--self-test`)

`verify_lir.py --self-test` verifies both:
- **Sound optimizations (`PROVEN`)**: dead code / copy propagation, algebraic folds, RC elision on immortal/unique paths, join-tail cloning, checked-op strengthening under valid preconditions.
- **Unsound mutations (`REJECTED-AS-EXPECTED`)**: transformations that drop traps, mutate shared heap blocks, introduce use-after-free or RC imbalance, or violate refinement on edge inputs — confirming the validator produces concrete `sat` counterexamples.
