# `module-graph-contract` model

A compositional black-box differential formal model and pure-Python reference oracle for Roc's multi-module diamond DAGs (`Base.roc`, `Left.roc`, `Right.roc`, `Mid.roc`, optional `Leaf.roc`, `app.roc`), opaque (`::`) vs transparent (`:=`) vs alias (`:`) encapsulation, sibling symbol shadowing (`step`, `combine`, `tag_val`, `mk_adjuster`, `upd_row`, `score_pair`), cross-module generics/`where`/CTFE/closures/open-record row updates, and warm-cache vs clean-build incremental rebuild parity.

## Requirements

- Python 3.10 or later, standard library only.
- A `roc` compiler binary (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`, or override with `ROC=/path/to/roc`). No `dev_diagnostics` variable is read; a Debug build turns compiler invariants into panics that the model catches directly.

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check tests/diamond-shadow-ctfe
./run.sh check tests/warm-cache-opaque-layout
./run.sh check tests/opaque-encapsulation
```

```bash
./run.sh fuzz 15 --seed 1
```

```bash
./run.sh gen 1 --mutate
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). `JOBS` (default 3) controls parallel execution per program. Output goes to `out/`.

`fuzz` accepts `N` (default 10), `--seed S` (program `i` uses seed `S + i`), `--cases K` (default 8), `--configs a,b,...` (M1), `--m2-configs a,b,...` (M2), `--keep`, `--no-reduce`, `--no-m2`, and `--no-m3`. It exits nonzero if any M1, M2, or M3 check fails.

## How it works

1. `ref_eval.py` defines the typed multi-module DAG AST (`BaseMod`, `BranchMod`, `MidMod`, `LeafMod`, `ObjExpr`, `AppExpr`, `CaseSpec`, `DagProgram`) and an exact pure-Python evaluator (`DagEvaluator`) that evaluates CTFE constants in topological module order (`Base` -> `{Left, Right}` -> `Mid` -> `Leaf`), resolves cross-module static `.score()` and derived `==`/`map` operations, evaluates shadowed branch helpers and closure factories, tracks row-polymorphic open-record updates, and emits canonical output lines via `expected_lines(prog)`.
2. `gen.py` compositionally generates well-typed 5-to-6-module diamond DAGs from seed `S`:
   - `Base.roc`: opaque record `Secret ::`, opaque tag union `Token ::`, generic opaque `Vault(a) ::`, transparent defaulted nominal `Meter :=`, generic transparent `Wrap(a) :=` (with derived `is_eq : _` and `map : _`), structural alias `Meta :`, top-level CTFE constants, and `where`-constrained polymorphic helpers (`eval_score`, `sum_scores`, `apply_twice`, `map_score`, `same_eq`).
   - `Left.roc` and `Right.roc`: both import `Base`, re-export/alias `Base` types (`ReSecret`, `ReMeter`, `ReToken`, `ReVault(a)`, `ReWrap(a)`), define their own opaque (`LBox ::`, `RSeal ::`) and transparent (`LRec :=`, `RBox :=`) nominals wrapping `Base` types, declare identically-named shadowed helpers (`step`, `combine`, `tag_val`, `mk_adjuster`, `upd_row`, `score_pair`) with distinct compositional formulas, and define CTFE constants referencing `Base`.
   - `Mid.roc`: imports `Base`, `Left`, and `Right` (completing the diamond), defines chained re-exports (`MidSecret : Left.ReSecret`, `MidMeter : Right.ReMeter`), `Bridge :=`, opaque `VaultPair ::`, multi-branch CTFE constants, and cross-module generic HOF/closure/row-update combinators.
   - `Leaf.roc` (optional 6th module): imports `Base`, `Left`, `Right`, and `Mid`, defining opaque `SealLeaf ::`, transitive CTFE constants, a `where`-constrained combiner, and a chained row updater.
   - `app.roc`: imports the diamond, defines a downstream `AppItem :=` passed back into upstream `Base.Wrap`/`Base.Vault`/`Base.eval_score`/`Left.score_pair`, and evaluates `K` compositional cases against a runtime zero `z`.
   - `mutate_program` applies 1-to-2-module semantic edits (CTFE constant updates, opaque record private-field layout mutations, opaque tag variant toggles, shadowed helper formula edits, defaulted field changes, or `app.roc` edits) while returning the exact updated `DagProgram`.
   - `emit_encapsulation_probes` synthesizes 11-to-12 negative probes attempting unauthorized field access, direct record/tag construction, destructuring, pattern matching, and re-export alias breaches on opaque `::` types.
3. `driver.py` verifies three judgments on every generated DAG and fixture:
   - **M1**: Clean `roc check --no-cache` and all 5 execution configs (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`) match `ref_eval.expected_lines(prog)` byte-for-byte with zero panics or errors.
   - **M2**: Warm-cache (`ROC_CACHE_DIR` / `XDG_CACHE_HOME`) incremental rebuild after overwriting only the mutated module file(s) produces the exact same `roc check` status and runtime stdout as a clean `--no-cache` build (and `ref_eval.py`) across both `dev` and `speed`.
   - **M3**: `roc check --no-cache` rejects every negative opaque-encapsulation probe without panicking or crashing.
   - Any failure is automatically reduced and saved to `out/fuzz/<seed>/min/`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | executable entry point (`selftest`, `check`, `fuzz`, `gen`, `reduce`) |
| `ref_eval.py` | typed multi-module DAG AST and exact pure-Python reference evaluator |
| `gen.py` | compositional DAG generator, M2 semantic edit mutator, Roc emitter, and M3 probe generator |
| `driver.py` | M1/M2/M3 differential oracle, fixture runner, and automatic reducer |
| `tests/*/` | 4 focused selftest fixtures covering M1, M2 (layout + shadowed/CTFE), and M3 |
| `RULES.md` | formal rules checked by the model, mapped to `design.md` and `src/` |

## Rules and format

- `RULES.md`: all rules checked (`M1-DIAMOND-SHADOW`, `M1-XMOD-GENERICS-CTFE`, `M2-WARM-CACHE-PARITY`, `M3-OPAQUE-ENCAPSULATION`).
- There is no `FORMAT.md`: the model is purely black-box and reads no compiler dump.

## Limits

- Native configs only (no wasm32 target).
- Single-package sibling module DAGs (cross-package `package [...]` caches are covered by `models/cache-incremental/`).
- `M2` tests 1-to-2-module single-step incremental edits per seed rather than long multi-step revert/edit histories (which `models/cache-incremental/` specializes in).
- `M3` verifies negative encapsulation rejection via `roc check --no-cache`; general error-recovery diagnostics are covered by `models/error-recovery/`.

## Bugs found

Initial 15-seed fuzz sweep (`./run.sh fuzz 15 --seed 1`, 8 cases/seed, 5-to-6-module diamond DAGs, covering M1 across all 5 configs, M2 warm-vs-clean across `dev` and `speed`, and M3 across 11–12 encapsulation probes per seed): **15/15 ok, 0 failed**.
