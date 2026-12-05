# Dict-set-contract model

A pure black-box property-based differential formal model checking Roc's `Dict` and `Set` builtins end-to-end against an exact Python reference model (`dict` / `set`) under heavy aliasing, snapshot sharing, top-level compile-time static constants (seed-0 -> runtime-seed transitions), Robin Hood collision chains, swap-remove / backward-shift churn, growth/rehash, and nested refcounted keys and values. It talks to the compiler only as a compositional program generator: it generates random typed DAGs in headerless Roc apps, executes them across `--opt=interpreter`, `--opt=dev`, `--opt=speed`, `--specialize=yes`, and `--specialize=no`, and compares canonical order-independent outputs against `ref_eval.py`.

## Requirements

- Python 3.10 or later, standard library only.
- A `roc` binary (`zig build roc` in a `roc` checkout). No `dev_diagnostics` variable is read; a Debug build turns compiler invariants into panics that the model catches directly.

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check tests/collision-churn-alias
./run.sh check path/to/program.roc
```

```bash
./run.sh fuzz 15 --seed 1 --cases 6
```

```bash
./run.sh gen 1
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). `JOBS` (default 3) controls how many compiler configs run in parallel per program. Output goes to `out/`.

`fuzz` accepts `N` (default 10), `--seed S` (program `i` uses seed `S + i`), `--suite all|dict|set`, `--cases K` (default 6), `--configs a,b,...`, `--keep`, and `--no-reduce`. It exits nonzero when a new disagreement (or generator error) is found.

## How it works

1. `gen.py` compositionally constructs random typed operation DAGs (never handwritten catalog scenarios):
   - Covers `Dict` `(k, v)` pairs: `(U64, U64)`, `(Str, List(U64))`, `(Str, Str)`, `(List(U64), Str)`, `(DerKey, Str)` (custom nominal with derived `is_eq : _` and `to_hash : _`), `(CollKey, List(U64))` (custom nominal with `to_hash` colliding on `id % 3`), `((U64, Str), U64)`, and `({ id : U64, tag : Str }, Str)`.
   - Covers `Set` element types: `U64`, `Str`, `List(U64)`, `DerKey`, `CollKey`, `(U64, Str)`, and `{ id : U64, tag : Str }`.
   - Emits top-level static `Dict` and `Set` constants (evaluated at compile time with seed 0) alongside runtime-allocated roots (`empty`, `with_capacity`, `single`, `from_list` with duplicate keys).
   - Chains and branches operations (`insert`, `remove`, `update` with all 5 alter shapes, `clear`, `reserve`, `release_excess_capacity`, `insert_all`, `remove_all`, `keep_shared`, `keep_if`, `drop_if`, `map`, `union`, `intersection`, `difference`, and multi-step `churn` bursts of inserts/removes/reinsertions crossing growth thresholds) while keeping multiple earlier snapshots and static constants live until after all mutations.
   - Observes every watched snapshot and static constant post-mutation via UTF-8 canonically sorted `to_list`, `len`, `is_empty`, `capacity >= len`, bidirectional `from_list(to_list(w)) == w` round-trip equality, `contains`/`get` probes across present/removed/absent keys, sorted `keys`/`values`, commutative weighted `fold`, and pairwise `is_eq`.
2. `ref_eval.py` evaluates every DAG strictly via pure Python `dict` and `set` copies and produces the exact expected canonical stdout lines.
3. `driver.py` runs `roc check --no-cache` and all five native configs (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`), diffs every output line against `ref_eval.py`, and automatically reduces any failing seed (isolating one case, pruning unused DAG steps, shrinking churn sequences and observations) into `out/fuzz/<seed>/min/`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | entry point (`selftest`, `check`, `fuzz`, `gen`, `reduce`) |
| `ref_eval.py` | pure Python reference evaluator and IR dataclasses for `Dict` and `Set` DAGs |
| `gen.py` | compositional typed random DAG generator and Roc app emitter |
| `driver.py` | 5-config differential oracle, DAG reducer, unit checks, CLI commands |
| `tests/*/` | selftest fixtures covering static seed-0 constants, colliding churn, and set/noop ops |
| `RULES.md` | rules checked by the model, mapped to `design.md` and `src/` |

## Rules and format

- `RULES.md`: all rules checked (`DICT-VALUE`, `SET-VALUE`, `SNAPSHOT-ISOLATION`, `STATIC-SEED`, `BUCKET-ENTRY-COHERENCE`, `CAP-CONTRACT`, `KEY-TYPE-ABI`, `BACKEND-AGREE`, `NOPANIC`).
- There is no `FORMAT.md`: the model is purely black-box and reads no compiler dump.

## Limits

- Native configs only (no wasm32 target).
- Iteration order itself is intentionally normalized away by sorting `to_list`, `keys`, and `values` and using commutative `fold` accumulators, so hash-order differences cannot cause false positives (consequently, insertion-order preservation guarantees of `Dict.to_list` are not checked here).
- `Dict.join_map`, `Set.join_map`, `Dict.fold_until`, `Set.fold_until`, `Dict.from_iter`, `Set.from_iter`, and JSON codec methods are not yet included in the generated DAG op set.
- Capacity checks verify lower bounds (`capacity >= requested`, `capacity >= len + extra`, `capacity >= len`) and `clear` preservation (`capacity(clear(x)) == capacity(x)`), not exact power-of-two bucket sizing.

## Bugs found

Found during the initial 15-seed fuzz sweep (`fuzz 15 --seed 1 --cases 6`):

- **NEW (`run-interp` and `dev-spec`, seeds 3 and 11)**: `builtin invariant violated: reallocateFresh of an allocated list requested a zero new_length`. Reduced to 3 steps (`out/fuzz/3/min/app.roc`): `d1 = Dict.with_capacity(24 + z); d2 = Dict.remove_all(d1, d1); d5 = Dict.insert_all(d2, d2)`. `Dict.insert_all(xs, ys)` calls `Dict.reserve(xs, Dict.len(ys))`, which calls `List.reserve(prepared.entries, 0)` on an allocated, zero-length `entries` list (`len == 0, capacity > 0`), triggering `reallocateFresh` with `new_length == 0` when shared/non-unique. Also triggered via `Dict.drop_if` leaving an allocated 0-length `entries` list followed by `Dict.insert_all(d2, empty_dict)` (seed 11, `out/fuzz/11/min/app.roc`).
- **NEW (`speed`, seed 14)**: compiler panic `ARC field take reached an absent aggregate resource` under `--opt=speed --specialize=yes`. Reduced to 3 bindings (`out/fuzz/14/min/app.roc`): a `Dict(List(U64), Str)` shared between a `var $cur` insert/remove churn block (`d2`, unused) and a subsequent `Dict.insert(d1, ...)` (`d9`).
