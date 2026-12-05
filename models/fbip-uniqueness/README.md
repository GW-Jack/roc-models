# FBIP uniqueness model

Decides the Functional-But-In-Place (FBIP) / uniqueness-preservation judgment on linear
container update pipelines in Roc (`List.set`, `List.append`, `List.replace`,
`Dict.insert`, record field updates through `match`, `Try`, nominal wrappers, `if`
branches, lambdas, and cross-module helpers) across all four lowering and optimization
modes: `--specialize=no` (Boxy) and `--specialize=yes` (LSS), at `--opt=dev` and
`--opt=speed`. The model is both a white-box oracle on real `lir.final` observations
(`ROC_OBSERVE="lir.final@..."`, decoded strictly via `../../transport/structural.py`) and
a compositional typed Roc program generator with an embedded pure Python reference oracle.

## Requirements

- Python 3.10 or later, standard library only.
- A Debug `roc` binary (`zig build roc` in a `roc` checkout) or one built with
  `-Ddev-diagnostics` that supports `ROC_OBSERVE="lir.final@..."` (routed through
  `../../transport/hooks.py` and `../../transport/hooks.sh`, decoded with
  `../../transport/structural.py`).

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check path/to/program.roc
```

```bash
./run.sh fuzz 20 --seed 1
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to
`../roc/zig-out/bin/roc`). Output goes to `out/`.

`check` takes `--modes no/dev,no/speed,yes/dev,yes/speed`, `--linear`, `--strict-rc`,
`--strict-speed-proofs`, `--include-builtins`, and `--verbose`. `fuzz` takes `[N]`
(default 10), `--seed S` (default 1), `--depth D` (default 3), `--iters K` (default 5),
and keeps any seed with findings in `out/fuzz/s<seed>/`.

## How it works

1. `driver.py` compiles each Roc program across the 4-mode matrix
   (`--specialize={no,yes}` × `--opt={dev,speed}`) with `ROC_OBSERVE="lir.final@..."`
   via `../../transport/hooks.py` and `../../transport/hooks.sh`, running `roc test`
   to verify semantic correctness against the embedded `expect`.
2. `analyze.py` strictly validates and decodes every `lir.final` record using
   `../../transport/structural.py` and runs two white-box checks:
   - an interprocedural symbolic refcount / ownership-unit simulator that tracks cell
     multiplicity, static vs fresh births, field takes (`take_kind`), and live semantic
     holders across mutating low-level ops (`may_runtime_uniqueness_check_args`,
     `unique_args`);
   - a path-sensitive structural auditor that inspects dying aggregates (`struct_`,
     `tag_union` / `Ok(record)` unpacks), redundant `incref`/`decref` pairs, and
     borrowed-parameter call sites (`rc_borrowed_params`).
3. `fuzz` generates compositional typed linear pipelines with `gen.py` (including sibling
   cross-module helpers `Helper_s<seed>.roc` and a pure Python reference value in
   `expect`) and checks all four modes with `--linear`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | entry point: `selftest`, `check`, `fuzz` |
| `driver.py` | 4-mode compilation driver using `../../transport/{roc_env,hooks,hooks.sh,structural}` |
| `analyze.py` | white-box `lir.final` FBIP / uniqueness-preservation analyzer on `.obs` streams |
| `gen.py` | compositional typed Roc generator + pure Python reference evaluator |
| `RULES.md` | `U-*` rules mapped to `design.md` and compiler sites |
| `FORMAT.md` | `ROC_OBSERVE="lir.final@..."` schema fields consumed and model boundaries |
| `tests/selftest.py` | offline unit tests with schema-valid synthetic `.obs` streams for every `U-*` rule |
| `tests/clean_linear.roc` | positive linear pipeline fixture (clean across all 4 modes) |
| `tests/legit_shared.roc` | intentional semantic-sharing fixture (0 false positives across all 4 modes) |
| `tests/dismantle_across_join.roc` | real compiler regression fixture exercising missed dismantle under `yes/dev` |

## Rules and format

- [RULES.md](RULES.md): the `U-*` rules the model checks, each mapped to `design.md` and the compiler code enforcing it.
- [FORMAT.md](FORMAT.md): the `lir.final` structural observation schema read via `../../transport/structural.py` and what it drops.

## Limits

- Only post-ARC `lir.final` is inspected; runtime heap allocation counts are not measured
  by executing instrumented binaries.
- Path exploration is bounded (`MAX_CALL_DEPTH=6`, `MAX_JOIN_VISITS=2`,
  `MAX_PATHS_PER_ROOT=48`) for deterministic termination on loops and large branch trees.
- External body-less procedures are summarized from their published `rc_borrowed_params`,
  `rc_ret_unique`, and `rc_ret_unique_fields` metadata.
- Under `--specialize=no`, `.boxy` polymorphic helpers operate on `dynamic`-layout locals
  whose concrete fields are materialized lazily by `DynVal` in the simulator.

## Bugs found

Initial 8-seed compositional fuzz sweep (seeds 1..8) against the `ROC_OBSERVE` compiler
found four distinct real FBIP / uniqueness-preservation violations (all 8 seeds passed
their semantic reference `expect` in all 4 modes):

1. **Field-forwarding defeats aggregate dismantling (`--specialize=no --opt=speed`)**
   (seeds 1, 6; e.g. `Helper_s1.m0`): an aggregate `assign_struct` stores a refcounted
   field `l333`, a later update reads `l333` directly instead of taking from the struct,
   forcing `incref l333` before `List.set`/`List.append` (`count == 2` → runtime copy)
   followed immediately by `ref.field(..., take) + decref` discarding the unused struct
   slot (`U-SHARED-MUT`).
2. **Missed dismantling of dying struct parameters across `join` (`--specialize=yes --opt=dev`)**
   (seeds 1, 2, 4, 6, 8 and `tests/dismantle_across_join.roc`): LSS `--opt=dev` emits
   `ref.local` chains around field reads separated by a `join` (`if` / `match`), causing
   ARC to emit `take=none` + `incref` on every mutated field and `decref` the struct
   afterward (`U-NO-DISMANTLE`, `U-SHARED-MUT`).
3. **SpecConstr split-worker copy cliff on multi-list record updates (`--specialize=yes --opt=speed`)**
   ([roc-lang/roc#13709](https://github.com/roc-lang/roc/issues/13709); seed 1 `run` → `Helper_s1.m0`):
   SpecConstr splits a two-list record update into two single-field workers that each still take
   the whole record, forcing `incref` on the first list before `list_set` (`count == 2` → runtime
   copy) while the second worker immediately drops it unused (`U-BORROW-BLOCKS-MUT`, `U-SHARED-MUT`).
4. **Inlined `Dict.insert` `Found` branch fails to dismantle `next_data` (`--specialize=yes --opt=speed`)**
   (seeds 4, 5, 8): inlined `Dict.insert` emits `take=none` + `incref(buckets)` +
   `incref(entries)` + `decref(next_data)` right before `list_set(entries, ...)`, adding
   redundant atomic RC traffic and preventing static `unique_args` proof (`U-NO-DISMANTLE`).
