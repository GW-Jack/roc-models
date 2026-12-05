# `record-pattern-mut` model

A compositional black-box differential formal model and pure-Python reference oracle for Roc's record updates, cross-module row polymorphism (`Helper.roc` + `app.roc`), nested destructuring patterns (records with `..` / `..rest`, tuples, tag unions, list rest patterns, `as`-patterns, `|` or-patterns, `if` guards), mutable `var $x` bindings, mixed structural reassignment, `while`/`for` loops with `break`/`return`, and closure snapshot captures. It generates random well-typed 2-module Roc programs directly from a typed AST, executes them across `roc check` and all five execution configs (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`), and compares canonical structural outputs line-by-line against `ref_eval.py`.

## Requirements

- Python 3.10 or later, standard library only.
- A `roc` compiler binary (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`, or override with `ROC=/path/to/roc`). No `dev_diagnostics` variable is read; a Debug build turns compiler invariants into panics that the model catches directly.

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check tests/row-poly-cross-module
./run.sh check path/to/program.roc
```

```bash
./run.sh fuzz 15 --seed 1
```

```bash
./run.sh gen 1
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). `JOBS` (default 3) controls how many compiler configs run in parallel per program. Output goes to `out/`.

`fuzz` accepts `N` (default 10), `--seed S` (program `i` uses seed `S + i`), `--cases K` (default 8), `--configs a,b,...`, `--keep`, and `--no-reduce`. It exits nonzero when a new disagreement (or generator error) is found.

## How it works

1. `ref_eval.py` defines the typed AST (`Ty`, `Pat`, `Expr`, `Stmt`, `FuncDef`, `CaseDef`, `Prog`), pure immutable runtime values (`RecVal`, `ListVal`, `TupVal`, `TagVal`, `ClosureVal`), exact pattern matcher, exact statement/loop/early-exit/snapshot-closure evaluator, and canonical structural formatter `fmt_val`.
2. `gen.py` compositionally builds random well-typed 2-module programs (`Helper.roc` + `app.roc`) from seed `S`:
   - Synthesizes per-seed closed tag unions (`Tag0`, `Tag1`) and 3–4 distinct multi-field record schemas mixing padding-sensitive scalar types (`U8`, `Bool`, `U64`), refcounted heap & SSO strings (`Str`), `List(U64)`, nested records, tuples, and nested tag unions, with extra fields sorting before, between, and after the shared row-polymorphic core fields.
   - Emits cross-module row-polymorphic helpers in `Helper.roc` (`upd_k`, `upd_lbl`, `upd_nums`, `upd_multi`, `drop_k`, `split_kl`, `apply_poly`, `apply_twice`, `apply_rec`, `fold_rec`, `make_updater`, `list_probe`, `loop_scan`).
   - Compositionally builds `K` cases per seed, sequencing record construction, local/nested/chained `{ ..r, ... }` updates, cross-module row-polymorphic updates and HOF record-updating closures, `..rest` extraction, nested `match` expressions (list rest patterns `[first, .. as mid, last]` / `[.. as init, last]`, `as`-bindings, disjoint `|` or-patterns, and `if` guards that can fail after binding heap values), `while`/`for` loops with `var $...`, mixed structural reassignment, `break`/`return`, and lists of closures capturing `$var` snapshots & destructured heap values invoked after further mutations.
   - Observes pre-mutation snapshots alongside updated/loop/match/closure outputs via generated canonical `show_*` functions matching `ref_eval.fmt_val` byte-for-byte.
3. `driver.py` runs `roc check --no-cache` and all five native configs (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`), compares every output line against `ref_eval.expected_lines(prog)`, and automatically reduces any failure (isolating a single failing case, shrinking watched observations, dropping unneeded statements, and pruning unused `Helper.roc` functions) into `out/fuzz/<seed>/min/`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | executable entry point (`selftest`, `check`, `fuzz`, `gen`, `reduce`) |
| `ref_eval.py` | typed AST, pure-Python reference evaluator, and canonical value formatter |
| `gen.py` | compositional random typed AST generator and 2-module Roc emitter (`Helper.roc` + `app.roc`) |
| `driver.py` | 5-config + `roc check` differential oracle, unit checks, fixture runner, and automatic reducer |
| `tests/*/` | focused regression fixtures checked by `selftest` |
| `RULES.md` | formal rules checked by the model, mapped to `design.md` and `src/` |

## Rules and format

- `RULES.md`: all rules checked (`REC-UPDATE`, `ROW-POLY`, `PAT-NESTED`, `GUARD-CLEANUP`, `MUT-LOOP-CTRL`, `CLOSURE-SNAP`, `BACKEND-AGREE`, `NOPANIC`).
- There is no `FORMAT.md`: the model is purely black-box and reads no compiler dump.

## Limits

- Native configs only (no wasm32 target).
- Generates only well-typed programs; ill-typed error-recovery diagnostics are covered by `models/error-recovery/`.
- Top-level `|` or-patterns only (Roc does not yet implement nested `|` alternatives inside subpatterns) and mutually disjoint alternatives to avoid redundant-pattern ambiguity.
- Uses `break` and `return` for loop early exit (Roc has no `continue` keyword).

## Bugs found

Found during the initial 15-seed fuzz sweep (`fuzz 15 --seed 1`, 8 cases/seed; 14/15 ok, 1 NEW):

- **NEW (`dev` on seed 2, also observed in `run-interp` on seeds crossing the `LirStore.local_ids` capacity-doubling threshold)**:
  `panic: guarded list invalidated: LirStore.local_ids: span element access` in `src/lir/str_append.zig:164` (`cloneJoinReturn` called from `interceptStmt` during `post-check / lir_passes`).
  `cloneJoinReturn` holds a borrowed `args` span into `LirStore.local_ids` across LIR cloning/emission calls that can grow and reallocate `LirStore.local_ids`, invalidating `args` before `GuardedList.at(args, 0)` reads it (use-after-realloc). Reproducer saved in `out/fuzz/2/min/`.
