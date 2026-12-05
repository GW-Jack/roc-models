# diagnostic-crash-fuzzer model

A compositional random-AST fuzzer targeting compiler crashes, panics, invariant violations, `unreachable` hits,
and signals (SIGSEGV / SIGABRT) on malformed, partially-annotated, and edge-case ill-typed Roc programs across
`roc check`, `roc test`, `roc build --opt=dev --specialize=no`, and `roc build --opt=speed --specialize=yes`
(plus optional `--opt=speed --specialize=no` and other modes).

Unlike handwritten scenario catalogs, `gen.py` builds 1-module (`app.roc`) and 2-module (`Helper.roc` + `app.roc`)
programs by randomly composing small language building blocks — `dbg`, unannotated destructuring bindings, string
interpolation, `Json.to_str`/`Json.parse`, polymorphic constants, `where` clauses, opaque `::` types, recursive
nominals, circular aliases, `var`/`for` loops, `?`, `expect` blocks, dead helpers, and `main!` — then `driver.py`
checks Property D1 and automatically AST-delta-reduces every crashing seed into `out/fuzz/<seed>/min/`.

## Requirements

- Python 3.10 or newer (standard library only).
- A `roc` compiler binary (Debug `zig build roc` for full invariant/assertion coverage, or ReleaseFast). Programs
  use the built-in default platform so no separate platform host needs to be compiled.

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh fuzz 40 --seed 1
```

```bash
./run.sh gen 1
```

```bash
./run.sh check tests/ill-typed-single
```

```bash
./run.sh reduce 1
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`).
Output goes to `out/`.

## How it works

1. **Compositional AST generation (`gen.py`)**:
   Each seed deterministically constructs either a 1-module (`app.roc`) or 2-module (`Helper.roc` + `app.roc`)
   structured AST by recursively composing small language constructs:
   - `dbg` expressions and statements on arbitrary subexpressions (valid values, invalid fields `x.missing`,
     loop-captured `$var`s, closures, undefined names, unannotated bindings).
   - Unannotated destructuring let-bindings (`Ok(x) = e`, `Err(e) = x`, `{ a, ..rest } = e`, `(a, b) = e`, and
     `[h, .. as t]` in `match`/`for`/let positions) paired with polymorphic, open-union, `Json.parse`, or wrong-type RHS.
   - String interpolation `"..${e}.."` with `Str`, zero-arg functions `|| "a"`, 1-arg functions `|x| x`, undefined
     names, records, tags, `Try`, or nested expressions.
   - `Json.to_str(e)`, `Json.to_str_try(e)`, and `Json.parse(s)` on records holding functions, recursive nominals,
     open tag unions, `Try`, tuples, closures, and opaque `::` types.
   - Unannotated functions returning tag unions, records, closures, `if`, `match`, or `?` on non-`Try` values.
   - Tuples and records combining polymorphic constants (`[]`, `Ok(1)`, `Dict.empty()`, `|x| x`) with undefined names
     and type errors.
   - `where` clauses with valid constraints, wrong arity, missing methods, wrong/unbound receivers, or cyclic constraints.
   - Cross-module `Helper.roc` + `app.roc` programs with opaque `::` internal access, missing module members, broken
     imports, and circular type aliases.
   - `expect` blocks, `main!`, and unused dead helper functions (`dead0`, `dead1`).

2. **Parallel oracle (`driver.py`)**:
   Runs the 4 compiler invocations (`check`, `test`, `build-dev`, `build-speed`; plus optional `build-speed-boxy`,
   `build-dev-spec`, `test-speed` via `--commands`) in a bounded worker pool (`-j`), deletes build binaries after each
   run, classifies every run against Property D1 ([RULES.md](RULES.md)), records all seeds to `out/fuzz/results.tsv`,
   and deduplicates crashes by `(cmd, status, normalized_panic_line, top_frame)`.

3. **Automatic AST-aware delta reduction (`driver.py`)**:
   Any crashing seed is saved to `out/fuzz/<seed>/orig/` and automatically minimized into `out/fuzz/<seed>/min/` by
   dropping `Helper.roc`, imports, `main!`, `expect`s, top-level defs, type declarations, nominal methods, `where`
   clauses, annotations, block statements, and simplifying subexpressions while preserving the exact crash signature.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | entry point (`selftest`, `fuzz`, `gen`, `check`, `reduce`) |
| `gen.py` | structured AST representation, Roc renderer, and compositional generator |
| `driver.py` | command runner, D1 panic/signal classifier, parallel fuzz loop, and AST delta reducer |
| `RULES.md` | Property D1 specification and classification rules |
| `tests/clean-single/` | well-formed single-module fixture (`clean`) |
| `tests/clean-two-mod/` | well-formed 2-module fixture with opaque `::` and recursive nominal (`clean`) |
| `tests/ill-typed-single/` | ill-typed single-module fixture verifying clean diagnostics (`diag`) |
| `tests/ill-typed-two-mod/` | ill-typed 2-module fixture with opaque access & cyclic alias (`diag`) |
| `out/fuzz/results.tsv` | per-seed results from the last fuzz run |
| `out/fuzz/<seed>/min/` | delta-reduced minimal reproducer, `report.txt`, and failing command logs |

## Rules

- [RULES.md](RULES.md): Property D1 and panic/signal classification rules.

## Limits

- Does not run compiled binaries (focuses strictly on compile-time crashes/panics/SIGSEGVs during `check`, `test`,
  and `build`).
- Uses headerless default-platform apps and local type modules (`Helper.roc`); custom platform headers and external
  package URLs are not generated.
- Does not verify diagnostic wording or error-count agreement across modes (see `models/error-recovery/` for
  cross-mode error-agreement checks).

## Bugs found

- **Unannotated function destructuring `Json.parse` crashes both Boxy and Monotype lowering** (seeds `4`, `17`, `25`,
  `29`, `38` in `./run.sh fuzz 40 --seed 1`, minimized to 5 lines in `out/fuzz/17/min/app.roc`):
  - `check`, `test`, `build-dev`, `build-speed-boxy`: `Boxy lowering invariant violated: evidence named dictionary parameter 0 at depth 0, which worker a template (scope depth 0 of 1, 0 dictionaries, 0 sealed; evidence params:) does not have` at `src/postcheck/boxy/body.zig:9241:21 in scopeDictionary`.
  - `build-speed`: `postcheck invariant violated: checked requirement reference was absent from its lexical evidence chain` at `src/postcheck/monotype/lower.zig:56670:37 in materializeIndirectCheckedEvidenceRef`.

