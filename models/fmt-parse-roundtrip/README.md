# fmt-parse-roundtrip model

A formal property model and compositional fuzzer for Roc's formatter (`roc fmt`) and parser round-trip invariants. It
generates well-typed, runnable Roc programs composed from small typed constructs, applies compositional formatting and
comment stressors (plus an aggressive `--mut-syntax` minimal-whitespace/layout mode), and checks five invariants on
every program: no crash or file truncation (`F1`), parse and check preservation (`F2`), byte-for-byte idempotence and
`--check` agreement (`F3`), exact runtime semantic preservation (`F4`), and comment preservation across tricky grammar
positions (`F5`). It talks to the compiler as a black-box CLI oracle (`roc fmt`, `roc fmt --stdin`, `roc fmt --check`,
`roc check`, `roc test`, `roc run`), always operating on temporary copies so source files are never mutated in place.

## Requirements

- Python 3.10 or later, standard library only.
- A `roc` binary (`zig build roc` in a `roc` checkout). No `dev_diagnostics` variable is read; a Debug build turns
  compiler invariants into panics the model catches.

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check path/to/program.roc
```

```bash
./run.sh fuzz 25 --seed 1
```

```bash
./run.sh fuzz 25 --seed 1 --mut-syntax
```

```bash
./run.sh gen 1
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). Output goes
to `out/`.

## How it works

1. `gen.py` builds a well-typed, terminating, crash-free Roc program (headerless default app with top-level `expect`s
   and `main!`) by recursively composing small typed constructs: `I64`, `U64`, `Dec`, `Str`, `Bool`, `List`, tuples,
   structural records and updates, structural tag unions, `Try(..., [Oops])`, nominal types (`:=` and `::`) with
   methods, polymorphic functions with `where` clauses, lambdas, `if`/`else if`/`else` (both braced and braceless),
   `match` with `if` guards and `|` alternatives, bounded `while`/`for` loops with `var $x`, `??`/`?`, pipe `|>` chains,
   chained arithmetic/comparison/boolean operators, numeric literals (`0x`, `0b`, `0o`, underscores, `.I64`/`.U64`/`.Dec`),
   and strings with escapes, `\u(...)` unicode escapes, `"${...}"` interpolations, and `\\` multiline strings.
2. The compositional renderer perturbs whitespace, indentation, blank lines, parenthesization, and injects uniquely
   tagged `# c<N>` comments at valid AST boundaries. With `--mut-syntax`, it applies aggressive minimal-whitespace,
   tight-delimiter, CRLF (`\r\n`), missing-EOF-newline, and tricky-comment layouts (and in selftest, also tests
   malformed syntax to confirm `roc fmt` never crashes or truncates a file on parse error).
3. `driver.py` copies each program into a fresh temporary directory and checks `F1`–`F5`:
   - Runs `roc check` on `p`.
   - Runs `roc fmt` on a temporary copy (`fmt_file(p)`) and `roc fmt --stdin` (`fmt_stdin(p)`), checking no crash,
     no truncation, non-mutation on failure, and byte-for-byte file/stdin equality (`F1`).
   - Runs `roc fmt --check` on `p` (verifying agreement with `fmt(p) == p`) and on `fmt(p)` (verifying exit 0), plus a
     second `roc fmt` pass verifying `fmt(fmt(p)) == fmt(p)` byte-for-byte (`F3`).
   - Runs `roc check` on `fmt(p)` verifying 0 errors when `p` had 0 errors (`F2`).
   - Runs `roc run --opt=interpreter` (and `roc test --opt=dev` when `expect`s are present) on both `p` and `fmt(p)` and
     verifies exact stdout and exit-code equality (`F4`).
   - Verifies that every generated comment marker `c<N>` survives in a `#` comment in `fmt(p)` in the original order
     (`F5`).
4. Any failing seed is saved under `out/fuzz/fail/<seed>/` with `orig.roc`, `fmt1.roc`, `fmt2.roc`, and `report.txt`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | executable entry point (`selftest`, `fuzz`, `check`, `gen`) |
| `gen.py` | compositional typed Roc generator and formatting/comment stressor |
| `driver.py` | `F1`–`F5` oracle, CLI commands, and self-tests |
| `RULES.md` | formal definitions of `F1`–`F5` mapped to compiler source |
| `README.md` | this overview |

## Rules and format

- `RULES.md`: the five invariants (`F1`–`F5`), mapped to `src/fmt/`, `src/parse/`, `src/cli/`, and `docs/langref/`.
- There is no `FORMAT.md`: the model reads no compiler dump.

## Limits

- Generated programs are single-file headerless apps (`main!`, `expect`, local nominal/structural types) and do not
  exercise multi-module headers (`app [...]`, `package [...]`, `platform [...]`) or `roc: "..."` version-pin upgrades
  in `roc fmt`.
- Semantic preservation (`F4`) evaluates via `--opt=interpreter` (plus `roc test --opt=dev` for `expect`s); backend
  codegen differences are out of scope (see `models/backend-diff/`).
- Comment preservation (`F5`) checks that generated comment markers survive in `#` comments in order; it does not
  enforce exact column alignment or internal comment whitespace beyond marker preservation.
- When `check FILE.roc` is run on an arbitrary external file that does not define `main!` or `expect`, `F4` evaluation
  is skipped if not applicable; files that rely on external relative imports or platforms outside the temp copy directory
  are checked in a temporary copy placed alongside or copied with their file contents.

## Bugs found

*(Updated as issues are discovered during fuzzing.)*
