# Str-iter-contract model

A pure black-box property-based differential formal model checking Roc's `Str` operations and `Iter` combinator pipelines end-to-end against an exact Python reference evaluator (`ref_eval.py`). It talks to the compiler only as a compositional program generator: it constructs random typed `Str` and `Iter` DAGs in headerless Roc apps, executes them across `--opt=interpreter`, `--opt=dev`, `--opt=speed`, `--specialize=yes`, and `--specialize=no`, and compares every output line against `ref_eval.py`.

## Requirements

- Python 3.10 or later, standard library only.
- A `roc` binary (`zig build roc` in a `roc` checkout). No `dev_diagnostics` variable is read; a Debug build turns compiler invariants into panics that the model catches directly.

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check tests/str-boundary-slices
./run.sh check path/to/program.roc
```

```bash
./run.sh fuzz 15 --seed 1
```

```bash
./run.sh gen 1
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). `JOBS` (default 3) controls how many compiler configs run in parallel per program. Output goes to `out/`.

`fuzz` accepts `N` (default 10), `--seed S` (program `i` uses seed `S + i`), `--suite all|str|iter`, `--cases K` (default 6), `--configs a,b,...`, `--keep`, and `--no-reduce`. It exits nonzero when a new disagreement (or generator error) is found.

## How it works

1. `gen.py` compositionally builds random typed DAG programs (never handwritten catalog scenarios):
   - **`str` suite**: combines top-level static compile-time `Str` constants and runtime `Str` roots (`Str.with_capacity`, `Str.from_utf8`, `Str.from_utf8_lossy`, runtime concats) hitting exact UTF-8 byte boundaries (`0, 1, 22, 23, 24, 25, 47, 48`), multi-byte UTF-8 (`é`, `中`, `🚀`), ASCII & Unicode whitespace (`" "`, `"\t"`, `"\n"`, `"\r"`, `"\u00A0"`, `"\u3000"`), seamless slices (`trim`, `trim_start`, `trim_end`, `drop_prefix`, `drop_prefix_caseless_ascii`, `drop_suffix`, `split_on`, `split_first`, `split_last`, `drop_first_bytes`, `drop_last_bytes`), unique in-place mutation chains (`reserve`, `concat`, `with_ascii_lowercased`, `with_ascii_uppercased`, `release_excess_capacity`), `replace_each`/`replace_first`/`replace_last`, `repeat`, `with_prefix`, `join_with`, string interpolation `"..${s}.."`, and non-backtracking string pattern matching (`match s { "exact" => ..., "pre${rest}" => ..., "${a}d${b}" => ..., "pre${_}d${tail}" => ... }`). Every watched snapshot and static constant is checked post-mutation for exact value, `count_utf8_bytes(s) == List.len(to_utf8(s))`, `is_empty`, and `from_utf8(to_utf8(s)) == Ok(s)` / `from_utf8_lossy(to_utf8(s)) == s` round-trips.
   - **`iter` suite**: builds branching `Iter` DAGs over `List.iter`, `List.iter_rev`, `Str.iter_utf8` (including seamless-sliced strings), `Dict.iter`, `Dict.iter_rev`, `Set.iter`, `Set.iter_rev`, `Iter.single`, `Iter.custom`, and `Range.iter` / `Range.iter_rev`, chaining 3–6 lazy adapters (`map`, `keep_if`, `drop_if`, `keep_oks`, `keep_errs`, `take_first`, `drop_first`, `step_by`, `with_index`, `prepended`, `append`, `concat`, `iter`) whose closures capture runtime heap `Str` and `List` values, and consuming both intermediate and tip bindings via `List.from_iter`, `Iter.collect`, `Dict.from_iter`, `Set.from_iter`, `Iter.fold`, `Iter.first`, `Iter.next`, `Iter.sum`, `Iter.product`, `Iter.min`, `Iter.max`, `Iter.len_if_known`, and short-circuiting `for` loops.
2. `ref_eval.py` evaluates every `Str` DAG under exact UTF-8 value semantics and every `Iter` DAG under exact lazy sequence + `len_if_known` semantics, producing the exact expected stdout lines.
3. `driver.py` runs `roc check --no-cache` and all five native configs (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`), diffs every output line against `ref_eval.py`, and automatically reduces any failing seed into `out/fuzz/<seed>/min/`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | entry point (`selftest`, `check`, `fuzz`, `gen`, `reduce`) |
| `ref_eval.py` | pure Python reference evaluator and IR dataclasses for `Str` and `Iter` DAGs |
| `gen.py` | compositional typed random DAG generator and Roc app emitter |
| `driver.py` | 5-config differential oracle, DAG reducer, unit checks, CLI commands |
| `tests/*/` | selftest fixtures covering SSO/heap boundaries, seamless slices, UTF-8 patterns, and branching heap-capturing iterators |
| `RULES.md` | rules checked by the model, mapped to `design.md` and `src/` |

## Rules and format

- `RULES.md`: all rules checked (`STR-VALUE`, `STR-UTF8-INVARIANT`, `STR-BOUNDARY-SLICE-ALIAS`, `STR-PATTERN`, `ITER-LAZY-SEMANTICS`, `ITER-DAG-CAPTURE-RC`, `BACKEND-AGREE`, `NOPANIC`).
- There is no `FORMAT.md`: the model is purely black-box and reads no compiler dump.

## Limits

- Native configs only (no wasm32 target).
- `Str.from_utf16_*` and `Str.from_utf32_*` decoders and effectful `Stream` pipelines are outside the scope of this model.
- `Dict.iter`/`Set.iter` order checks rely on `Dict.from_list`/`Set.from_list` (no removals), where `Builtin.roc` documents insertion/first-seen entry order.
