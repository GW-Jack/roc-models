# Wasm-dev-diff model

A black-box differential oracle for Roc's WebAssembly 32-bit backend, surgical linker, 32-bit ABI/layout lowering, and ARC memory management. It builds a minimal self-contained freestanding wasm32 host on demand via `zig`, generates compositional 2-module Roc programs (`Helper.roc` + `app.roc`) whose exact `compute : U64 -> Str` logic executes on both wasm32 and native targets, and verifies build cleanliness (`W1`), trap-free execution (`W2`), byte-for-byte semantic parity against native reference builds (`W3`), and exact allocation/deallocation balance (`W4`) across `wasm-dev`, `wasm-dev-spec`, `wasm-speed`, and `wasm-size-boxy`.

## Requirements

- Python 3.10 or later, standard library only.
- Zig (`zig`, set `ZIG` to override) to compile `platform/host.zig` on demand into `out/host_cache/host.wasm`.
- Node.js (`node`, set `NODE` to override) to instantiate and run compiled `.wasm` modules via `run_wasm.mjs`.
- A `roc` binary (`zig build roc` in a `roc` checkout). No `dev_diagnostics` variable is read; a Debug build turns compiler invariants into panics that `W1` catches directly.

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check tests/padded-wide-records
./run.sh check tests/*/
```

```bash
./run.sh fuzz 15 --seed 1
```

```bash
./run.sh gen 1 --target wasm
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). `JOBS` (default 4) controls how many compiler configs run in parallel per program. All build caches (`out/host_cache/host.wasm`) and run output go into `out/`.

`fuzz` accepts `N` (default 15), `--seed S` (program `i` uses seed `S + i`), `--configs a,b,...`, `--no-reduce`, and `--keep`. It exits nonzero when a violation or generator error is found, and automatically reduces failing programs into `out/fuzz/<seed>/min/`.

## How it works

1. **On-demand self-contained wasm32 host**: `driver.py` compiles `platform/host.zig` with `zig build-obj -target wasm32-freestanding -OReleaseSmall -fPIC -ffunction-sections -fdata-sections -fcompiler-rt` into `out/host_cache/host.wasm` (no committed binaries). The host implements Roc's size-prefix allocator (`roc_alloc`, `roc_dealloc`, `roc_realloc`), runtime callbacks (`roc_dbg`, `roc_expect_failed`, `roc_crashed`), deterministic `roc_runtime_seed`, and exports `wasm_main`, `wasm_result_len`, `wasm_free_result`, `wasm_reset_alloc_counts`, `wasm_alloc_count`, and `wasm_dealloc_count`.
2. **Compositional 2-module generator (`gen.py`)**: Randomly composes small typed constructs into `Helper.roc` (a type module defining nominal & structural types plus cross-module functions) and `app.roc` (`compute : U64 -> Str`):
   - **32-bit layout & alignment**: padded records (`{ a : U8, b : U64, c : U8, d : U128 }` and refcounted `PadRecStr`), per-seed wide records with 12–20 mixed-alignment fields (`WideRec`), nested recursive nominal tag unions (`Chain`, `Tree`), boxed ZSTs (`Box({})`), and 128-bit `U128`/`I128`/`Dec` ops.
   - **Cross-module & tail calls**: cross-module calls, mutual tail-recursive cycles, self-tail recursion (`#13356`), and polymorphic tail-recursive HOFs.
   - **Collections, slicing, and patterns**: `List` & `Str` ops including seamless slices (and seamless-slice return values), `drop_last` with alias uniqueness (`#13020`), `append`, `concat`, `split_on`, list rest patterns `[a, .. as mid, b]`, and string delimiter patterns with `if` guards (`#13426`).
   - **Dictionaries, closures, derived methods, and loops**: `Dict(Str, U64)` and `Dict(Helper.Item, Str)` (observed canonically/order-independently), higher-order/polymorphic Boxy closures capturing refcounted values, derived `is_eq`/`to_hash`/structural `Str.inspect` and custom `to_inspect`, and `for`/`while`/`var $...` loops (including `.iter().map(...).append(...)` and `.iter_rev()`).
   - Every generated program passes `roc check --no-cache` with zero errors and zero warnings.
3. **6-config differential & ARC balance oracle (`driver.py` + `run_wasm.mjs`)**:
   - Compiles the same `Helper.roc` + `compute : U64 -> Str` logic on `native-dev`, `native-speed`, `wasm-dev`, `wasm-dev-spec`, `wasm-speed`, and `wasm-size-boxy` (`W1`).
   - Executes every `.wasm` module in Node via `run_wasm.mjs`, which calls `wasm_reset_alloc_counts()`, runs `wasm_main()`, reads `wasm_result_len()` UTF-8 bytes from linear memory, frees the returned `RocStr` via `wasm_free_result()`, and reports `allocs` and `deallocs` (`W2`).
   - Compares every wasm32 output byte-for-byte against the native reference (`W3`) and asserts `allocs == deallocs` on every wasm32 config (`W4`).
4. **AST reducer**: Any failing seed is automatically shrunk (isolating a single failing output, pruning unreachable defs, shrinking sub-expressions and counts, and testing single-module collapse) into `out/fuzz/<seed>/min/`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | entry point (`selftest`, `check`, `fuzz`, `gen`, `reduce`) |
| `platform/main.roc` | minimal wasm32 test platform definition |
| `platform/Runtime.roc` | `Runtime.seed! : () => U64` hosted effect declaration |
| `platform/host.zig` | self-contained freestanding wasm32 host with allocation counters and `RocStr` cleanup |
| `run_wasm.mjs` | Node.js WebAssembly runner emitting structured result and alloc/dealloc counts |
| `gen.py` | compositional typed 2-module Roc program generator and emitter |
| `driver.py` | on-demand host builder, 6-config differential oracle, W1–W4 checker, and AST reducer |
| `tests/*/` | 5 selftest fixtures (`padded-wide-records`, `recursive-trees`, `cross-module-tail`, `str-list-patterns`, `closures-dict-loops`) |
| `RULES.md` | W1–W4 rules mapped to `design.md` and `src/` |

## Rules and format

- `RULES.md`: rules `W1`, `W2`, `W3`, and `W4` mapped to `design.md` and compiler sources.
- There is no `FORMAT.md`: the model is purely black-box and reads no compiler IR dump.

## Limits

- Checks `wasm32` (`--target=wasm32`), not `wasm32v1` or custom reserved-low-memory stack-overflow trapping.
- Native reference runs do not track native host allocation counts; `W4` (`allocs == deallocs`) is enforced on every wasm32 configuration.
- `Dict` values are observed order-independently (length, `contains`, commutative folds) so differences between native random hash seeding and wasm32's deterministic seed 0 do not produce false positives.

## Bugs found

No compiler bugs triggered in the initial 15-seed fuzz sweep (`seeds 1..15`, all 15 passed across all 6 configs with balanced wasm32 allocation counts).
