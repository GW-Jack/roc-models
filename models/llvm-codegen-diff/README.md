# llvm-codegen-diff

A compositional differential oracle targeting **LLVM backend codegen bugs** (`MonoLlvmCodeGen.zig`, `SlotLifetimes.zig`, `ValuePlan.zig`) against the Dev native backend (`LirCodeGen.zig`), the Interpreter, and a pure-Python reference evaluator (`ref_eval.py`) across both Monotype (`--specialize=yes`) and Boxy (`--specialize=no`), both `-O3` (`--opt=speed`) and `-Oz` (`--opt=size`), and both native and `wasm32` targets.

## What it tests

Every generated program is a 2-module Roc program (`Helper.roc` + `app.roc`) composed from typed AST primitives that directly exercise five LLVM codegen landmine surfaces:

1. **Slot lifetimes & stack coloring (`SlotLifetimes.zig`)**: multiple large aggregate locals (>32–140 bytes) passed by address to out-of-line `Helper` calls and RC helpers, mutated across re-entered `while`/`for` loops, nested `if`/`match` joins, early `break`/`return`, and **deferred string-match captures** (`"pre${a}mid${b}"`, `"pre${a}mid${b}end"`, `"${a}:${b}:${c}"` with guards and non-backtracking semantics).
2. **ABI & calling-convention stress (`ValuePlan.zig`, arm64 & wasm32)**: 10–14 parameter out-of-line functions mixing `U8`, `U16`, `U32`, `I64`, `U64`, `U128`, `I128`, `F32`, `F64`, `Dec`, `U8x16`, `I16x8`, `Str`, `List(U64)`, padded structs, `{}` ZSTs, and nested tag unions returning large `sret` structs/unions; closures capturing mutated `$var` snapshots and large aggregates; polymorphic higher-order functions (`poly_apply_n`, `poly_swap`) exercising Boxy vs Monotype; and self/mutual tail recursion (`musttail`) carrying large aggregates.
3. **Nested tag unions, unwritten tail padding, & big switches**: `Try([A(U8), B(U128, Str), C({ x: U8, y: U64, z: U8 })], [E1(Dec), E2(U8, U8, U8), E3])` copied through records and lists and compared with `==`, 16-tag mixed-payload unions (`Mix16`), 264-tag payloadless `BigEnum` switches, and sparse signed `I64` switches (`I64_MIN`..`I64_MAX`).
4. **Zero-sized types & single-tag nominal wrappers**: `{ a: {}, b: U8, c: {}, d: U128, e: Str, f: {} }`, `Box({})`, `List({})`, `WrapZst := [WrapZst({})]`, and `WrapBig := [WrapBig(U128, Str)]`.
5. **Cross-module out-of-line boundaries & runtime barrier**: every generated literal and loop/recursion bound depends on a runtime-opaque `seed` (`args.len() * 0` natively; hosted `Runtime.seed!()` on wasm32) so LLVM cannot constant-fold away the calls, switches, or stack frames.

## Configurations & properties

By default, every program runs with `ROC_VERIFY_ARC=1` across all 9 configurations:

| Config | Target | Opt | Specialize | Role |
|---|---|---|---|---|
| `run-interp` | native | `interpreter` | `no` | Interpreter reference |
| `dev` | native | `dev` | `no` | Native Dev backend (Boxy) |
| `dev-spec` | native | `dev` | `yes` | Native Dev backend (Monotype) |
| `speed` | native | `speed` | `yes` | LLVM `-O3` Monotype |
| `speed-boxy` | native | `speed` | `no` | LLVM `-O3` Boxy |
| `size` | native | `size` | `yes` | LLVM `-Oz` Monotype |
| `size-boxy` | native | `size` | `no` | LLVM `-Oz` Boxy |
| `wasm-speed` | `wasm32` | `speed` | `yes` | LLVM wasm32 `-O3` Monotype |
| `wasm-size-boxy` | `wasm32` | `size` | `no` | LLVM wasm32 `-Oz` Boxy |

Properties checked (see [RULES.md](RULES.md)):
- **L1**: Clean `roc check --no-cache` and clean compilation across all 9 configs with `ROC_VERIFY_ARC=1`.
- **L2**: Crash-free and trap-free execution across all 9 configs.
- **L3**: Exact byte-for-byte output agreement across `ref_eval.py` (or `expected.txt`) and all 9 configs.
- **L4**: Exact `wasm_alloc_count == wasm_dealloc_count` on `wasm-speed` and `wasm-size-boxy`.

## Usage

```bash
# Run self-tests (ref_eval unit checks, all 5 fixtures in tests/, and 2-seed fuzz sanity)
ROC=/path/to/roc ./models/llvm-codegen-diff/run.sh selftest

# Fuzz 20 compositional 2-module programs starting at seed 1
ROC=/path/to/roc ./models/llvm-codegen-diff/run.sh fuzz 20 --seed 1

# Run a subset of configs (e.g. native LLVM vs Dev only)
ROC=/path/to/roc ./models/llvm-codegen-diff/run.sh fuzz 20 --seed 1 --configs dev,dev-spec,speed,speed-boxy,size,size-boxy

# Check one or more fixture directories
ROC=/path/to/roc ./models/llvm-codegen-diff/run.sh check ./models/llvm-codegen-diff/tests/slot-lifetimes-loops

# Print generated Helper.roc, app.roc, and ref_eval expected output for a seed
./models/llvm-codegen-diff/run.sh gen 1

# Reduce a failing seed into out/fuzz/seed-<S>/min/
ROC=/path/to/roc ./models/llvm-codegen-diff/run.sh reduce 1
```

Environment variables:
- `ROC`: path to the `roc` compiler binary (resolved automatically via `transport/env.sh` when unset).
- `ZIG`: path to `zig` for on-demand compilation of `platform/host.zig` (default: `zig`).
- `NODE`: path to `node` for executing compiled `.wasm` modules via `run_wasm.mjs` (default: `node`).
- `JOBS`: number of parallel config builds per program (default: `4`).
- `TIMEOUT`: per-command timeout in seconds (default: `180`).

Passing seed temp directories and compiled binaries are cleaned up automatically unless `--keep` is passed. Failing seeds and their automatically reduced minimal reproducers are saved under `out/fuzz/seed-<S>/` and `out/fuzz/seed-<S>/min/`.
