# Rules

Each rule is a black-box judgment checked by `wasm-dev-diff` on every 2-module Roc program (`Helper.roc` + `app.roc`, sharing the exact same `compute : U64 -> Str` logic across wasm32 and native), mapped to `design.md` and the compiler/runtime implementation in the `roc` repository.

Every program is checked with `roc check --no-cache` and compiled + executed across six configurations:

- Native reference configs:
  - `native-dev`: `roc build --opt=dev --specialize=no --no-cache`
  - `native-speed`: `roc build --opt=speed --specialize=yes --no-cache`
- WebAssembly 32-bit configs (linked against the self-contained `platform/host.zig` compiled to `<OUT>/host_cache/host.wasm`):
  - `wasm-dev`: `roc build --target=wasm32 --opt=dev --specialize=no --no-cache`
  - `wasm-dev-spec`: `roc build --target=wasm32 --opt=dev --specialize=yes --no-cache`
  - `wasm-speed`: `roc build --target=wasm32 --opt=speed --specialize=yes --no-cache`
  - `wasm-size-boxy`: `roc build --target=wasm32 --opt=size --specialize=no --no-cache`

## W1: Clean build and link across all wasm32 and native configurations

Building `app.roc` (with `Helper.roc`) must succeed with exit code 0 and produce a valid executable or `.wasm` module across `wasm-dev`, `wasm-dev-spec`, `wasm-speed`, `wasm-size-boxy`, `native-dev`, and `native-speed` with zero compiler panics, invariant assertions, SIGSEGV, or wasm surgical-linker errors.

- `design.md` "Backends", "Dynamic Values In LIR", "Specialization", and "Every Rejection Is Explicit Recovery".
- `src/backend/wasm/`, `src/backend/llvm/`, `src/build/link/`.

## W2: Trap-free WebAssembly execution

Instantiating each compiled `.wasm` module in Node (`run_wasm.mjs`), calling `wasm_reset_alloc_counts()`, calling `wasm_main()`, reading `wasm_result_len()` bytes from linear memory, and calling `wasm_free_result()` must complete without WebAssembly traps (out-of-bounds memory access, `unreachable`, stack overflow, indirect call signature mismatch) or `roc_panic` / `roc_crashed`.

- `design.md` "Backends" and "Dynamic Values In LIR" (32-bit word width, shadow stack, 32-bit descriptors, padded record layouts, 128-bit `U128`/`I128`/`Dec` ABI, tail-call lowering).
- `src/backend/wasm/`, `src/builtins/str.zig`, `src/builtins/list.zig`, `src/builtins/compiler_rt_128.zig`.

## W3: Byte-for-byte wasm32 vs native semantic parity

The UTF-8 `Str` returned by `wasm_main()` on every wasm32 configuration (`wasm-dev`, `wasm-dev-spec`, `wasm-speed`, `wasm-size-boxy`) must match the native reference (`native-dev` and `native-speed`, which must also agree with each other) byte-for-byte.

Covers:
- 32-bit vs 64-bit record padding and alignment (`{ a: U8, b: U64, c: U8, d: U128 }`, 12–20 field wide records),
- nested recursive nominal tag unions (`Chain`, `Tree`) with derived `is_eq`,
- boxed zero-sized types (`Box({})`),
- 128-bit `U128`/`I128`/`Dec` arithmetic and formatting,
- cross-module calls, mutual tail recursion, and self-tail recursion (`roc-lang/roc#13356`),
- `List` & `Str` operations including seamless slices, `drop_last`, `append`, `concat`, `split_on`, list rest patterns `[a, .. as mid, b]`, and string patterns with delimiters & `if` guards (`roc-lang/roc#13426`, `#13020`),
- `Dict` operations observed canonically/order-independently (so runtime hash seed differences between native and wasm32 never cause false positives),
- higher-order & polymorphic Boxy closures, derived `is_eq`/`to_hash`/structural `Str.inspect` and custom `to_inspect`, and `for`/`while`/`var $...` loops.

- `design.md` "Dynamic Values In LIR", "Specialization", "Tail Calls", and "Ownership".

## W4: Exact wasm32 ARC memory balance (`allocs == deallocs`)

After `wasm_reset_alloc_counts()`, running `wasm_main()`, reading the returned UTF-8 string bytes, and releasing the returned `RocStr` via `wasm_free_result()`, every wasm32 configuration must report `wasm_alloc_count() == wasm_dealloc_count()` (with no refcount underflow in `wasm_free_result()`).

This catches any wasm32-specific ARC leak (`allocs > deallocs`), over-retain (shared refcount > 1 on returned `Str`), or double-free (`allocs < deallocs` or refcount underflow), including across heap strings, seamless-slice returns, nested `List(List(U8))` `drop_last`, recursive tag unions, wide records, closures, and `Dict` allocations.

- `design.md` "Ownership", "RcEffect", and "Dynamic Values In LIR".
- `src/lir/arc_solve.zig`, `src/builtins/str.zig`, `src/builtins/list.zig`, `src/builtins/utils.zig`.
