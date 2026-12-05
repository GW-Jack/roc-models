# Rules

Each rule is a black-box judgment checked by `llvm-codegen-diff` on every generated 2-module program (`Helper.roc` + `app.roc`) and every fixture under `tests/`, mapped to `design.md` and the compiler implementation in the `roc` repository. Paths are relative to the `roc` repository root; `design.md` sections are named rather than numbered.

Every program is checked with `roc check --no-cache` and executed across nine compiler configurations (all with `ROC_VERIFY_ARC=1`):
`run-interp` (`--opt=interpreter --specialize=no`), `dev` (`--opt=dev --specialize=no`), `dev-spec` (`--opt=dev --specialize=yes`), `speed` (`--opt=speed --specialize=yes`), `speed-boxy` (`--opt=speed --specialize=no`), `size` (`--opt=size --specialize=yes`), `size-boxy` (`--opt=size --specialize=no`), `wasm-speed` (`--target=wasm32 --opt=speed --specialize=yes`), and `wasm-size-boxy` (`--target=wasm32 --opt=size --specialize=no`).

## L1: Clean compilation without panic, ISel crash, or ARC verification failure

Every generated well-typed 2-module program must pass `roc check --no-cache` with zero errors and zero warnings, and compile cleanly with `ROC_VERIFY_ARC=1` across all nine configurations without LLVM ISel SIGSEGV/crash, LLVM bitcode verification failure, ARC verifier panic, invariant failure, or linker error.

- `src/backend/llvm/MonoLlvmCodeGen.zig`: LLVM IR lowering, bitcode generation, and target ISel.
- `src/backend/llvm/SlotLifetimes.zig`: `llvm.lifetime.start` / `llvm.lifetime.end` placement over `lir.StackPlan`.
- `src/backend/llvm/ValuePlan.zig`: SSA vs addressable slot representation, `view`/`part` aliasing, and callee ABI placement.
- `src/backend/dev/LirCodeGen.zig`: Native dev backend code generation.
- `design.md`: "LIR", "ARC", "Dynamic Values In LIR", "Specialization", and "Backend ABI".

## L2: Trap-free and crash-free execution

Every compiled native binary must exit cleanly with status 0 and no signal or runtime panic. Every compiled `.wasm` module must instantiate and run in Node (`run_wasm.mjs`) without WebAssembly trap, out-of-bounds memory access, `unreachable`, or `roc_panic` (including refcount underflow during `wasm_free_result`).

- `src/backend/llvm/MonoLlvmCodeGen.zig`
- `src/backend/dev/LirCodeGen.zig`
- `src/builtins/`

## L3: Exact byte-for-byte agreement with `ref_eval.py` across all nine configurations

Every configuration (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`, `size`, `size-boxy`, `wasm-speed`, `wasm-size-boxy`) must return the exact same UTF-8 output byte-for-byte as `ref_eval.py` (for generated programs) or `expected.txt` (for fixtures).

This catches silent miscompiles across:
- **Slot lifetimes & stack coloring (`SlotLifetimes.zig`)**: large aggregate locals (>32–140 bytes) whose addresses escape to out-of-line `Helper` calls and RC helpers, mutated across re-entered `while`/`for` loops, nested `if`/`match` joins, early `break`/`return`, and deferred string-match captures (`"pre${a}mid${b}"`, `"pre${a}mid${b}end"` with non-backtracking left-to-right semantics and guards).
- **ABI, calling conventions, & SSA/memory planning (`ValuePlan.zig`)**: 10–14 parameter out-of-line calls mixing `U8`, `U16`, `U32`, `I64`, `U64`, `U128`, `I128`, `F32`, `F64`, `Dec`, `U8x16`, `I16x8`, `Str`, `List(U64)`, padded structs, `{}` ZSTs, and nested tag unions returning large `sret` structs/unions; closures capturing mutated `$var` snapshots and large aggregates; polymorphic higher-order functions stressing Boxy (`--specialize=no`) vs Monotype (`--specialize=yes`); and self/mutual tail recursion (`musttail`) with large aggregates.
- **Nested tag unions, unwritten tail padding, & large switches**: `Try([A(U8), B(U128, Str), C({ x: U8, y: U64, z: U8 })], [E1(Dec), E2(U8, U8, U8), E3])` copied through records/lists and compared with structural `==`, 16-tag mixed-payload unions, 264-tag `BigEnum` switches, and sparse signed `I64` switches including `I64_MIN`/`I64_MAX`.
- **Zero-sized types & single-tag nominal wrappers**: `{ a: {}, b: U8, c: {}, d: U128, e: Str, f: {} }`, `Box({})`, `List({})`, `WrapZst := [WrapZst({})]`, and `WrapBig := [WrapBig(U128, Str)]`.

- `src/backend/llvm/SlotLifetimes.zig`
- `src/backend/llvm/ValuePlan.zig`
- `src/backend/llvm/MonoLlvmCodeGen.zig`
- `design.md`: "Dynamic Values In LIR", "Backend ABI", "Tail Call Optimization".

## L4: Exact allocation / deallocation balance on wasm32 LLVM targets

After `wasm_main()` returns the output `Str` and `wasm_free_result()` decrefs it (including seamless slices via `Str.drop_prefix`), the tracked freestanding allocator counts must balance exactly (`wasm_alloc_count == wasm_dealloc_count`) on both `wasm-speed` (`-O3` Monotype) and `wasm-size-boxy` (`-Oz` Boxy).

- `design.md`: "ARC" and "Ownership" under "Dynamic Values In LIR".
