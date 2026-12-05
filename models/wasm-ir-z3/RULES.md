# Rules — `wasm-ir-z3`

This model checks two layers of Roc's `--opt=native` WebAssembly 32-bit IR and code generation pipeline (see `roc-lang/roc#13684`):

## 1. WasmIR / WasmOpt / WasmControlFlow / WasmFastPaths (`verify_wasm_ir.py`)

31 Z3 `unsat` bitvector/array equivalence obligations (`W1`–`W31`), including:

| Rule family | Checked property |
|---|---|
| Structured control flow (`W1`, `W3`, `W30`, `W31`) | Zero-flag structured `join` (`block`/`loop`) equivalence against flag-loop state machines; dense `br_table` unsigned-subtract index normalization (`min_k <=s v <=s max_k` iff `(v - min_k) <u span`); common-tail local-copy hoisting across `if`/`else`; tail `br_if 0` diamond to branchless `select` and `select(a, b, i32.eqz(c)) == select(b, a, c)`. |
| Boolean & comparison folding (`W2`, ...) | Redundant `& 0xFF`, `== 1`, `== 0`, and `eqz(eqz(c))` elimination on Wasm `i32` comparison outputs in `{0, 1}`. |
| Arithmetic & overflow-freedom (`W29`, ...) | Even-plus-one `(x << 1) + 1 == (x << 1) | 1` with zero unsigned overflow; strength reductions and address-offset folds. |
| Fast-path memory & loops (`W28`, ...) | Counted 8-byte and 16-byte struct-fill loops and linear-memory copy/store equivalences. |

## 2. WasmCert-Aligned WasmCodeGen Invariants (`verify_wasm_codegen.py`)

5 Z3 `unsat` proofs aligned with WasmCert-Coq / Wasm 2.0 semantics for `src/backend/wasm/WasmCodeGen.zig`:

| Rule | Checked property |
|---|---|
| `wasm32.i64_uadd_trap` | `i64.lt_u(i64.add(a, b), a)` triggers iff 65-bit unsigned sum overflows `2^64`. |
| `wasm32.i64_sadd_trap` | `i32.ne(i64.lt_s(a + b, a), i64.lt_s(b, 0))` triggers iff 65-bit signed sum overflows `[-2^63, 2^63 - 1]`. |
| `wasm32.i64_ssub_trap` | `i32.ne(i64.lt_s(a, a - b), i64.lt_s(b, 0))` triggers iff 65-bit signed difference overflows `[-2^63, 2^63 - 1]`. |
| `wasm32.simd128_swizzle_nibble_in_bounds` | High-nibble index `byte >> 4` is strictly `< 16` for all 256 byte values, so Wasm `i8x16.swizzle` out-of-bounds zeroing never silently triggers on UTF-8 high-nibble classification. |
| `wasm32.linear_memory_stack_alignment` | `align16(sp - size)` preserves 16-byte stack alignment and never overlaps the caller's linear-memory frame. |
