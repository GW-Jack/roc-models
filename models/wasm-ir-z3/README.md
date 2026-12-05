# `wasm-ir-z3` model

Standalone Z3 formal verification suite for Roc's `--opt=native` WebAssembly 32-bit IR (`WasmIR`), optimizer (`WasmOpt`), structured control flow (`WasmControlFlow`), fast paths (`WasmFastPaths`), and `WasmCodeGen` (`roc-lang/roc#13684`).

## Requirements

- Python 3.10+
- `z3-solver` (`pip install z3-solver`; verified with Z3 5.1.0)
- No `roc` binary required.

## Quick start

```bash
./run.sh selftest
```

Run individual suites:

```bash
./run.sh ir
./run.sh codegen
```

## How it works

1. `verify_wasm_ir.py` proves 31 `WasmIR`/`WasmOpt`/`WasmControlFlow`/`WasmFastPaths` rewrite rules (`W1`–`W31`) return `unsat` over all 32-bit and 64-bit bitvectors and linear-memory array states.
2. `verify_wasm_codegen.py` proves 5 WasmCert-aligned invariants for `src/backend/wasm/WasmCodeGen.zig`: flagless `i64` checked add/sub trap equivalence, `i8x16.swizzle` UTF-8 high-nibble bounds safety, and 16-byte linear-memory stack-slot alignment.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | Entry point (`selftest`, `ir`, `codegen`) |
| `verify_wasm_ir.py` | 31 Z3 `unsat` proofs for `WasmIR`, `WasmOpt`, `WasmControlFlow`, and `WasmFastPaths` |
| `verify_wasm_codegen.py` | 5 WasmCert-aligned Z3 proofs for `WasmCodeGen.zig` |
| `RULES.md` | Inventory of verified rules and invariants |

## Limits

- Proofs verify the algebraic, bitvector, control-flow, and memory equations behind each WasmIR rewrite and lowering sequence; end-to-end execution parity of emitted `.wasm` binaries is tested separately by `models/wasm-dev-diff/` and `models/backend-diff/`.
