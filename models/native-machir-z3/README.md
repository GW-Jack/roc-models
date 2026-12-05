# `native-machir-z3` model

Standalone Z3 formal verification suite for Roc's `--opt=native` MachIR/MachOpt and declarative ISLE lowering pipeline (`roc-lang/roc#13684`). Proves bit-exact value, trap, and frame equivalence over all 64-bit / 128-bit / 256-bit machine states for:

1. **Declarative ISLE lowering rules** (`isle_verify_gen.py`) across `aarch64`, `x86_64`, `riscv64`, and `arm32` (`isa/<isa>/lower.isle`).
2. **MachOpt & AArch64 peephole / codegen rewrites** (`verify_peepholes.py`, 350 Z3 `unsat` obligations).
3. **CEGIS branchless/flagless superoptimizer** (`cegis_superopt.py`) synthesizing and proving minimal 1–4 op sequences for Roc primitives.

## Requirements

- Python 3.10+
- `z3-solver` (`pip install z3-solver`; verified with Z3 5.1.0)
- No `roc` binary required for `selftest`. To verify a live `roc` checkout's `lower.isle` files directly, pass `--isa-root "$ROC_REPO/src/backend/native/isa"`.

## Quick start

```bash
./run.sh selftest
```

Run individual suites or point `isle` at a `roc` checkout (e.g., `roc-lang/roc#13684`):

```bash
./run.sh isle --isa-root "$ROC_REPO/src/backend/native/isa"
./run.sh peepholes
./run.sh superopt
```

## How it works

Each lowering rule and rewrite is encoded into Z3 bitvector/array formulas (`QF_BV` / `QF_ABV`) comparing the canonical Roc LIR specification against the lowered or optimized machine instruction sequence. A proof succeeds only when Z3 returns `unsat` (zero counterexamples across every possible input bit-pattern and architectural flag state).

## Layout

| Path | What it is |
|---|---|
| `run.sh` | Entry point (`selftest`, `isle`, `peepholes`, `superopt`) |
| `isle_verify_gen.py` | VeriISLE-style S-expression parser, Z3 verifier, and deterministic Zig descriptor generator |
| `verify_peepholes.py` | 350 Z3 `unsat` proofs for `MachOpt.zig`, `AArch64Peephole.zig`, and `AArch64CodeGen.zig` |
| `cegis_superopt.py` | Offline Z3 CEGIS superoptimizer for flagless overflow & small-`Str` / tag-niche primitives |
| `isa/<isa>/lower.isle` | Vendored declarative ISLE lowering rules (`aarch64`, `x86_64`, `riscv64` synced with PR `#13684`, plus `arm32`) |
| `RULES.md` | Inventory of verified rules and invariants |

## Limits

- `verify_peepholes.py` models each rewrite rule directly in Python/Z3 rather than parsing `MachOpt.zig` or `AArch64Peephole.zig`; correspondence between a Zig pass and its Z3 formula is checked by inspection and differential testing (see `models/backend-diff/`).
- `isle_verify_gen.py` parses and verifies the actual `lower.isle` S-expression source files directly, including against a live `roc` checkout via `--isa-root`.
