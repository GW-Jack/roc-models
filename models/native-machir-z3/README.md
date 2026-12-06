# `native-machir-z3` model

Standalone Z3 formal verification suite for Roc's `--opt=native` MachIR/MachOpt, Sail-structured ISA encoder generator, and declarative ISLE lowering pipeline (`roc-lang/roc#13684`). Proves bit-exact value, trap, encoding-bijection, and frame equivalence over all 32-bit / 64-bit / 128-bit / 256-bit machine states for:

1. **ISA instruction encoding bijections & codegen** (`gen_isa.py`, formerly `tools/isa_gen/gen_isa.py`): proves non-overlapping bijective 32-bit bit-field layouts for every `aarch64`, `riscv64`, and `arm32` instruction encoding and generates/verifies `encode.zig`, `meta.zig`, and `x86_64/generated/meta_windows.zig`.
2. **Declarative ISLE lowering rules** (`isle_verify_gen.py`) across `aarch64`, `x86_64`, `riscv64`, and `arm32` (`isa/<isa>/lower.isle`).
3. **MachOpt & AArch64 peephole / codegen rewrites** (`verify_peepholes.py`, 350 Z3 `unsat` obligations).
4. **CEGIS branchless/flagless superoptimizer** (`cegis_superopt.py`) synthesizing and proving minimal 1–4 op sequences for Roc primitives.

## Requirements

- Python 3.10+
- `z3-solver` (`pip install z3-solver`; verified with Z3 5.1.0)
- Optional: `zig` on `PATH` for `gen_isa.py --check-isa-root` / `--out-dir` (`zig fmt` normalization).
- No `roc` binary required for `selftest`. To verify a live `roc` checkout's generated `encode.zig`/`meta.zig`/`meta_windows.zig` and `lower.isle` files directly, pass `--check-isa-root` / `--isa-root "$ROC_REPO/src/backend/native/isa"`.

## Quick start

```bash
./run.sh selftest
```

Run individual suites or verify a `roc` checkout (e.g., `roc-lang/roc#13684`) directly:

```bash
./run.sh isa --check-isa-root "$ROC_REPO/src/backend/native/isa"
./run.sh isle --isa-root "$ROC_REPO/src/backend/native/isa"
./run.sh peepholes
./run.sh superopt
```

## How it works

Each instruction encoding, lowering rule, and rewrite is encoded into Z3 bitvector/array formulas (`QF_BV` / `QF_ABV`) comparing the canonical Roc LIR or bit-field specification against the emitted machine instruction or sequence. A proof succeeds only when Z3 returns `unsat` (zero counterexamples across every possible input bit-pattern and architectural flag state).

## Layout

| Path | What it is |
|---|---|
| `run.sh` | Entry point (`selftest`, `isa`, `isle`, `peepholes`, `superopt`) |
| `gen_isa.py` | Sail-structured ISA encoder/metadata generator (`encode.zig`, `meta.zig`, `meta_windows.zig`) with Z3 fixed-32-bit bijection proofs |
| `isle_verify_gen.py` | VeriISLE-style S-expression parser, Z3 verifier, and deterministic Zig descriptor generator |
| `verify_peepholes.py` | 350 Z3 `unsat` proofs for `MachOpt.zig`, `AArch64Peephole.zig`, and `AArch64CodeGen.zig` |
| `cegis_superopt.py` | Offline Z3 CEGIS superoptimizer for flagless overflow & small-`Str` / tag-niche primitives |
| `isa/<isa>/lower.isle` | Vendored declarative ISLE lowering rules (`aarch64`, `x86_64`, `riscv64` synced with PR `#13684`, plus `arm32`) |
| `RULES.md` | Inventory of verified rules and invariants |

## Limits

- `verify_peepholes.py` models each rewrite rule directly in Python/Z3 rather than parsing `MachOpt.zig` or `AArch64Peephole.zig`; correspondence between a Zig pass and its Z3 formula is checked by inspection and differential testing (see `models/backend-diff/`).
- `gen_isa.py` (`--check-isa-root`) and `isle_verify_gen.py` (`--isa-root`) verify PR `#13684`'s actual checked-in `generated/{encode,meta,meta_windows}.zig` and `lower.isle` source files directly.
