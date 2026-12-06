# Rules — `native-machir-z3`

This model checks four layers of Roc's `--opt=native` MachIR/MachOpt/ISA/ISLE compiler pipeline (see `roc-lang/roc#13684`):

## 1. Fixed-32-Bit ISA Encoding Bijections & Codegen (`gen_isa.py`)

For every fixed-32-bit instruction specification in `AARCH64_INSTS`, `RISCV64_INSTS`, and `ARM32_INSTS`:

| Rule | Checked property |
|---|---|
| Partition coverage | Bit fields partition `0..31` with zero overlaps and zero gaps. |
| Lossless encode/decode bijection | Z3 proves `unsat` that any operand or constant bit-field fails to decode back to its exact symbolic input from the OR-encoded 32-bit instruction word. |
| Deterministic codegen check (`--check-isa-root`) | Generated `encode.zig`, `meta.zig`, and `x86_64/generated/meta_windows.zig` (after `zig fmt`) match the checked-in compiler files byte-for-byte. |

## 2. Declarative ISLE Lowering Rules (`isle_verify_gen.py`)

For every `(rule <name> (<params>...) (let ...))` in `isa/<isa>/lower.isle` (`aarch64`, `x86_64`, `riscv64`, `arm32`):

| Rule | Checked property |
|---|---|
| Value equivalence | Whenever the canonical LIR specification does not trap, every returned machine word matches the canonical bitvector specification over all `2^64` / `2^128` / `2^256` inputs (`unsat`). |
| Trap equivalence | The ISA flag/predicate condition (`B.VS`, `JO`, `B.CS`, flagless RISC-V `SLTU`/XOR overflow check, etc.) triggers if and only if the canonical LIR operation overflows (`trap_z3 == spec_trap`). |
| Frame preservation | An untouched symbolic architectural frame register `r_frame` is preserved across every rule. |
| No input clobber | Bindings never overwrite an input parameter name. |

Covered LIR primitives per 64-bit ISA: `add_wrap64`, `sub_wrap64`, `mul_wrap64`, `sadd_trap64`, `uadd_trap64`, `ssub_trap64`, `usub_trap64`, `umul_trap64`, `smul_trap64`, `sadd_trap128`, `small_str_is_inline`, `small_str_len` (plus 32-bit equivalents on `arm32`).

## 3. MachOpt & AArch64 Peephole Rewrites (`verify_peepholes.py`)

350 Z3 `unsat` bitvector/array equivalence obligations covering:

- **Post-emission AArch64 peepholes** (`AArch64Peephole.zig`): FP store-to-load forwarding, redundant FP load CSE, self-move elimination, `MOVZ`+`ADD`/`SUB` immediate folding, `UXTB`/`UXTH`, `CSET`+`CINC` fusion, `B.cond`+`MOV` to `CSEL`, `CMN` negative immediate folding.
- **MachOpt SSA & CFG transforms** (`MachOpt.zig`): strength reduction, immediate folding, branchless lowering, dead store elimination, constant-trip loop unrolling (including secondary IV pointer strength reduction), multi-predecessor stack-slot forwarding intersection meet.
- **Roc representation & builtin lowering** (`AArch64CodeGen.zig`): inline small-`Str` bit checks, `List` capacity/index scaling, checked `I64` multiply-by-10 and signed range checks, inline `roc_alloc` / box / list fast paths, struct/tag/ptr direct-store fusions.

## 4. CEGIS Superoptimization (`cegis_superopt.py`)

Synthesizes and proves minimal branchless/flagless instruction sequences (1–4 ops) over all inputs:

1. Flagless unsigned add overflow detection (`RISC-V` / `Wasm32`).
2. Flagless signed add overflow detection (`RISC-V` / `Wasm32`).
3. Branchless Roc small-`Str` inline length extraction (`(w2 >> 56) & 0x7F`).
4. Branchless Roc tag-union niche check (non-null pointer tag bit).
