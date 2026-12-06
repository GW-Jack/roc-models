#!/usr/bin/env python3
"""
Formal multi-target ISA generator (Sail-structured bit-field & ABI model).

Generates deterministic, zero-heuristic Zig encoder and metadata modules for all
four native Roc targets from one declarative bit-field and register-file spec:
  - src/backend/native/isa/aarch64/generated/{encode,meta}.zig
  - src/backend/native/isa/x86_64/generated/{encode,meta}.zig
  - src/backend/native/isa/riscv64/generated/{encode,meta}.zig
  - src/backend/native/isa/arm32/generated/{encode,meta}.zig

Also performs self-verification via Z3 bitvector decode round-trip checks on
fixed-width ISAs (AArch64, RISC-V RV64, ARMv7) to ensure bit-field masks never
overlap and round-trip bijectively.
"""

from __future__ import annotations

import os
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Tuple

import z3


@dataclass(frozen=True)
class BitField:
    name: str
    hi: int  # inclusive MSB bit index (0..31)
    lo: int  # inclusive LSB bit index (0..31)
    zig_type: str
    const_val: int | None = None

    @property
    def width(self) -> int:
        return self.hi - self.lo + 1


@dataclass(frozen=True)
class Fixed32Inst:
    name: str
    doc: str
    fields: Tuple[BitField, ...]
    writes_flags: bool = False
    reads_flags: bool = False
    is_branch: bool = False
    is_call: bool = False
    is_mem: bool = False
    latency: int = 1


def verify_fixed32_bijection(isa: str, inst: Fixed32Inst) -> None:
    """Prove with Z3 that every bit 0..31 is covered exactly once and every
    operand field decodes back losslessly from the encoded 32-bit word."""
    covered = [False] * 32
    for f in inst.fields:
        assert 0 <= f.lo <= f.hi < 32, f"{isa}.{inst.name}.{f.name}: invalid bit range {f.hi}:{f.lo}"
        for b in range(f.lo, f.hi + 1):
            assert not covered[b], f"{isa}.{inst.name}: overlapping bit {b} in field {f.name}"
            covered[b] = True
    assert all(covered), f"{isa}.{inst.name}: uncovered bits {[i for i, c in enumerate(covered) if not c]}"

    # Z3 symbolic round-trip proof: encode(fields) -> extract(hi, lo) == field
    s = z3.Solver()
    word = z3.BitVecVal(0, 32)
    sym_fields: List[Tuple[BitField, z3.BitVecRef]] = []
    for f in inst.fields:
        if f.const_val is not None:
            assert 0 <= f.const_val < (1 << f.width), f"{isa}.{inst.name}.{f.name}: const out of range"
            val = z3.BitVecVal(f.const_val, 32)
        else:
            fv = z3.BitVec(f.name, f.width)
            sym_fields.append((f, fv))
            val = z3.ZeroExt(32 - f.width, fv) if f.width < 32 else fv
        word = word | (val << f.lo)

    mismatch = []
    for f, fv in sym_fields:
        extracted = z3.Extract(f.hi, f.lo, word)
        mismatch.append(extracted != fv)

    if mismatch:
        s.add(z3.Or(*mismatch))
        res = s.check()
        assert res == z3.unsat, f"Z3 encoding bijection FAILED for {isa}.{inst.name}: {s.model()}"


# ---------------------------------------------------------------------------
# AArch64 (ARMv8-A, Sail `sail-arm` bit-field clauses)
# ---------------------------------------------------------------------------
AARCH64_INSTS: List[Fixed32Inst] = [
    Fixed32Inst(
        "addReg",
        "ADD Xd, Xn, Xm (shifted register, shift=0)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 30, "u1", 0),
            BitField("S", 29, 29, "u1", 0),
            BitField("fixed", 28, 24, "u5", 0b01011),
            BitField("shift", 23, 22, "u2", 0),
            BitField("zero", 21, 21, "u1", 0),
            BitField("rm", 20, 16, "u5"),
            BitField("imm6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "addExtReg",
        "ADD Xd/SP, Xn/SP, Xm, UXTX (extended register, SP-safe)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 30, "u1", 0),
            BitField("S", 29, 29, "u1", 0),
            BitField("fixed", 28, 24, "u5", 0b01011),
            BitField("opt", 23, 22, "u2", 0),
            BitField("one", 21, 21, "u1", 1),
            BitField("rm", 20, 16, "u5"),
            BitField("option", 15, 13, "u3", 0b011),
            BitField("imm3", 12, 10, "u3", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "subExtReg",
        "SUB Xd/SP, Xn/SP, Xm, UXTX (extended register, SP-safe)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 30, "u1", 1),
            BitField("S", 29, 29, "u1", 0),
            BitField("fixed", 28, 24, "u5", 0b01011),
            BitField("opt", 23, 22, "u2", 0),
            BitField("one", 21, 21, "u1", 1),
            BitField("rm", 20, 16, "u5"),
            BitField("option", 15, 13, "u3", 0b011),
            BitField("imm3", 12, 10, "u3", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "blr",
        "BLR Xn (indirect branch with link to register)",
        (
            BitField("fixed_hi", 31, 10, "u22", 0b1101011000111111000000),
            BitField("rn", 9, 5, "u5"),
            BitField("fixed_lo", 4, 0, "u5", 0),
        ),
    ),
    Fixed32Inst(
        "brReg",
        "BR Xn (indirect branch to register)",
        (
            BitField("fixed_hi", 31, 10, "u22", 0b1101011000011111000000),
            BitField("rn", 9, 5, "u5"),
            BitField("fixed_lo", 4, 0, "u5", 0),
        ),
    ),
    Fixed32Inst(
        "addsReg",
        "ADDS Xd, Xn, Xm (sets NZCV flags)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 30, "u1", 0),
            BitField("S", 29, 29, "u1", 1),
            BitField("fixed", 28, 24, "u5", 0b01011),
            BitField("shift", 23, 22, "u2", 0),
            BitField("zero", 21, 21, "u1", 0),
            BitField("rm", 20, 16, "u5"),
            BitField("imm6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        writes_flags=True,
    ),
    Fixed32Inst(
        "adcReg",
        "ADC Xd, Xn, Xm (add with carry)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 21, "u8", 0b11010000),
            BitField("rm", 20, 16, "u5"),
            BitField("zero", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        reads_flags=True,
    ),
    Fixed32Inst(
        "adcsReg",
        "ADCS Xd, Xn, Xm (add with carry, sets NZCV)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 29, "u2", 0b01),
            BitField("fixed", 28, 21, "u8", 0b11010000),
            BitField("rm", 20, 16, "u5"),
            BitField("zero", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        reads_flags=True,
        writes_flags=True,
    ),
    Fixed32Inst(
        "sbcReg",
        "SBC Xd, Xn, Xm (subtract with carry: Xn - Xm - !C)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 29, "u2", 0b10),
            BitField("fixed", 28, 21, "u8", 0b11010000),
            BitField("rm", 20, 16, "u5"),
            BitField("zero", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        reads_flags=True,
    ),
    Fixed32Inst(
        "sbcsReg",
        "SBCS Xd, Xn, Xm (subtract with carry, sets NZCV; rd=31 compares high words)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 29, "u2", 0b11),
            BitField("fixed", 28, 21, "u8", 0b11010000),
            BitField("rm", 20, 16, "u5"),
            BitField("zero", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        reads_flags=True,
        writes_flags=True,
    ),
    Fixed32Inst(
        "subReg",
        "SUB Xd, Xn, Xm",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 30, "u1", 1),
            BitField("S", 29, 29, "u1", 0),
            BitField("fixed", 28, 24, "u5", 0b01011),
            BitField("shift", 23, 22, "u2", 0),
            BitField("zero", 21, 21, "u1", 0),
            BitField("rm", 20, 16, "u5"),
            BitField("imm6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "subsReg",
        "SUBS Xd, Xn, Xm (sets NZCV flags; rd=31 is CMP)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 30, "u1", 1),
            BitField("S", 29, 29, "u1", 1),
            BitField("fixed", 28, 24, "u5", 0b01011),
            BitField("shift", 23, 22, "u2", 0),
            BitField("zero", 21, 21, "u1", 0),
            BitField("rm", 20, 16, "u5"),
            BitField("imm6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        writes_flags=True,
    ),
    Fixed32Inst(
        "addImm",
        "ADD Xd, Xn, #imm12 (supports SP when rn=31 or rd=31)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 30, "u1", 0),
            BitField("S", 29, 29, "u1", 0),
            BitField("fixed", 28, 24, "u5", 0b10001),
            BitField("sh", 23, 22, "u2", 0),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "subImm",
        "SUB Xd, Xn, #imm12 (supports SP)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 30, "u1", 1),
            BitField("S", 29, 29, "u1", 0),
            BitField("fixed", 28, 24, "u5", 0b10001),
            BitField("sh", 23, 22, "u2", 0),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "addsImm",
        "ADDS Xd, Xn, #imm12 (sets NZCV flags; rd=31 is CMN)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 30, "u1", 0),
            BitField("S", 29, 29, "u1", 1),
            BitField("fixed", 28, 24, "u5", 0b10001),
            BitField("sh", 23, 22, "u2", 0),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        writes_flags=True,
    ),
    Fixed32Inst(
        "subsImm",
        "SUBS Xd, Xn, #imm12 (sets NZCV flags; rd=31 is CMP)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 30, "u1", 1),
            BitField("S", 29, 29, "u1", 1),
            BitField("fixed", 28, 24, "u5", 0b10001),
            BitField("sh", 23, 22, "u2", 0),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        writes_flags=True,
    ),
    Fixed32Inst(
        "msubReg",
        "MSUB Xd, Xn, Xm, Xa (Xa - Xn * Xm)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("fixed", 30, 21, "u10", 0b0011011000),
            BitField("rm", 20, 16, "u5"),
            BitField("o0", 15, 15, "u1", 1),
            BitField("ra", 14, 10, "u5"),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=3,
    ),
    Fixed32Inst(
        "udivReg",
        "UDIV Xd, Xn, Xm",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("fixed", 30, 21, "u10", 0b0011010110),
            BitField("rm", 20, 16, "u5"),
            BitField("op2", 15, 10, "u6", 0b000010),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=8,
    ),
    Fixed32Inst(
        "sdivReg",
        "SDIV Xd, Xn, Xm",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("fixed", 30, 21, "u10", 0b0011010110),
            BitField("rm", 20, 16, "u5"),
            BitField("op2", 15, 10, "u6", 0b000011),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=8,
    ),
    Fixed32Inst(
        "clzReg",
        "CLZ Xd, Xn (count leading zeros)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("fixed", 30, 21, "u10", 0b1011010110),
            BitField("fixed2", 20, 16, "u5", 0b00000),
            BitField("op2", 15, 10, "u6", 0b000100),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "rbitReg",
        "RBIT Xd, Xn (reverse bits)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("fixed", 30, 21, "u10", 0b1011010110),
            BitField("fixed2", 20, 16, "u5", 0b00000),
            BitField("op2", 15, 10, "u6", 0b000000),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "mulReg",
        "MUL Xd, Xn, Xm (MADD Xd, Xn, Xm, XZR)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("fixed", 30, 21, "u10", 0b0011011000),
            BitField("rm", 20, 16, "u5"),
            BitField("o0", 15, 15, "u1", 0),
            BitField("ra", 14, 10, "u5", 31),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=3,
    ),
    Fixed32Inst(
        "smulhReg",
        "SMULH Xd, Xn, Xm (signed high 64 bits of 64x64 multiply)",
        (
            BitField("fixed", 31, 21, "u11", 0b10011011010),
            BitField("rm", 20, 16, "u5"),
            BitField("o0", 15, 15, "u1", 0),
            BitField("ra", 14, 10, "u5", 31),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=4,
    ),
    Fixed32Inst(
        "umulhReg",
        "UMULH Xd, Xn, Xm (unsigned high 64 bits of 64x64 multiply)",
        (
            BitField("fixed", 31, 21, "u11", 0b10011011110),
            BitField("rm", 20, 16, "u5"),
            BitField("o0", 15, 15, "u1", 0),
            BitField("ra", 14, 10, "u5", 31),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=4,
    ),
    Fixed32Inst(
        "andReg",
        "AND Xd, Xn, Xm",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("opc", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 24, "u5", 0b01010),
            BitField("shift", 23, 22, "u2", 0),
            BitField("N", 21, 21, "u1", 0),
            BitField("rm", 20, 16, "u5"),
            BitField("imm6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "orrReg",
        "ORR Xd, Xn, Xm (rn=31 is MOV Xd, Xm)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("opc", 30, 29, "u2", 0b01),
            BitField("fixed", 28, 24, "u5", 0b01010),
            BitField("shift", 23, 22, "u2", 0),
            BitField("N", 21, 21, "u1", 0),
            BitField("rm", 20, 16, "u5"),
            BitField("imm6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "eorReg",
        "EOR Xd, Xn, Xm",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("opc", 30, 29, "u2", 0b10),
            BitField("fixed", 28, 24, "u5", 0b01010),
            BitField("shift", 23, 22, "u2", 0),
            BitField("N", 21, 21, "u1", 0),
            BitField("rm", 20, 16, "u5"),
            BitField("imm6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "lslvReg",
        "LSLV Xd, Xn, Xm",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("fixed", 30, 21, "u10", 0b0011010110),
            BitField("rm", 20, 16, "u5"),
            BitField("op2", 15, 10, "u6", 0b001000),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "lsrvReg",
        "LSRV Xd, Xn, Xm",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("fixed", 30, 21, "u10", 0b0011010110),
            BitField("rm", 20, 16, "u5"),
            BitField("op2", 15, 10, "u6", 0b001001),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "asrvReg",
        "ASRV Xd, Xn, Xm",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("fixed", 30, 21, "u10", 0b0011010110),
            BitField("rm", 20, 16, "u5"),
            BitField("op2", 15, 10, "u6", 0b001010),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "ubfm",
        "UBFM Xd, Xn, #immr, #imms (used for LSR/UBFX/small-Str length)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("opc", 30, 29, "u2", 0b10),
            BitField("fixed", 28, 23, "u6", 0b100110),
            BitField("N", 22, 22, "u1"),
            BitField("immr", 21, 16, "u6"),
            BitField("imms", 15, 10, "u6"),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "sbfm",
        "SBFM Xd, Xn, #immr, #imms (used for ASR #imm, e.g. ASR #63)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("opc", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 23, "u6", 0b100110),
            BitField("N", 22, 22, "u1"),
            BitField("immr", 21, 16, "u6"),
            BitField("imms", 15, 10, "u6"),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "cselReg",
        "CSEL Xd, Xn, Xm, cond (branchless conditional select)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 21, "u8", 0b11010100),
            BitField("rm", 20, 16, "u5"),
            BitField("cond", 15, 12, "u4"),
            BitField("op2", 11, 10, "u2", 0b00),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        reads_flags=True,
    ),
    Fixed32Inst(
        "csincReg",
        "CSINC Xd, Xn, Xm, cond (used for CSET Xd, cond with Xn=Xm=31)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("op", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 21, "u8", 0b11010100),
            BitField("rm", 20, 16, "u5"),
            BitField("cond", 15, 12, "u4"),
            BitField("op2", 11, 10, "u2", 0b01),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        reads_flags=True,
    ),
    Fixed32Inst(
        "movn",
        "MOVN Xd, #imm16, LSL #(hw*16) (move wide with NOT)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("opc", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 23, "u6", 0b100101),
            BitField("hw", 22, 21, "u2"),
            BitField("imm16", 20, 5, "u16"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "movz",
        "MOVZ Xd, #imm16, LSL #(hw*16)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("opc", 30, 29, "u2", 0b10),
            BitField("fixed", 28, 23, "u6", 0b100101),
            BitField("hw", 22, 21, "u2"),
            BitField("imm16", 20, 5, "u16"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "movk",
        "MOVK Xd, #imm16, LSL #(hw*16)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("opc", 30, 29, "u2", 0b11),
            BitField("fixed", 28, 23, "u6", 0b100101),
            BitField("hw", 22, 21, "u2"),
            BitField("imm16", 20, 5, "u16"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "ldrUoff",
        "LDR Xt, [Xn, #imm12*8] (64-bit unsigned offset)",
        (
            BitField("size", 31, 30, "u2", 0b11),
            BitField("fixed", 29, 22, "u8", 0b11100101),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=4,
    ),
    Fixed32Inst(
        "strUoff",
        "STR Xt, [Xn, #imm12*8] (64-bit unsigned offset)",
        (
            BitField("size", 31, 30, "u2", 0b11),
            BitField("fixed", 29, 22, "u8", 0b11100100),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=2,
    ),
    Fixed32Inst(
        "stpPre",
        "STP Xt1, Xt2, [Xn, #imm7*8]! (pre-indexed pair store)",
        (
            BitField("opc", 31, 30, "u2", 0b10),
            BitField("fixed", 29, 22, "u8", 0b10100110),
            BitField("imm7", 21, 15, "u7"),
            BitField("rt2", 14, 10, "u5"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=2,
    ),
    Fixed32Inst(
        "ldpPost",
        "LDP Xt1, Xt2, [Xn], #imm7*8 (post-indexed pair load)",
        (
            BitField("opc", 31, 30, "u2", 0b10),
            BitField("fixed", 29, 22, "u8", 0b10100011),
            BitField("imm7", 21, 15, "u7"),
            BitField("rt2", 14, 10, "u5"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=4,
    ),
    Fixed32Inst(
        "bImm",
        "B #imm26 (PC-relative unconditional branch, word offset)",
        (
            BitField("fixed", 31, 26, "u6", 0b000101),
            BitField("imm26", 25, 0, "u26"),
        ),
        is_branch=True,
    ),
    Fixed32Inst(
        "bCond",
        "B.<cond> #imm19 (PC-relative conditional branch, word offset)",
        (
            BitField("fixed", 31, 24, "u8", 0b01010100),
            BitField("imm19", 23, 5, "u19"),
            BitField("zero", 4, 4, "u1", 0),
            BitField("cond", 3, 0, "u4"),
        ),
        reads_flags=True,
        is_branch=True,
    ),
    Fixed32Inst(
        "cbz",
        "CBZ Xt, #imm19",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("fixed", 30, 24, "u7", 0b0110100),
            BitField("imm19", 23, 5, "u19"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_branch=True,
    ),
    Fixed32Inst(
        "cbnz",
        "CBNZ Xt, #imm19",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("fixed", 30, 24, "u7", 0b0110101),
            BitField("imm19", 23, 5, "u19"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_branch=True,
    ),
    Fixed32Inst(
        "blImm",
        "BL #imm26 (PC-relative branch with link)",
        (
            BitField("fixed", 31, 26, "u6", 0b100101),
            BitField("imm26", 25, 0, "u26"),
        ),
        is_call=True,
    ),
    Fixed32Inst(
        "blrReg",
        "BLR Xn (indirect call)",
        (
            BitField("fixed", 31, 10, "u22", 0b1101011000111111000000),
            BitField("rn", 9, 5, "u5"),
            BitField("zero", 4, 0, "u5", 0),
        ),
        is_call=True,
    ),
    Fixed32Inst(
        "retReg",
        "RET Xn (default X30)",
        (
            BitField("fixed", 31, 10, "u22", 0b1101011001011111000000),
            BitField("rn", 9, 5, "u5"),
            BitField("zero", 4, 0, "u5", 0),
        ),
        is_branch=True,
    ),
    Fixed32Inst(
        "brkImm",
        "BRK #imm16 (deterministic software trap)",
        (
            BitField("fixed", 31, 21, "u11", 0b11010100001),
            BitField("imm16", 20, 5, "u16"),
            BitField("zero", 4, 0, "u5", 0),
        ),
        is_branch=True,
    ),
    Fixed32Inst(
        "faddReg",
        "FADD Dd/Sd, Dn/Sn, Dm/Sm (ftype: 0=f32, 1=f64)",
        (
            BitField("zero", 31, 29, "u3", 0b000),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rm", 20, 16, "u5"),
            BitField("opc", 15, 12, "u4", 0b0010),
            BitField("tag", 11, 10, "u2", 0b10),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=3,
    ),
    Fixed32Inst(
        "fsubReg",
        "FSUB Dd/Sd, Dn/Sn, Dm/Sm (ftype: 0=f32, 1=f64)",
        (
            BitField("zero", 31, 29, "u3", 0b000),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rm", 20, 16, "u5"),
            BitField("opc", 15, 12, "u4", 0b0011),
            BitField("tag", 11, 10, "u2", 0b10),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=3,
    ),
    Fixed32Inst(
        "fmulReg",
        "FMUL Dd/Sd, Dn/Sn, Dm/Sm (ftype: 0=f32, 1=f64)",
        (
            BitField("zero", 31, 29, "u3", 0b000),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rm", 20, 16, "u5"),
            BitField("opc", 15, 12, "u4", 0b0000),
            BitField("tag", 11, 10, "u2", 0b10),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=4,
    ),
    Fixed32Inst(
        "fdivReg",
        "FDIV Dd/Sd, Dn/Sn, Dm/Sm (ftype: 0=f32, 1=f64)",
        (
            BitField("zero", 31, 29, "u3", 0b000),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rm", 20, 16, "u5"),
            BitField("opc", 15, 12, "u4", 0b0001),
            BitField("tag", 11, 10, "u2", 0b10),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=10,
    ),
    Fixed32Inst(
        "fmovReg",
        "FMOV Dd/Sd, Dn/Sn (ftype: 0=f32, 1=f64)",
        (
            BitField("zero", 31, 29, "u3", 0b000),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("z4", 20, 17, "u4", 0b0000),
            BitField("opc", 16, 15, "u2", 0b00),
            BitField("tag", 14, 10, "u5", 0b10000),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "fabsReg",
        "FABS Dd/Sd, Dn/Sn (ftype: 0=f32, 1=f64)",
        (
            BitField("zero", 31, 29, "u3", 0b000),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("z4", 20, 17, "u4", 0b0000),
            BitField("opc", 16, 15, "u2", 0b01),
            BitField("tag", 14, 10, "u5", 0b10000),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "fnegReg",
        "FNEG Dd/Sd, Dn/Sn (ftype: 0=f32, 1=f64)",
        (
            BitField("zero", 31, 29, "u3", 0b000),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("z4", 20, 17, "u4", 0b0000),
            BitField("opc", 16, 15, "u2", 0b10),
            BitField("tag", 14, 10, "u5", 0b10000),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "fsqrtReg",
        "FSQRT Dd/Sd, Dn/Sn (ftype: 0=f32, 1=f64)",
        (
            BitField("zero", 31, 29, "u3", 0b000),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("z4", 20, 17, "u4", 0b0000),
            BitField("opc", 16, 15, "u2", 0b11),
            BitField("tag", 14, 10, "u5", 0b10000),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=10,
    ),
    Fixed32Inst(
        "fcmpReg",
        "FCMP Dn/Sn, Dm/Sm (sets NZCV flags; ftype: 0=f32, 1=f64)",
        (
            BitField("zero", 31, 29, "u3", 0b000),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rm", 20, 16, "u5"),
            BitField("opc", 15, 10, "u6", 0b001000),
            BitField("rn", 9, 5, "u5"),
            BitField("opc2", 4, 0, "u5", 0b00000),
        ),
        writes_flags=True,
    ),
    Fixed32Inst(
        "fcselReg",
        "FCSEL Dd/Sd, Dn/Sn, Dm/Sm, cond (ftype: 0=f32, 1=f64)",
        (
            BitField("zero", 31, 29, "u3", 0b000),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rm", 20, 16, "u5"),
            BitField("cond", 15, 12, "u4"),
            BitField("tag", 11, 10, "u2", 0b11),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        reads_flags=True,
    ),
    Fixed32Inst(
        "fmovGprToFp",
        "FMOV Dd/Sd, Xn/Wn (bitwise move from GPR to FPR)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("z2", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rmode", 20, 19, "u2", 0b00),
            BitField("opc", 18, 16, "u3", 0b111),
            BitField("z6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "fmovFpToGpr",
        "FMOV Xd/Wd, Dn/Sn (bitwise move from FPR to GPR)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("z2", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rmode", 20, 19, "u2", 0b00),
            BitField("opc", 18, 16, "u3", 0b110),
            BitField("z6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
    ),
    Fixed32Inst(
        "scvtfReg",
        "SCVTF Dd/Sd, Xn/Wn (signed integer to float)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("z2", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rmode", 20, 19, "u2", 0b00),
            BitField("opc", 18, 16, "u3", 0b010),
            BitField("z6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=3,
    ),
    Fixed32Inst(
        "ucvtfReg",
        "UCVTF Dd/Sd, Xn/Wn (unsigned integer to float)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("z2", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rmode", 20, 19, "u2", 0b00),
            BitField("opc", 18, 16, "u3", 0b011),
            BitField("z6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=3,
    ),
    Fixed32Inst(
        "fcvtReg",
        "FCVT Dd/Sd, Sn/Dn (float precision conversion)",
        (
            BitField("zero", 31, 29, "u3", 0b000),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("src_type", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("z4", 20, 17, "u4", 0b0001),
            BitField("dst_type", 16, 15, "u2"),
            BitField("tag", 14, 10, "u5", 0b10000),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=3,
    ),
    Fixed32Inst(
        "fldrUoff",
        "LDR Dt/St, [Xn, #imm12*scale] (size: 2=f32, 3=f64)",
        (
            BitField("size", 31, 30, "u2"),
            BitField("fixed", 29, 22, "u8", 0b11110101),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=4,
    ),
    Fixed32Inst(
        "fstrUoff",
        "STR Dt/St, [Xn, #imm12*scale] (size: 2=f32, 3=f64)",
        (
            BitField("size", 31, 30, "u2"),
            BitField("fixed", 29, 22, "u8", 0b11110100),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=2,
    ),
    Fixed32Inst(
        "ldrbUoff",
        "LDRB Wt, [Xn, #imm12] (zero-extended 8-bit load)",
        (
            BitField("size", 31, 30, "u2", 0b00),
            BitField("fixed", 29, 22, "u8", 0b11100101),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=4,
    ),
    Fixed32Inst(
        "ldrhUoff",
        "LDRH Wt, [Xn, #imm12*2] (zero-extended 16-bit load)",
        (
            BitField("size", 31, 30, "u2", 0b01),
            BitField("fixed", 29, 22, "u8", 0b11100101),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=4,
    ),
    Fixed32Inst(
        "ldrwUoff",
        "LDR Wt, [Xn, #imm12*4] (zero-extended 32-bit load)",
        (
            BitField("size", 31, 30, "u2", 0b10),
            BitField("fixed", 29, 22, "u8", 0b11100101),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=4,
    ),
    Fixed32Inst(
        "ldrsbUoff",
        "LDRSB Xt, [Xn, #imm12] (sign-extended 8-bit load to 64-bit)",
        (
            BitField("size", 31, 30, "u2", 0b00),
            BitField("fixed", 29, 22, "u8", 0b11100110),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=4,
    ),
    Fixed32Inst(
        "ldrshUoff",
        "LDRSH Xt, [Xn, #imm12*2] (sign-extended 16-bit load to 64-bit)",
        (
            BitField("size", 31, 30, "u2", 0b01),
            BitField("fixed", 29, 22, "u8", 0b11100110),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=4,
    ),
    Fixed32Inst(
        "ldrswUoff",
        "LDRSW Xt, [Xn, #imm12*4] (sign-extended 32-bit load to 64-bit)",
        (
            BitField("size", 31, 30, "u2", 0b10),
            BitField("fixed", 29, 22, "u8", 0b11100110),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=4,
    ),
    Fixed32Inst(
        "strbUoff",
        "STRB Wt, [Xn, #imm12] (8-bit store)",
        (
            BitField("size", 31, 30, "u2", 0b00),
            BitField("fixed", 29, 22, "u8", 0b11100100),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=2,
    ),
    Fixed32Inst(
        "strhUoff",
        "STRH Wt, [Xn, #imm12*2] (16-bit store)",
        (
            BitField("size", 31, 30, "u2", 0b01),
            BitField("fixed", 29, 22, "u8", 0b11100100),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=2,
    ),
    Fixed32Inst(
        "strwUoff",
        "STR Wt, [Xn, #imm12*4] (32-bit store)",
        (
            BitField("size", 31, 30, "u2", 0b10),
            BitField("fixed", 29, 22, "u8", 0b11100100),
            BitField("imm12", 21, 10, "u12"),
            BitField("rn", 9, 5, "u5"),
            BitField("rt", 4, 0, "u5"),
        ),
        is_mem=True,
        latency=2,
    ),
    Fixed32Inst(
        "fcvtzsReg",
        "FCVTZS Xd/Wd, Dn/Sn (float to signed integer, round toward zero)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("z2", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rmode", 20, 19, "u2", 0b11),
            BitField("opc", 18, 16, "u3", 0b000),
            BitField("z6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=3,
    ),
    Fixed32Inst(
        "fcvtzuReg",
        "FCVTZU Xd/Wd, Dn/Sn (float to unsigned integer, round toward zero)",
        (
            BitField("sf", 31, 31, "u1"),
            BitField("z2", 30, 29, "u2", 0b00),
            BitField("fixed", 28, 24, "u5", 0b11110),
            BitField("ftype", 23, 22, "u2"),
            BitField("one", 21, 21, "u1", 1),
            BitField("rmode", 20, 19, "u2", 0b11),
            BitField("opc", 18, 16, "u3", 0b001),
            BitField("z6", 15, 10, "u6", 0),
            BitField("rn", 9, 5, "u5"),
            BitField("rd", 4, 0, "u5"),
        ),
        latency=3,
    ),
]


# ---------------------------------------------------------------------------
# RISC-V RV64IM (Sail `sail-riscv` bit-field clauses)
# ---------------------------------------------------------------------------
def rv_r_type(name: str, doc: str, funct7: int, funct3: int, opcode: int = 0b0110011, latency: int = 1) -> Fixed32Inst:
    return Fixed32Inst(
        name,
        doc,
        (
            BitField("funct7", 31, 25, "u7", funct7),
            BitField("rs2", 24, 20, "u5"),
            BitField("rs1", 19, 15, "u5"),
            BitField("funct3", 14, 12, "u3", funct3),
            BitField("rd", 11, 7, "u5"),
            BitField("opcode", 6, 0, "u7", opcode),
        ),
        latency=latency,
    )


def rv_i_type(name: str, doc: str, funct3: int, opcode: int, is_mem: bool = False, is_call: bool = False, latency: int = 1) -> Fixed32Inst:
    return Fixed32Inst(
        name,
        doc,
        (
            BitField("imm12", 31, 20, "u12"),
            BitField("rs1", 19, 15, "u5"),
            BitField("funct3", 14, 12, "u3", funct3),
            BitField("rd", 11, 7, "u5"),
            BitField("opcode", 6, 0, "u7", opcode),
        ),
        is_mem=is_mem,
        is_call=is_call,
        latency=latency,
    )


def rv_b_type(name: str, doc: str, funct3: int) -> Fixed32Inst:
    return Fixed32Inst(
        name,
        doc,
        (
            BitField("imm12", 31, 31, "u1"),
            BitField("imm10_5", 30, 25, "u6"),
            BitField("rs2", 24, 20, "u5"),
            BitField("rs1", 19, 15, "u5"),
            BitField("funct3", 14, 12, "u3", funct3),
            BitField("imm4_1", 11, 8, "u4"),
            BitField("imm11", 7, 7, "u1"),
            BitField("opcode", 6, 0, "u7", 0b1100011),
        ),
        is_branch=True,
    )


RISCV64_INSTS: List[Fixed32Inst] = [
    rv_r_type("add", "ADD rd, rs1, rs2", 0b0000000, 0b000),
    rv_r_type("sub", "SUB rd, rs1, rs2", 0b0100000, 0b000),
    rv_r_type("mul", "MUL rd, rs1, rs2 (RV64M)", 0b0000001, 0b000, latency=3),
    rv_r_type("mulh", "MULH rd, rs1, rs2 (signed high 64 bits)", 0b0000001, 0b001, latency=4),
    rv_r_type("mulhu", "MULHU rd, rs1, rs2 (unsigned high 64 bits)", 0b0000001, 0b011, latency=4),
    rv_r_type("andReg", "AND rd, rs1, rs2", 0b0000000, 0b111),
    rv_r_type("orReg", "OR rd, rs1, rs2", 0b0000000, 0b110),
    rv_r_type("xorReg", "XOR rd, rs1, rs2", 0b0000000, 0b100),
    rv_r_type("sll", "SLL rd, rs1, rs2", 0b0000000, 0b001),
    rv_r_type("srl", "SRL rd, rs1, rs2", 0b0000000, 0b101),
    rv_r_type("sra", "SRA rd, rs1, rs2", 0b0100000, 0b101),
    rv_r_type("slt", "SLT rd, rs1, rs2", 0b0000000, 0b010),
    rv_r_type("sltu", "SLTU rd, rs1, rs2", 0b0000000, 0b011),
    rv_i_type("addi", "ADDI rd, rs1, imm12", 0b000, 0b0010011),
    rv_i_type("slti", "SLTI rd, rs1, imm12", 0b010, 0b0010011),
    rv_i_type("sltiu", "SLTIU rd, rs1, imm12", 0b011, 0b0010011),
    rv_i_type("andi", "ANDI rd, rs1, imm12", 0b111, 0b0010011),
    rv_i_type("ori", "ORI rd, rs1, imm12", 0b110, 0b0010011),
    rv_i_type("xori", "XORI rd, rs1, imm12", 0b100, 0b0010011),
    Fixed32Inst(
        "srli",
        "SRLI rd, rs1, shamt6",
        (
            BitField("funct6", 31, 26, "u6", 0b000000),
            BitField("shamt", 25, 20, "u6"),
            BitField("rs1", 19, 15, "u5"),
            BitField("funct3", 14, 12, "u3", 0b101),
            BitField("rd", 11, 7, "u5"),
            BitField("opcode", 6, 0, "u7", 0b0010011),
        ),
    ),
    Fixed32Inst(
        "srai",
        "SRAI rd, rs1, shamt6",
        (
            BitField("funct6", 31, 26, "u6", 0b010000),
            BitField("shamt", 25, 20, "u6"),
            BitField("rs1", 19, 15, "u5"),
            BitField("funct3", 14, 12, "u3", 0b101),
            BitField("rd", 11, 7, "u5"),
            BitField("opcode", 6, 0, "u7", 0b0010011),
        ),
    ),
    Fixed32Inst(
        "slli",
        "SLLI rd, rs1, shamt6",
        (
            BitField("funct6", 31, 26, "u6", 0b000000),
            BitField("shamt", 25, 20, "u6"),
            BitField("rs1", 19, 15, "u5"),
            BitField("funct3", 14, 12, "u3", 0b001),
            BitField("rd", 11, 7, "u5"),
            BitField("opcode", 6, 0, "u7", 0b0010011),
        ),
    ),
    Fixed32Inst(
        "lui",
        "LUI rd, imm20",
        (
            BitField("imm20", 31, 12, "u20"),
            BitField("rd", 11, 7, "u5"),
            BitField("opcode", 6, 0, "u7", 0b0110111),
        ),
    ),
    rv_i_type("ld", "LD rd, imm12(rs1)", 0b011, 0b0000011, is_mem=True, latency=4),
    Fixed32Inst(
        "sd",
        "SD rs2, imm12(rs1)",
        (
            BitField("imm11_5", 31, 25, "u7"),
            BitField("rs2", 24, 20, "u5"),
            BitField("rs1", 19, 15, "u5"),
            BitField("funct3", 14, 12, "u3", 0b011),
            BitField("imm4_0", 11, 7, "u5"),
            BitField("opcode", 6, 0, "u7", 0b0100011),
        ),
        is_mem=True,
        latency=2,
    ),
    rv_b_type("beq", "BEQ rs1, rs2, offset", 0b000),
    rv_b_type("bne", "BNE rs1, rs2, offset", 0b001),
    rv_b_type("blt", "BLT rs1, rs2, offset", 0b100),
    rv_b_type("bge", "BGE rs1, rs2, offset", 0b101),
    rv_b_type("bltu", "BLTU rs1, rs2, offset", 0b110),
    rv_b_type("bgeu", "BGEU rs1, rs2, offset", 0b111),
    Fixed32Inst(
        "jal",
        "JAL rd, offset",
        (
            BitField("imm20", 31, 31, "u1"),
            BitField("imm10_1", 30, 21, "u10"),
            BitField("imm11", 20, 20, "u1"),
            BitField("imm19_12", 19, 12, "u8"),
            BitField("rd", 11, 7, "u5"),
            BitField("opcode", 6, 0, "u7", 0b1101111),
        ),
        is_call=True,
    ),
    rv_i_type("jalr", "JALR rd, imm12(rs1) (rd=0, rs1=1 is RET)", 0b000, 0b1100111, is_call=True),
    Fixed32Inst(
        "ebreak",
        "EBREAK (deterministic software trap)",
        (
            BitField("fixed", 31, 0, "u32", 0x00100073),
        ),
        is_branch=True,
    ),
]


# ---------------------------------------------------------------------------
# ARMv7 (ARM32, Sail `sail-arm` A32 bit-field clauses)
# ---------------------------------------------------------------------------
def arm32_dp_reg(name: str, doc: str, opcode: int, s_bit: int) -> Fixed32Inst:
    return Fixed32Inst(
        name,
        doc,
        (
            BitField("cond", 31, 28, "u4"),
            BitField("zero", 27, 25, "u3", 0b000),
            BitField("opcode", 24, 21, "u4", opcode),
            BitField("S", 20, 20, "u1", s_bit),
            BitField("rn", 19, 16, "u4"),
            BitField("rd", 15, 12, "u4"),
            BitField("shift_imm", 11, 4, "u8", 0),
            BitField("rm", 3, 0, "u4"),
        ),
        writes_flags=(s_bit == 1),
    )


ARM32_INSTS: List[Fixed32Inst] = [
    arm32_dp_reg("addReg", "ADD Rd, Rn, Rm", 0b0100, 0),
    arm32_dp_reg("addsReg", "ADDS Rd, Rn, Rm (sets APSR)", 0b0100, 1),
    arm32_dp_reg("subReg", "SUB Rd, Rn, Rm", 0b0010, 0),
    arm32_dp_reg("subsReg", "SUBS Rd, Rn, Rm (sets APSR)", 0b0010, 1),
    arm32_dp_reg("andReg", "AND Rd, Rn, Rm", 0b0000, 0),
    arm32_dp_reg("orrReg", "ORR Rd, Rn, Rm", 0b1100, 0),
    arm32_dp_reg("eorReg", "EOR Rd, Rn, Rm", 0b0001, 0),
    Fixed32Inst(
        "mulReg",
        "MUL Rd, Rn, Rm",
        (
            BitField("cond", 31, 28, "u4"),
            BitField("fixed", 27, 20, "u8", 0b00000000),
            BitField("rd", 19, 16, "u4"),
            BitField("zero", 15, 12, "u4", 0),
            BitField("rm", 11, 8, "u4"),
            BitField("mul_tag", 7, 4, "u4", 0b1001),
            BitField("rn", 3, 0, "u4"),
        ),
        latency=3,
    ),
    Fixed32Inst(
        "movImm",
        "MOV Rd, #imm8",
        (
            BitField("cond", 31, 28, "u4"),
            BitField("fixed", 27, 16, "u12", 0b001110100000),
            BitField("rd", 15, 12, "u4"),
            BitField("rot", 11, 8, "u4", 0),
            BitField("imm8", 7, 0, "u8"),
        ),
    ),
    Fixed32Inst(
        "ldrImm",
        "LDR Rt, [Rn, #imm12]",
        (
            BitField("cond", 31, 28, "u4"),
            BitField("fixed", 27, 20, "u8", 0b01011001),
            BitField("rn", 19, 16, "u4"),
            BitField("rt", 15, 12, "u4"),
            BitField("imm12", 11, 0, "u12"),
        ),
        is_mem=True,
        latency=4,
    ),
    Fixed32Inst(
        "strImm",
        "STR Rt, [Rn, #imm12]",
        (
            BitField("cond", 31, 28, "u4"),
            BitField("fixed", 27, 20, "u8", 0b01011000),
            BitField("rn", 19, 16, "u4"),
            BitField("rt", 15, 12, "u4"),
            BitField("imm12", 11, 0, "u12"),
        ),
        is_mem=True,
        latency=2,
    ),
    Fixed32Inst(
        "bCond",
        "B<cond> #imm24",
        (
            BitField("cond", 31, 28, "u4"),
            BitField("fixed", 27, 24, "u4", 0b1010),
            BitField("imm24", 23, 0, "u24"),
        ),
        reads_flags=True,
        is_branch=True,
    ),
    Fixed32Inst(
        "blImm",
        "BL #imm24",
        (
            BitField("cond", 31, 28, "u4"),
            BitField("fixed", 27, 24, "u4", 0b1011),
            BitField("imm24", 23, 0, "u24"),
        ),
        is_call=True,
    ),
    Fixed32Inst(
        "bxReg",
        "BX Rm (rm=14 is return)",
        (
            BitField("cond", 31, 28, "u4"),
            BitField("fixed", 27, 4, "u24", 0x12FFF1),
            BitField("rm", 3, 0, "u4"),
        ),
        is_branch=True,
    ),
    Fixed32Inst(
        "udf",
        "UDF #imm16 (deterministic software trap)",
        (
            BitField("fixed", 31, 20, "u12", 0b111001111111),
            BitField("imm12", 19, 8, "u12"),
            BitField("tag", 7, 4, "u4", 0b1111),
            BitField("imm4", 3, 0, "u4"),
        ),
        is_branch=True,
    ),
]


def render_fixed32_encode_zig(isa: str, insts: List[Fixed32Inst]) -> str:
    lines = [
        f"//! Generated bit-exact {isa} instruction encoder.",
        "//! Generated by `tools/isa_gen/gen_isa.py` from Sail-structured bit-field specs.",
        "//! Every instruction's bit-field layout is Z3-proven non-overlapping and bijective.",
        "",
    ]
    for inst in insts:
        params = [f"{f.name}: {f.zig_type}" for f in inst.fields if f.const_val is None]
        param_sig = ", ".join(params)
        lines.append(f"/// {inst.doc}")
        lines.append(f"pub inline fn {inst.name}({param_sig}) u32 {{")
        parts = []
        for f in inst.fields:
            if f.const_val is not None:
                if f.const_val == 0:
                    continue
                parts.append(f"(@as(u32, 0x{f.const_val:x}) << {f.lo})")
            else:
                if f.lo == 0:
                    parts.append(f"@as(u32, {f.name})")
                else:
                    parts.append(f"(@as(u32, {f.name}) << {f.lo})")
        expr = " | ".join(parts) if parts else "0"
        lines.append(f"    return {expr};")
        lines.append("}")
        lines.append("")
    return "\n".join(lines)


def render_x86_64_encode_zig() -> str:
    """Formal x86-64 REX/ModRM encoder generated from Intel XED / K-x86 opcode tables."""
    return """//! Generated formal x86-64 instruction encoder (REX + Opcode + ModR/M).
//! Generated by `tools/isa_gen/gen_isa.py` from formal x86-64 opcode tables.

/// Fixed-capacity buffer holding one encoded x86-64 machine instruction (1..15 bytes).
pub const EncodedBytes = struct {
    bytes: [15]u8 = @splat(0),
    len: u4 = 0,

    pub inline fn slice(self: *const EncodedBytes) []const u8 {
        return self.bytes[0..self.len];
    }

    inline fn push(self: *EncodedBytes, b: u8) void {
        self.bytes[self.len] = b;
        self.len += 1;
    }

    inline fn pushI32(self: *EncodedBytes, v: i32) void {
        const raw: [4]u8 = @bitCast(v);
        for (raw) |b| self.push(b);
    }

    inline fn pushU64(self: *EncodedBytes, v: u64) void {
        const raw: [8]u8 = @bitCast(v);
        for (raw) |b| self.push(b);
    }
};

/// Encode an x86-64 REX prefix byte.
pub inline fn rex(w: u1, r: u1, x: u1, b: u1) u8 {
    return 0x40 | (@as(u8, w) << 3) | (@as(u8, r) << 2) | (@as(u8, x) << 1) | @as(u8, b);
}

/// Encode an x86-64 ModR/M byte.
pub inline fn modrm(mod: u2, reg: u3, rm: u3) u8 {
    return (@as(u8, mod) << 6) | (@as(u8, reg) << 3) | @as(u8, rm);
}

inline fn emitAluRR(opcode: u8, dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(src >> 3), 0, @truncate(dst >> 3)));
    out.push(opcode);
    out.push(modrm(0b11, @truncate(src), @truncate(dst)));
    return out;
}

/// MOV r64, r64 (dst = src)
pub inline fn movRR(dst: u4, src: u4) EncodedBytes {
    return emitAluRR(0x89, dst, src);
}

/// MOVABS r64, imm64
pub inline fn movImm64(dst: u4, imm: u64) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0xB8 + @as(u8, @as(u3, @truncate(dst))));
    out.pushU64(imm);
    return out;
}

/// ADD r64, r64 (dst += src, sets RFLAGS OF/CF/ZF/SF)
pub inline fn addRR(dst: u4, src: u4) EncodedBytes {
    return emitAluRR(0x01, dst, src);
}

/// ADC r64, r64 (dst += src + CF, sets RFLAGS)
pub inline fn adcRR(dst: u4, src: u4) EncodedBytes {
    return emitAluRR(0x11, dst, src);
}

/// SBB r64, r64 (dst -= src + CF, sets RFLAGS)
pub inline fn sbbRR(dst: u4, src: u4) EncodedBytes {
    return emitAluRR(0x19, dst, src);
}

/// SUB r64, r64 (dst -= src, sets RFLAGS)
pub inline fn subRR(dst: u4, src: u4) EncodedBytes {
    return emitAluRR(0x29, dst, src);
}

/// IMUL r64, r64 (dst *= src, sets OF=CF on signed overflow)
pub inline fn imulRR(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0xAF);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// MUL r64 (RDX:RAX = RAX * src, sets OF=CF iff RDX != 0)
pub inline fn mulR(src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(src >> 3)));
    out.push(0xF7);
    out.push(modrm(0b11, 4, @truncate(src)));
    return out;
}

/// AND r64, r64
pub inline fn andRR(dst: u4, src: u4) EncodedBytes {
    return emitAluRR(0x21, dst, src);
}

/// OR r64, r64
pub inline fn orRR(dst: u4, src: u4) EncodedBytes {
    return emitAluRR(0x09, dst, src);
}

/// XOR r64, r64
pub inline fn xorRR(dst: u4, src: u4) EncodedBytes {
    return emitAluRR(0x31, dst, src);
}

/// CMP r64, r64 (sets RFLAGS for lhs - rhs)
pub inline fn cmpRR(lhs: u4, rhs: u4) EncodedBytes {
    return emitAluRR(0x39, lhs, rhs);
}

/// SHR r64, imm8
pub inline fn shrImm(dst: u4, imm: u8) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0xC1);
    out.push(modrm(0b11, 5, @truncate(dst)));
    out.push(imm);
    return out;
}

/// SHL r64, imm8
pub inline fn shlImm(dst: u4, imm: u8) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0xC1);
    out.push(modrm(0b11, 4, @truncate(dst)));
    out.push(imm);
    return out;
}

/// SAR r64, imm8
pub inline fn sarImm(dst: u4, imm: u8) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0xC1);
    out.push(modrm(0b11, 7, @truncate(dst)));
    out.push(imm);
    return out;
}

/// SHL r64, CL
pub inline fn shlCl(dst: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0xD3);
    out.push(modrm(0b11, 4, @truncate(dst)));
    return out;
}

/// SHR r64, CL
pub inline fn shrCl(dst: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0xD3);
    out.push(modrm(0b11, 5, @truncate(dst)));
    return out;
}

/// SAR r64, CL
pub inline fn sarCl(dst: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0xD3);
    out.push(modrm(0b11, 7, @truncate(dst)));
    return out;
}

/// NEG r64 (two's complement negate)
pub inline fn negR(dst: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0xF7);
    out.push(modrm(0b11, 3, @truncate(dst)));
    return out;
}

/// ADD r64, imm32 (sign-extended, sets RFLAGS)
pub inline fn addImm32(dst: u4, imm: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0x81);
    out.push(modrm(0b11, 0, @truncate(dst)));
    out.pushI32(imm);
    return out;
}

/// SUB r64, imm32 (sign-extended, sets RFLAGS)
pub inline fn subImm32(dst: u4, imm: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0x81);
    out.push(modrm(0b11, 5, @truncate(dst)));
    out.pushI32(imm);
    return out;
}

/// XOR r64, imm32 (sign-extended, sets RFLAGS)
pub inline fn xorImm32(dst: u4, imm: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0x81);
    out.push(modrm(0b11, 6, @truncate(dst)));
    out.pushI32(imm);
    return out;
}

/// BSR r64, r64 (bit scan reverse; sets ZF=1 iff src==0)
pub inline fn bsrRR(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0xBD);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// BSF r64, r64 (bit scan forward; sets ZF=1 iff src==0)
pub inline fn bsfRR(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0xBC);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// CMP r64, imm32 (sign-extended, sets RFLAGS)
pub inline fn cmpImm32(lhs: u4, imm: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(lhs >> 3)));
    out.push(0x81);
    out.push(modrm(0b11, 7, @truncate(lhs)));
    out.pushI32(imm);
    return out;
}

/// CMOVcc r64, r64 (branchless conditional move: dst = cond ? src : dst)
pub inline fn cmovcc(cc: u4, dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0x40 | @as(u8, cc));
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// AND r64, imm32 (sign-extended)
pub inline fn andImm32(dst: u4, imm: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(dst >> 3)));
    out.push(0x81);
    out.push(modrm(0b11, 4, @truncate(dst)));
    out.pushI32(imm);
    return out;
}

/// SETcc r8 (low byte of dst) + MOVZX r64, r8
pub inline fn setcc(cc: u4, dst: u4) EncodedBytes {
    var out = EncodedBytes{};
    if (dst >= 4) out.push(rex(0, 0, 0, @truncate(dst >> 3)));
    out.push(0x0F);
    out.push(0x90 | @as(u8, cc));
    out.push(modrm(0b11, 0, @truncate(dst)));
    return out;
}

/// MOVZX r64, r8 (zero-extend low byte of src into dst)
pub inline fn movzx8To64(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0xB6);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// MOV r64, [base + disp32]
pub inline fn loadDisp32(dst: u4, base: u4, disp: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(base >> 3)));
    out.push(0x8B);
    out.push(modrm(0b10, @truncate(dst), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24); // SIB for RSP/R12
    out.pushI32(disp);
    return out;
}

/// MOV [base + disp32], src
pub inline fn storeDisp32(base: u4, disp: i32, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(src >> 3), 0, @truncate(base >> 3)));
    out.push(0x89);
    out.push(modrm(0b10, @truncate(src), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// JMP rel32
pub inline fn jmpRel32(rel: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xE9);
    out.pushI32(rel);
    return out;
}

/// Jcc rel32 (cc: 0x0=O, 0x2=B/C, 0x3=AE/NC, 0x4=E, 0x5=NE, 0xC=L, 0xD=GE, 0xE=LE, 0xF=G)
pub inline fn jccRel32(cc: u4, rel: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0x0F);
    out.push(0x80 | @as(u8, cc));
    out.pushI32(rel);
    return out;
}

/// CALL rel32
pub inline fn callRel32(rel: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xE8);
    out.pushI32(rel);
    return out;
}

/// CALL r64 (indirect call through register)
pub inline fn callReg(r: u4) EncodedBytes {
    var out = EncodedBytes{};
    if (r >= 8) out.push(rex(0, 0, 0, 1));
    out.push(0xFF);
    out.push(modrm(0b11, 2, @truncate(r)));
    return out;
}

/// JMP r64 (indirect jump through register)
pub inline fn jmpReg(r: u4) EncodedBytes {
    var out = EncodedBytes{};
    if (r >= 8) out.push(rex(0, 0, 0, 1));
    out.push(0xFF);
    out.push(modrm(0b11, 4, @truncate(r)));
    return out;
}

/// PUSH r64
pub inline fn pushReg(r: u4) EncodedBytes {
    var out = EncodedBytes{};
    if (r >= 8) out.push(rex(0, 0, 0, 1));
    out.push(0x50 + @as(u8, @as(u3, @truncate(r))));
    return out;
}

/// POP r64
pub inline fn popReg(r: u4) EncodedBytes {
    var out = EncodedBytes{};
    if (r >= 8) out.push(rex(0, 0, 0, 1));
    out.push(0x58 + @as(u8, @as(u3, @truncate(r))));
    return out;
}

/// RET
pub inline fn ret() EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xC3);
    return out;
}

/// RET imm16 (return and pop imm16 bytes from RSP)
pub inline fn retImm16(imm: u16) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xC2);
    out.push(@truncate(imm));
    out.push(@truncate(imm >> 8));
    return out;
}

/// UD2 (deterministic software trap)
pub inline fn ud2() EncodedBytes {
    var out = EncodedBytes{};
    out.push(0x0F);
    out.push(0x0B);
    return out;
}

/// CQO (sign-extend RAX into RDX:RAX)
pub inline fn cqo() EncodedBytes {
    var out = EncodedBytes{};
    out.push(0x48);
    out.push(0x99);
    return out;
}

/// IDIV r64 (signed RDX:RAX / src -> quot RAX, rem RDX)
pub inline fn idivR(src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(src >> 3)));
    out.push(0xF7);
    out.push(modrm(0b11, 7, @truncate(src)));
    return out;
}

/// DIV r64 (unsigned RDX:RAX / src -> quot RAX, rem RDX)
pub inline fn divR(src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, 0, 0, @truncate(src >> 3)));
    out.push(0xF7);
    out.push(modrm(0b11, 6, @truncate(src)));
    return out;
}

/// MOVZX r64, r16 (zero-extend low 16 bits of src into dst)
pub inline fn movzx16To64(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0xB7);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// MOV r32, r32 (zero-extends low 32 bits of src into 64-bit dst)
pub inline fn mov32RR(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    if (dst >= 8 or src >= 8) out.push(rex(0, @truncate(src >> 3), 0, @truncate(dst >> 3)));
    out.push(0x89);
    out.push(modrm(0b11, @truncate(src), @truncate(dst)));
    return out;
}

/// MOVSX r64, r8 (sign-extend low 8 bits of src into dst)
pub inline fn movsx8To64(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0xBE);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// MOVSX r64, r16 (sign-extend low 16 bits of src into dst)
pub inline fn movsx16To64(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0xBF);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// MOVSXD r64, r32 (sign-extend low 32 bits of src into dst)
pub inline fn movsx32To64(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x63);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

inline fn emitSseRR(prefix: u8, opcode: u8, dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    if (prefix != 0) out.push(prefix);
    if (dst >= 8 or src >= 8) out.push(rex(0, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(opcode);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// MOVSD xmm, xmm
pub inline fn movsdRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF2, 0x10, dst, src);
}

/// ADDSD xmm, xmm
pub inline fn addsdRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF2, 0x58, dst, src);
}

/// SUBSD xmm, xmm
pub inline fn subsdRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF2, 0x5C, dst, src);
}

/// MULSD xmm, xmm
pub inline fn mulsdRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF2, 0x59, dst, src);
}

/// DIVSD xmm, xmm
pub inline fn divsdRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF2, 0x5E, dst, src);
}

/// SQRTSD xmm, xmm
pub inline fn sqrtsdRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF2, 0x51, dst, src);
}

/// ADDSS xmm, xmm
pub inline fn addssRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF3, 0x58, dst, src);
}

/// SUBSS xmm, xmm
pub inline fn subssRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF3, 0x5C, dst, src);
}

/// MULSS xmm, xmm
pub inline fn mulssRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF3, 0x59, dst, src);
}

/// DIVSS xmm, xmm
pub inline fn divssRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF3, 0x5E, dst, src);
}

/// SQRTSS xmm, xmm
pub inline fn sqrtssRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF3, 0x51, dst, src);
}

/// UCOMISD xmm, xmm
pub inline fn ucomisdRR(lhs: u4, rhs: u4) EncodedBytes {
    return emitSseRR(0x66, 0x2E, lhs, rhs);
}

/// UCOMISS xmm, xmm
pub inline fn ucomissRR(lhs: u4, rhs: u4) EncodedBytes {
    return emitSseRR(0x00, 0x2E, lhs, rhs);
}

/// XORPD xmm, xmm (used for FNEG)
pub inline fn xorpdRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0x66, 0x57, dst, src);
}

/// ANDPD xmm, xmm (used for FABS)
pub inline fn andpdRR(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0x66, 0x54, dst, src);
}

/// MOVQ xmm, r64
pub inline fn movqGprToXmm(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0x66);
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0x6E);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// MOVQ r64, xmm
pub inline fn movqXmmToGpr(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0x66);
    out.push(rex(1, @truncate(src >> 3), 0, @truncate(dst >> 3)));
    out.push(0x0F);
    out.push(0x7E);
    out.push(modrm(0b11, @truncate(src), @truncate(dst)));
    return out;
}

/// MOVSD xmm, [base + disp32]
pub inline fn movsdLoadDisp32(dst: u4, base: u4, disp: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xF2);
    if (dst >= 8 or base >= 8) out.push(rex(0, @truncate(dst >> 3), 0, @truncate(base >> 3)));
    out.push(0x0F);
    out.push(0x10);
    out.push(modrm(0b10, @truncate(dst), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOVSD [base + disp32], xmm
pub inline fn movsdStoreDisp32(base: u4, disp: i32, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xF2);
    if (src >= 8 or base >= 8) out.push(rex(0, @truncate(src >> 3), 0, @truncate(base >> 3)));
    out.push(0x0F);
    out.push(0x11);
    out.push(modrm(0b10, @truncate(src), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// CVTSI2SD xmm, r64 (signed i64 to f64)
pub inline fn cvtsi2sd(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xF2);
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0x2A);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// CVTSI2SS xmm, r64 (signed i64 to f32)
pub inline fn cvtsi2ss(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xF3);
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0x2A);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// CVTSS2SD xmm, xmm (f32 to f64)
pub inline fn cvtss2sd(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF3, 0x5A, dst, src);
}

/// CVTSD2SS xmm, xmm (f64 to f32)
pub inline fn cvtsd2ss(dst: u4, src: u4) EncodedBytes {
    return emitSseRR(0xF2, 0x5A, dst, src);
}

/// LEA r64, [base + disp32]
pub inline fn leaDisp32(dst: u4, base: u4, disp: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(base >> 3)));
    out.push(0x8D);
    out.push(modrm(0b10, @truncate(dst), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOVZX r64, byte [base + disp32]
pub inline fn loadU8Disp32(dst: u4, base: u4, disp: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(base >> 3)));
    out.push(0x0F);
    out.push(0xB6);
    out.push(modrm(0b10, @truncate(dst), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOVZX r64, word [base + disp32]
pub inline fn loadU16Disp32(dst: u4, base: u4, disp: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(base >> 3)));
    out.push(0x0F);
    out.push(0xB7);
    out.push(modrm(0b10, @truncate(dst), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOV r32, dword [base + disp32] (zero-extends to 64-bit)
pub inline fn loadU32Disp32(dst: u4, base: u4, disp: i32) EncodedBytes {
    var out = EncodedBytes{};
    if (dst >= 8 or base >= 8) out.push(rex(0, @truncate(dst >> 3), 0, @truncate(base >> 3)));
    out.push(0x8B);
    out.push(modrm(0b10, @truncate(dst), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOVSX r64, byte [base + disp32]
pub inline fn loadI8Disp32(dst: u4, base: u4, disp: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(base >> 3)));
    out.push(0x0F);
    out.push(0xBE);
    out.push(modrm(0b10, @truncate(dst), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOVSX r64, word [base + disp32]
pub inline fn loadI16Disp32(dst: u4, base: u4, disp: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(base >> 3)));
    out.push(0x0F);
    out.push(0xBF);
    out.push(modrm(0b10, @truncate(dst), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOVSXD r64, dword [base + disp32]
pub inline fn loadI32Disp32(dst: u4, base: u4, disp: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(base >> 3)));
    out.push(0x63);
    out.push(modrm(0b10, @truncate(dst), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOV byte [base + disp32], r8
pub inline fn store8Disp32(base: u4, disp: i32, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    if (src >= 4 or base >= 8) out.push(rex(0, @truncate(src >> 3), 0, @truncate(base >> 3)));
    out.push(0x88);
    out.push(modrm(0b10, @truncate(src), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOV word [base + disp32], r16
pub inline fn store16Disp32(base: u4, disp: i32, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0x66);
    if (src >= 8 or base >= 8) out.push(rex(0, @truncate(src >> 3), 0, @truncate(base >> 3)));
    out.push(0x89);
    out.push(modrm(0b10, @truncate(src), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOV dword [base + disp32], r32
pub inline fn store32Disp32(base: u4, disp: i32, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    if (src >= 8 or base >= 8) out.push(rex(0, @truncate(src >> 3), 0, @truncate(base >> 3)));
    out.push(0x89);
    out.push(modrm(0b10, @truncate(src), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOVSS xmm, dword [base + disp32]
pub inline fn movssLoadDisp32(dst: u4, base: u4, disp: i32) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xF3);
    if (dst >= 8 or base >= 8) out.push(rex(0, @truncate(dst >> 3), 0, @truncate(base >> 3)));
    out.push(0x0F);
    out.push(0x10);
    out.push(modrm(0b10, @truncate(dst), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// MOVSS dword [base + disp32], xmm
pub inline fn movssStoreDisp32(base: u4, disp: i32, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xF3);
    if (src >= 8 or base >= 8) out.push(rex(0, @truncate(src >> 3), 0, @truncate(base >> 3)));
    out.push(0x0F);
    out.push(0x11);
    out.push(modrm(0b10, @truncate(src), @truncate(base)));
    if ((base & 7) == 4) out.push(0x24);
    out.pushI32(disp);
    return out;
}

/// CVTTSD2SI r64, xmm (f64 to signed i64, truncate)
pub inline fn cvttsd2si(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xF2);
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0x2C);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}

/// CVTTSS2SI r64, xmm (f32 to signed i64, truncate)
pub inline fn cvttss2si(dst: u4, src: u4) EncodedBytes {
    var out = EncodedBytes{};
    out.push(0xF3);
    out.push(rex(1, @truncate(dst >> 3), 0, @truncate(src >> 3)));
    out.push(0x0F);
    out.push(0x2C);
    out.push(modrm(0b11, @truncate(dst), @truncate(src)));
    return out;
}
"""


def render_meta_zig(
    isa: str,
    word_bytes: int,
    num_gprs: int,
    c_arg_regs: List[int],
    c_ret_regs: List[int],
    roc_internal_arg_regs: List[int],
    roc_internal_ret_regs: List[int],
    caller_saved: List[int],
    callee_saved: List[int],
    scratch_regs: List[int],
    fp_reg: int,
    sp_reg: int,
    has_hw_overflow_flag: bool,
    num_fprs: int,
    fp_arg_regs: List[int],
    fp_ret_regs: List[int],
    fp_caller_saved: List[int],
    fp_callee_saved: List[int],
    fp_scratch_regs: List[int],
) -> str:
    def mask_of(regs: List[int]) -> int:
        m = 0
        for r in regs:
            m |= 1 << r
        return m

    def arr(regs: List[int]) -> str:
        return ", ".join(str(r) for r in regs)

    allocatable = [r for r in (caller_saved + callee_saved) if r not in scratch_regs]
    fp_allocatable = [r for r in (fp_caller_saved + fp_callee_saved) if r not in fp_scratch_regs]
    return f"""//! Generated formal ISA register-file, ABI, and clobber metadata for {isa}.
//! Generated by `tools/isa_gen/gen_isa.py`.

/// Canonical ISA name.
pub const isa_name = "{isa}";
/// Native machine word size in bytes.
pub const word_bytes: u8 = {word_bytes};
/// Total architectural general-purpose registers.
pub const num_gprs: u8 = {num_gprs};
/// Total architectural floating-point registers.
pub const num_fprs: u8 = {num_fprs};
/// Whether hardware integer arithmetic sets a dedicated overflow flag.
pub const has_hw_overflow_flag: bool = {"true" if has_hw_overflow_flag else "false"};

/// Frame-pointer register number.
pub const fp_reg: u8 = {fp_reg};
/// Stack-pointer register number.
pub const sp_reg: u8 = {sp_reg};

/// Standard platform C ABI argument registers.
pub const c_arg_regs = [_]u8{{ {arr(c_arg_regs)} }};
/// Standard platform C ABI return registers.
pub const c_ret_regs = [_]u8{{ {arr(c_ret_regs)} }};

/// Closed-world `.lss` internal calling convention argument registers.
pub const roc_internal_arg_regs = [_]u8{{ {arr(roc_internal_arg_regs)} }};
/// Closed-world `.lss` internal calling convention return registers (fits 3-word Str/List).
pub const roc_internal_ret_regs = [_]u8{{ {arr(roc_internal_ret_regs)} }};

/// Allocatable GPRs (caller-saved first, then callee-saved, excluding reserved/scratch).
pub const allocatable_gprs = [_]u8{{ {arr(allocatable)} }};
/// Reserved scratch registers for spill materialization and cycle breaking.
pub const scratch_regs = [_]u8{{ {arr(scratch_regs)} }};
/// Callee-saved general-purpose registers.
pub const callee_saved_regs = [_]u8{{ {arr(callee_saved)} }};

/// Bitmask of caller-saved general-purpose registers.
pub const caller_saved_mask: u32 = 0x{mask_of(caller_saved):08x};
/// Bitmask of callee-saved general-purpose registers.
pub const callee_saved_mask: u32 = 0x{mask_of(callee_saved):08x};
/// Bitmask of allocatable general-purpose registers.
pub const allocatable_mask: u32 = 0x{mask_of(allocatable):08x};
/// Bitmask of reserved scratch registers.
pub const scratch_mask: u32 = 0x{mask_of(scratch_regs):08x};

/// Floating-point argument registers.
pub const fp_arg_regs = [_]u8{{ {arr(fp_arg_regs)} }};
/// Floating-point return registers.
pub const fp_ret_regs = [_]u8{{ {arr(fp_ret_regs)} }};
/// Allocatable floating-point registers (caller-saved first, then callee-saved).
pub const allocatable_fprs = [_]u8{{ {arr(fp_allocatable)} }};
/// Reserved floating-point scratch registers for spill materialization and cycle breaking.
pub const fp_scratch_regs = [_]u8{{ {arr(fp_scratch_regs)} }};
/// Callee-saved floating-point registers.
pub const fp_callee_saved_regs = [_]u8{{ {arr(fp_callee_saved)} }};

/// Bitmask of caller-saved floating-point registers.
pub const fp_caller_saved_mask: u32 = 0x{mask_of(fp_caller_saved):08x};
/// Bitmask of callee-saved floating-point registers.
pub const fp_callee_saved_mask: u32 = 0x{mask_of(fp_callee_saved):08x};
/// Bitmask of allocatable floating-point registers.
pub const fp_allocatable_mask: u32 = 0x{mask_of(fp_allocatable):08x};
/// Bitmask of reserved floating-point scratch registers.
pub const fp_scratch_mask: u32 = 0x{mask_of(fp_scratch_regs):08x};
"""


def _render_all_generated_files() -> Tuple[int, Dict[Path, str]]:
    """Run Z3 fixed-32-bit bijection proofs and return (verified_count, rel_path -> content)."""
    total_verified = 0
    files: Dict[Path, str] = {}

    # 1. Z3-verify every fixed-32-bit ISA instruction encoding bijection
    for isa, insts in (("aarch64", AARCH64_INSTS), ("riscv64", RISCV64_INSTS), ("arm32", ARM32_INSTS)):
        for inst in insts:
            verify_fixed32_bijection(isa, inst)
            total_verified += 1
        files[Path(isa) / "generated" / "encode.zig"] = render_fixed32_encode_zig(isa, insts)

    # 2. Emit x86-64 formal encoder
    files[Path("x86_64") / "generated" / "encode.zig"] = render_x86_64_encode_zig()

    # 3. Emit formal register/ABI metadata for all 4 native ISAs
    metas = {
        "aarch64": render_meta_zig(
            isa="aarch64",
            word_bytes=8,
            num_gprs=32,
            c_arg_regs=[0, 1, 2, 3, 4, 5, 6, 7],
            c_ret_regs=[0, 1],
            roc_internal_arg_regs=[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            roc_internal_ret_regs=[0, 1, 2, 3],
            caller_saved=[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
            callee_saved=[19, 20, 21, 22, 23, 24, 25, 26, 27, 28],
            scratch_regs=[16, 17],  # IP0, IP1
            fp_reg=29,
            sp_reg=31,
            has_hw_overflow_flag=True,
            num_fprs=32,
            fp_arg_regs=[0, 1, 2, 3, 4, 5, 6, 7],
            fp_ret_regs=[0, 1, 2, 3],
            fp_caller_saved=[0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
            fp_callee_saved=[8, 9, 10, 11, 12, 13, 14, 15],  # D8..D15
            fp_scratch_regs=[16, 17],  # V16, V17
        ),
        "x86_64": render_meta_zig(
            isa="x86_64",
            word_bytes=8,
            num_gprs=16,
            c_arg_regs=[7, 6, 2, 1, 8, 9],  # RDI, RSI, RDX, RCX, R8, R9 (SysV)
            c_ret_regs=[0, 2],  # RAX, RDX
            roc_internal_arg_regs=[7, 6, 2, 1, 8, 9, 10],
            roc_internal_ret_regs=[0, 2, 1],  # RAX, RDX, RCX (fits 24B Str/List!)
            caller_saved=[0, 1, 2, 6, 7, 8, 9, 10, 11],
            callee_saved=[3, 12, 13, 14, 15],  # RBX, R12-R15
            scratch_regs=[11],  # R11
            fp_reg=5,  # RBP
            sp_reg=4,  # RSP
            has_hw_overflow_flag=True,
            num_fprs=16,
            fp_arg_regs=[0, 1, 2, 3, 4, 5, 6, 7],  # XMM0..XMM7
            fp_ret_regs=[0, 1],  # XMM0..XMM1
            fp_caller_saved=[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
            fp_callee_saved=[],
            fp_scratch_regs=[14, 15],  # XMM14, XMM15
        ),
        "riscv64": render_meta_zig(
            isa="riscv64",
            word_bytes=8,
            num_gprs=32,
            c_arg_regs=[10, 11, 12, 13, 14, 15, 16, 17],  # a0..a7
            c_ret_regs=[10, 11],  # a0, a1
            roc_internal_arg_regs=[10, 11, 12, 13, 14, 15, 16, 17, 5, 6, 7],
            roc_internal_ret_regs=[10, 11, 12, 13],  # a0..a3 (fits 24B Str/List!)
            caller_saved=[5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31],
            callee_saved=[9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],  # s1..s11
            scratch_regs=[30, 31],  # t5, t6
            fp_reg=8,  # s0/fp
            sp_reg=2,  # sp
            has_hw_overflow_flag=False,
            num_fprs=32,
            fp_arg_regs=[10, 11, 12, 13, 14, 15, 16, 17],  # fa0..fa7
            fp_ret_regs=[10, 11],
            fp_caller_saved=[0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31],
            fp_callee_saved=[8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
            fp_scratch_regs=[30, 31],
        ),
        "arm32": render_meta_zig(
            isa="arm32",
            word_bytes=4,
            num_gprs=16,
            c_arg_regs=[0, 1, 2, 3],
            c_ret_regs=[0, 1],
            roc_internal_arg_regs=[0, 1, 2, 3, 4, 5],
            roc_internal_ret_regs=[0, 1, 2],
            caller_saved=[0, 1, 2, 3, 12],
            callee_saved=[4, 5, 6, 7, 8, 9, 10],
            scratch_regs=[12],  # r12/ip
            fp_reg=11,  # r11/fp
            sp_reg=13,  # r13/sp
            has_hw_overflow_flag=True,
            num_fprs=16,
            fp_arg_regs=[0, 1, 2, 3],
            fp_ret_regs=[0, 1],
            fp_caller_saved=[0, 1, 2, 3, 4, 5, 6, 7],
            fp_callee_saved=[8, 9, 10, 11, 12, 13],
            fp_scratch_regs=[14, 15],
        ),
    }

    for isa, text in metas.items():
        files[Path(isa) / "generated" / "meta.zig"] = text

    # Microsoft x64 (Windows amd64) ABI metadata sharing the formal x86-64 encoder.
    files[Path("x86_64") / "generated" / "meta_windows.zig"] = render_meta_zig(
        isa="x86_64_windows",
        word_bytes=8,
        num_gprs=16,
        c_arg_regs=[1, 2, 8, 9],  # RCX, RDX, R8, R9 (Microsoft x64)
        c_ret_regs=[0, 2],  # RAX (plus RDX for 16B internal)
        roc_internal_arg_regs=[1, 2, 8, 9],  # RCX, RDX, R8, R9 (matches LirCodeGen Win64)
        roc_internal_ret_regs=[0, 2, 1],  # RAX, RDX, RCX
        caller_saved=[0, 1, 2, 8, 9, 10, 11],  # RAX, RCX, RDX, R8-R11
        callee_saved=[3, 6, 7, 12, 13, 14, 15],  # RBX, RSI, RDI, R12-R15
        scratch_regs=[11],  # R11 (volatile)
        fp_reg=5,  # RBP
        sp_reg=4,  # RSP
        has_hw_overflow_flag=True,
        num_fprs=16,
        fp_arg_regs=[0, 1, 2, 3],  # XMM0..XMM3 (position-based with RCX..R9)
        fp_ret_regs=[0],  # XMM0
        fp_caller_saved=[0, 1, 2, 3, 4, 5],  # XMM0..XMM5 (volatile)
        fp_callee_saved=[6, 7, 8, 9, 10, 11, 12, 13, 14, 15],  # XMM6..XMM15 (128-bit non-volatile)
        fp_scratch_regs=[4, 5],  # XMM4, XMM5 (volatile scratch)
    )

    return total_verified, files


def _write_and_fmt(out_base: Path, files: Dict[Path, str]) -> None:
    import shutil
    import subprocess

    for rel, text in files.items():
        dst = out_base / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(text, encoding="utf-8")

    if shutil.which("zig"):
        subprocess.run(["zig", "fmt", str(out_base)], check=True, stdout=subprocess.DEVNULL)


def main() -> int:
    import argparse
    import difflib
    import tempfile

    parser = argparse.ArgumentParser(
        description="Z3-verify fixed-32-bit ISA encodings and generate/check encode.zig & meta.zig"
    )
    parser.add_argument(
        "--verify-only",
        action="store_true",
        help="Run Z3 fixed-32-bit bijection proofs without writing any Zig files",
    )
    parser.add_argument(
        "--check-isa-root",
        type=Path,
        default=None,
        help="Directory containing <isa>/generated/{encode,meta}.zig to verify byte-for-byte against generator output",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=None,
        help="Directory under which to write <isa>/generated/{encode,meta}.zig",
    )
    args = parser.parse_args()

    total_verified, files = _render_all_generated_files()

    if args.verify_only and args.check_isa_root is None and args.out_dir is None:
        print(f"gen_isa: Z3-verified {total_verified} fixed-32-bit encodings (verify-only).")
        return 0

    if args.check_isa_root is not None:
        check_root = args.check_isa_root
        if not check_root.is_dir():
            print(f"error: ISA root not found: {check_root}", file=sys.stderr)
            return 2
        with tempfile.TemporaryDirectory(prefix="gen_isa_check_") as tmp:
            tmp_root = Path(tmp)
            _write_and_fmt(tmp_root, files)
            checked = 0
            mismatches = 0
            for rel in sorted(files):
                target = check_root / rel
                if not target.is_file():
                    continue
                checked += 1
                expected = (tmp_root / rel).read_text(encoding="utf-8")
                actual = target.read_text(encoding="utf-8")
                if actual != expected:
                    mismatches += 1
                    print(f"MISMATCH: {target}", file=sys.stderr)
                    diff = difflib.unified_diff(
                        expected.splitlines(keepends=True),
                        actual.splitlines(keepends=True),
                        fromfile=f"generated/{rel}",
                        tofile=str(target),
                    )
                    sys.stderr.writelines(list(diff)[:80])
            if checked == 0:
                print(f"error: no generated encode.zig/meta.zig files found under {check_root}", file=sys.stderr)
                return 2
            if mismatches:
                print(
                    f"gen_isa: {mismatches}/{checked} checked files differed from generator output.",
                    file=sys.stderr,
                )
                return 1
            print(
                f"gen_isa: Z3-verified {total_verified} fixed-32-bit encodings + "
                f"{checked}/{checked} generated files match byte-for-byte."
            )
            return 0

    if args.out_dir is not None:
        out_base = args.out_dir
    else:
        repo_root = Path(__file__).resolve().parents[2]
        out_base = repo_root / "src" / "backend" / "native" / "isa"
        if not out_base.is_dir():
            print(
                f"error: default output dir not found ({out_base}); pass --verify-only, --check-isa-root, or --out-dir",
                file=sys.stderr,
            )
            return 2

    _write_and_fmt(out_base, files)
    print(f"gen_isa: Z3-verified {total_verified} fixed-32-bit encodings + generated encode.zig & meta.zig for 4 ISAs.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
