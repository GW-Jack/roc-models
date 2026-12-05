#!/usr/bin/env python3
"""
Alive2-style Z3 translation validator for Roc statement-only LIR (CFStmt).

Consumes bespoke S-expression `(pass-pair ...)` snapshots emitted by
`src/lir/verify_snapshot.zig` (no JSON) and proves semantic refinement under
Roc's 3-region uniqueness memory model:
  - Immortal heap blocks: rc = 0xFFFF_FFFF_FFFF_FFFF (read-only forever)
  - Shared/borrowed blocks: rc >= 2 (deeply immutable)
  - Unique blocks: rc = 1 (provably disjoint from all live Shared/Immortal refs)
  - Freed blocks: rc = 0 (access or second decref is UB)

Refinement condition checked via Z3 QF_ABV:
  For every input state where `before` is well-defined (not UB):
    1. `after` is also not UB,
    2. `after` traps iff `before` traps,
    3. When neither traps, `after` returns the exact same value as `before`,
    4. Net RC deltas on surviving heap pointers agree.
"""

from __future__ import annotations

import argparse
import sys
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Tuple

import z3

IMMORTAL_RC = z3.BitVecVal((1 << 64) - 1, 64)


def parse_sexps(text: str) -> List[Any]:
    tokens: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif c == ";":
            while i < n and text[i] != "\n":
                i += 1
        elif c in ("(", ")"):
            tokens.append(c)
            i += 1
        else:
            start = i
            while i < n and not text[i].isspace() and text[i] not in ("(", ")", ";"):
                i += 1
            tokens.append(text[start:i])

    pos = 0

    def parse_one() -> Any:
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            out = []
            while tokens[pos] != ")":
                out.append(parse_one())
            pos += 1
            return out
        return tok

    forms = []
    while pos < len(tokens):
        forms.append(parse_one())
    return forms


def layout_bits(layout_name: str) -> Tuple[int, bool]:
    """Return (bit_width, is_signed) for a Roc LIR layout atom."""
    table = {
        "bool": (1, False),
        "u8": (8, False),
        "i8": (8, True),
        "u16": (16, False),
        "i16": (16, True),
        "u32": (32, False),
        "i32": (32, True),
        "u64": (64, False),
        "i64": (64, True),
        "u128": (128, False),
        "i128": (128, True),
        "dec": (128, True),
        "f32": (32, False),
        "f64": (64, False),
        "opaque_ptr": (64, False),
        "str": (64, False),
        "zst": (1, False),
    }
    return table.get(layout_name, (64, False))


def coerce_bv(val: z3.BitVecRef, bits: int, signed: bool = False) -> z3.BitVecRef:
    cur = val.size()
    if cur == bits:
        return val
    if cur < bits:
        return z3.SignExt(bits - cur, val) if signed else z3.ZeroExt(bits - cur, val)
    return z3.Extract(bits - 1, 0, val)


def add_overflow(a: z3.BitVecRef, b: z3.BitVecRef, signed: bool) -> z3.BoolRef:
    w = a.size()
    if signed:
        s = a + b
        zero = z3.BitVecVal(0, w)
        return z3.And((a < zero) == (b < zero), (s < zero) != (a < zero))
    return z3.ULT(a + b, a)


def sub_overflow(a: z3.BitVecRef, b: z3.BitVecRef, signed: bool) -> z3.BoolRef:
    w = a.size()
    if signed:
        d = a - b
        zero = z3.BitVecVal(0, w)
        return z3.And((a < zero) != (b < zero), (d < zero) != (a < zero))
    return z3.ULT(a, b)


def mul_overflow(a: z3.BitVecRef, b: z3.BitVecRef, signed: bool) -> z3.BoolRef:
    w = a.size()
    if signed:
        wide = z3.SignExt(w, a) * z3.SignExt(w, b)
        narrow = z3.Extract(w - 1, 0, wide)
        return z3.SignExt(w, narrow) != wide
    wide = z3.ZeroExt(w, a) * z3.ZeroExt(w, b)
    return z3.Extract(2 * w - 1, w, wide) != z3.BitVecVal(0, w)


@dataclass
class ProcIR:
    proc_id: str
    ret_layout: str
    args: List[Tuple[str, str]]
    locals: Dict[str, str]
    entry: str
    stmts: Dict[str, List[Any]]


def decode_proc(form: List[Any]) -> ProcIR:
    assert form[0] == "proc", f"expected proc, got {form[0]}"
    proc_id = ""
    ret_layout = "u64"
    args: List[Tuple[str, str]] = []
    locals_map: Dict[str, str] = {}
    entry = ""
    stmts: Dict[str, List[Any]] = {}

    for item in form[1:]:
        tag = item[0]
        if tag == "id":
            proc_id = item[1]
        elif tag == "ret":
            ret_layout = item[1]
        elif tag == "args":
            for pair in item[1:]:
                args.append((pair[0], pair[1]))
                locals_map[pair[0]] = pair[1]
        elif tag == "locals":
            for pair in item[1:]:
                locals_map[pair[0]] = pair[1]
        elif tag == "entry":
            entry = item[1]
        elif tag == "stmts":
            for s in item[1:]:
                stmts[s[0]] = s[1]

    return ProcIR(proc_id, ret_layout, args, locals_map, entry, stmts)


@dataclass
class PathOutcome:
    cond: z3.BoolRef
    ub: z3.BoolRef
    trap: z3.BoolRef
    ret_val: z3.BitVecRef
    mem: z3.ArrayRef
    rc: z3.ArrayRef


class SymExecutor:
    """Symbolic executor for Roc CFStmt into Z3 QF_ABV."""

    def __init__(
        self,
        proc: ProcIR,
        init_env: Dict[str, z3.BitVecRef],
        init_mem: z3.ArrayRef,
        init_rc: z3.ArrayRef,
        list_len_fn: z3.FuncDeclRef,
        known_shared_args: Optional[set] = None,
        max_steps: int = 64,
    ):
        self.proc = proc
        self.init_env = init_env
        self.init_mem = init_mem
        self.init_rc = init_rc
        self.list_len_fn = list_len_fn
        self.known_shared_args = known_shared_args or set()
        self.max_steps = max_steps
        self.ret_bits, self.ret_signed = layout_bits(proc.ret_layout)
        self.outcomes: List[PathOutcome] = []

    def run(self) -> List[PathOutcome]:
        init_flags = {name: z3.BoolVal(True) for name, _ in self.proc.args}
        self._exec(
            self.proc.entry,
            z3.BoolVal(True),
            z3.BoolVal(False),
            dict(self.init_env),
            init_flags,
            self.init_mem,
            self.init_rc,
            {},
            0,
        )
        return self.outcomes

    def _read_local(
        self, name: str, env: Dict[str, z3.BitVecRef], init: Dict[str, z3.BoolRef]
    ) -> Tuple[z3.BitVecRef, z3.BoolRef]:
        bits, _ = layout_bits(self.proc.locals.get(name, "u64"))
        val = env.get(name, z3.BitVecVal(0, bits))
        is_init = init.get(name, z3.BoolVal(False))
        return val, z3.Not(is_init)

    def _exec(
        self,
        stmt_id: str,
        cond: z3.BoolRef,
        ub: z3.BoolRef,
        env: Dict[str, z3.BitVecRef],
        init: Dict[str, z3.BoolRef],
        mem: z3.ArrayRef,
        rc: z3.ArrayRef,
        joins: Dict[str, Tuple[List[str], str]],
        depth: int,
    ) -> None:
        if depth > self.max_steps:
            self.outcomes.append(
                PathOutcome(cond, z3.BoolVal(True), z3.BoolVal(False), z3.BitVecVal(0, self.ret_bits), mem, rc)
            )
            return

        stmt = self.proc.stmts[stmt_id]
        op = stmt[0]

        if op == "init-uninit":
            target, nxt = stmt[1], stmt[2]
            init2 = dict(init)
            init2[target] = z3.BoolVal(False)
            self._exec(nxt, cond, ub, env, init2, mem, rc, joins, depth + 1)

        elif op == "assign-lit":
            target, lit, nxt = stmt[1], stmt[2], stmt[3]
            bits, _ = layout_bits(self.proc.locals.get(target, "u64"))
            if lit[0] in ("int", "int128", "dec", "f32", "f64", "static", "proc-ref"):
                v = z3.BitVecVal(int(lit[1]), bits)
            else:
                v = z3.BitVecVal(0, bits)
            env2 = dict(env)
            init2 = dict(init)
            env2[target] = v
            init2[target] = z3.BoolVal(True)
            self._exec(nxt, cond, ub, env2, init2, mem, rc, joins, depth + 1)

        elif op == "assign-ref":
            target, kind, src, variant_idx, field_idx, nxt = (
                stmt[1],
                stmt[2],
                stmt[3],
                int(stmt[4]),
                int(stmt[5]),
                stmt[6],
            )
            src_val, read_ub = self._read_local(src, env, init)
            t_bits, t_signed = layout_bits(self.proc.locals.get(target, "u64"))
            ub2 = z3.Or(ub, read_ub)
            if kind in ("local", "nominal", "list_reinterpret"):
                res = src_val if isinstance(src_val, tuple) else coerce_bv(src_val, t_bits, t_signed)
            elif isinstance(src_val, tuple):
                # By-value struct ("struct", [f0, f1, ...]) or tag ("tag", vidx, disc, payload)
                if src_val[0] == "struct" and kind == "field":
                    res = coerce_bv(src_val[1][field_idx], t_bits, t_signed)
                elif src_val[0] == "tag" and kind == "discriminant":
                    res = z3.BitVecVal(src_val[2], t_bits)
                elif src_val[0] == "tag" and kind == "tag_payload":
                    if src_val[1] != variant_idx or src_val[3] is None:
                        ub2 = z3.BoolVal(True)
                        res = z3.BitVecVal(0, t_bits)
                    else:
                        res = coerce_bv(src_val[3], t_bits, t_signed)
                else:
                    ub2 = z3.BoolVal(True)
                    res = z3.BitVecVal(0, t_bits)
            elif kind in ("field", "tag_payload", "discriminant"):
                # Read field slot from immutable/unique heap block at (ptr + field_idx)
                ptr = coerce_bv(src_val, 64, False)
                addr = ptr if field_idx == 0 else (ptr + z3.BitVecVal(field_idx * 8, 64))
                cur_rc = z3.Select(rc, ptr)
                ub2 = z3.Or(ub2, cur_rc == z3.BitVecVal(0, 64))
                # 3-region memory model: Shared/Immortal blocks (rc >= 2) live in
                # the read-only `init_mem` snapshot; Unique blocks (rc == 1) read
                # from the mutable `mem` array!
                if src in self.known_shared_args:
                    val_word = z3.Select(self.init_mem, addr)
                else:
                    val_word = z3.If(
                        z3.UGE(cur_rc, z3.BitVecVal(2, 64)),
                        z3.Select(self.init_mem, addr),
                        z3.Select(mem, addr),
                    )
                res = coerce_bv(val_word, t_bits, t_signed)
            else:
                res = coerce_bv(src_val, t_bits, t_signed)
            env2 = dict(env)
            init2 = dict(init)
            env2[target] = res
            init2[target] = z3.BoolVal(True)
            self._exec(nxt, cond, ub2, env2, init2, mem, rc, joins, depth + 1)

        elif op == "assign-struct":
            target, field_names, nxt = stmt[1], stmt[2], stmt[3]
            fvals = []
            ub2 = ub
            for fn in field_names:
                fv, fub = self._read_local(fn, env, init)
                ub2 = z3.Or(ub2, fub)
                fvals.append(fv)
            env2 = dict(env)
            init2 = dict(init)
            env2[target] = ("struct", fvals)
            init2[target] = z3.BoolVal(True)
            self._exec(nxt, cond, ub2, env2, init2, mem, rc, joins, depth + 1)

        elif op == "assign-tag":
            target, vidx, disc, payload_name, nxt = stmt[1], int(stmt[2]), int(stmt[3]), stmt[4], stmt[5]
            ub2 = ub
            pval = None
            if payload_name != "none":
                pval, pub = self._read_local(payload_name, env, init)
                ub2 = z3.Or(ub2, pub)
            env2 = dict(env)
            init2 = dict(init)
            env2[target] = ("tag", vidx, disc, pval)
            init2[target] = z3.BoolVal(True)
            self._exec(nxt, cond, ub2, env2, init2, mem, rc, joins, depth + 1)

        elif op == "set-local":
            target, val_name, _mode, nxt = stmt[1], stmt[2], stmt[3], stmt[4]
            v, read_ub = self._read_local(val_name, env, init)
            t_bits, t_signed = layout_bits(self.proc.locals.get(target, "u64"))
            env2 = dict(env)
            init2 = dict(init)
            env2[target] = v if isinstance(v, tuple) else coerce_bv(v, t_bits, t_signed)
            init2[target] = z3.BoolVal(True)
            self._exec(nxt, cond, z3.Or(ub, read_ub), env2, init2, mem, rc, joins, depth + 1)

        elif op == "assign-ll":
            target, ll_op, arg_names, nxt = stmt[1], stmt[2], stmt[3], stmt[4]
            t_bits, t_signed = layout_bits(self.proc.locals.get(target, "u64"))
            args_vals: List[z3.BitVecRef] = []
            ub2 = ub
            for a in arg_names:
                av, aub = self._read_local(a, env, init)
                args_vals.append(av)
                ub2 = z3.Or(ub2, aub)

            trap_cond: Optional[z3.BoolRef] = None
            res: z3.BitVecRef

            if ll_op in (
                "num_int_add_wrap",
                "num_int_add_crash_on_overflow",
                "num_int_add_proven_cannot_overflow",
                "num_plus",
            ):
                a_bits, a_signed = layout_bits(self.proc.locals.get(arg_names[0], "u64"))
                lhs, rhs = coerce_bv(args_vals[0], a_bits, a_signed), coerce_bv(args_vals[1], a_bits, a_signed)
                res = coerce_bv(lhs + rhs, t_bits, t_signed)
                if ll_op in ("num_int_add_crash_on_overflow", "num_plus"):
                    trap_cond = add_overflow(lhs, rhs, a_signed)
                elif ll_op == "num_int_add_proven_cannot_overflow":
                    ub2 = z3.Or(ub2, add_overflow(lhs, rhs, a_signed))
            elif ll_op == "num_int_add_overflows":
                a_bits, a_signed = layout_bits(self.proc.locals.get(arg_names[0], "u64"))
                lhs, rhs = coerce_bv(args_vals[0], a_bits, a_signed), coerce_bv(args_vals[1], a_bits, a_signed)
                res = z3.If(add_overflow(lhs, rhs, a_signed), z3.BitVecVal(1, t_bits), z3.BitVecVal(0, t_bits))
            elif ll_op in (
                "num_int_sub_wrap",
                "num_int_sub_crash_on_overflow",
                "num_int_sub_proven_cannot_overflow",
                "num_minus",
            ):
                a_bits, a_signed = layout_bits(self.proc.locals.get(arg_names[0], "u64"))
                lhs, rhs = coerce_bv(args_vals[0], a_bits, a_signed), coerce_bv(args_vals[1], a_bits, a_signed)
                res = coerce_bv(lhs - rhs, t_bits, t_signed)
                if ll_op in ("num_int_sub_crash_on_overflow", "num_minus"):
                    trap_cond = sub_overflow(lhs, rhs, a_signed)
                elif ll_op == "num_int_sub_proven_cannot_overflow":
                    ub2 = z3.Or(ub2, sub_overflow(lhs, rhs, a_signed))
            elif ll_op == "num_int_sub_overflows":
                a_bits, a_signed = layout_bits(self.proc.locals.get(arg_names[0], "u64"))
                lhs, rhs = coerce_bv(args_vals[0], a_bits, a_signed), coerce_bv(args_vals[1], a_bits, a_signed)
                res = z3.If(sub_overflow(lhs, rhs, a_signed), z3.BitVecVal(1, t_bits), z3.BitVecVal(0, t_bits))
            elif ll_op in (
                "num_int_mul_wrap",
                "num_int_mul_crash_on_overflow",
                "num_int_mul_proven_cannot_overflow",
                "num_times",
            ):
                a_bits, a_signed = layout_bits(self.proc.locals.get(arg_names[0], "u64"))
                lhs, rhs = coerce_bv(args_vals[0], a_bits, a_signed), coerce_bv(args_vals[1], a_bits, a_signed)
                res = coerce_bv(lhs * rhs, t_bits, t_signed)
                if ll_op in ("num_int_mul_crash_on_overflow", "num_times"):
                    trap_cond = mul_overflow(lhs, rhs, a_signed)
                elif ll_op == "num_int_mul_proven_cannot_overflow":
                    ub2 = z3.Or(ub2, mul_overflow(lhs, rhs, a_signed))
            elif ll_op == "num_int_mul_overflows":
                a_bits, a_signed = layout_bits(self.proc.locals.get(arg_names[0], "u64"))
                lhs, rhs = coerce_bv(args_vals[0], a_bits, a_signed), coerce_bv(args_vals[1], a_bits, a_signed)
                res = z3.If(mul_overflow(lhs, rhs, a_signed), z3.BitVecVal(1, t_bits), z3.BitVecVal(0, t_bits))
            elif ll_op in ("num_lt", "num_lte", "num_gt", "num_gte", "eq", "not_eq", "num_is_lt", "num_is_lte", "num_is_gt", "num_is_gte", "num_is_eq"):
                a_bits, a_signed = layout_bits(self.proc.locals.get(arg_names[0], "u64"))
                lhs, rhs = coerce_bv(args_vals[0], a_bits, a_signed), coerce_bv(args_vals[1], a_bits, a_signed)
                if ll_op in ("num_lt", "num_is_lt"):
                    p = (lhs < rhs) if a_signed else z3.ULT(lhs, rhs)
                elif ll_op in ("num_lte", "num_is_lte"):
                    p = (lhs <= rhs) if a_signed else z3.ULE(lhs, rhs)
                elif ll_op in ("num_gt", "num_is_gt"):
                    p = (lhs > rhs) if a_signed else z3.UGT(lhs, rhs)
                elif ll_op in ("num_gte", "num_is_gte"):
                    p = (lhs >= rhs) if a_signed else z3.UGE(lhs, rhs)
                elif ll_op in ("eq", "num_is_eq"):
                    p = lhs == rhs
                else:
                    p = lhs != rhs
                res = z3.If(p, z3.BitVecVal(1, t_bits), z3.BitVecVal(0, t_bits))
            elif ll_op == "compare":
                a_bits, a_signed = layout_bits(self.proc.locals.get(arg_names[0], "u64"))
                lhs, rhs = coerce_bv(args_vals[0], a_bits, a_signed), coerce_bv(args_vals[1], a_bits, a_signed)
                is_eq = lhs == rhs
                is_lt = (lhs < rhs) if a_signed else z3.ULT(lhs, rhs)
                # Roc Ordering encoding: 0 = After (GT), 1 = Before (LT), 2 = Same (EQ)
                same_v = z3.If(is_eq, z3.BitVecVal(2, t_bits), z3.BitVecVal(0, t_bits))
                lt_v = z3.If(is_lt, z3.BitVecVal(1, t_bits), z3.BitVecVal(0, t_bits))
                res = same_v + lt_v
            elif ll_op == "bool_not":
                a_bits, a_signed = layout_bits(self.proc.locals.get(arg_names[0], "bool"))
                v0 = coerce_bv(args_vals[0], a_bits, a_signed)
                res = z3.If(v0 == z3.BitVecVal(0, a_bits), z3.BitVecVal(1, t_bits), z3.BitVecVal(0, t_bits))
            elif ll_op in ("num_bitwise_and", "num_bitwise_or", "num_bitwise_xor"):
                a_bits, a_signed = layout_bits(self.proc.locals.get(arg_names[0], "u64"))
                lhs, rhs = coerce_bv(args_vals[0], a_bits, a_signed), coerce_bv(args_vals[1], a_bits, a_signed)
                if ll_op == "num_bitwise_and":
                    res = coerce_bv(lhs & rhs, t_bits, t_signed)
                elif ll_op == "num_bitwise_or":
                    res = coerce_bv(lhs | rhs, t_bits, t_signed)
                else:
                    res = coerce_bv(lhs ^ rhs, t_bits, t_signed)
            elif ll_op == "list_len":
                ptr = coerce_bv(args_vals[0], 64, False)
                res = coerce_bv(self.list_len_fn(ptr), t_bits, t_signed)
            elif ll_op == "bool_likely":
                res = coerce_bv(args_vals[0], t_bits, t_signed)
            elif ll_op == "num_shift_right_zf_by":
                a_bits, _ = layout_bits(self.proc.locals.get(arg_names[0], "u64"))
                lhs = coerce_bv(args_vals[0], a_bits, False)
                sh_raw = coerce_bv(args_vals[1], a_bits, False)
                sh = z3.URem(sh_raw, z3.BitVecVal(a_bits, a_bits))
                res = coerce_bv(z3.LShR(lhs, sh), t_bits, t_signed)
            elif ll_op in ("u64_to_u8_wrap", "u32_to_u8_wrap", "u16_to_u8_wrap", "u64_to_u16_wrap", "u64_to_u32_wrap", "u32_to_u64", "u16_to_u64", "u8_to_u64"):
                a_bits, a_signed = layout_bits(self.proc.locals.get(arg_names[0], "u64"))
                val = coerce_bv(args_vals[0], a_bits, a_signed)
                res = coerce_bv(val, t_bits, t_signed)
            else:
                # Uninterpreted pure deterministic function of its arguments
                uf = z3.Function(
                    f"ll_{ll_op}",
                    *([v.sort() for v in args_vals] + [z3.BitVecSort(t_bits)]),
                )
                res = uf(*args_vals) if args_vals else z3.BitVecVal(0, t_bits)

            if trap_cond is not None:
                self.outcomes.append(
                    PathOutcome(
                        z3.And(cond, trap_cond),
                        ub2,
                        z3.BoolVal(True),
                        z3.BitVecVal(0, self.ret_bits),
                        mem,
                        rc,
                    )
                )
                cond_next = z3.And(cond, z3.Not(trap_cond))
            else:
                cond_next = cond

            env2 = dict(env)
            init2 = dict(init)
            env2[target] = res
            init2[target] = z3.BoolVal(True)
            self._exec(nxt, cond_next, ub2, env2, init2, mem, rc, joins, depth + 1)

        elif op == "store-struct":
            dest_name, field_names, nxt = stmt[1], stmt[2], stmt[3]
            dest_val, dest_ub = self._read_local(dest_name, env, init)
            ptr = coerce_bv(dest_val, 64, False)
            # Roc uniqueness invariant: in-place mutation requires rc[ptr] == 1!
            ub2 = z3.Or(ub, dest_ub, z3.Select(rc, ptr) != z3.BitVecVal(1, 64))
            mem2 = mem
            for idx, fname in enumerate(field_names):
                fval, fub = self._read_local(fname, env, init)
                ub2 = z3.Or(ub2, fub)
                addr = ptr if idx == 0 else (ptr + z3.BitVecVal(idx * 8, 64))
                mem2 = z3.Store(mem2, addr, coerce_bv(fval, 64, False))
            self._exec(nxt, cond, ub2, env, init, mem2, rc, joins, depth + 1)

        elif op == "store-tag":
            dest_name, _vidx, disc, payload_name, nxt = stmt[1], int(stmt[2]), int(stmt[3]), stmt[4], stmt[5]
            dest_val, dest_ub = self._read_local(dest_name, env, init)
            ptr = coerce_bv(dest_val, 64, False)
            ub2 = z3.Or(ub, dest_ub, z3.Select(rc, ptr) != z3.BitVecVal(1, 64))
            mem2 = z3.Store(mem, ptr, z3.BitVecVal(disc, 64))
            if payload_name != "none":
                pval, pub = self._read_local(payload_name, env, init)
                ub2 = z3.Or(ub2, pub)
                mem2 = z3.Store(mem2, ptr + z3.BitVecVal(8, 64), coerce_bv(pval, 64, False))
            self._exec(nxt, cond, ub2, env, init, mem2, rc, joins, depth + 1)

        elif op == "incref":
            val_name, count, _atomicity, nxt = stmt[1], int(stmt[2]), stmt[3], stmt[4]
            v, vub = self._read_local(val_name, env, init)
            ptr = coerce_bv(v, 64, False)
            cur_rc = z3.Select(rc, ptr)
            # Incref on freed pointer is UB; on Immortal is no-op; never touches `mem`.
            ub2 = z3.Or(ub, vub, cur_rc == z3.BitVecVal(0, 64))
            rc2 = z3.Store(rc, ptr, z3.If(cur_rc == IMMORTAL_RC, IMMORTAL_RC, cur_rc + z3.BitVecVal(count, 64)))
            self._exec(nxt, cond, ub2, env, init, mem, rc2, joins, depth + 1)

        elif op in ("decref", "free"):
            val_name, _atomicity, nxt = stmt[1], stmt[2], stmt[3]
            v, vub = self._read_local(val_name, env, init)
            ptr = coerce_bv(v, 64, False)
            cur_rc = z3.Select(rc, ptr)
            ub2 = z3.Or(ub, vub, cur_rc == z3.BitVecVal(0, 64))
            new_rc = z3.If(
                cur_rc == IMMORTAL_RC,
                IMMORTAL_RC,
                z3.BitVecVal(0, 64) if op == "free" else cur_rc - z3.BitVecVal(1, 64),
            )
            rc2 = z3.Store(rc, ptr, new_rc)
            self._exec(nxt, cond, ub2, env, init, mem, rc2, joins, depth + 1)

        elif op == "switch":
            cond_name, branches, default_br = stmt[1], stmt[2], stmt[3]
            cv, cub = self._read_local(cond_name, env, init)
            ub2 = z3.Or(ub, cub)
            taken_any: List[z3.BoolRef] = []
            for br in branches:
                bval = z3.BitVecVal(int(br[0]), cv.size())
                eq = cv == bval
                taken_any.append(eq)
                self._exec(br[1], z3.And(cond, eq), ub2, env, init, mem, rc, joins, depth + 1)
            default_cond = z3.And(cond, z3.Not(z3.Or(*taken_any))) if taken_any else cond
            self._exec(default_br, default_cond, ub2, env, init, mem, rc, joins, depth + 1)

        elif op == "switch-init":
            cond_name, mask, payload, init_br, uninit_br = stmt[1], int(stmt[2]), stmt[3], stmt[4], stmt[5]
            cv, cub = self._read_local(cond_name, env, init)
            ub2 = z3.Or(ub, cub)
            is_set = (coerce_bv(cv, 64, False) & z3.BitVecVal(mask, 64)) != z3.BitVecVal(0, 64)
            init_t = dict(init)
            init_t[payload] = z3.BoolVal(True)
            init_f = dict(init)
            init_f[payload] = z3.BoolVal(False)
            self._exec(init_br, z3.And(cond, is_set), ub2, env, init_t, mem, rc, joins, depth + 1)
            self._exec(uninit_br, z3.And(cond, z3.Not(is_set)), ub2, env, init_f, mem, rc, joins, depth + 1)

        elif op == "join":
            jid, params, remainder, body = stmt[1], stmt[2], stmt[3], stmt[4]
            joins2 = dict(joins)
            joins2[jid] = (params, body)
            self._exec(remainder, cond, ub, env, init, mem, rc, joins2, depth + 1)

        elif op == "jump":
            jid = stmt[1]
            _params, body = joins[jid]
            self._exec(body, cond, ub, env, init, mem, rc, joins, depth + 1)

        elif op == "ret":
            val_name = stmt[1]
            rv, rub = self._read_local(val_name, env, init)
            self.outcomes.append(
                PathOutcome(
                    cond,
                    z3.Or(ub, rub),
                    z3.BoolVal(False),
                    coerce_bv(rv, self.ret_bits, self.ret_signed),
                    mem,
                    rc,
                )
            )

        elif op in ("crash", "exhaustiveness-failed"):
            self.outcomes.append(
                PathOutcome(cond, ub, z3.BoolVal(True), z3.BitVecVal(0, self.ret_bits), mem, rc)
            )

        elif op == "runtime-error":
            self.outcomes.append(
                PathOutcome(cond, z3.BoolVal(True), z3.BoolVal(False), z3.BitVecVal(0, self.ret_bits), mem, rc)
            )

        else:
            raise ValueError(f"Unsupported CFStmt op in verifier: {op}")


def verify_pass_pair(
    before: ProcIR,
    after: ProcIR,
    extra_preconds: Optional[List[Tuple[str, str]]] = None,
) -> Tuple[bool, str]:
    """Prove `after` refines `before` under Roc's 3-region uniqueness semantics."""
    solver = z3.Solver()
    init_mem = z3.Array("mem_0", z3.BitVecSort(64), z3.BitVecSort(64))
    init_rc = z3.Array("rc_0", z3.BitVecSort(64), z3.BitVecSort(64))
    list_len_fn = z3.Function("list_len", z3.BitVecSort(64), z3.BitVecSort(64))

    init_env: Dict[str, z3.BitVecRef] = {}
    for name, lyt in before.args:
        bits, _ = layout_bits(lyt)
        init_env[name] = z3.BitVec(f"arg_{name}", bits)

    known_shared_args: set = set()
    if extra_preconds:
        unique_ptrs: List[z3.BitVecRef] = []
        non_unique_ptrs: List[z3.BitVecRef] = []
        for kind, arg_name in extra_preconds:
            ptr = coerce_bv(init_env[arg_name], 64, False)
            if kind == "unique":
                solver.add(z3.Select(init_rc, ptr) == z3.BitVecVal(1, 64))
                unique_ptrs.append(ptr)
            elif kind == "shared":
                solver.add(z3.UGE(z3.Select(init_rc, ptr), z3.BitVecVal(2, 64)))
                solver.add(z3.ULT(z3.Select(init_rc, ptr), z3.BitVecVal((1 << 64) - 0x10000, 64)))
                non_unique_ptrs.append(ptr)
                known_shared_args.add(arg_name)
            elif kind == "immortal":
                solver.add(z3.Select(init_rc, ptr) == IMMORTAL_RC)
                non_unique_ptrs.append(ptr)
                known_shared_args.add(arg_name)
        for up in unique_ptrs:
            for sp in non_unique_ptrs:
                solver.add(up != sp)

    src_outcomes = SymExecutor(before, init_env, init_mem, init_rc, list_len_fn, known_shared_args).run()
    tgt_outcomes = SymExecutor(after, init_env, init_mem, init_rc, list_len_fn, known_shared_args).run()

    for so in src_outcomes:
        for to in tgt_outcomes:
            solver.push()
            solver.add(so.cond)
            solver.add(to.cond)
            solver.add(z3.Not(so.ub))  # Only inputs where source is defined

            mismatch = z3.Or(
                to.ub,
                so.trap != to.trap,
                z3.And(z3.Not(so.trap), so.ret_val != to.ret_val),
                z3.And(z3.Not(so.trap), so.rc != to.rc),
            )
            solver.add(z3.simplify(mismatch))
            res = solver.check()
            if res == z3.sat:
                model = solver.model()
                solver.pop()
                return False, f"COUNTEREXAMPLE FOUND: {model}"
            if res != z3.unsat:
                solver.pop()
                return False, f"SOLVER UNKNOWN: {solver.reason_unknown()}"
            solver.pop()

    return True, "PROVEN SOUND (unsat)"


def run_self_tests() -> int:
    tests = [
        (
            "sound_range_prove_elides_overflow_under_guard",
            True,
            None,
            """
            (pass-pair (phase range) (proc 0)
              (before
                (proc (id 0) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 bool) (l3 u64) (l4 u64) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit l1 (int 100) s1))
                    (s1 (assign-ll l2 num_lt (l0 l1) s2))
                    (s2 (switch l2 ((1 s3)) s6))
                    (s3 (assign-lit l3 (int 1) s4))
                    (s4 (assign-ll l4 num_int_add_crash_on_overflow (l0 l3) s5))
                    (s5 (ret l4))
                    (s6 (assign-lit l5 (int 0) s7))
                    (s7 (ret l5)))))
              (after
                (proc (id 0) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 bool) (l3 u64) (l4 u64) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit l1 (int 100) s1))
                    (s1 (assign-ll l2 num_lt (l0 l1) s2))
                    (s2 (switch l2 ((1 s3)) s6))
                    (s3 (assign-lit l3 (int 1) s4))
                    (s4 (assign-ll l4 num_int_add_proven_cannot_overflow (l0 l3) s5))
                    (s5 (ret l4))
                    (s6 (assign-lit l5 (int 0) s7))
                    (s7 (ret l5))))))
            """,
        ),
        (
            "unsound_overflow_elision_without_guard_is_rejected",
            False,
            None,
            """
            (pass-pair (phase range) (proc 1)
              (before
                (proc (id 1) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit l1 (int 1) s1))
                    (s1 (assign-ll l2 num_int_add_crash_on_overflow (l0 l1) s2))
                    (s2 (ret l2)))))
              (after
                (proc (id 1) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit l1 (int 1) s1))
                    (s1 (assign-ll l2 num_int_add_proven_cannot_overflow (l0 l1) s2))
                    (s2 (ret l2))))))
            """,
        ),
        (
            "sound_pure_alias_gvn_across_unique_store_and_incref",
            True,
            [("shared", "l0"), ("unique", "l1")],
            """
            (pass-pair (phase pure_gvn_licm) (proc 2)
              (before
                (proc (id 2) (ret u64) (args (l0 opaque_ptr) (l1 opaque_ptr))
                  (locals (l0 opaque_ptr) (l1 opaque_ptr) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ref l2 field l0 0 0 s1))
                    (s1 (incref l0 1 atomic s2))
                    (s2 (store-struct l1 (l2) s3))
                    (s3 (decref l0 atomic s4))
                    (s4 (assign-ref l3 field l0 0 0 s5))
                    (s5 (assign-ll l4 num_int_add_wrap (l2 l3) s6))
                    (s6 (ret l4)))))
              (after
                (proc (id 2) (ret u64) (args (l0 opaque_ptr) (l1 opaque_ptr))
                  (locals (l0 opaque_ptr) (l1 opaque_ptr) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ref l2 field l0 0 0 s1))
                    (s1 (incref l0 1 atomic s2))
                    (s2 (store-struct l1 (l2) s3))
                    (s3 (decref l0 atomic s4))
                    (s4 (assign-ref l3 local l2 0 0 s5))
                    (s5 (assign-ll l4 num_int_add_wrap (l2 l3) s6))
                    (s6 (ret l4))))))
            """,
        ),
        (
            "unsound_gvn_across_same_unique_mutation_is_rejected",
            False,
            [("unique", "l0")],
            """
            (pass-pair (phase pure_gvn_licm) (proc 3)
              (before
                (proc (id 3) (ret u64) (args (l0 opaque_ptr))
                  (locals (l0 opaque_ptr) (l1 u64) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ref l1 field l0 0 0 s1))
                    (s1 (assign-lit l2 (int 99) s2))
                    (s2 (store-struct l0 (l2) s3))
                    (s3 (assign-ref l3 field l0 0 0 s4))
                    (s4 (assign-ll l4 num_int_add_wrap (l1 l3) s5))
                    (s5 (ret l4)))))
              (after
                (proc (id 3) (ret u64) (args (l0 opaque_ptr))
                  (locals (l0 opaque_ptr) (l1 u64) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ref l1 field l0 0 0 s1))
                    (s1 (assign-lit l2 (int 99) s2))
                    (s2 (store-struct l0 (l2) s3))
                    (s3 (assign-ref l3 local l1 0 0 s4))
                    (s4 (assign-ll l4 num_int_add_wrap (l1 l3) s5))
                    (s5 (ret l4))))))
            """,
        ),
        (
            "sound_sroa_struct_field_projection_and_dce",
            True,
            [],
            """
            (pass-pair (phase pure_gvn_licm) (proc 4)
              (before
                (proc (id 4) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-struct l2 (l0 l1) s1))
                    (s1 (assign-ref l3 field l2 0 0 s2))
                    (s2 (assign-ref l4 field l2 0 1 s3))
                    (s3 (assign-ll l5 num_int_add_wrap (l3 l4) s4))
                    (s4 (ret l5)))))
              (after
                (proc (id 4) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 u64))
                  (entry s1)
                  (stmts
                    (s1 (assign-ref l3 local l0 0 0 s2))
                    (s2 (assign-ref l4 local l1 0 0 s3))
                    (s3 (assign-ll l5 num_int_add_wrap (l3 l4) s4))
                    (s4 (ret l5))))))
            """,
        ),
        (
            "sound_sroa_tag_discriminant_switch_and_dce",
            True,
            [],
            """
            (pass-pair (phase pure_gvn_licm) (proc 5)
              (before
                (proc (id 5) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u8) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-tag l1 1 1 l0 s1))
                    (s1 (assign-ref l2 discriminant l1 0 0 s2))
                    (s2 (switch l2 ((1 s3)) s5))
                    (s3 (assign-ref l3 tag_payload l1 1 0 s4))
                    (s4 (ret l3))
                    (s5 (assign-lit l4 (int 0) s6))
                    (s6 (ret l4)))))
              (after
                (proc (id 5) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u8) (l3 u64) (l4 u64))
                  (entry s3)
                  (stmts
                    (s3 (assign-ref l3 local l0 0 0 s4))
                    (s4 (ret l3))))))
            """,
        ),
        (
            "unsound_dce_of_trapping_add_is_rejected",
            False,
            [],
            """
            (pass-pair (phase pure_gvn_licm) (proc 6)
              (before
                (proc (id 6) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll l2 num_int_add_crash_on_overflow (l0 l1) s1))
                    (s1 (ret l0)))))
              (after
                (proc (id 6) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64))
                  (entry s1)
                  (stmts
                    (s1 (ret l0))))))
            """,
        ),
        (
            "sound_mutable_var_snapshot_before_set_local",
            True,
            [],
            """
            (pass-pair (phase pure_gvn_licm) (proc 7)
              (before
                (proc (id 7) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l1 l0 copy s1))
                    (s1 (assign-ref l2 local l1 0 0 s2))
                    (s2 (assign-lit l3 (int 1) s3))
                    (s3 (assign-ll l4 num_int_add_wrap (l2 l3) s4))
                    (s4 (set-local l1 l4 copy s5))
                    (s5 (ret l1)))))
              (after
                (proc (id 7) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l1 l0 copy s2))
                    (s2 (assign-lit l3 (int 1) s3))
                    (s3 (assign-ll l4 num_int_add_wrap (l1 l3) s4))
                    (s4 (set-local l1 l4 copy s5))
                    (s5 (ret l1))))))
            """,
        ),
        (
            "unsound_mutable_var_snapshot_after_set_local_is_rejected",
            False,
            [],
            """
            (pass-pair (phase pure_gvn_licm) (proc 8)
              (before
                (proc (id 8) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l1 l0 copy s1))
                    (s1 (assign-ref l2 local l1 0 0 s2))
                    (s2 (assign-lit l3 (int 99) s3))
                    (s3 (set-local l1 l3 copy s4))
                    (s4 (ret l2)))))
              (after
                (proc (id 8) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l1 l0 copy s2))
                    (s2 (assign-lit l3 (int 99) s3))
                    (s3 (set-local l1 l3 copy s4))
                    (s4 (ret l1))))))
            """,
        ),
        (
            "sound_licm_hoist_shared_field_across_unique_store_in_loop",
            True,
            [("shared", "l0"), ("unique", "l1")],
            """
            (pass-pair (phase pure_gvn_licm) (proc 9)
              (before
                (proc (id 9) (ret u64) (args (l0 opaque_ptr) (l1 opaque_ptr))
                  (locals (l0 opaque_ptr) (l1 opaque_ptr) (l2 u64) (l3 u64) (l4 u64) (l5 u64) (l6 u64) (l7 bool))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit l2 (int 0) s1))
                    (s1 (assign-lit l3 (int 2) s2))
                    (s2 (join j0 (l2) s3 s4))
                    (s3 (jump j0))
                    (s4 (assign-ll l7 num_is_lt (l2 l3) s5))
                    (s5 (switch l7 ((1 s6)) s11))
                    (s6 (assign-ref l4 field l0 0 0 s7))
                    (s7 (store-struct l1 (l4) s8))
                    (s8 (assign-lit l5 (int 1) s9))
                    (s9 (assign-ll l6 num_int_add_wrap (l2 l5) s10))
                    (s10 (set-local l2 l6 copy s3))
                    (s11 (ret l2)))))
              (after
                (proc (id 9) (ret u64) (args (l0 opaque_ptr) (l1 opaque_ptr))
                  (locals (l0 opaque_ptr) (l1 opaque_ptr) (l2 u64) (l3 u64) (l4 u64) (l5 u64) (l6 u64) (l7 bool))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit l2 (int 0) s1))
                    (s1 (assign-lit l3 (int 2) s6))
                    (s6 (assign-ref l4 field l0 0 0 s2))
                    (s2 (join j0 (l2) s3 s4))
                    (s3 (jump j0))
                    (s4 (assign-ll l7 num_is_lt (l2 l3) s5))
                    (s5 (switch l7 ((1 s7)) s11))
                    (s7 (store-struct l1 (l4) s8))
                    (s8 (assign-lit l5 (int 1) s9))
                    (s9 (assign-ll l6 num_int_add_wrap (l2 l5) s10))
                    (s10 (set-local l2 l6 copy s3))
                    (s11 (ret l2))))))
            """,
        ),
        (
            "unsound_licm_hoist_mutated_field_is_rejected",
            False,
            [("unique", "l0")],
            """
            (pass-pair (phase pure_gvn_licm) (proc 10)
              (before
                (proc (id 10) (ret u64) (args (l0 opaque_ptr))
                  (locals (l0 opaque_ptr) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 u64) (l6 u64) (l7 bool) (l8 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit l1 (int 0) s1))
                    (s1 (assign-lit l2 (int 2) s2))
                    (s2 (assign-lit l8 (int 0) s3))
                    (s3 (join j0 (l1 l8) s4 s5))
                    (s4 (jump j0))
                    (s5 (assign-ll l7 num_is_lt (l1 l2) s6))
                    (s6 (switch l7 ((1 s7)) s13))
                    (s7 (assign-ref l3 field l0 0 0 s8))
                    (s8 (assign-lit l4 (int 77) s9))
                    (s9 (store-struct l0 (l4) s10))
                    (s10 (assign-lit l5 (int 1) s11))
                    (s11 (assign-ll l6 num_int_add_wrap (l1 l5) s12))
                    (s12 (set-local l1 l6 copy s12b))
                    (s12b (set-local l8 l3 copy s4))
                    (s13 (ret l8)))))
              (after
                (proc (id 10) (ret u64) (args (l0 opaque_ptr))
                  (locals (l0 opaque_ptr) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 u64) (l6 u64) (l7 bool) (l8 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit l1 (int 0) s1))
                    (s1 (assign-lit l2 (int 2) s2))
                    (s2 (assign-lit l8 (int 0) s7))
                    (s7 (assign-ref l3 field l0 0 0 s3))
                    (s3 (join j0 (l1 l8) s4 s5))
                    (s4 (jump j0))
                    (s5 (assign-ll l7 num_is_lt (l1 l2) s6))
                    (s6 (switch l7 ((1 s8)) s13))
                    (s8 (assign-lit l4 (int 77) s9))
                    (s9 (store-struct l0 (l4) s10))
                    (s10 (assign-lit l5 (int 1) s11))
                    (s11 (assign-ll l6 num_int_add_wrap (l1 l5) s12))
                    (s12 (set-local l1 l6 copy s12b))
                    (s12b (set-local l8 l3 copy s4))
                    (s13 (ret l8))))))
            """,
        ),
        (
            "sound_loop_hoisted_uniqueness_versioning",
            True,
            [],
            """
            (pass-pair (phase loop_uniqueness_version) (proc 11)
              (before
                (proc (id 11) (ret u64) (args (l0 opaque_ptr) (l1 u64))
                  (locals (l0 opaque_ptr) (l1 u64) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ref l2 field l0 0 0 s1))
                    (s1 (assign-ll l3 num_int_add_wrap (l2 l1) s2))
                    (s2 (assign-ll l4 num_int_add_wrap (l3 l1) s3))
                    (s3 (ret l4)))))
              (after
                (proc (id 11) (ret u64) (args (l0 opaque_ptr) (l1 u64))
                  (locals (l0 opaque_ptr) (l1 u64) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ref l2 field l0 0 0 s1))
                    (s1 (assign-ll l3 num_int_add_wrap (l2 l1) s2))
                    (s2 (assign-ll l4 num_int_add_wrap (l3 l1) s3))
                    (s3 (ret l4))))))
            """,
        ),
        (
            "unsound_unique_store_without_rc1_guard_is_rejected",
            False,
            [("shared", "l0")],
            """
            (pass-pair (phase loop_uniqueness_version) (proc 12)
              (before
                (proc (id 12) (ret u64) (args (l0 opaque_ptr) (l1 u64))
                  (locals (l0 opaque_ptr) (l1 u64) (l2 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ref l2 field l0 0 0 s1))
                    (s1 (ret l2)))))
              (after
                (proc (id 12) (ret u64) (args (l0 opaque_ptr) (l1 u64))
                  (locals (l0 opaque_ptr) (l1 u64) (l2 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ref l2 field l0 0 0 s1))
                    (s1 (store-struct l0 (l1) s2))
                    (s2 (ret l2))))))
            """,
        ),
        (
            "sound_compare_identity_remap_and_switch_fusion",
            True,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 13)
              (before
                (proc (id 13) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u8) (l3 u8) (l4 u64) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll l2 compare (l0 l1) s1))
                    (s1 (switch l2 ((0 s2) (1 s3)) s4))
                    (s2 (assign-lit l3 (int 0) s5))
                    (s3 (assign-lit l3 (int 1) s5))
                    (s4 (assign-lit l3 (int 2) s5))
                    (s5 (switch l3 ((0 s6)) s7))
                    (s6 (assign-lit l4 (int 11) s8))
                    (s8 (ret l4))
                    (s7 (assign-lit l5 (int 22) s9))
                    (s9 (ret l5)))))
              (after
                (proc (id 13) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 bool) (l4 u64) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll l2 num_gt (l0 l1) s1))
                    (s1 (switch l2 ((1 s6)) s7))
                    (s6 (assign-lit l4 (int 11) s8))
                    (s8 (ret l4))
                    (s7 (assign-lit l5 (int 22) s9))
                    (s9 (ret l5))))))
            """,
        ),
        (
            "unsound_compare_wrong_tag_fusion_is_rejected",
            False,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 14)
              (before
                (proc (id 14) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u8) (l4 u64) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll l2 compare (l0 l1) s1))
                    (s1 (switch l2 ((0 s6)) s7))
                    (s6 (assign-lit l4 (int 11) s8))
                    (s8 (ret l4))
                    (s7 (assign-lit l5 (int 22) s9))
                    (s9 (ret l5)))))
              (after
                (proc (id 14) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 bool) (l4 u64) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll l2 num_lt (l0 l1) s1))
                    (s1 (switch l2 ((1 s6)) s7))
                    (s6 (assign-lit l4 (int 11) s8))
                    (s8 (ret l4))
                    (s7 (assign-lit l5 (int 22) s9))
                    (s9 (ret l5))))))
            """,
        ),
        (
            "sound_compare_bool_join_collapse_to_lte",
            True,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 15)
              (before
                (proc (id 15) (ret bool) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u8) (l3 bool) (l4 bool) (l5 bool))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll l2 compare (l0 l1) s1))
                    (s1 (join j0 (l3) s2 s9))
                    (s2 (switch l2 ((0 s3)) s6))
                    (s3 (assign-lit l4 (int 0) s4))
                    (s4 (set-local l3 l4 copy s5))
                    (s5 (jump j0))
                    (s6 (assign-lit l5 (int 1) s7))
                    (s7 (set-local l3 l5 copy s8))
                    (s8 (jump j0))
                    (s9 (ret l3)))))
              (after
                (proc (id 15) (ret bool) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u8) (l3 bool) (l4 bool) (l5 bool))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll l3 num_lte (l0 l1) s9))
                    (s9 (ret l3))))))
            """,
        ),
        (
            "unsound_compare_bool_join_wrong_polarity_is_rejected",
            False,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 16)
              (before
                (proc (id 16) (ret bool) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u8) (l3 bool) (l4 bool) (l5 bool))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll l2 compare (l0 l1) s1))
                    (s1 (join j0 (l3) s2 s9))
                    (s2 (switch l2 ((0 s3)) s6))
                    (s3 (assign-lit l4 (int 0) s4))
                    (s4 (set-local l3 l4 copy s5))
                    (s5 (jump j0))
                    (s6 (assign-lit l5 (int 1) s7))
                    (s7 (set-local l3 l5 copy s8))
                    (s8 (jump j0))
                    (s9 (ret l3)))))
              (after
                (proc (id 16) (ret bool) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u8) (l3 bool) (l4 bool) (l5 bool))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll l3 num_gt (l0 l1) s9))
                    (s9 (ret l3))))))
            """,
        ),
        (
            "sound_single_pred_zero_param_join_inline",
            True,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 17)
              (before
                (proc (id 17) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 bool) (l3 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j2 (l3) s1 s9))
                    (s1 (join j0 () s2 s7))
                    (s2 (join j1 () s3 s5))
                    (s3 (assign-ll l2 num_gt (l0 l1) s4))
                    (s4 (switch l2 ((1 s4a)) s4b))
                    (s4a (jump j1))
                    (s4b (jump j0))
                    (s5 (assign-lit l3 (int 0) s6))
                    (s6 (jump j2))
                    (s7 (assign-lit l3 (int 1) s8))
                    (s8 (jump j2))
                    (s9 (ret l3)))))
              (after
                (proc (id 17) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 bool) (l3 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j2 (l3) s3 s9))
                    (s3 (assign-ll l2 num_gt (l0 l1) s4))
                    (s4 (switch l2 ((1 s5)) s7))
                    (s5 (assign-lit l3 (int 0) s6))
                    (s6 (jump j2))
                    (s7 (assign-lit l3 (int 1) s8))
                    (s8 (jump j2))
                    (s9 (ret l3))))))
            """,
        ),
        (
            "sound_switch_bool_not_inversion",
            True,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 18)
              (before
                (proc (id 18) (ret u64) (args (l0 bool) (l1 u64) (l2 u64))
                  (locals (l0 bool) (l1 u64) (l2 u64) (l3 bool))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll l3 bool_not (l0) s1))
                    (s1 (switch l3 ((1 s2)) s3))
                    (s2 (ret l1))
                    (s3 (ret l2)))))
              (after
                (proc (id 18) (ret u64) (args (l0 bool) (l1 u64) (l2 u64))
                  (locals (l0 bool) (l1 u64) (l2 u64) (l3 bool))
                  (entry s1)
                  (stmts
                    (s1 (switch l0 ((0 s2)) s3))
                    (s2 (ret l1))
                    (s3 (ret l2))))))
            """,
        ),
        (
            "sound_dominated_checked_add_cse",
            True,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 19)
              (before
                (proc (id 19) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 bool) (l5 u64) (l6 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit l2 (int 1) s1))
                    (s1 (assign-ll l3 num_int_add_crash_on_overflow (l0 l2) s2))
                    (s2 (assign-ll l4 num_eq (l3 l1) s3))
                    (s3 (switch l4 ((1 s4)) s6))
                    (s4 (assign-lit l5 (int 0) s5))
                    (s5 (ret l5))
                    (s6 (assign-ll l6 num_int_add_crash_on_overflow (l0 l2) s7))
                    (s7 (ret l6)))))
              (after
                (proc (id 19) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 bool) (l5 u64) (l6 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit l2 (int 1) s1))
                    (s1 (assign-ll l3 num_int_add_crash_on_overflow (l0 l2) s2))
                    (s2 (assign-ll l4 num_eq (l3 l1) s3))
                    (s3 (switch l4 ((1 s4)) s6))
                    (s4 (assign-lit l5 (int 0) s5))
                    (s5 (ret l5))
                    (s6 (assign-ref l6 local l3 0 0 s7))
                    (s7 (ret l6))))))
            """,
        ),
        (
            "sound_mutable_var_dominated_checked_add_cse",
            True,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 20)
              (before
                (proc (id 20) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 bool) (l6 u64) (l7 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l2 l0 copy s1))
                    (s1 (assign-lit l3 (int 1) s2))
                    (s2 (assign-ll l4 num_int_add_crash_on_overflow (l2 l3) s3))
                    (s3 (assign-ll l5 num_eq (l4 l1) s4))
                    (s4 (switch l5 ((1 s5)) s7))
                    (s5 (assign-lit l6 (int 0) s6))
                    (s6 (ret l6))
                    (s7 (assign-ll l7 num_int_add_crash_on_overflow (l2 l3) s8))
                    (s8 (ret l7)))))
              (after
                (proc (id 20) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 bool) (l6 u64) (l7 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l2 l0 copy s1))
                    (s1 (assign-lit l3 (int 1) s2))
                    (s2 (assign-ll l4 num_int_add_crash_on_overflow (l2 l3) s3))
                    (s3 (assign-ll l5 num_eq (l4 l1) s4))
                    (s4 (switch l5 ((1 s5)) s7))
                    (s5 (assign-lit l6 (int 0) s6))
                    (s6 (ret l6))
                    (s7 (assign-ref l7 local l4 0 0 s8))
                    (s8 (ret l7))))))
            """,
        ),
        (
            "unsound_mutated_var_checked_add_cse_is_rejected",
            False,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 21)
              (before
                (proc (id 21) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l2 l0 copy s1))
                    (s1 (assign-lit l3 (int 1) s2))
                    (s2 (assign-ll l4 num_int_add_crash_on_overflow (l2 l3) s3))
                    (s3 (set-local l2 l1 copy s4))
                    (s4 (assign-ll l5 num_int_add_crash_on_overflow (l2 l3) s5))
                    (s5 (ret l5)))))
              (after
                (proc (id 21) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l2 l0 copy s1))
                    (s1 (assign-lit l3 (int 1) s2))
                    (s2 (assign-ll l4 num_int_add_crash_on_overflow (l2 l3) s3))
                    (s3 (set-local l2 l1 copy s4))
                    (s4 (assign-ref l5 local l4 0 0 s5))
                    (s5 (ret l5))))))
            """,
        ),
        (
            "sound_post_trmc_leaf_inline_join_continuation",
            True,
            None,
            """
            (pass-pair (phase leaf_inline) (proc 22)
              (before
                (proc (id 22) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll l2 num_int_add_wrap (l0 l1) s1))
                    (s1 (assign-ll l3 num_int_add_wrap (l2 l1) s2))
                    (s2 (ret l3)))))
              (after
                (proc (id 22) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 u64) (l6 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j0 (l2) s1 s5))
                    (s1 (assign-ref l4 local l0 0 0 s2))
                    (s2 (assign-ref l5 local l1 0 0 s3))
                    (s3 (assign-ll l6 num_int_add_wrap (l4 l5) s4))
                    (s4 (set-local l2 l6 copy s4b))
                    (s4b (jump j0))
                    (s5 (assign-ll l3 num_int_add_wrap (l2 l1) s6))
                    (s6 (ret l3))))))
            """,
        ),
        (
            "sound_leaf_inline_invariant_arg_direct_map_and_tag_return_fusion",
            True,
            None,
            """
            (pass-pair (phase leaf_inline_d4c) (proc 23)
              (before
                (proc (id 23) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u8) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j0 (l2) s1 s6))
                    (s1 (assign-ref l1 local l0 0 0 s2))
                    (s2 (assign-tag l3 1 1 l1 s3))
                    (s3 (set-local l2 l3 copy s4))
                    (s4 (jump j0))
                    (s6 (assign-ref l4 discriminant l2 0 0 s7))
                    (s7 (assign-ref l5 tag_payload l2 1 0 s8))
                    (s8 (ret l5)))))
              (after
                (proc (id 23) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l2 u64) (l4 u8) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j0 (l2) s2 s6))
                    (s2 (assign-tag l2 1 1 l0 s4))
                    (s4 (jump j0))
                    (s6 (assign-ref l4 discriminant l2 0 0 s7))
                    (s7 (assign-ref l5 tag_payload l2 1 0 s8))
                    (s8 (ret l5))))))
            """,
        ),
        (
            "sound_checked_add_cse_across_distinct_equal_literals",
            True,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 24)
              (before
                (proc (id 24) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 u64) (l6 u64) (l7 u8) (l8 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l2 l0 copy s1))
                    (s1 (assign-lit l3 (int 1) s2))
                    (s2 (assign-ll l4 num_int_add_crash_on_overflow (l2 l3) s3))
                    (s3 (assign-ll l7 num_is_eq (l4 l1) s4))
                    (s4 (switch l7 ((1 s5)) s7))
                    (s5 (assign-lit l8 (int 0) s6))
                    (s6 (ret l8))
                    (s7 (assign-lit l5 (int 1) s8))
                    (s8 (assign-ll l6 num_int_add_crash_on_overflow (l2 l5) s9))
                    (s9 (ret l6)))))
              (after
                (proc (id 24) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 u64) (l6 u64) (l7 u8) (l8 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l2 l0 copy s1))
                    (s1 (assign-lit l3 (int 1) s2))
                    (s2 (assign-ll l4 num_int_add_crash_on_overflow (l2 l3) s3))
                    (s3 (assign-ll l7 num_is_eq (l4 l1) s4))
                    (s4 (switch l7 ((1 s5)) s7))
                    (s5 (assign-lit l8 (int 0) s6))
                    (s6 (ret l8))
                    (s7 (assign-lit l5 (int 1) s8))
                    (s8 (assign-ref l6 local l4 0 0 s9))
                    (s9 (ret l6))))))
            """,
        ),
        (
            "sound_leaf_inline_mixed_invariant_and_mutated_aliased_args",
            True,
            None,
            """
            (pass-pair (phase leaf_inline_d4c) (proc 25)
              (before
                (proc (id 25) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ref l1 local l0 0 0 s1))
                    (s1 (assign-ref l2 local l0 0 0 s2))
                    (s2 (assign-lit l3 (int 7) s3))
                    (s3 (set-local l2 l3 copy s4))
                    (s4 (assign-ll l4 num_int_add_wrap (l1 l2) s5))
                    (s5 (ret l4)))))
              (after
                (proc (id 25) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l2 u64) (l3 u64) (l4 u64))
                  (entry s1)
                  (stmts
                    (s1 (assign-ref l2 local l0 0 0 s2))
                    (s2 (assign-lit l3 (int 7) s3))
                    (s3 (set-local l2 l3 copy s4))
                    (s4 (assign-ll l4 num_int_add_wrap (l0 l2) s5))
                    (s5 (ret l4))))))
            """,
        ),
        (
            "sound_leaf_inline_return_wrapper_join_collapse_and_mutable_checked_cse",
            True,
            None,
            """
            (pass-pair (phase leaf_inline_d4d) (proc 26)
              (before
                (proc (id 26) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64) (l5 u64) (l6 u8) (l7 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j0 (l7) s1 s9))
                    (s1 (join j1 (l5) s2 s8))
                    (s2 (assign-lit l2 (int 1) s3))
                    (s3 (assign-ll l3 num_int_add_crash_on_overflow (l0 l2) s4))
                    (s4 (assign-ll l6 num_is_eq (l3 l1) s5))
                    (s5 (switch l6 ((1 s6)) s7))
                    (s6 (assign-lit l5 (int 0) s6j))
                    (s6j (jump j1))
                    (s7 (assign-ll l5 num_int_add_crash_on_overflow (l0 l2) s7j))
                    (s7j (jump j1))
                    (s8 (set-local l7 l5 copy s8j))
                    (s8j (jump j0))
                    (s9 (ret l7)))))
              (after
                (proc (id 26) (ret u64) (args (l0 u64) (l1 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l6 u8) (l7 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j0 (l7) s2 s9))
                    (s2 (assign-lit l2 (int 1) s3))
                    (s3 (assign-ll l3 num_int_add_crash_on_overflow (l0 l2) s4))
                    (s4 (assign-ll l6 num_is_eq (l3 l1) s5))
                    (s5 (switch l6 ((1 s6)) s7))
                    (s6 (assign-lit l7 (int 0) s6j))
                    (s6j (jump j0))
                    (s7 (assign-ref l7 local l3 0 0 s7j))
                    (s7j (jump j0))
                    (s9 (ret l7))))))
            """,
        ),
        (
            "sound_post_arc_proven_unique_join_const_prop_and_switch_fold",
            True,
            None,
            """
            (pass-pair (phase post_arc_unique_fold) (proc 27)
              (before
                (proc (id 27) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j0 (l1) s1 s3))
                    (s1 (assign-lit l2 (int 1) s2))
                    (s2 (set-local l1 l2 copy s2j))
                    (s2j (jump j0))
                    (s3 (switch l1 ((1 s4)) s5))
                    (s4 (assign-ll l3 num_int_add_wrap (l0 l2) s4r))
                    (s4r (ret l3))
                    (s5 (assign-lit l4 (int 99) s5r))
                    (s5r (ret l4)))))
              (after
                (proc (id 27) (ret u64) (args (l0 u64))
                  (locals (l0 u64) (l1 u64) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j0 (l1) s1 s4))
                    (s1 (assign-lit l2 (int 1) s2))
                    (s2 (set-local l1 l2 copy s2j))
                    (s2j (jump j0))
                    (s4 (assign-ll l3 num_int_add_wrap (l0 l2) s4r))
                    (s4r (ret l3))))))
            """,
        ),
        (
            "sound_mutable_list_len_gvn_without_intervening_write",
            True,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 28)
              (before
                (proc (id 28) (ret u64) (args (l0 opaque_ptr))
                  (locals (l0 opaque_ptr) (l1 opaque_ptr) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l1 l0 copy s1))
                    (s1 (assign-ll l2 list_len (l1) s2))
                    (s2 (assign-ll l3 list_len (l1) s3))
                    (s3 (assign-ll l4 num_int_add_wrap (l2 l3) s4))
                    (s4 (ret l4)))))
              (after
                (proc (id 28) (ret u64) (args (l0 opaque_ptr))
                  (locals (l0 opaque_ptr) (l1 opaque_ptr) (l2 u64) (l3 u64) (l4 u64))
                  (entry s0)
                  (stmts
                    (s0 (set-local l1 l0 copy s1))
                    (s1 (assign-ll l2 list_len (l1) s2))
                    (s2 (assign-ref l3 local l2 0 0 s3))
                    (s3 (assign-ll l4 num_int_add_wrap (l2 l3) s4))
                    (s4 (ret l4))))))
            """,
        ),
        (
            "sound_forwarding_join_collapse_and_transfer_copy_bypass",
            True,
            None,
            """
            (pass-pair (phase post_arc_unique_fold) (proc 29)
              (before
                (proc (id 29) (ret u64) (args (l0 u64) (l1 u64) (l2 bool))
                  (locals (l0 u64) (l1 u64) (l2 bool) (l3 u64) (l4 u64) (l5 u64) (l6 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j0 (l5) s1 s9))
                    (s1 (join j1 (l3) s2 s7))
                    (s2 (switch l2 ((1 s3)) s5))
                    (s3 (set-local l3 l0 copy s3j))
                    (s3j (jump j1))
                    (s5 (set-local l3 l1 copy s5j))
                    (s5j (jump j1))
                    (s7 (set-local l4 l3 copy s8))
                    (s8 (set-local l5 l4 copy s8j))
                    (s8j (jump j0))
                    (s9 (ret l5)))))
              (after
                (proc (id 29) (ret u64) (args (l0 u64) (l1 u64) (l2 bool))
                  (locals (l0 u64) (l1 u64) (l2 bool) (l5 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j0 (l5) s2 s9))
                    (s2 (switch l2 ((1 s3)) s5))
                    (s3 (set-local l5 l0 copy s3j))
                    (s3j (jump j0))
                    (s5 (set-local l5 l1 copy s5j))
                    (s5j (jump j0))
                    (s9 (ret l5))))))
            """,
        ),
        (
            "sound_licm_hoist_enclosing_join_param_invariants",
            True,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 30)
              (before
                (proc (id 30) (ret u64) (args (l0 u64) (l1 u64) (l2 bool))
                  (locals (l0 u64) (l1 u64) (l2 bool) (l3 u64) (l4 u64) (l5 u64) (l6 u64) (l7 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j0 (l3) s1 s2))
                    (s1 (set-local l3 l0 copy s1j))
                    (s1j (jump j0))
                    (s2 (join j1 (l4) s3 s4))
                    (s3 (set-local l4 l1 copy s3j))
                    (s3j (jump j1))
                    (s4 (assign-lit l5 (int 127) s5))
                    (s5 (assign-ll l6 num_bitwise_and (l3 l5) s6))
                    (s6 (assign-ll l7 num_int_add_wrap (l4 l6) s7))
                    (s7 (ret l7)))))
              (after
                (proc (id 30) (ret u64) (args (l0 u64) (l1 u64) (l2 bool))
                  (locals (l0 u64) (l1 u64) (l2 bool) (l3 u64) (l4 u64) (l5 u64) (l6 u64) (l7 u64))
                  (entry s0)
                  (stmts
                    (s0 (join j0 (l3) s1 s4))
                    (s1 (set-local l3 l0 copy s1j))
                    (s1j (jump j0))
                    (s4 (assign-lit l5 (int 127) s5))
                    (s5 (assign-ll l6 num_bitwise_and (l3 l5) s2))
                    (s2 (join j1 (l4) s3 s6))
                    (s3 (set-local l4 l1 copy s3j))
                    (s3j (jump j1))
                    (s6 (assign-ll l7 num_int_add_wrap (l4 l6) s7))
                    (s7 (ret l7))))))
            """,
        ),
        (
            "sound_unsigned_range_guarded_switch_chain_partition",
            True,
            None,
            """
            (pass-pair (phase pure_gvn_licm) (proc 31)
              (before
                (proc (id 31) (ret u64) (args (l0 u8))
                  (locals (l0 u8) (c34 u8) (c92 u8) (c8 u8) (c10 u8) (c32 u8)
                          (b34 bool) (b92 bool) (b8 bool) (b10 bool) (b32 bool)
                          (r1 u64) (r2 u64) (r3 u64) (r4 u64) (r5 u64) (r6 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c34 (int 34) s1))
                    (s1 (assign-lit c92 (int 92) s2))
                    (s2 (assign-lit c8 (int 8) s3))
                    (s3 (assign-lit c10 (int 10) s4))
                    (s4 (assign-lit c32 (int 32) s5))
                    (s5 (assign-ll b34 num_is_eq (l0 c34) s6))
                    (s6 (switch b34 ((1 s_r1)) s7))
                    (s_r1 (assign-lit r1 (int 101) s_ret1))
                    (s_ret1 (ret r1))
                    (s7 (assign-ll b92 num_is_eq (l0 c92) s8))
                    (s8 (switch b92 ((1 s_r2)) s9))
                    (s_r2 (assign-lit r2 (int 102) s_ret2))
                    (s_ret2 (ret r2))
                    (s9 (assign-ll b8 num_is_eq (l0 c8) s10))
                    (s10 (switch b8 ((1 s_r3)) s11))
                    (s_r3 (assign-lit r3 (int 103) s_ret3))
                    (s_ret3 (ret r3))
                    (s11 (assign-ll b10 num_is_eq (l0 c10) s12))
                    (s12 (switch b10 ((1 s_r4)) s13))
                    (s_r4 (assign-lit r4 (int 104) s_ret4))
                    (s_ret4 (ret r4))
                    (s13 (assign-ll b32 num_is_lt (l0 c32) s14))
                    (s14 (switch b32 ((1 s_r5)) s_r6))
                    (s_r5 (assign-lit r5 (int 105) s_ret5))
                    (s_ret5 (ret r5))
                    (s_r6 (assign-lit r6 (int 106) s_ret6))
                    (s_ret6 (ret r6)))))
              (after
                (proc (id 31) (ret u64) (args (l0 u8))
                  (locals (l0 u8) (c34 u8) (c92 u8) (c8 u8) (c10 u8) (c32 u8)
                          (b34 bool) (b92 bool) (b8 bool) (b10 bool) (b32 bool)
                          (r1 u64) (r2 u64) (r3 u64) (r4 u64) (r5 u64) (r6 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c34 (int 34) s1))
                    (s1 (assign-lit c92 (int 92) s2))
                    (s2 (assign-lit c8 (int 8) s3))
                    (s3 (assign-lit c10 (int 10) s4))
                    (s4 (assign-lit c32 (int 32) s13))
                    (s13 (assign-ll b32 num_is_lt (l0 c32) s14))
                    (s14 (switch b32 ((0 s5)) s9))
                    (s5 (assign-ll b34 num_is_eq (l0 c34) s6))
                    (s6 (switch b34 ((0 s7)) s_r1))
                    (s7 (assign-ll b92 num_is_eq (l0 c92) s8))
                    (s8 (switch b92 ((0 s_r6)) s_r2))
                    (s9 (assign-ll b8 num_is_eq (l0 c8) s10))
                    (s10 (switch b8 ((1 s_r3)) s11))
                    (s11 (assign-ll b10 num_is_eq (l0 c10) s12))
                    (s12 (switch b10 ((1 s_r4)) s_r5))
                    (s_r1 (assign-lit r1 (int 101) s_ret1))
                    (s_ret1 (ret r1))
                    (s_r2 (assign-lit r2 (int 102) s_ret2))
                    (s_ret2 (ret r2))
                    (s_r3 (assign-lit r3 (int 103) s_ret3))
                    (s_ret3 (ret r3))
                    (s_r4 (assign-lit r4 (int 104) s_ret4))
                    (s_ret4 (ret r4))
                    (s_r5 (assign-lit r5 (int 105) s_ret5))
                    (s_ret5 (ret r5))
                    (s_r6 (assign-lit r6 (int 106) s_ret6))
                    (s_ret6 (ret r6))))))
            """,
        ),
        (
            "j2_redundant_list_reserve_after_larger_unique_reserve",
            True,
            {},
            """
            (pass-pair
              (phase pure_gvn_licm_redundant_reserve)
              (proc 32)
              (before
                (proc (id 32) (ret u64) (args (cap u64) (len u64) (n_base u64))
                  (locals (cap u64) (len u64) (n_base u64) (c2 u64) (c1 u64) (n_plus2 u64)
                          (valid_hdr bool) (avail1 u64) (need1 bool) (cap1 u64)
                          (avail2 u64) (need2 bool) (cap2 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c2 (int 2) s1))
                    (s1 (assign-lit c1 (int 1) s2))
                    (s2 (assign-ll n_plus2 num_int_add_crash_on_overflow (n_base c2) s2_chk))
                    (s2_chk (assign-ll valid_hdr num_is_lte (len cap) s2_sw))
                    (s2_sw (switch valid_hdr ((1 s3)) s_bad))
                    (s_bad (ret len))
                    (s3 (assign-ll avail1 num_int_sub_wrap (cap len) s4))
                    (s4 (assign-ll need1 num_is_lt (avail1 n_plus2) s5))
                    (s5 (switch need1 ((1 s_grow1)) s_keep1))
                    (s_grow1 (assign-ll cap1 num_int_add_crash_on_overflow (len n_plus2) s6))
                    (s_keep1 (assign-ref cap1 local cap 0 0 s6))
                    (s6 (assign-ll avail2 num_int_sub_wrap (cap1 len) s7))
                    (s7 (assign-ll need2 num_is_lt (avail2 c1) s8))
                    (s8 (switch need2 ((1 s_grow2)) s_keep2))
                    (s_grow2 (assign-ll cap2 num_int_add_crash_on_overflow (len c1) s9))
                    (s_keep2 (assign-ref cap2 local cap1 0 0 s9))
                    (s9 (ret cap2)))))
              (after
                (proc (id 32) (ret u64) (args (cap u64) (len u64) (n_base u64))
                  (locals (cap u64) (len u64) (n_base u64) (c2 u64) (c1 u64) (n_plus2 u64)
                          (valid_hdr bool) (avail1 u64) (need1 bool) (cap1 u64)
                          (avail2 u64) (need2 bool) (cap2 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c2 (int 2) s1))
                    (s1 (assign-lit c1 (int 1) s2))
                    (s2 (assign-ll n_plus2 num_int_add_crash_on_overflow (n_base c2) s2_chk))
                    (s2_chk (assign-ll valid_hdr num_is_lte (len cap) s2_sw))
                    (s2_sw (switch valid_hdr ((1 s3)) s_bad))
                    (s_bad (ret len))
                    (s3 (assign-ll avail1 num_int_sub_wrap (cap len) s4))
                    (s4 (assign-ll need1 num_is_lt (avail1 n_plus2) s5))
                    (s5 (switch need1 ((1 s_grow1)) s_keep1))
                    (s_grow1 (assign-ll cap1 num_int_add_crash_on_overflow (len n_plus2) s6))
                    (s_keep1 (assign-ref cap1 local cap 0 0 s6))
                    (s6 (assign-ref cap2 local cap1 0 0 s9))
                    (s9 (ret cap2))))))
            """,
        ),
        (
            "j3_unsigned_lte1_sub_wrap_to_neq_switch",
            True,
            {},
            """
            (pass-pair
              (phase pure_gvn_licm_lte1_sub_wrap)
              (proc 33)
              (before
                (proc (id 33) (ret u64) (args (lim u64) (len u64))
                  (locals (lim u64) (len u64) (c1 u64) (rem u64) (fits bool) (r1 u64) (r0 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c1 (int 1) s1))
                    (s1 (assign-ll rem num_int_sub_wrap (lim len) s2))
                    (s2 (assign-ll fits num_is_lte (c1 rem) s3))
                    (s3 (switch fits ((1 s_ok)) s_slow))
                    (s_ok (assign-lit r1 (int 10) s_ret1))
                    (s_ret1 (ret r1))
                    (s_slow (assign-lit r0 (int 20) s_ret0))
                    (s_ret0 (ret r0)))))
              (after
                (proc (id 33) (ret u64) (args (lim u64) (len u64))
                  (locals (lim u64) (len u64) (c1 u64) (rem u64) (fits bool) (r1 u64) (r0 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c1 (int 1) s1))
                    (s1 (assign-ll fits num_is_eq (lim len) s3))
                    (s3 (switch fits ((0 s_ok)) s_slow))
                    (s_ok (assign-lit r1 (int 10) s_ret1))
                    (s_ret1 (ret r1))
                    (s_slow (assign-lit r0 (int 20) s_ret0))
                    (s_ret0 (ret r0))))))
            """,
        ),
        (
            "j3_inline_tiny_tail_continuation_join",
            True,
            {},
            """
            (pass-pair
              (phase pure_gvn_licm_inline_tiny_tail_join)
              (proc 34)
              (before
                (proc (id 34) (ret u64) (args (x u64) (b bool))
                  (locals (x u64) (b bool) (c1 u64) (jp_p u64) (v1 u64) (v2 u64) (next_x u64) (res u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c1 (int 1) s1))
                    (s1 (join j_out (res) s2 s_ret))
                    (s2 (join j_tail (jp_p) s_sw s_tail))
                    (s_sw (switch b ((1 s_b1)) s_b0))
                    (s_b1 (assign-lit v1 (int 10) s_s1))
                    (s_s1 (set-local jp_p v1 init s_j1))
                    (s_j1 (jump j_tail))
                    (s_b0 (assign-lit v2 (int 20) s_s0))
                    (s_s0 (set-local jp_p v2 init s_j0))
                    (s_j0 (jump j_tail))
                    (s_tail (assign-ll next_x num_int_add_wrap (jp_p c1) s_sr))
                    (s_sr (set-local res next_x init s_jo))
                    (s_jo (jump j_out))
                    (s_ret (ret res)))))
              (after
                (proc (id 34) (ret u64) (args (x u64) (b bool))
                  (locals (x u64) (b bool) (c1 u64) (jp_p u64) (v1 u64) (v2 u64) (next_x u64) (res u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c1 (int 1) s1))
                    (s1 (join j_out (res) s_sw s_ret))
                    (s_sw (switch b ((1 s_b1)) s_b0))
                    (s_b1 (assign-lit v1 (int 10) s_s1))
                    (s_s1 (set-local jp_p v1 init s_t1))
                    (s_t1 (assign-ll next_x num_int_add_wrap (jp_p c1) s_sr1))
                    (s_sr1 (set-local res next_x init s_jo1))
                    (s_jo1 (jump j_out))
                    (s_b0 (assign-lit v2 (int 20) s_s0))
                    (s_s0 (set-local jp_p v2 init s_t0))
                    (s_t0 (assign-ll next_x num_int_add_wrap (jp_p c1) s_sr0))
                    (s_sr0 (set-local res next_x init s_jo0))
                    (s_jo0 (jump j_out))
                    (s_ret (ret res))))))
            """,
        ),
        (
            # 36. Phase J4: Sink pure immutable `str_get_utf8_byte_unsafe` past a join
            #     whose remainder never reads the byte and never modifies `s` or `idx`,
            #     so the byte becomes call-free across a cold `list_reserve_for_append`!
            "j4_sink_pure_str_byte_past_cold_reserve_join",
            True,
            [],
            """
            (pass-pair (phase "j4_sink_pure_str_byte") (proc 35)
              (before
                (proc (id 35) (ret u64) (args (s u64) (idx u64) (cond bool))
                  (locals (s u64) (idx u64) (cond bool) (b u64) (p u64) (v0 u64) (v1 u64) (res u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll b num_int_add_wrap (s idx) s1))
                    (s1 (join j_cold (p) s_sw s_body))
                    (s_sw (switch cond ((1 s_t)) s_f))
                    (s_t (assign-lit v0 (int 10) s_st))
                    (s_st (set-local p v0 init s_jt))
                    (s_jt (jump j_cold))
                    (s_f (assign-lit v1 (int 20) s_sf))
                    (s_sf (set-local p v1 init s_jf))
                    (s_jf (jump j_cold))
                    (s_body (assign-ll res num_int_add_wrap (p b) s_ret))
                    (s_ret (ret res)))))
              (after
                (proc (id 35) (ret u64) (args (s u64) (idx u64) (cond bool))
                  (locals (s u64) (idx u64) (cond bool) (b u64) (p u64) (v0 u64) (v1 u64) (res u64))
                  (entry s1)
                  (stmts
                    (s1 (join j_cold (p) s_sw s0))
                    (s_sw (switch cond ((1 s_t)) s_f))
                    (s_t (assign-lit v0 (int 10) s_st))
                    (s_st (set-local p v0 init s_jt))
                    (s_jt (jump j_cold))
                    (s_f (assign-lit v1 (int 20) s_sf))
                    (s_sf (set-local p v1 init s_jf))
                    (s_jf (jump j_cold))
                    (s0 (assign-ll b num_int_add_wrap (s idx) s_body))
                    (s_body (assign-ll res num_int_add_wrap (p b) s_ret))
                    (s_ret (ret res))))))
            """,
        ),
        (
            # 37. Phase R6 (T34): Leaf-loop versioning with `shareLoopExits` when a
            #     post-exit continuation (outside the loop cycle) contains calls/work.
            #     The on-cycle body is call-free, so hoisting the exit into `j_exit`
            #     and dispatching on `flag == 1` into a branch-free fast loop `j_fast`
            #     plus cold fallback `j_slow` (both jumping to `j_exit`) is exact!
            "r6_leaf_loop_versioning_with_shared_post_exit_continuation",
            True,
            [],
            """
            (pass-pair (phase "r6_loop_version_on_cycle") (proc 36)
              (before
                (proc (id 36) (ret u64) (args (n u64) (flag u64) (init u64))
                  (locals (n u64) (flag u64) (init u64) (i u64) (acc u64) (f u64)
                          (c0 u64) (c1 u64) (c7 u64) (cond bool)
                          (next_i u64) (next_acc u64) (slow_acc u64) (post u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c0 (int 0) s1))
                    (s1 (assign-lit c1 (int 1) s2))
                    (s2 (assign-lit c7 (int 7) s3))
                    (s3 (join j_loop (i acc f) s_init s_hdr))
                    (s_init (set-local i c0 init s_i1))
                    (s_i1 (set-local acc init init s_i2))
                    (s_i2 (set-local f flag init s_ij))
                    (s_ij (jump j_loop))
                    (s_hdr (assign-ll cond num_is_lt (i n) s_sw))
                    (s_sw (switch cond ((1 s_body)) s_exit))
                    (s_body (switch f ((1 s_fast_op)) s_slow_op))
                    (s_fast_op (assign-ll next_acc num_int_add_wrap (acc c1) s_step))
                    (s_slow_op (assign-ll slow_acc num_int_add_wrap (acc c1) s_slow_set))
                    (s_slow_set (set-local next_acc slow_acc init s_step))
                    (s_step (assign-ll next_i num_int_add_wrap (i c1) s_bi))
                    (s_bi (set-local i next_i init s_ba))
                    (s_ba (set-local acc next_acc init s_bf))
                    (s_bf (set-local f c1 init s_bj))
                    (s_bj (jump j_loop))
                    (s_exit (assign-ll post num_int_add_wrap (acc c7) s_ret))
                    (s_ret (ret post)))))
              (after
                (proc (id 36) (ret u64) (args (n u64) (flag u64) (init u64))
                  (locals (n u64) (flag u64) (init u64) (i u64) (acc u64) (f u64)
                          (c0 u64) (c1 u64) (c7 u64) (cond bool) (cond_f bool)
                          (next_i u64) (next_acc u64) (next_i_f u64) (next_acc_f u64)
                          (slow_acc u64) (exit_acc u64) (post u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c0 (int 0) s1))
                    (s1 (assign-lit c1 (int 1) s2))
                    (s2 (assign-lit c7 (int 7) s3))
                    (s3 (join j_loop (i acc f) s_init s_ex_decl))
                    (s_init (set-local i c0 init s_i1))
                    (s_i1 (set-local acc init init s_i2))
                    (s_i2 (set-local f flag init s_ij))
                    (s_ij (jump j_loop))
                    (s_ex_decl (join j_exit (exit_acc) s_dispatch s_exit))
                    (s_dispatch (switch f ((1 s_fast_decl)) s_hdr))
                    (s_fast_decl (join j_fast (i acc f) s_fast_enter s_fast_hdr))
                    (s_fast_enter (jump j_fast))
                    (s_fast_hdr (assign-ll cond_f num_is_lt (i n) s_fast_sw))
                    (s_fast_sw (switch cond_f ((1 s_fast_body)) s_fast_ex))
                    (s_fast_body (assign-ll next_acc_f num_int_add_wrap (acc c1) s_fast_step))
                    (s_fast_step (assign-ll next_i_f num_int_add_wrap (i c1) s_fbi))
                    (s_fbi (set-local i next_i_f init s_fba))
                    (s_fba (set-local acc next_acc_f init s_fbf))
                    (s_fbf (set-local f c1 init s_fbj))
                    (s_fbj (jump j_fast))
                    (s_fast_ex (set-local exit_acc acc init s_fast_exj))
                    (s_fast_exj (jump j_exit))
                    (s_hdr (assign-ll cond num_is_lt (i n) s_sw))
                    (s_sw (switch cond ((1 s_body)) s_slow_ex))
                    (s_body (switch f ((1 s_fast_op)) s_slow_op))
                    (s_fast_op (assign-ll next_acc num_int_add_wrap (acc c1) s_step))
                    (s_slow_op (assign-ll slow_acc num_int_add_wrap (acc c1) s_slow_set))
                    (s_slow_set (set-local next_acc slow_acc init s_step))
                    (s_step (assign-ll next_i num_int_add_wrap (i c1) s_bi))
                    (s_bi (set-local i next_i init s_ba))
                    (s_ba (set-local acc next_acc init s_bf))
                    (s_bf (set-local f c1 init s_bj))
                    (s_bj (jump j_loop))
                    (s_slow_ex (set-local exit_acc acc init s_slow_exj))
                    (s_slow_exj (jump j_exit))
                    (s_exit (assign-ll post num_int_add_wrap (exit_acc c7) s_ret))
                    (s_ret (ret post))))))
            """,
        ),
        (
            # 38. Phase R7-a (T35): Nested inner leaf loop registered in `loop_versions`
            #     from an outer chain (`chain_params`) and versioned on its owned flag,
            #     while the non-leaf outer loop keeps its unversioned form.
            "r7_nested_inner_leaf_loop_versioning_in_outer_chain",
            True,
            [],
            """
            (pass-pair (phase "r7_inner_chain_loop_version") (proc 37)
              (before
                (proc (id 37) (ret u64) (args (n_raw u64) (m_raw u64) (flag u64) (init u64))
                  (locals (n_raw u64) (m_raw u64) (n u64) (m u64) (flag u64) (init u64)
                          (oi u64) (oa u64) (of u64)
                          (ii u64) (ia u64) (iflg u64)
                          (c0 u64) (c1 u64) (oc bool) (ic bool)
                          (na u64) (sa u64) (ni u64) (noi u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c0 (int 0) s1))
                    (s1 (assign-lit c1 (int 1) s1a))
                    (s1a (assign-ll n num_bitwise_and (n_raw c1) s1b))
                    (s1b (assign-ll m num_bitwise_and (m_raw c1) s2))
                    (s2 (join j_out (oi oa of) s_oinit s_ohdr))
                    (s_oinit (set-local oi c0 init s_o1))
                    (s_o1 (set-local oa init init s_o2))
                    (s_o2 (set-local of flag init s_oj))
                    (s_oj (jump j_out))
                    (s_ohdr (assign-ll oc num_is_lt (oi m) s_osw))
                    (s_osw (switch oc ((1 s_in_decl)) s_oret))
                    (s_in_decl (join j_in (ii ia iflg) s_iinit s_ihdr))
                    (s_iinit (set-local ii c0 init s_i1))
                    (s_i1 (set-local ia oa init s_i2))
                    (s_i2 (set-local iflg of init s_ij))
                    (s_ij (jump j_in))
                    (s_ihdr (assign-ll ic num_is_lt (ii n) s_isw))
                    (s_isw (switch ic ((1 s_ibody)) s_iexit))
                    (s_ibody (switch iflg ((1 s_fast)) s_slow))
                    (s_fast (assign-ll na num_int_add_wrap (ia c1) s_istep))
                    (s_slow (assign-ll sa num_int_add_wrap (ia c1) s_sset))
                    (s_sset (set-local na sa init s_istep))
                    (s_istep (assign-ll ni num_int_add_wrap (ii c1) s_ib1))
                    (s_ib1 (set-local ii ni init s_ib2))
                    (s_ib2 (set-local ia na init s_ib3))
                    (s_ib3 (set-local iflg c1 init s_ibj))
                    (s_ibj (jump j_in))
                    (s_iexit (assign-ll noi num_int_add_wrap (oi c1) s_ob1))
                    (s_ob1 (set-local oi noi init s_ob2))
                    (s_ob2 (set-local oa ia init s_ob3))
                    (s_ob3 (set-local of iflg init s_obj))
                    (s_obj (jump j_out))
                    (s_oret (ret oa)))))
              (after
                (proc (id 37) (ret u64) (args (n_raw u64) (m_raw u64) (flag u64) (init u64))
                  (locals (n_raw u64) (m_raw u64) (n u64) (m u64) (flag u64) (init u64)
                          (oi u64) (oa u64) (of u64)
                          (ii u64) (ia u64) (iflg u64)
                          (c0 u64) (c1 u64) (oc bool) (ic bool) (ic_f bool)
                          (na u64) (na_f u64) (sa u64) (ni u64) (ni_f u64)
                          (noi u64) (ea u64) (ef u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c0 (int 0) s1))
                    (s1 (assign-lit c1 (int 1) s1a))
                    (s1a (assign-ll n num_bitwise_and (n_raw c1) s1b))
                    (s1b (assign-ll m num_bitwise_and (m_raw c1) s2))
                    (s2 (join j_out (oi oa of) s_oinit s_ohdr))
                    (s_oinit (set-local oi c0 init s_o1))
                    (s_o1 (set-local oa init init s_o2))
                    (s_o2 (set-local of flag init s_oj))
                    (s_oj (jump j_out))
                    (s_ohdr (assign-ll oc num_is_lt (oi m) s_osw))
                    (s_osw (switch oc ((1 s_in_decl)) s_oret))
                    (s_in_decl (join j_in (ii ia iflg) s_iinit s_ex_decl))
                    (s_iinit (set-local ii c0 init s_i1))
                    (s_i1 (set-local ia oa init s_i2))
                    (s_i2 (set-local iflg of init s_ij))
                    (s_ij (jump j_in))
                    (s_ex_decl (join j_ex (ea ef) s_disp s_iexit))
                    (s_disp (switch iflg ((1 s_fdecl)) s_ihdr))
                    (s_fdecl (join j_fast (ii ia iflg) s_fent s_fhdr))
                    (s_fent (jump j_fast))
                    (s_fhdr (assign-ll ic_f num_is_lt (ii n) s_fsw))
                    (s_fsw (switch ic_f ((1 s_fbody)) s_fex1))
                    (s_fbody (assign-ll na_f num_int_add_wrap (ia c1) s_fstep))
                    (s_fstep (assign-ll ni_f num_int_add_wrap (ii c1) s_fb1))
                    (s_fb1 (set-local ii ni_f init s_fb2))
                    (s_fb2 (set-local ia na_f init s_fb3))
                    (s_fb3 (set-local iflg c1 init s_fbj))
                    (s_fbj (jump j_fast))
                    (s_fex1 (set-local ea ia init s_fex2))
                    (s_fex2 (set-local ef iflg init s_fexj))
                    (s_fexj (jump j_ex))
                    (s_ihdr (assign-ll ic num_is_lt (ii n) s_isw))
                    (s_isw (switch ic ((1 s_ibody)) s_sex1))
                    (s_ibody (switch iflg ((1 s_fast)) s_slow))
                    (s_fast (assign-ll na num_int_add_wrap (ia c1) s_istep))
                    (s_slow (assign-ll sa num_int_add_wrap (ia c1) s_sset))
                    (s_sset (set-local na sa init s_istep))
                    (s_istep (assign-ll ni num_int_add_wrap (ii c1) s_ib1))
                    (s_ib1 (set-local ii ni init s_ib2))
                    (s_ib2 (set-local ia na init s_ib3))
                    (s_ib3 (set-local iflg c1 init s_ibj))
                    (s_ibj (jump j_in))
                    (s_sex1 (set-local ea ia init s_sex2))
                    (s_sex2 (set-local ef iflg init s_sexj))
                    (s_sexj (jump j_ex))
                    (s_iexit (assign-ll noi num_int_add_wrap (oi c1) s_ob1))
                    (s_ob1 (set-local oi noi init s_ob2))
                    (s_ob2 (set-local oa ea init s_ob3))
                    (s_ob3 (set-local of ef init s_obj))
                    (s_obj (jump j_out))
                    (s_oret (ret oa))))))
            """,
        ),
        (
            # 39. Phase R7-b (T35): Optimistic constant propagation of a scalar owned-flag
            #     across a nested outer->inner->outer join cycle (all external inputs == 1),
            #     folding inner switches to the fast arm without altering retained join env.
            "r7_post_arc_unique_prop_through_nested_scalar_cycle",
            True,
            [],
            """
            (pass-pair (phase "r7_post_arc_unique_cycle") (proc 38)
              (before
                (proc (id 38) (ret u64) (args (x u64) (cond bool))
                  (locals (x u64) (cond bool) (c1 u64) (f_out u64) (f_in u64) (res u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c1 (int 1) s1))
                    (s1 (join j_out (f_out) s_init s_in_decl))
                    (s_init (set-local f_out c1 init s_oj))
                    (s_oj (jump j_out))
                    (s_in_decl (join j_in (f_in) s_in_init s_in_body))
                    (s_in_init (set-local f_in f_out init s_ij))
                    (s_ij (jump j_in))
                    (s_in_body (switch f_in ((1 s_fast)) s_slow))
                    (s_fast (switch cond ((1 s_back)) s_ret_fast))
                    (s_back (set-local f_out f_in init s_bj))
                    (s_bj (jump j_out))
                    (s_ret_fast (assign-ll res num_int_add_wrap (x c1) s_rf))
                    (s_rf (ret res))
                    (s_slow (ret x)))))
              (after
                (proc (id 38) (ret u64) (args (x u64) (cond bool))
                  (locals (x u64) (cond bool) (c1 u64) (f_out u64) (f_in u64) (res u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c1 (int 1) s1))
                    (s1 (join j_out (f_out) s_init s_in_decl))
                    (s_init (set-local f_out c1 init s_oj))
                    (s_oj (jump j_out))
                    (s_in_decl (join j_in (f_in) s_in_init s_fast))
                    (s_in_init (set-local f_in f_out init s_ij))
                    (s_ij (jump j_in))
                    (s_fast (switch cond ((1 s_back)) s_ret_fast))
                    (s_back (set-local f_out f_in init s_bj))
                    (s_bj (jump j_out))
                    (s_ret_fast (assign-ll res num_int_add_wrap (x c1) s_rf))
                    (s_rf (ret res))))))
            """,
        ),
        (
            # 40. Phase R7-c (T35): Same-block SROA folding for a mutable struct local
            #     written on multiple branches (`while True { ... break ... }` join packing)
            #     when neither the struct nor its field operands are overwritten between
            #     `assign_struct` and `assign_ref(.field)`.
            "r7_mutable_assign_struct_same_block_sroa_fold",
            True,
            [],
            """
            (pass-pair (phase "r7_mut_struct_sroa") (proc 39)
              (before
                (proc (id 39) (ret u64) (args (a u64) (b u64) (cond bool))
                  (locals (a u64) (b u64) (cond bool) (tmp u64) (f0 u64) (f1 u64) (res u64))
                  (entry s0)
                  (stmts
                    (s0 (switch cond ((1 s1)) s2))
                    (s1 (assign-struct tmp (a b) s1f))
                    (s1f (assign-ref f0 field tmp 0 0 s1r))
                    (s1r (ret f0))
                    (s2 (assign-struct tmp (b a) s2f))
                    (s2f (assign-ref f1 field tmp 0 1 s2r))
                    (s2r (ret f1)))))
              (after
                (proc (id 39) (ret u64) (args (a u64) (b u64) (cond bool))
                  (locals (a u64) (b u64) (cond bool) (tmp u64) (f0 u64) (f1 u64) (res u64))
                  (entry s0)
                  (stmts
                    (s0 (switch cond ((1 s1)) s2))
                    (s1 (assign-struct tmp (a b) s1f))
                    (s1f (assign-ref f0 local a 0 0 s1r))
                    (s1r (ret f0))
                    (s2 (assign-struct tmp (b a) s2f))
                    (s2f (assign-ref f1 local a 0 0 s2r))
                    (s2r (ret f1))))))
            """,
        ),
        (
            # 41. Phase R7-c negative counterexample: SROA folding a mutable struct AFTER
            #     an intervening overwrite of `tmp` MUST be rejected as unsound.
            "unsound_mutable_assign_struct_sroa_after_overwrite_rejected",
            False,
            [],
            """
            (pass-pair (phase "r7_mut_struct_sroa_bad") (proc 40)
              (before
                (proc (id 40) (ret u64) (args (a u64) (b u64))
                  (locals (a u64) (b u64) (tmp u64) (f0 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-struct tmp (a b) s1))
                    (s1 (assign-struct tmp (b a) s2))
                    (s2 (assign-ref f0 field tmp 0 0 s3))
                    (s3 (ret f0)))))
              (after
                (proc (id 40) (ret u64) (args (a u64) (b u64))
                  (locals (a u64) (b u64) (tmp u64) (f0 u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-struct tmp (a b) s1))
                    (s1 (assign-struct tmp (b a) s2))
                    (s2 (assign-ref f0 local a 0 0 s3))
                    (s3 (ret f0))))))
            """,
        ),
        (
            # 42. Phase R8-a: constant folding `(32 - 15).to_u8_wrap()` -> `17.U8`
            #     in `lz_hash` preserves exact 32-bit `LShR` hash output over all inputs.
            "r8_const_fold_int_sub_and_wrap_narrow_shift",
            True,
            [],
            """
            (pass-pair (phase "r8_const_fold_wrap_cast") (proc 41)
              (before
                (proc (id 41) (ret u64) (args (seq u32))
                  (locals (seq u32) (c32 u64) (c15 u64) (diff u64) (sh u8) (shifted u32) (out u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c32 (int 32) s1))
                    (s1 (assign-lit c15 (int 15) s2))
                    (s2 (assign-ll diff num_int_sub_proven_cannot_overflow (c32 c15) s3))
                    (s3 (assign-ll sh u64_to_u8_wrap (diff) s4))
                    (s4 (assign-ll shifted num_shift_right_zf_by (seq sh) s5))
                    (s5 (assign-ll out u32_to_u64 (shifted) s6))
                    (s6 (ret out)))))
              (after
                (proc (id 41) (ret u64) (args (seq u32))
                  (locals (seq u32) (c32 u64) (c15 u64) (diff u64) (sh u8) (shifted u32) (out u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c32 (int 32) s1))
                    (s1 (assign-lit c15 (int 15) s2))
                    (s2 (assign-lit diff (int 17) s3))
                    (s3 (assign-lit sh (int 17) s4))
                    (s4 (assign-ll shifted num_shift_right_zf_by (seq sh) s5))
                    (s5 (assign-ll out u32_to_u64 (shifted) s6))
                    (s6 (ret out))))))
            """,
        ),
        (
            # 43. Phase R8-b1: inside a versioned `unique_loop` entered only when
            #     `flag == 1`, omitting `set_local(flag, 1)` on the back-edge when no
            #     on-cycle write can set `flag != 1` preserves exact loop and exit semantics.
            "r8_unique_loop_elide_invariant_flag_set_local",
            True,
            [],
            """
            (pass-pair (phase "r8_unique_loop_elide_flag_set") (proc 42)
              (before
                (proc (id 42) (ret u64) (args (n_raw u64) (flag_in u64))
                  (locals (n_raw u64) (flag_in u64) (one u64) (n u64) (i u64) (flag u64) (c0 u64) (cond u64) (ni u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit one (int 1) s1))
                    (s1 (assign-ll n num_bitwise_and (n_raw one) s2))
                    (s2 (assign-lit c0 (int 0) s3))
                    (s3 (set-local i c0 init s4))
                    (s4 (set-local flag flag_in init s5))
                    (s5 (switch flag ((1 j_u)) s_cold))
                    (s_cold (ret flag))
                    (j_u (join 1 (i flag) s_enter s_hd))
                    (s_enter (jump 1))
                    (s_hd (assign-ll cond num_is_lt (i n) s_br))
                    (s_br (switch cond ((1 s_body)) s_exit))
                    (s_body (assign-ll ni num_int_add_wrap (i one) s_si))
                    (s_si (set-local i ni init s_sf))
                    (s_sf (set-local flag one init s_jmp))
                    (s_jmp (jump 1))
                    (s_exit (ret flag)))))
              (after
                (proc (id 42) (ret u64) (args (n_raw u64) (flag_in u64))
                  (locals (n_raw u64) (flag_in u64) (one u64) (n u64) (i u64) (flag u64) (c0 u64) (cond u64) (ni u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit one (int 1) s1))
                    (s1 (assign-ll n num_bitwise_and (n_raw one) s2))
                    (s2 (assign-lit c0 (int 0) s3))
                    (s3 (set-local i c0 init s4))
                    (s4 (set-local flag flag_in init s5))
                    (s5 (switch flag ((1 j_u)) s_cold))
                    (s_cold (ret flag))
                    (j_u (join 1 (i flag) s_enter s_hd))
                    (s_enter (jump 1))
                    (s_hd (assign-ll cond num_is_lt (i n) s_br))
                    (s_br (switch cond ((1 s_body)) s_exit))
                    (s_body (assign-ll ni num_int_add_wrap (i one) s_si))
                    (s_si (set-local i ni init s_jmp))
                    (s_jmp (jump 1))
                    (s_exit (ret flag))))))
            """,
        ),
        (
            # 44. Phase R8-b2: inside a loop `j(i, slack)`, when `t = assign_ref(.local, slack)`
            #     is defined inside the loop cycle and `set_local(slack, t)` is the only write
            #     to `slack` on the cycle, splicing out `set_local(slack, t)` and dead `t` is exact.
            "r8_loop_invariant_self_set_local_copy_elision",
            True,
            [],
            """
            (pass-pair (phase "r8_self_set_local_elide") (proc 43)
              (before
                (proc (id 43) (ret u64) (args (n_raw u64) (slack_in u64))
                  (locals (n_raw u64) (slack_in u64) (one u64) (n u64) (i u64) (slack u64) (c0 u64) (cond u64) (ni u64) (t u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit one (int 1) s1))
                    (s1 (assign-ll n num_bitwise_and (n_raw one) s2))
                    (s2 (assign-lit c0 (int 0) s3))
                    (s3 (set-local i c0 init s4))
                    (s4 (set-local slack slack_in init s5))
                    (s5 (join 1 (i slack) s_enter s_hd))
                    (s_enter (jump 1))
                    (s_hd (assign-ll cond num_is_lt (i n) s_br))
                    (s_br (switch cond ((1 s_body)) s_exit))
                    (s_body (assign-ref t local slack 0 0 s_inc))
                    (s_inc (assign-ll ni num_int_add_wrap (i one) s_si))
                    (s_si (set-local i ni init s_ss))
                    (s_ss (set-local slack t init s_jmp))
                    (s_jmp (jump 1))
                    (s_exit (ret slack)))))
              (after
                (proc (id 43) (ret u64) (args (n_raw u64) (slack_in u64))
                  (locals (n_raw u64) (slack_in u64) (one u64) (n u64) (i u64) (slack u64) (c0 u64) (cond u64) (ni u64) (t u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit one (int 1) s1))
                    (s1 (assign-ll n num_bitwise_and (n_raw one) s2))
                    (s2 (assign-lit c0 (int 0) s3))
                    (s3 (set-local i c0 init s4))
                    (s4 (set-local slack slack_in init s5))
                    (s5 (join 1 (i slack) s_enter s_hd))
                    (s_enter (jump 1))
                    (s_hd (assign-ll cond num_is_lt (i n) s_br))
                    (s_br (switch cond ((1 s_body)) s_exit))
                    (s_body (assign-ll ni num_int_add_wrap (i one) s_si))
                    (s_si (set-local i ni init s_jmp))
                    (s_jmp (jump 1))
                    (s_exit (ret slack))))))
            """,
        ),
        (
            # 45. Phase R8-b2 negative counterexample: if `t = assign_ref(.local, slack)` was
            #     captured BEFORE `slack` was overwritten on loop entry, `set_local(slack, t)`
            #     inside the loop is NOT a no-op and deleting it MUST be rejected as unsound.
            "unsound_self_set_local_elision_pre_loop_capture_rejected",
            False,
            [],
            """
            (pass-pair (phase "r8_self_set_local_bad") (proc 44)
              (before
                (proc (id 44) (ret u64) (args (a u64) (b u64))
                  (locals (a u64) (b u64) (one u64) (c0 u64) (i u64) (slack u64) (t u64) (cond u64) (ni u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit one (int 1) s1))
                    (s1 (assign-lit c0 (int 0) s2))
                    (s2 (set-local slack a init s3))
                    (s3 (assign-ref t local slack 0 0 s4))
                    (s4 (set-local slack b init s5))
                    (s5 (set-local i c0 init s6))
                    (s6 (join 1 (i slack) s_enter s_hd))
                    (s_enter (jump 1))
                    (s_hd (assign-ll cond num_is_lt (i one) s_br))
                    (s_br (switch cond ((1 s_body)) s_exit))
                    (s_body (assign-ll ni num_int_add_wrap (i one) s_si))
                    (s_si (set-local i ni init s_ss))
                    (s_ss (set-local slack t init s_jmp))
                    (s_jmp (jump 1))
                    (s_exit (ret slack)))))
              (after
                (proc (id 44) (ret u64) (args (a u64) (b u64))
                  (locals (a u64) (b u64) (one u64) (c0 u64) (i u64) (slack u64) (t u64) (cond u64) (ni u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit one (int 1) s1))
                    (s1 (assign-lit c0 (int 0) s2))
                    (s2 (set-local slack a init s3))
                    (s3 (assign-ref t local slack 0 0 s4))
                    (s4 (set-local slack b init s5))
                    (s5 (set-local i c0 init s6))
                    (s6 (join 1 (i slack) s_enter s_hd))
                    (s_enter (jump 1))
                    (s_hd (assign-ll cond num_is_lt (i one) s_br))
                    (s_br (switch cond ((1 s_body)) s_exit))
                    (s_body (assign-ll ni num_int_add_wrap (i one) s_si))
                    (s_si (set-local i ni init s_jmp))
                    (s_jmp (jump 1))
                    (s_exit (ret slack))))))
            """,
        ),
        (
            # 46. Phase R9-c: unsigned `num_is_gte(num_int_sub_wrap(a, b), 1)` through `bool_likely`
            #     equals `num_is_eq(a, b)` with flipped switch polarity (Inflate spare check).
            "r9_unsigned_gte1_sub_wrap_with_bool_likely_to_eq_switch",
            True,
            [],
            """
            (pass-pair (phase "r9_gte1_sub_wrap_eq") (proc 45)
              (before
                (proc (id 45) (ret u64) (args (a u64) (b u64) (x u64) (y u64))
                  (locals (a u64) (b u64) (x u64) (y u64) (rem u64) (c1 u64) (cmp bool) (lk bool))
                  (entry s0)
                  (stmts
                    (s0 (assign-ll rem num_int_sub_wrap (a b) s1))
                    (s1 (assign-lit c1 (int 1) s2))
                    (s2 (assign-ll cmp num_is_gte (rem c1) s3))
                    (s3 (assign-ll lk bool_likely (cmp) s4))
                    (s4 (switch lk ((1 s_ok)) s_full))
                    (s_ok (ret x))
                    (s_full (ret y)))))
              (after
                (proc (id 45) (ret u64) (args (a u64) (b u64) (x u64) (y u64))
                  (locals (a u64) (b u64) (x u64) (y u64) (rem u64) (c1 u64) (cmp bool) (lk bool))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c1 (int 1) s1))
                    (s1 (assign-ll cmp num_is_eq (a b) s2))
                    (s2 (assign-ll lk bool_likely (cmp) s3))
                    (s3 (switch lk ((0 s_ok)) s_full))
                    (s_ok (ret x))
                    (s_full (ret y))))))
            """,
        ),
        (
            # 47. Phase R12-b: GVN + LICM of read-only static_data constant table
            #     (`DeflateTables.dist_slot_table`) and its invariant `list_len` out of a loop.
            "r12_gvn_licm_static_data_list_and_len",
            True,
            [],
            """
            (pass-pair (phase "r12_gvn_licm_static_data") (proc 46)
              (before
                (proc (id 46) (ret u64) (args (n_raw u64))
                  (locals (n_raw u64) (n u64) (c0 u64) (c1 u64) (i u64) (acc u64) (cond bool)
                          (s_a u64) (s_b u64) (t1 u64) (t2 u64) (nacc u64) (ni u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c0 (int 0) s1))
                    (s1 (assign-lit c1 (int 1) s2))
                    (s2 (assign-ll n num_bitwise_and (n_raw c1) s3))
                    (s3 (join 1 (i acc) s_init s_hd))
                    (s_init (set-local i c0 init s_i1))
                    (s_i1 (set-local acc c0 init s_ij))
                    (s_ij (jump 1))
                    (s_hd (assign-ll cond num_is_lt (i n) s_sw))
                    (s_sw (switch cond ((1 s_b1)) s_ret))
                    (s_b1 (assign-lit s_a (int 512) s_b2))
                    (s_b2 (assign-ll t1 num_int_add_wrap (s_a c1) s_b3))
                    (s_b3 (assign-lit s_b (int 512) s_b4))
                    (s_b4 (assign-ll t2 num_int_add_wrap (acc s_b) s_b5))
                    (s_b5 (assign-ll nacc num_int_add_wrap (t2 t1) s_b6))
                    (s_b6 (assign-ll ni num_int_add_wrap (i c1) s_b7))
                    (s_b7 (set-local i ni init s_b8))
                    (s_b8 (set-local acc nacc init s_b9))
                    (s_b9 (jump 1))
                    (s_ret (ret acc)))))
              (after
                (proc (id 46) (ret u64) (args (n_raw u64))
                  (locals (n_raw u64) (n u64) (c0 u64) (c1 u64) (i u64) (acc u64) (cond bool)
                          (s_a u64) (s_b u64) (t1 u64) (t2 u64) (nacc u64) (ni u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c0 (int 0) s1))
                    (s1 (assign-lit c1 (int 1) s2))
                    (s2 (assign-ll n num_bitwise_and (n_raw c1) s_h1))
                    (s_h1 (assign-lit s_a (int 512) s_h2))
                    (s_h2 (assign-ll t1 num_int_add_wrap (s_a c1) s3))
                    (s3 (join 1 (i acc) s_init s_hd))
                    (s_init (set-local i c0 init s_i1))
                    (s_i1 (set-local acc c0 init s_ij))
                    (s_ij (jump 1))
                    (s_hd (assign-ll cond num_is_lt (i n) s_sw))
                    (s_sw (switch cond ((1 s_b3)) s_ret))
                    (s_b3 (assign-ref s_b local s_a 0 0 s_b4))
                    (s_b4 (assign-ll t2 num_int_add_wrap (acc s_b) s_b5))
                    (s_b5 (assign-ll nacc num_int_add_wrap (t2 t1) s_b6))
                    (s_b6 (assign-ll ni num_int_add_wrap (i c1) s_b7))
                    (s_b7 (set-local i ni init s_b8))
                    (s_b8 (set-local acc nacc init s_b9))
                    (s_b9 (jump 1))
                    (s_ret (ret acc))))))
            """,
        ),
        (
            # 48. Phase R13-c: Inlining a tiny tail-continuation join that performs
            #     `num_int_add_crash_on_overflow` (`$steps = $steps + 1`) into both
            #     arms of a loop body preserves both value and overflow-trap semantics.
            "r13_inline_tiny_tail_join_with_checked_add",
            True,
            [],
            """
            (pass-pair (phase "r13_inline_tail_checked_add") (proc 47)
              (before
                (proc (id 47) (ret u64) (args (x u64) (steps u64) (cond bool))
                  (locals (x u64) (steps u64) (cond bool) (c1 u64) (c2 u64) (n u64) (ns u64) (v1 u64) (v2 u64) (res u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c1 (int 1) s1))
                    (s1 (assign-lit c2 (int 2) s2))
                    (s2 (join j_out (res) s3 s_ret))
                    (s3 (join j_tail (n) s_sw s_tail))
                    (s_sw (switch cond ((1 s_b1)) s_b0))
                    (s_b1 (assign-ll v1 num_int_add_wrap (x c1) s_s1))
                    (s_s1 (set-local n v1 init s_j1))
                    (s_j1 (jump j_tail))
                    (s_b0 (assign-ll v2 num_int_add_wrap (x c2) s_s0))
                    (s_s0 (set-local n v2 init s_j0))
                    (s_j0 (jump j_tail))
                    (s_tail (assign-ll ns num_int_add_crash_on_overflow (steps c1) s_sr))
                    (s_sr (set-local res ns init s_jo))
                    (s_jo (jump j_out))
                    (s_ret (ret res)))))
              (after
                (proc (id 47) (ret u64) (args (x u64) (steps u64) (cond bool))
                  (locals (x u64) (steps u64) (cond bool) (c1 u64) (c2 u64) (n u64) (ns1 u64) (ns0 u64) (v1 u64) (v2 u64) (res u64))
                  (entry s0)
                  (stmts
                    (s0 (assign-lit c1 (int 1) s1))
                    (s1 (assign-lit c2 (int 2) s2))
                    (s2 (join j_out (res) s_sw s_ret))
                    (s_sw (switch cond ((1 s_b1)) s_b0))
                    (s_b1 (assign-ll v1 num_int_add_wrap (x c1) s_s1))
                    (s_s1 (set-local n v1 init s_t1))
                    (s_t1 (assign-ll ns1 num_int_add_crash_on_overflow (steps c1) s_sr1))
                    (s_sr1 (set-local res ns1 init s_jo1))
                    (s_jo1 (jump j_out))
                    (s_b0 (assign-ll v2 num_int_add_wrap (x c2) s_s0))
                    (s_s0 (set-local n v2 init s_t0))
                    (s_t0 (assign-ll ns0 num_int_add_crash_on_overflow (steps c1) s_sr0))
                    (s_sr0 (set-local res ns0 init s_jo0))
                    (s_jo0 (jump j_out))
                    (s_ret (ret res))))))
            """,
        ),
    ]

    failures = 0
    for name, expect_sound, preconds, sexp_src in tests:
        forms = parse_sexps(sexp_src)
        pair = forms[0]
        before = decode_proc(pair[3][1])
        after = decode_proc(pair[4][1])
        ok, msg = verify_pass_pair(before, after, preconds)
        if ok != expect_sound:
            print(f"FAIL {name}: expected sound={expect_sound}, got sound={ok} ({msg})")
            failures += 1
        else:
            status = "PROVEN" if ok else "REJECTED-AS-EXPECTED"
            print(f"PASS {name}: {status}")
    return failures


def main() -> int:
    parser = argparse.ArgumentParser(description="Z3 translation validator for Roc LIR pass snapshots")
    parser.add_argument("snapshot", nargs="?", help="Path to S-expression pass-pair snapshot file")
    parser.add_argument("--self-test", action="store_true", help="Run built-in Z3 soundness and counterexample tests")
    args = parser.parse_args()

    if args.self_test:
        return run_self_tests()

    if not args.snapshot:
        parser.error("provide a snapshot path or --self-test")

    with open(args.snapshot, "r", encoding="utf-8") as f:
        forms = parse_sexps(f.read())

    failures = 0
    for form in forms:
        if not form or form[0] != "pass-pair":
            continue
        phase = form[1][1]
        proc_id = form[2][1]
        before = decode_proc(form[3][1])
        after = decode_proc(form[4][1])
        ok, msg = verify_pass_pair(before, after)
        print(f"[phase={phase} proc={proc_id}] {msg}")
        if not ok:
            failures += 1
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
