"""Typed compositional AST and exact pure-Python reference evaluator for llvm-codegen-diff.

Models a 2-module Roc program (Helper.roc + app.roc) with:
- Bit-exact IEEE-754 F32/F64 arithmetic (via exact RNE rounding, no double-rounding)
- Exact U8/U16/U32/U64/I64/U128/I128 wrapping and widening arithmetic
- Exact Dec (I128 attos scaled by 10^18, truncating mul_and_decimalize)
- Exact 128-bit SIMD lane ops (U8x16, I16x8)
- Exact non-backtracking string pattern matching with optional guards
- Exact ZST ({}), Box({}), List({}), single-tag nominal wrappers, wide records,
  nested tag unions with structural ==, 260+ tag enums, sparse signed I64 switches
- Exact mutable $var locals, while/for loops, break, early return, and closure
  snapshot captures
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import math
import struct
from typing import Any

# ---------------------------------------------------------------------------
# Integer & numeric bit helpers
# ---------------------------------------------------------------------------

INT_SPECS: dict[str, tuple[int, bool]] = {
    "U8": (8, False),
    "U16": (16, False),
    "U32": (32, False),
    "U64": (64, False),
    "I64": (64, True),
    "U128": (128, False),
    "I128": (128, True),
}

DEC_SCALE = 10**18
I128_MIN = -(1 << 127)
I128_MAX = (1 << 127) - 1
U128_MAX = (1 << 128) - 1
I64_MIN = -(1 << 63)
I64_MAX = (1 << 63) - 1

F32_QNAN = 0x7FC00000
F64_QNAN = 0x7FF8000000000000


def wrap_int(ty: str, v: int) -> int:
    bits, signed = INT_SPECS[ty]
    mask = (1 << bits) - 1
    u = v & mask
    if signed and (u & (1 << (bits - 1))):
        return u - (1 << bits)
    return u


def _round_fraction_rne(frac: Fraction, frac_bits: int, exp_min: int, exp_max: int) -> tuple[int, int]:
    """Round positive Fraction to IEEE-754 (biased_exp, significand) using RNE.

    Returns (exp_field, mantissa) where exp_field == (exp_max - exp_min + 2) means +Inf.
    """
    bias = exp_max
    inf_exp = (1 << (int(math.log2(exp_max + 1)) + 1)) - 1
    num = frac.numerator
    den = frac.denominator
    # Find floor(log2(num / den))
    e = num.bit_length() - den.bit_length()
    if e >= 0:
        if num < (den << e):
            e -= 1
    else:
        if (num << (-e)) < den:
            e -= 1

    if e < exp_min:
        # Subnormal or underflow to 0: value = q * 2^(exp_min - frac_bits)
        shift = frac_bits - exp_min
        scaled_num = num << shift if shift >= 0 else num
        scaled_den = den if shift >= 0 else den << (-shift)
        q, r = divmod(scaled_num, scaled_den)
        twice_r = r << 1
        if twice_r > scaled_den or (twice_r == scaled_den and (q & 1)):
            q += 1
        if q >= (1 << frac_bits):
            return (1, 0)
        return (0, q)

    # Normal: value = q * 2^(e - frac_bits), 2^frac_bits <= q < 2^(frac_bits+1)
    shift = frac_bits - e
    scaled_num = num << shift if shift >= 0 else num
    scaled_den = den if shift >= 0 else den << (-shift)
    q, r = divmod(scaled_num, scaled_den)
    twice_r = r << 1
    if twice_r > scaled_den or (twice_r == scaled_den and (q & 1)):
        q += 1
        if q >= (1 << (frac_bits + 1)):
            q >>= 1
            e += 1
    if e > exp_max:
        return (inf_exp, 0)
    return (e + bias, q & ((1 << frac_bits) - 1))


def f32_bits_to_exact(bits: int) -> tuple[str, int, Fraction]:
    """Decode uint32 bits -> (kind, sign, exact_abs_fraction)."""
    sign = (bits >> 31) & 1
    exp = (bits >> 23) & 0xFF
    mant = bits & 0x7FFFFF
    if exp == 0xFF:
        if mant != 0:
            return ("nan", 0, Fraction(0))
        return ("inf", sign, Fraction(0))
    if exp == 0:
        if mant == 0:
            return ("zero", sign, Fraction(0))
        return ("fin", sign, Fraction(mant, 1 << 149))
    val_exp = exp - 127 - 23
    sig = (1 << 23) | mant
    if val_exp >= 0:
        return ("fin", sign, Fraction(sig << val_exp, 1))
    return ("fin", sign, Fraction(sig, 1 << (-val_exp)))


def exact_to_f32_bits(sign: int, frac: Fraction) -> int:
    if frac == 0:
        return (sign << 31)
    exp_f, mant = _round_fraction_rne(frac, 23, -126, 127)
    return (sign << 31) | (exp_f << 23) | mant


def f32_binop(op: str, a_bits: int, b_bits: int) -> int:
    ka, sa, fa = f32_bits_to_exact(a_bits)
    kb, sb, fb = f32_bits_to_exact(b_bits)
    if ka == "nan" or kb == "nan":
        return F32_QNAN
    if op == "f_sub":
        sb ^= 1
        op = "f_add"
    if op == "f_add":
        if ka == "inf" or kb == "inf":
            if ka == "inf" and kb == "inf":
                return F32_QNAN if sa != sb else ((sa << 31) | (0xFF << 23))
            s = sa if ka == "inf" else sb
            return (s << 31) | (0xFF << 23)
        if ka == "zero" and kb == "zero":
            return ((sa & sb) << 31)
        va = -fa if sa else fa
        vb = -fb if sb else fb
        v = va + vb
        if v == 0:
            return 0
        return exact_to_f32_bits(1 if v < 0 else 0, abs(v))
    if op == "f_mul":
        s = sa ^ sb
        if (ka == "inf" and kb == "zero") or (kb == "inf" and ka == "zero"):
            return F32_QNAN
        if ka == "inf" or kb == "inf":
            return (s << 31) | (0xFF << 23)
        if ka == "zero" or kb == "zero":
            return s << 31
        return exact_to_f32_bits(s, fa * fb)
    raise ValueError(f"unknown f32 op: {op}")


def f64_binop(op: str, a_bits: int, b_bits: int) -> int:
    a = struct.unpack("<d", struct.pack("<Q", a_bits & 0xFFFFFFFFFFFFFFFF))[0]
    b = struct.unpack("<d", struct.pack("<Q", b_bits & 0xFFFFFFFFFFFFFFFF))[0]
    if op == "f_add":
        r = a + b
    elif op == "f_sub":
        r = a - b
    elif op == "f_mul":
        r = a * b
    else:
        raise ValueError(f"unknown f64 op: {op}")
    if math.isnan(r):
        return F64_QNAN
    return struct.unpack("<Q", struct.pack("<d", r))[0]


def dec_mul_attos(a: int, b: int) -> int:
    neg = (a < 0) != (b < 0)
    mag = (abs(a) * abs(b)) // DEC_SCALE
    return -mag if neg else mag


# ---------------------------------------------------------------------------
# SIMD lane helpers (U8x16 and I16x8)
# ---------------------------------------------------------------------------

SIMD_SPEC: dict[str, tuple[int, int, bool]] = {
    "U8x16": (16, 8, False),
    "I16x8": (8, 16, True),
}


def simd_unpack(kind: str, bits: int) -> list[int]:
    lanes, width, signed = SIMD_SPEC[kind]
    mask = (1 << width) - 1
    half = 1 << (width - 1)
    full = 1 << width
    out = []
    for i in range(lanes):
        v = (bits >> (i * width)) & mask
        if signed and v >= half:
            v -= full
        out.append(v)
    return out


def simd_pack(kind: str, vals: list[int]) -> int:
    lanes, width, _ = SIMD_SPEC[kind]
    mask = (1 << width) - 1
    bits = 0
    for i in range(lanes):
        bits |= (vals[i] & mask) << (i * width)
    return bits


def simd_wrap_lane(kind: str, v: int) -> int:
    _, width, signed = SIMD_SPEC[kind]
    mask = (1 << width) - 1
    u = v & mask
    if signed and (u & (1 << (width - 1))):
        return u - (1 << width)
    return u


def simd_binop(op: str, kind: str, a_bits: int, b_bits: int) -> int:
    if op == "simd_xor":
        return (a_bits ^ b_bits) & U128_MAX
    if op == "simd_and":
        return (a_bits & b_bits) & U128_MAX
    if op == "simd_or":
        return (a_bits | b_bits) & U128_MAX
    la = simd_unpack(kind, a_bits)
    lb = simd_unpack(kind, b_bits)
    if op == "simd_add_wrap":
        res = [simd_wrap_lane(kind, x + y) for x, y in zip(la, lb)]
    elif op == "simd_sub_wrap":
        res = [simd_wrap_lane(kind, x - y) for x, y in zip(la, lb)]
    elif op == "simd_min":
        res = [min(x, y) for x, y in zip(la, lb)]
    elif op == "simd_max":
        res = [max(x, y) for x, y in zip(la, lb)]
    else:
        raise ValueError(f"unknown simd op: {op}")
    return simd_pack(kind, res)


# ---------------------------------------------------------------------------
# Runtime values
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class UnitVal:
    pass


UNIT = UnitVal()


@dataclass(frozen=True)
class F32Val:
    bits: int


@dataclass(frozen=True)
class F64Val:
    bits: int


@dataclass(frozen=True)
class DecVal:
    attos: int


@dataclass(frozen=True)
class SimdVal:
    kind: str
    bits: int


@dataclass(frozen=True)
class BoxVal:
    inner: Any


@dataclass(frozen=True)
class TupleVal:
    elems: tuple[Any, ...]


@dataclass(frozen=True)
class RecVal:
    fields: tuple[tuple[str, Any], ...]

    def get(self, name: str) -> Any:
        for k, v in self.fields:
            if k == name:
                return v
        raise KeyError(f"missing field {name} in {self}")

    def updated(self, updates: dict[str, Any]) -> RecVal:
        return RecVal(tuple((k, updates.get(k, v)) for k, v in self.fields))

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, RecVal):
            return False
        return dict(self.fields) == dict(other.fields)


@dataclass(frozen=True)
class TagVal:
    tag: str
    args: tuple[Any, ...] = ()


@dataclass
class ClosureVal:
    params: tuple[str, ...]
    body: Block
    env: dict[str, Any]


# ---------------------------------------------------------------------------
# Type AST
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ScalarTy:
    name: str  # Unit, Bool, U8, U16, U32, U64, I64, U128, I128, F32, F64, Dec, U8x16, I16x8, Str


@dataclass(frozen=True)
class NamedTy:
    name: str  # Refers to Helper.<name>


@dataclass(frozen=True)
class ListTy:
    elem: Ty


@dataclass(frozen=True)
class BoxTy:
    elem: Ty


@dataclass(frozen=True)
class TupleTy:
    elems: tuple[Ty, ...]


@dataclass(frozen=True)
class RecordTy:
    fields: tuple[tuple[str, Ty], ...]


@dataclass(frozen=True)
class FnTy:
    params: tuple[Ty, ...]
    ret: Ty


@dataclass(frozen=True)
class PolyTy:
    name: str  # Type variable e.g. "a", "b"


Ty = ScalarTy | NamedTy | ListTy | BoxTy | TupleTy | RecordTy | FnTy | PolyTy


# Named type declarations in Helper.roc
@dataclass(frozen=True)
class AliasRecDecl:
    name: str
    fields: tuple[tuple[str, Ty], ...]


@dataclass(frozen=True)
class NomRecDecl:
    name: str
    fields: tuple[tuple[str, Ty], ...]


@dataclass(frozen=True)
class NomWrapDecl:
    """Single-tag nominal wrapper: `Name := [Tag(T1, ...)]`."""
    name: str
    tag: str
    payload: tuple[Ty, ...]


@dataclass(frozen=True)
class TagVariant:
    tag: str
    payload: tuple[Ty, ...] = ()


@dataclass(frozen=True)
class AliasTagDecl:
    name: str
    variants: tuple[TagVariant, ...]


@dataclass(frozen=True)
class AliasTryDecl:
    """`Name : Try([OkVariants...], [ErrVariants...])`."""
    name: str
    ok_variants: tuple[TagVariant, ...]
    err_variants: tuple[TagVariant, ...]


TypeDecl = AliasRecDecl | NomRecDecl | NomWrapDecl | AliasTagDecl | AliasTryDecl


# ---------------------------------------------------------------------------
# Pattern, Expression, Statement, Function, and Program AST
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PatWild:
    pass


@dataclass(frozen=True)
class PatVar:
    name: str


@dataclass(frozen=True)
class PatUnit:
    pass


@dataclass(frozen=True)
class PatRec:
    fields: tuple[tuple[str, Pat], ...]
    has_rest: bool = False


@dataclass(frozen=True)
class PatTag:
    tag: str
    args: tuple[Pat, ...] = ()
    nom_prefix: str | None = None


Pat = PatWild | PatVar | PatUnit | PatRec | PatTag


@dataclass(frozen=True)
class StrPat:
    """Alternating literals and capture variable names: lits[0] ${vars[0]} lits[1] ... lits[k]."""
    lits: tuple[str, ...]
    vars: tuple[str, ...]


@dataclass(frozen=True)
class StrPatArm:
    pat: StrPat
    guard: Expr | None
    body: Block


@dataclass(frozen=True)
class StrPatStmtArm:
    pat: StrPat
    guard: Expr | None
    stmts: tuple[Stmt, ...]


@dataclass(frozen=True)
class TagArm:
    pat: Pat
    body: Block


@dataclass(frozen=True)
class Lit:
    ty: str  # ScalarTy name
    val: Any  # Python primitive / F32Val / F64Val / DecVal / SimdVal / UnitVal


@dataclass(frozen=True)
class Var:
    name: str
    is_mut: bool = False


@dataclass(frozen=True)
class BinOp:
    op: str
    ty: str
    lhs: Expr
    rhs: Expr


@dataclass(frozen=True)
class UnOp:
    op: str
    ty: str
    arg: Expr


@dataclass(frozen=True)
class SimdLaneOp:
    op: str  # "splat" | "get_lane" | "with_lane"
    kind: str  # "U8x16" | "I16x8"
    vec: Expr | None
    lane: int
    val: Expr | None


@dataclass(frozen=True)
class RecLit:
    fields: tuple[tuple[str, Expr], ...]
    nom_type: str | None = None  # e.g. "Helper.WideRec"


@dataclass(frozen=True)
class RecUpdate:
    base: Expr
    updates: tuple[tuple[str, Expr], ...]


@dataclass(frozen=True)
class FieldAccess:
    base: Expr
    field: str


@dataclass(frozen=True)
class TupleLit:
    elems: tuple[Expr, ...]


@dataclass(frozen=True)
class TupleAccess:
    base: Expr
    idx: int


@dataclass(frozen=True)
class ListLit:
    elem_ty: Ty
    elems: tuple[Expr, ...]


@dataclass(frozen=True)
class ListAppend:
    lst: Expr
    item: Expr


@dataclass(frozen=True)
class ListDropLast:
    lst: Expr
    n: Expr


@dataclass(frozen=True)
class BoxNew:
    inner: Expr


@dataclass(frozen=True)
class BoxUnbox:
    boxed: Expr


@dataclass(frozen=True)
class TagLit:
    tag: str
    args: tuple[Expr, ...] = ()
    nom_prefix: str | None = None  # e.g. "Helper.WrapBig"


@dataclass(frozen=True)
class Call:
    module: str | None  # "Helper" or None (local)
    fn_name: str
    args: tuple[Expr, ...]


@dataclass(frozen=True)
class CallClosure:
    fn_expr: Expr
    args: tuple[Expr, ...]


@dataclass(frozen=True)
class Lambda:
    params: tuple[tuple[str, Ty], ...]
    ret_ty: Ty
    body: Block


@dataclass(frozen=True)
class IfExpr:
    cond: Expr
    then_blk: Block
    else_blk: Block


@dataclass(frozen=True)
class MatchInt:
    scrut: Expr
    int_ty: str
    arms: tuple[tuple[int, Block], ...]
    default: Block


@dataclass(frozen=True)
class MatchTag:
    scrut: Expr
    arms: tuple[TagArm, ...]
    default: Block | None = None


@dataclass(frozen=True)
class MatchStr:
    scrut: Expr
    arms: tuple[StrPatArm, ...]
    default: Block


@dataclass(frozen=True)
class BlockExpr:
    block: Block


@dataclass(frozen=True)
class StrInterp:
    parts: tuple[str | Expr, ...]


@dataclass(frozen=True)
class StrDropPrefix:
    s: Expr
    prefix: str


Expr = (
    Lit | Var | BinOp | UnOp | SimdLaneOp | RecLit | RecUpdate | FieldAccess
    | TupleLit | TupleAccess | ListLit | ListAppend | ListDropLast
    | BoxNew | BoxUnbox | TagLit | Call | CallClosure | Lambda
    | IfExpr | MatchInt | MatchTag | MatchStr | BlockExpr | StrInterp
    | StrDropPrefix
)


@dataclass(frozen=True)
class Let:
    name: str
    ty: Ty | None
    expr: Expr


@dataclass(frozen=True)
class LetUnit:
    expr: Expr


@dataclass(frozen=True)
class VarDecl:
    name: str
    ty: Ty | None
    expr: Expr


@dataclass(frozen=True)
class VarAssign:
    name: str
    expr: Expr


@dataclass(frozen=True)
class WhileLoop:
    cond: Expr
    body: tuple[Stmt, ...]


@dataclass(frozen=True)
class ForLoop:
    item_var: str
    list_expr: Expr
    body: tuple[Stmt, ...]


@dataclass(frozen=True)
class IfStmt:
    cond: Expr
    then_stmts: tuple[Stmt, ...]
    else_stmts: tuple[Stmt, ...]


@dataclass(frozen=True)
class MatchStrStmt:
    scrut: Expr
    arms: tuple[StrPatStmtArm, ...]
    default: tuple[Stmt, ...]


@dataclass(frozen=True)
class BreakStmt:
    pass


@dataclass(frozen=True)
class ReturnStmt:
    expr: Expr


Stmt = (
    Let | LetUnit | VarDecl | VarAssign | WhileLoop | ForLoop
    | IfStmt | MatchStrStmt | BreakStmt | ReturnStmt
)


@dataclass(frozen=True)
class Block:
    stmts: tuple[Stmt, ...]
    tail: Expr


@dataclass(frozen=True)
class FuncDef:
    name: str
    params: tuple[tuple[str, Ty], ...]
    ret_ty: Ty
    body: Block
    category: str = ""


@dataclass(frozen=True)
class CaseDef:
    name: str
    body: Block
    category: str = ""


@dataclass(frozen=True)
class Program:
    seed: int
    types: tuple[TypeDecl, ...]
    helper_funcs: tuple[FuncDef, ...]
    cases: tuple[CaseDef, ...]


# ---------------------------------------------------------------------------
# Pattern matching helpers
# ---------------------------------------------------------------------------

def match_str_pat(s: str, pat: StrPat) -> dict[str, str] | None:
    """Exact Roc non-backtracking left-to-right string pattern match."""
    lits = pat.lits
    pvars = pat.vars
    assert len(lits) == len(pvars) + 1
    first = lits[0]
    if first:
        if not s.startswith(first):
            return None
        pos = len(first)
    else:
        pos = 0
    bindings: dict[str, str] = {}
    n = len(pvars)
    for i in range(n):
        vname = pvars[i]
        nxt = lits[i + 1]
        if i == n - 1 and nxt == "":
            bindings[vname] = s[pos:]
            pos = len(s)
        else:
            idx = s.find(nxt, pos)
            if idx == -1:
                return None
            bindings[vname] = s[pos:idx]
            pos = idx + len(nxt)
    if pos != len(s):
        return None
    return bindings


def match_pat(val: Any, pat: Pat, out: dict[str, Any]) -> bool:
    if isinstance(pat, PatWild):
        return True
    if isinstance(pat, PatUnit):
        return isinstance(val, UnitVal)
    if isinstance(pat, PatVar):
        out[pat.name] = val
        return True
    if isinstance(pat, PatRec):
        if not isinstance(val, RecVal):
            return False
        for fname, fpat in pat.fields:
            if not match_pat(val.get(fname), fpat, out):
                return False
        return True
    if isinstance(pat, PatTag):
        if not isinstance(val, TagVal) or val.tag != pat.tag or len(val.args) != len(pat.args):
            return False
        for av, ap in zip(val.args, pat.args):
            if not match_pat(av, ap, out):
                return False
        return True
    raise TypeError(f"unknown pattern: {pat!r}")


# ---------------------------------------------------------------------------
# Pure-Python reference evaluator
# ---------------------------------------------------------------------------

class _BreakSignal(Exception):
    pass


class _ReturnSignal(Exception):
    def __init__(self, value: Any):
        self.value = value


MAX_STEPS = 200_000


class Evaluator:
    def __init__(self, prog: Program):
        self.prog = prog
        self.helpers: dict[str, FuncDef] = {f.name: f for f in prog.helper_funcs}
        self.cases: dict[str, CaseDef] = {c.name: c for c in prog.cases}
        self.steps = 0

    def _tick(self) -> None:
        self.steps += 1
        if self.steps > MAX_STEPS:
            raise RuntimeError("ref_eval exceeded MAX_STEPS (possible infinite loop)")

    def eval_program(self, seed_val: int = 0) -> str:
        lines: list[str] = []
        for c in self.prog.cases:
            res = self.call_case(c, seed_val)
            if not isinstance(res, str):
                raise TypeError(f"case {c.name} returned {type(res)}, expected str")
            lines.append(res)
        return "\n".join(lines)

    def call_case(self, case: CaseDef, seed_val: int) -> str:
        env: dict[str, Any] = {"seed": wrap_int("U64", seed_val)}
        try:
            return self.eval_block(case.body, env)
        except _ReturnSignal as ret:
            return ret.value

    def call_func(self, fn: FuncDef, arg_vals: list[Any]) -> Any:
        if len(arg_vals) != len(fn.params):
            raise RuntimeError(f"arity mismatch calling {fn.name}: got {len(arg_vals)}, want {len(fn.params)}")
        env: dict[str, Any] = {}
        for (pname, _), v in zip(fn.params, arg_vals):
            env[pname] = v
        try:
            return self.eval_block(fn.body, env)
        except _ReturnSignal as ret:
            return ret.value

    def eval_block(self, blk: Block, outer_env: dict[str, Any]) -> Any:
        env = dict(outer_env)
        self.exec_stmts(blk.stmts, env, outer_env)
        return self.eval_expr(blk.tail, env)

    def exec_stmts(self, stmts: tuple[Stmt, ...], env: dict[str, Any], mut_owner: dict[str, Any] | None = None) -> None:
        for st in stmts:
            self._tick()
            if isinstance(st, Let):
                env[st.name] = self.eval_expr(st.expr, env)
            elif isinstance(st, LetUnit):
                v = self.eval_expr(st.expr, env)
                if not isinstance(v, UnitVal):
                    raise TypeError(f"LetUnit expected UnitVal, got {v!r}")
            elif isinstance(st, VarDecl):
                env[f"${st.name}"] = self.eval_expr(st.expr, env)
            elif isinstance(st, VarAssign):
                key = f"${st.name}"
                val = self.eval_expr(st.expr, env)
                if key not in env:
                    raise KeyError(f"assign to undeclared var {key}")
                env[key] = val
                if mut_owner is not None and key in mut_owner:
                    mut_owner[key] = val
            elif isinstance(st, WhileLoop):
                guard = 0
                while True:
                    guard += 1
                    if guard > 10_000:
                        raise RuntimeError("while loop exceeded 10000 iterations")
                    cond = self.eval_expr(st.cond, env)
                    if not isinstance(cond, bool):
                        raise TypeError(f"while cond must be bool, got {cond!r}")
                    if not cond:
                        break
                    loop_env = dict(env)
                    try:
                        self.exec_stmts(st.body, loop_env, env)
                    except _BreakSignal:
                        # Sync any $var mutations before breaking
                        for k in list(env):
                            if k.startswith("$") and k in loop_env:
                                env[k] = loop_env[k]
                                if mut_owner is not None and k in mut_owner:
                                    mut_owner[k] = loop_env[k]
                        break
                    for k in list(env):
                        if k.startswith("$") and k in loop_env:
                            env[k] = loop_env[k]
                            if mut_owner is not None and k in mut_owner:
                                mut_owner[k] = loop_env[k]
            elif isinstance(st, ForLoop):
                seq = self.eval_expr(st.list_expr, env)
                if not isinstance(seq, tuple):
                    raise TypeError(f"for loop expected tuple/List, got {seq!r}")
                for item in seq:
                    loop_env = dict(env)
                    loop_env[st.item_var] = item
                    try:
                        self.exec_stmts(st.body, loop_env, env)
                    except _BreakSignal:
                        for k in list(env):
                            if k.startswith("$") and k in loop_env:
                                env[k] = loop_env[k]
                                if mut_owner is not None and k in mut_owner:
                                    mut_owner[k] = loop_env[k]
                        break
                    for k in list(env):
                        if k.startswith("$") and k in loop_env:
                            env[k] = loop_env[k]
                            if mut_owner is not None and k in mut_owner:
                                mut_owner[k] = loop_env[k]
            elif isinstance(st, IfStmt):
                cond = self.eval_expr(st.cond, env)
                branch = st.then_stmts if cond else st.else_stmts
                branch_env = dict(env)
                try:
                    self.exec_stmts(branch, branch_env, env)
                finally:
                    for k in list(env):
                        if k.startswith("$") and k in branch_env:
                            env[k] = branch_env[k]
                            if mut_owner is not None and k in mut_owner:
                                mut_owner[k] = branch_env[k]
            elif isinstance(st, MatchStrStmt):
                sv = self.eval_expr(st.scrut, env)
                if not isinstance(sv, str):
                    raise TypeError(f"MatchStrStmt expected str, got {sv!r}")
                matched = False
                for arm in st.arms:
                    binds = match_str_pat(sv, arm.pat)
                    if binds is None:
                        continue
                    arm_env = dict(env)
                    arm_env.update(binds)
                    if arm.guard is not None and not self.eval_expr(arm.guard, arm_env):
                        continue
                    try:
                        self.exec_stmts(arm.stmts, arm_env, env)
                    finally:
                        for k in list(env):
                            if k.startswith("$") and k in arm_env:
                                env[k] = arm_env[k]
                                if mut_owner is not None and k in mut_owner:
                                    mut_owner[k] = arm_env[k]
                    matched = True
                    break
                if not matched:
                    def_env = dict(env)
                    try:
                        self.exec_stmts(st.default, def_env, env)
                    finally:
                        for k in list(env):
                            if k.startswith("$") and k in def_env:
                                env[k] = def_env[k]
                                if mut_owner is not None and k in mut_owner:
                                    mut_owner[k] = def_env[k]
            elif isinstance(st, BreakStmt):
                raise _BreakSignal()
            elif isinstance(st, ReturnStmt):
                raise _ReturnSignal(self.eval_expr(st.expr, env))
            else:
                raise TypeError(f"unknown stmt: {st!r}")

    def eval_expr(self, expr: Expr, env: dict[str, Any]) -> Any:
        self._tick()
        if isinstance(expr, Lit):
            return expr.val
        if isinstance(expr, Var):
            key = f"${expr.name}" if expr.is_mut else expr.name
            return env[key]
        if isinstance(expr, BinOp):
            op = expr.op
            if op == "bool_and":
                lv = self.eval_expr(expr.lhs, env)
                return False if not lv else bool(self.eval_expr(expr.rhs, env))
            if op == "bool_or":
                lv = self.eval_expr(expr.lhs, env)
                return True if lv else bool(self.eval_expr(expr.rhs, env))
            lv = self.eval_expr(expr.lhs, env)
            rv = self.eval_expr(expr.rhs, env)
            if op == "add_wrap":
                return wrap_int(expr.ty, lv + rv)
            if op == "sub_wrap":
                return wrap_int(expr.ty, lv - rv)
            if op == "mul_wrap":
                return wrap_int(expr.ty, lv * rv)
            if op == "bit_xor":
                return wrap_int(expr.ty, lv ^ rv)
            if op == "bit_and":
                return wrap_int(expr.ty, lv & rv)
            if op == "bit_or":
                return wrap_int(expr.ty, lv | rv)
            if op in ("f_add", "f_sub", "f_mul"):
                if expr.ty == "F32":
                    return F32Val(f32_binop(op, lv.bits, rv.bits))
                return F64Val(f64_binop(op, lv.bits, rv.bits))
            if op == "dec_add":
                return DecVal(lv.attos + rv.attos)
            if op == "dec_sub":
                return DecVal(lv.attos - rv.attos)
            if op == "dec_mul":
                return DecVal(dec_mul_attos(lv.attos, rv.attos))
            if op.startswith("simd_"):
                return SimdVal(expr.ty, simd_binop(op, expr.ty, lv.bits, rv.bits))
            if op == "eq":
                return lv == rv
            if op == "neq":
                return lv != rv
            if op == "lt":
                return lv < rv
            if op == "gt":
                return lv > rv
            if op == "lte":
                return lv <= rv
            if op == "gte":
                return lv >= rv
            if op == "str_concat":
                return lv + rv
            raise ValueError(f"unknown BinOp: {op}")
        if isinstance(expr, UnOp):
            av = self.eval_expr(expr.arg, env)
            op = expr.op
            if op == "bool_not":
                return not av
            if op == "to_u8_wrap":
                return wrap_int("U8", av)
            if op == "to_u16_wrap":
                return wrap_int("U16", av)
            if op == "to_u32_wrap":
                return wrap_int("U32", av)
            if op == "to_u64_wrap":
                return wrap_int("U64", av)
            if op == "to_i64_wrap":
                return wrap_int("I64", av)
            if op == "to_u128":
                return wrap_int("U128", av)
            if op == "to_i128":
                return wrap_int("I128", av)
            if op == "f32_to_bits":
                return wrap_int("U32", av.bits)
            if op == "f64_to_bits":
                return wrap_int("U64", av.bits)
            if op == "f32_from_bits":
                return F32Val(av & 0xFFFFFFFF)
            if op == "f64_from_bits":
                return F64Val(av & 0xFFFFFFFFFFFFFFFF)
            if op == "dec_to_attos":
                return av.attos
            if op == "dec_from_attos":
                return DecVal(av)
            if op == "simd_to_u128_bits":
                return av.bits
            if op == "simd_from_u128_bits":
                return SimdVal(expr.ty, av & U128_MAX)
            if op == "str_len":
                return len(av.encode("utf-8"))
            if op == "list_len":
                return len(av)
            if op == "to_str":
                return str(av)
            if op == "bool_str":
                return "True" if av else "False"
            raise ValueError(f"unknown UnOp: {op}")
        if isinstance(expr, SimdLaneOp):
            if expr.op == "splat":
                v = self.eval_expr(expr.val, env)  # type: ignore[arg-type]
                lanes = SIMD_SPEC[expr.kind][0]
                return SimdVal(expr.kind, simd_pack(expr.kind, [simd_wrap_lane(expr.kind, v)] * lanes))
            vec = self.eval_expr(expr.vec, env)  # type: ignore[arg-type]
            arr = simd_unpack(expr.kind, vec.bits)
            if expr.op == "get_lane":
                return arr[expr.lane]
            if expr.op == "with_lane":
                nv = self.eval_expr(expr.val, env)  # type: ignore[arg-type]
                arr[expr.lane] = simd_wrap_lane(expr.kind, nv)
                return SimdVal(expr.kind, simd_pack(expr.kind, arr))
            raise ValueError(f"unknown SimdLaneOp: {expr.op}")
        if isinstance(expr, RecLit):
            return RecVal(tuple((k, self.eval_expr(e, env)) for k, e in expr.fields))
        if isinstance(expr, RecUpdate):
            base = self.eval_expr(expr.base, env)
            upd = {k: self.eval_expr(e, env) for k, e in expr.updates}
            return base.updated(upd)
        if isinstance(expr, FieldAccess):
            return self.eval_expr(expr.base, env).get(expr.field)
        if isinstance(expr, TupleLit):
            return TupleVal(tuple(self.eval_expr(e, env) for e in expr.elems))
        if isinstance(expr, TupleAccess):
            return self.eval_expr(expr.base, env).elems[expr.idx]
        if isinstance(expr, ListLit):
            return tuple(self.eval_expr(e, env) for e in expr.elems)
        if isinstance(expr, ListAppend):
            lst = self.eval_expr(expr.lst, env)
            item = self.eval_expr(expr.item, env)
            return lst + (item,)
        if isinstance(expr, ListDropLast):
            lst = self.eval_expr(expr.lst, env)
            n = self.eval_expr(expr.n, env)
            if n <= 0:
                return lst
            if n >= len(lst):
                return ()
            return lst[:-n]
        if isinstance(expr, BoxNew):
            return BoxVal(self.eval_expr(expr.inner, env))
        if isinstance(expr, BoxUnbox):
            return self.eval_expr(expr.boxed, env).inner
        if isinstance(expr, TagLit):
            return TagVal(expr.tag, tuple(self.eval_expr(a, env) for a in expr.args))
        if isinstance(expr, Call):
            arg_vals = [self.eval_expr(a, env) for a in expr.args]
            if expr.module == "Helper":
                return self.call_func(self.helpers[expr.fn_name], arg_vals)
            raise ValueError(f"unknown call target: {expr.module}.{expr.fn_name}")
        if isinstance(expr, CallClosure):
            clos = self.eval_expr(expr.fn_expr, env)
            if not isinstance(clos, ClosureVal):
                raise TypeError(f"expected ClosureVal, got {clos!r}")
            arg_vals = [self.eval_expr(a, env) for a in expr.args]
            cenv = dict(clos.env)
            for p, v in zip(clos.params, arg_vals):
                cenv[p] = v
            try:
                return self.eval_block(clos.body, cenv)
            except _ReturnSignal as ret:
                return ret.value
        if isinstance(expr, Lambda):
            # Snapshot environment (including current values of any $var locals!)
            snap = dict(env)
            return ClosureVal(tuple(p for p, _ in expr.params), expr.body, snap)
        if isinstance(expr, IfExpr):
            cond = self.eval_expr(expr.cond, env)
            return self.eval_block(expr.then_blk if cond else expr.else_blk, env)
        if isinstance(expr, MatchInt):
            sv = self.eval_expr(expr.scrut, env)
            for k, blk in expr.arms:
                if sv == k:
                    return self.eval_block(blk, env)
            return self.eval_block(expr.default, env)
        if isinstance(expr, MatchTag):
            sv = self.eval_expr(expr.scrut, env)
            for arm in expr.arms:
                binds: dict[str, Any] = {}
                if match_pat(sv, arm.pat, binds):
                    aenv = dict(env)
                    aenv.update(binds)
                    return self.eval_block(arm.body, aenv)
            if expr.default is not None:
                return self.eval_block(expr.default, env)
            raise RuntimeError(f"non-exhaustive MatchTag on {sv!r}")
        if isinstance(expr, MatchStr):
            sv = self.eval_expr(expr.scrut, env)
            for arm in expr.arms:
                binds = match_str_pat(sv, arm.pat)
                if binds is None:
                    continue
                aenv = dict(env)
                aenv.update(binds)
                if arm.guard is not None and not self.eval_expr(arm.guard, aenv):
                    continue
                return self.eval_block(arm.body, aenv)
            return self.eval_block(expr.default, env)
        if isinstance(expr, BlockExpr):
            return self.eval_block(expr.block, env)
        if isinstance(expr, StrInterp):
            out = []
            for p in expr.parts:
                if isinstance(p, str):
                    out.append(p)
                else:
                    v = self.eval_expr(p, env)
                    if not isinstance(v, str):
                        raise TypeError(f"StrInterp part must be str, got {v!r}")
                    out.append(v)
            return "".join(out)
        if isinstance(expr, StrDropPrefix):
            sv = self.eval_expr(expr.s, env)
            if sv.startswith(expr.prefix):
                return sv[len(expr.prefix):]
            return sv
        raise TypeError(f"unknown Expr: {expr!r}")


def eval_program(prog: Program, seed_val: int = 0) -> str:
    return Evaluator(prog).eval_program(seed_val)
