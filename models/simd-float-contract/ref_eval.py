"""Pure Python mathematical reference oracle and IR dataclasses for simd-float-contract.

Covers four contracts:
  1. Fixed-width 128-bit integer SIMD vectors (`U8x16`, `I8x16`, `U16x8`, `I16x8`,
     `U32x4`, `I32x4`, `U64x2`, `I64x2`) with lane-exact evaluation.
  2. IEEE-754 binary32 (`F32`) and binary64 (`F64`) arithmetic, rounding, subnormals,
     signed zero, canonical NaN bit patterns (`to_bits`/`from_bits`), comparisons,
     `is_approx_eq`, conversions, and string parsing/round-trips.
  3. 128-bit integers (`U128`, `I128`) with exact two's complement wrapping,
     saturation, checked/try/overflows, division/floor/ceil/rem/mod, shifts mod 128,
     bit counts, byte loads, conversions, and exact single-rounding int->float.
  4. ABI / alignment / spilling / Boxy dynamic dispatch stress: loops, folds, maps,
     polymorphic higher-order closures, records, tag unions, and `Box(...)` carrying
     16-byte SIMD vectors, 128-bit integers, and floats.

No hardcoded paths and no external dependencies (Python 3.10+ stdlib only).
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import math
import re
import struct
from typing import Any

# --------------------------------------------------------------------------------------------- Integer & bit constants

MASK8 = (1 << 8) - 1
MASK16 = (1 << 16) - 1
MASK32 = (1 << 32) - 1
MASK64 = (1 << 64) - 1
MASK128 = (1 << 128) - 1

U128_MAX = MASK128
I128_MIN = -(1 << 127)
I128_MAX = (1 << 127) - 1

F32_CANON_NAN_BITS = 2143289344  # 0x7fc00000
F32_POS_INF_BITS = 2139095040    # 0x7f800000
F32_NEG_INF_BITS = 4286578688    # 0xff800000
F32_POS_ZERO_BITS = 0
F32_NEG_ZERO_BITS = 0x80000000

F64_CANON_NAN_BITS = 9221120237041090560  # 0x7ff8000000000000
F64_POS_INF_BITS = 9218868437227405312    # 0x7ff0000000000000
F64_NEG_INF_BITS = 18442240474082181120   # 0xfff0000000000000
F64_POS_ZERO_BITS = 0
F64_NEG_ZERO_BITS = 0x8000000000000000

F32_MAX_AS_F64 = struct.unpack("<f", struct.pack("<I", 0x7F7FFFFF))[0]

INT_SPECS: dict[str, tuple[int, bool]] = {
    "U8": (8, False),
    "I8": (8, True),
    "U16": (16, False),
    "I16": (16, True),
    "U32": (32, False),
    "I32": (32, True),
    "U64": (64, False),
    "I64": (64, True),
    "U128": (128, False),
    "I128": (128, True),
}

# kind -> (lane_bits, lane_count, signed, elem_type)
SIMD_SPECS: dict[str, tuple[int, int, bool, str]] = {
    "U8x16": (8, 16, False, "U8"),
    "I8x16": (8, 16, True, "I8"),
    "U16x8": (16, 8, False, "U16"),
    "I16x8": (16, 8, True, "I16"),
    "U32x4": (32, 4, False, "U32"),
    "I32x4": (32, 4, True, "I32"),
    "U64x2": (64, 2, False, "U64"),
    "I64x2": (64, 2, True, "I64"),
}
SIMD_KINDS = tuple(SIMD_SPECS.keys())


def int_bounds(bits: int, signed: bool) -> tuple[int, int]:
    if signed:
        return (-(1 << (bits - 1)), (1 << (bits - 1)) - 1)
    return (0, (1 << bits) - 1)


def wrap_int(val: int, bits: int, signed: bool) -> int:
    mask = (1 << bits) - 1
    u = val & mask
    if signed and (u & (1 << (bits - 1))):
        return u - (1 << bits)
    return u


def clamp_int(val: int, bits: int, signed: bool) -> int:
    lo, hi = int_bounds(bits, signed)
    if val < lo:
        return lo
    if val > hi:
        return hi
    return val


def to_unsigned_bits(val: int, bits: int) -> int:
    return val & ((1 << bits) - 1)


def from_unsigned_bits(u: int, bits: int, signed: bool) -> int:
    u &= (1 << bits) - 1
    if signed and (u & (1 << (bits - 1))):
        return u - (1 << bits)
    return u


# --------------------------------------------------------------------------------------------- Exact IEEE-754 F32 / F64

def f32_is_nan_bits(bits: int) -> bool:
    bits &= MASK32
    return ((bits >> 23) & 0xFF) == 0xFF and (bits & 0x7FFFFF) != 0


def f64_is_nan_bits(bits: int) -> bool:
    bits &= MASK64
    return ((bits >> 52) & 0x7FF) == 0x7FF and (bits & 0xFFFFFFFFFFFFF) != 0


def f32_canon_bits(bits: int) -> int:
    bits &= MASK32
    return F32_CANON_NAN_BITS if f32_is_nan_bits(bits) else bits


def f64_canon_bits(bits: int) -> int:
    bits &= MASK64
    return F64_CANON_NAN_BITS if f64_is_nan_bits(bits) else bits


def f32_bits_to_float(bits: int) -> float:
    return struct.unpack("<f", struct.pack("<I", bits & MASK32))[0]


def f64_bits_to_float(bits: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", bits & MASK64))[0]


def float_to_f64_bits(x: float) -> int:
    raw = struct.unpack("<Q", struct.pack("<d", x))[0]
    return f64_canon_bits(raw)


def _float_to_exact_rational(bits: int, exp_bits: int, frac_bits: int) -> tuple[int, Fraction] | None:
    """Return (sign, non_negative_exact_Fraction) for finite IEEE-754 bits, or None if NaN/Inf."""
    total = 1 + exp_bits + frac_bits
    sign = (bits >> (total - 1)) & 1
    exp_mask = (1 << exp_bits) - 1
    frac_mask = (1 << frac_bits) - 1
    exp = (bits >> frac_bits) & exp_mask
    frac = bits & frac_mask
    if exp == exp_mask:
        return None
    bias = (1 << (exp_bits - 1)) - 1
    if exp == 0:
        if frac == 0:
            return (sign, Fraction(0))
        # Subnormal: frac * 2^(1 - bias - frac_bits)
        shift = 1 - bias - frac_bits
        return (sign, Fraction(frac, 1 << (-shift)))
    # Normal: ((1 << frac_bits) | frac) * 2^(exp - bias - frac_bits)
    sig = (1 << frac_bits) | frac
    shift = exp - bias - frac_bits
    if shift >= 0:
        return (sign, Fraction(sig << shift, 1))
    return (sign, Fraction(sig, 1 << (-shift)))


def _rational_to_ieee_bits(num: int, den: int, sign: int, exp_bits: int, frac_bits: int) -> int:
    """Round exact non-negative rational num/den with given sign bit to exact IEEE-754 binary32/64.

    Single round-to-nearest, ties-to-even; handles subnormals, normals, signed zero, and overflow to Inf.
    """
    assert num >= 0 and den > 0
    total = 1 + exp_bits + frac_bits
    sign_shift = total - 1
    exp_mask = (1 << exp_bits) - 1
    bias = (1 << (exp_bits - 1)) - 1

    if num == 0:
        return sign << sign_shift

    # Find floor(log2(num / den)): integer e such that 2^e <= num/den < 2^(e+1)
    e = num.bit_length() - den.bit_length()
    if e >= 0:
        if num < (den << e):
            e -= 1
    else:
        if (num << (-e)) < den:
            e -= 1

    min_normal_exp = 1 - bias
    max_normal_exp = exp_mask - 1 - bias

    if e < min_normal_exp:
        # Subnormal (or underflow to 0, or rounds up to smallest normal)
        # Value in units of 2^(min_normal_exp - frac_bits):
        # scaled = (num * 2^(frac_bits - min_normal_exp)) / den
        scale_shift = frac_bits - min_normal_exp
        scaled_num = num << scale_shift
        q, r = divmod(scaled_num, den)
        twice_r = r << 1
        if twice_r > den or (twice_r == den and (q & 1) == 1):
            q += 1
        if q == 0:
            return sign << sign_shift
        if q >= (1 << frac_bits):
            # Rounded up to smallest normal (exp = 1, frac = 0)
            return (sign << sign_shift) | (1 << frac_bits)
        return (sign << sign_shift) | q

    # Normal range: align so integer significand has (frac_bits + 1) bits
    # significand = (num / den) * 2^(frac_bits - e)
    shift = frac_bits - e
    if shift >= 0:
        scaled_num = num << shift
        scaled_den = den
    else:
        scaled_num = num
        scaled_den = den << (-shift)
    q, r = divmod(scaled_num, scaled_den)
    twice_r = r << 1
    if twice_r > scaled_den or (twice_r == scaled_den and (q & 1) == 1):
        q += 1
    if q >= (1 << (frac_bits + 1)):
        q >>= 1
        e += 1
    if e > max_normal_exp:
        # Overflow to signed infinity
        return (sign << sign_shift) | (exp_mask << frac_bits)
    biased_exp = e + bias
    frac = q & ((1 << frac_bits) - 1)
    return (sign << sign_shift) | (biased_exp << frac_bits) | frac


def int_to_f32_bits(n: int) -> int:
    sign = 1 if n < 0 else 0
    return _rational_to_ieee_bits(abs(n), 1, sign, 8, 23)


def int_to_f64_bits(n: int) -> int:
    sign = 1 if n < 0 else 0
    return _rational_to_ieee_bits(abs(n), 1, sign, 11, 52)


def f32_to_f64_bits(bits: int) -> int:
    bits &= MASK32
    if f32_is_nan_bits(bits):
        return F64_CANON_NAN_BITS
    x = f32_bits_to_float(bits)
    return float_to_f64_bits(x)


def f64_to_f32_wrap_bits(bits: int) -> int:
    bits &= MASK64
    if f64_is_nan_bits(bits):
        return F32_CANON_NAN_BITS
    sign = (bits >> 63) & 1
    exp = (bits >> 52) & 0x7FF
    if exp == 0x7FF:
        return F32_NEG_INF_BITS if sign else F32_POS_INF_BITS
    res = _float_to_exact_rational(bits, 11, 52)
    assert res is not None
    s, frac = res
    return _rational_to_ieee_bits(frac.numerator, frac.denominator, s, 8, 23)


def f64_to_f32_try_bits(bits: int) -> int | None:
    bits &= MASK64
    if f64_is_nan_bits(bits):
        return None
    x = f64_bits_to_float(bits)
    if not math.isfinite(x):
        return None
    if x > F32_MAX_AS_F64 or x < -F32_MAX_AS_F64:
        return None
    return f64_to_f32_wrap_bits(bits)


def f_is_inf(bits: int, width: int) -> int:
    """Return +1 for +Inf, -1 for -Inf, 0 otherwise."""
    if width == 32:
        bits &= MASK32
        if bits == F32_POS_INF_BITS:
            return 1
        if bits == F32_NEG_INF_BITS:
            return -1
        return 0
    bits &= MASK64
    if bits == F64_POS_INF_BITS:
        return 1
    if bits == F64_NEG_INF_BITS:
        return -1
    return 0


def f_is_nan(bits: int, width: int) -> bool:
    return f32_is_nan_bits(bits) if width == 32 else f64_is_nan_bits(bits)


def f_is_finite(bits: int, width: int) -> bool:
    return not f_is_nan(bits, width) and f_is_inf(bits, width) == 0


def f_is_zero(bits: int, width: int) -> bool:
    if width == 32:
        return (bits & 0x7FFFFFFF) == 0
    return (bits & 0x7FFFFFFFFFFFFFFF) == 0


def f_sign(bits: int, width: int) -> int:
    return (bits >> (width - 1)) & 1


def f_canon(bits: int, width: int) -> int:
    return f32_canon_bits(bits) if width == 32 else f64_canon_bits(bits)


def f_to_py(bits: int, width: int) -> float:
    return f32_bits_to_float(bits) if width == 32 else f64_bits_to_float(bits)


def f_pos_inf(width: int) -> int:
    return F32_POS_INF_BITS if width == 32 else F64_POS_INF_BITS


def f_neg_inf(width: int) -> int:
    return F32_NEG_INF_BITS if width == 32 else F64_NEG_INF_BITS


def f_canon_nan(width: int) -> int:
    return F32_CANON_NAN_BITS if width == 32 else F64_CANON_NAN_BITS


def f_zero(sign: int, width: int) -> int:
    return (sign << (width - 1))


def f_negate(bits: int, width: int) -> int:
    if f_is_nan(bits, width):
        return f_canon_nan(width)
    return bits ^ (1 << (width - 1))


def f_abs(bits: int, width: int) -> int:
    if f_is_nan(bits, width):
        return f_canon_nan(width)
    return bits & ((1 << (width - 1)) - 1)


def f_cmp_lt(a: int, b: int, width: int) -> bool:
    if f_is_nan(a, width) or f_is_nan(b, width):
        return False
    return f_to_py(a, width) < f_to_py(b, width)


def f_cmp_lte(a: int, b: int, width: int) -> bool:
    if f_is_nan(a, width) or f_is_nan(b, width):
        return False
    return f_to_py(a, width) <= f_to_py(b, width)


def f_cmp_gt(a: int, b: int, width: int) -> bool:
    if f_is_nan(a, width) or f_is_nan(b, width):
        return False
    return f_to_py(a, width) > f_to_py(b, width)


def f_cmp_gte(a: int, b: int, width: int) -> bool:
    if f_is_nan(a, width) or f_is_nan(b, width):
        return False
    return f_to_py(a, width) >= f_to_py(b, width)


def f_cmp_eq(a: int, b: int, width: int) -> bool:
    if f_is_nan(a, width) or f_is_nan(b, width):
        return False
    return f_to_py(a, width) == f_to_py(b, width)


def f_min(a: int, b: int, width: int) -> int:
    """Matches Builtin.roc: `if (a < b) a else b`."""
    return f_canon(a if f_cmp_lt(a, b, width) else b, width)


def f_max(a: int, b: int, width: int) -> int:
    """Matches Builtin.roc: `if (a > b) a else b`."""
    return f_canon(a if f_cmp_gt(a, b, width) else b, width)


def f_add(a: int, b: int, width: int) -> int:
    if width == 64:
        return float_to_f64_bits(f64_bits_to_float(a) + f64_bits_to_float(b))
    if f_is_nan(a, 32) or f_is_nan(b, 32):
        return F32_CANON_NAN_BITS
    ia, ib = f_is_inf(a, 32), f_is_inf(b, 32)
    if ia != 0 or ib != 0:
        if ia != 0 and ib != 0 and ia != ib:
            return F32_CANON_NAN_BITS
        s = ia if ia != 0 else ib
        return F32_POS_INF_BITS if s > 0 else F32_NEG_INF_BITS
    ra = _float_to_exact_rational(a, 8, 23)
    rb = _float_to_exact_rational(b, 8, 23)
    assert ra is not None and rb is not None
    sa, fa = ra
    sb, fb = rb
    va = -fa if sa else fa
    vb = -fb if sb else fb
    tot = va + vb
    if tot == 0:
        # IEEE-754 round-to-nearest: (-0) + (-0) = -0; all other exact zeros -> +0
        sign = 1 if (fa == 0 and fb == 0 and sa == 1 and sb == 1) else 0
        return f_zero(sign, 32)
    sign = 1 if tot < 0 else 0
    mag = -tot if tot < 0 else tot
    return _rational_to_ieee_bits(mag.numerator, mag.denominator, sign, 8, 23)


def f_sub(a: int, b: int, width: int) -> int:
    if width == 64:
        return float_to_f64_bits(f64_bits_to_float(a) - f64_bits_to_float(b))
    return f_add(a, f_negate(b, 32), 32)


def f_mul(a: int, b: int, width: int) -> int:
    if width == 64:
        return float_to_f64_bits(f64_bits_to_float(a) * f64_bits_to_float(b))
    if f_is_nan(a, 32) or f_is_nan(b, 32):
        return F32_CANON_NAN_BITS
    sign = f_sign(a, 32) ^ f_sign(b, 32)
    ia, ib = f_is_inf(a, 32), f_is_inf(b, 32)
    if ia != 0 or ib != 0:
        if f_is_zero(a, 32) or f_is_zero(b, 32):
            return F32_CANON_NAN_BITS
        return F32_NEG_INF_BITS if sign else F32_POS_INF_BITS
    ra = _float_to_exact_rational(a, 8, 23)
    rb = _float_to_exact_rational(b, 8, 23)
    assert ra is not None and rb is not None
    prod = ra[1] * rb[1]
    return _rational_to_ieee_bits(prod.numerator, prod.denominator, sign, 8, 23)


def f_div(a: int, b: int, width: int) -> int:
    if width == 64:
        fa = f64_bits_to_float(a)
        fb = f64_bits_to_float(b)
        if f_is_nan(a, 64) or f_is_nan(b, 64):
            return F64_CANON_NAN_BITS
        sign = f_sign(a, 64) ^ f_sign(b, 64)
        if fb == 0.0:
            if fa == 0.0:
                return F64_CANON_NAN_BITS
            return F64_NEG_INF_BITS if sign else F64_POS_INF_BITS
        return float_to_f64_bits(fa / fb)
    if f_is_nan(a, 32) or f_is_nan(b, 32):
        return F32_CANON_NAN_BITS
    sign = f_sign(a, 32) ^ f_sign(b, 32)
    ia, ib = f_is_inf(a, 32), f_is_inf(b, 32)
    if ia != 0 and ib != 0:
        return F32_CANON_NAN_BITS
    if ia != 0:
        return F32_NEG_INF_BITS if sign else F32_POS_INF_BITS
    if ib != 0:
        return f_zero(sign, 32)
    if f_is_zero(b, 32):
        if f_is_zero(a, 32):
            return F32_CANON_NAN_BITS
        return F32_NEG_INF_BITS if sign else F32_POS_INF_BITS
    ra = _float_to_exact_rational(a, 8, 23)
    rb = _float_to_exact_rational(b, 8, 23)
    assert ra is not None and rb is not None
    if ra[1] == 0:
        return f_zero(sign, 32)
    q = ra[1] / rb[1]
    return _rational_to_ieee_bits(q.numerator, q.denominator, sign, 8, 23)


def f_sqrt_ieee(a: int, width: int) -> int:
    """Exact IEEE-754 square root (no crash check; negative -> NaN)."""
    if f_is_nan(a, width):
        return f_canon_nan(width)
    if f_is_zero(a, width):
        return f_canon(a, width)  # sqrt(-0.0) == -0.0, sqrt(+0.0) == +0.0
    if f_sign(a, width) == 1:
        return f_canon_nan(width)
    if f_is_inf(a, width) == 1:
        return f_pos_inf(width)
    if width == 64:
        return float_to_f64_bits(math.sqrt(f64_bits_to_float(a)))
    # Exact binary32 sqrt via integer isqrt (no double rounding!)
    ra = _float_to_exact_rational(a, 8, 23)
    assert ra is not None
    num, den = ra[1].numerator, ra[1].denominator
    # We need exact round-to-nearest-even of sqrt(num / den) to binary32.
    # Binary32 normal sqrt always lands in normal range [2^-75, 2^64) — never subnormal!
    # Find floor(log2(num / den)) = e, then floor(log2(sqrt(num/den))) = e // 2.
    e = num.bit_length() - den.bit_length()
    if e >= 0:
        if num < (den << e):
            e -= 1
    else:
        if (num << (-e)) < den:
            e -= 1
    es = e // 2
    # Compute floor(sqrt(num/den) * 2^(24 - es)) (1 extra guard bit for exact rounding)
    # = isqrt((num * 2^(2*(24 - es))) // den)
    shift2 = 2 * (24 - es)
    if shift2 >= 0:
        scaled_num = num << shift2
        scaled_den = den
    else:
        scaled_num = num
        scaled_den = den << (-shift2)
    # Let M = floor(sqrt(scaled_num / scaled_den))
    m = math.isqrt(scaled_num // scaled_den)
    while (m + 1) * (m + 1) * scaled_den <= scaled_num:
        m += 1
    while m * m * scaled_den > scaled_num:
        m -= 1
    exact_sq = (m * m * scaled_den == scaled_num)
    # m has 25 bits (2^24 <= m < 2^25): top 24 bits are q, lowest bit is half-ulp guard
    q = m >> 1
    half_bit = m & 1
    if half_bit == 1:
        # Either strictly above halfway (!exact_sq), or exact tie -> round to even
        if not exact_sq or (q & 1) == 1:
            q += 1
    if q >= (1 << 24):
        q >>= 1
        es += 1
    biased_exp = es + 127
    return (biased_exp << 23) | (q & 0x7FFFFF)


def f_sqrt_try(a: int, width: int) -> int | None:
    """Matches Builtin.roc: `if self < 0 { Err(SqrtOfNegative) } else { Ok(sqrt(self)) }`."""
    if f_cmp_lt(a, f_zero(0, width), width):
        return None
    return f_sqrt_ieee(a, width)


def f_trunc(a: int, width: int) -> int:
    if f_is_nan(a, width):
        return f_canon_nan(width)
    if f_is_inf(a, width) != 0 or f_is_zero(a, width):
        return f_canon(a, width)
    sign = f_sign(a, width)
    x = f_to_py(a, width)
    t = math.trunc(x)
    if t == 0:
        return f_zero(sign, width)
    return int_to_f32_bits(t) if width == 32 else int_to_f64_bits(t)


def f_floor(a: int, width: int) -> int:
    if f_is_nan(a, width):
        return f_canon_nan(width)
    if f_is_inf(a, width) != 0 or f_is_zero(a, width):
        return f_canon(a, width)
    sign = f_sign(a, width)
    x = f_to_py(a, width)
    fl = math.floor(x)
    if fl == 0:
        return f_zero(sign, width)
    return int_to_f32_bits(fl) if width == 32 else int_to_f64_bits(fl)


def f_ceiling(a: int, width: int) -> int:
    if f_is_nan(a, width):
        return f_canon_nan(width)
    if f_is_inf(a, width) != 0 or f_is_zero(a, width):
        return f_canon(a, width)
    sign = f_sign(a, width)
    x = f_to_py(a, width)
    ce = math.ceil(x)
    if ce == 0:
        return f_zero(sign, width)
    return int_to_f32_bits(ce) if width == 32 else int_to_f64_bits(ce)


def f_round_to_whole(a: int, width: int) -> int:
    """Matches Builtin.roc: `if self >= 0 { floor(self + 0.5) } else { ceiling(self - 0.5) }`."""
    half = 0x3F000000 if width == 32 else 0x3FE0000000000000
    if f_cmp_gte(a, f_zero(0, width), width):
        return f_floor(f_add(a, half, width), width)
    return f_ceiling(f_sub(a, half, width), width)


def f_div_trunc(a: int, b: int, width: int) -> int:
    return f_trunc(f_div(a, b, width), width)


def f_div_floor(a: int, b: int, width: int) -> int:
    return f_floor(f_div(a, b, width), width)


def f_rem(a: int, b: int, width: int) -> int:
    """IEEE-754 / C fmod (matches Zig `@rem` on floats)."""
    if f_is_nan(a, width) or f_is_nan(b, width):
        return f_canon_nan(width)
    if f_is_inf(a, width) != 0 or f_is_zero(b, width):
        return f_canon_nan(width)
    if f_is_inf(b, width) != 0 or f_is_zero(a, width):
        return f_canon(a, width)
    fa = f_to_py(a, width)
    fb = f_to_py(b, width)
    r = math.fmod(fa, fb)
    if r == 0.0:
        return f_zero(f_sign(a, width), width)
    if width == 32:
        # fmod of two binary32 floats is always exact in binary32
        return f32_canon_bits(struct.unpack("<I", struct.pack("<f", r))[0])
    return float_to_f64_bits(r)


def f_abs_diff(a: int, b: int, width: int) -> int:
    return f_abs(f_sub(a, b, width), width)


def f_is_approx_eq(a: int, b: int, rel: int, abs_tol: int, width: int) -> bool:
    """Matches Builtin.roc `is_approx_eq` exactly (caller ensures valid rel/abs_tol)."""
    if f_cmp_eq(a, b, width):
        return True
    if f_is_finite(a, width) and f_is_finite(b, width):
        diff = f_abs(f_sub(a, b, width), width)
        max_ab = f_max(f_abs(a, width), f_abs(b, width), width)
        bound = f_max(abs_tol, f_mul(rel, max_ab, width), width)
        return f_cmp_lte(diff, bound, width)
    return False


def f_to_int_wrap(bits: int, width: int, dst_ty: str) -> int:
    """Exact match to `src/builtins/numeric_conversions.zig:floatToIntWrapBits`."""
    dst_bits, dst_signed = INT_SPECS[dst_ty]
    if not f_is_finite(bits, width):
        return 0
    x = f_to_py(bits, width)
    t = math.trunc(x)
    return wrap_int(t, dst_bits, dst_signed)


def f_to_int_try(bits: int, width: int, dst_ty: str) -> int | None:
    """Exact match to `src/builtins/numeric_conversions.zig:floatToIntTry`."""
    dst_bits, dst_signed = INT_SPECS[dst_ty]
    if not f_is_finite(bits, width):
        return None
    x = f_to_py(bits, width)
    t = math.trunc(x)
    lo, hi = int_bounds(dst_bits, dst_signed)
    if lo <= t <= hi:
        return t
    return None


def f_round_to_int_try(bits: int, width: int, mode: str, dst_ty: str) -> int | None:
    if mode == "round":
        w = f_round_to_whole(bits, width)
    elif mode == "floor":
        w = f_floor(bits, width)
    elif mode == "ceiling":
        w = f_ceiling(bits, width)
    else:
        raise ValueError(mode)
    return f_to_int_try(w, width, dst_ty)


_FLOAT_STR_RE = re.compile(
    r"^[+-]?(?:(?:inf|infinity|nan)|(?:(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?))$"
)


def f_from_str(s: str, width: int) -> int | None:
    """Reference parser for standard decimal/scientific/inf/nan float strings generated by our suite."""
    if not s or s != s.strip():
        return None
    low = s.lower()
    if low in ("nan", "+nan", "-nan"):
        return f_canon_nan(width)
    if low in ("inf", "+inf", "infinity", "+infinity"):
        return f_pos_inf(width)
    if low in ("-inf", "-infinity"):
        return f_neg_inf(width)
    if not _FLOAT_STR_RE.match(low):
        return None
    try:
        # Parse exact rational from decimal string to avoid double-rounding for F32!
        sign = 1 if low[0] == "-" else 0
        body = low[1:] if low[0] in "+-" else low
        if "e" in body:
            mant_s, exp_s = body.split("e", 1)
            exp10 = int(exp_s)
        else:
            mant_s, exp10 = body, 0
        if "." in mant_s:
            int_part, frac_part = mant_s.split(".", 1)
            digits = int_part + frac_part
            exp10 -= len(frac_part)
        else:
            digits = mant_s
        iv = int(digits) if digits else 0
        if iv == 0:
            return f_zero(sign, width)
        # Quick overflow/underflow bounds check so huge exponents don't blow up Fraction
        # value = iv * 10^exp10; approx log10 = len(digits.lstrip('0')) - 1 + exp10
        sig_digits = digits.lstrip("0")
        approx_exp10 = (len(sig_digits) - 1) + exp10
        if width == 32:
            if approx_exp10 > 40:
                return None  # overflows finite F32 -> BadNumStr
            if approx_exp10 < -50:
                return f_zero(sign, 32)
        else:
            if approx_exp10 > 310:
                return None  # overflows finite F64 -> BadNumStr
            if approx_exp10 < -330:
                return f_zero(sign, 64)
        if exp10 >= 0:
            num = iv * (10 ** exp10)
            den = 1
        else:
            num = iv
            den = 10 ** (-exp10)
        bits = _rational_to_ieee_bits(num, den, sign, 8 if width == 32 else 11, 23 if width == 32 else 52)
        # Roc's from_str rejects finite decimal strings that overflow to infinity!
        if f_is_inf(bits, width) != 0:
            return None
        return bits
    except ValueError:
        return None


# --------------------------------------------------------------------------------------------- Exact 128-bit Integers

def i128_div_trunc(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


def i128_rem(a: int, b: int) -> int:
    r = abs(a) % abs(b)
    return -r if a < 0 else r


def i128_div_floor(a: int, b: int) -> int:
    return a // b


def i128_div_ceil_try(a: int, b: int, signed: bool) -> tuple[str, int]:
    if b == 0:
        return ("DivByZero", 0)
    if signed and a == I128_MIN and b == -1:
        return ("Overflow", 0)
    q = i128_div_trunc(a, b) if signed else (a // b)
    r = i128_rem(a, b) if signed else (a % b)
    if r != 0 and ((a > 0 and b > 0) or (a < 0 and b < 0)):
        q += 1
        lo, hi = int_bounds(128, signed)
        if not (lo <= q <= hi):
            return ("Overflow", 0)
    return ("Ok", q)


def i128_div_try(a: int, b: int, signed: bool) -> tuple[str, int]:
    if b == 0:
        return ("DivByZero", 0)
    if signed and a == I128_MIN and b == -1:
        return ("Overflow", 0)
    return ("Ok", i128_div_trunc(a, b) if signed else (a // b))


def int128_pow_try(base: int, exp: int, signed: bool) -> tuple[str, int]:
    """Exact match to unsigned_pow_try / signed_pow_try in Builtin.roc."""
    if signed and exp < 0:
        if base == 1:
            return ("Ok", 1)
        if base == -1:
            return ("Ok", 1 if (exp % 2 == 0) else -1)
        return ("Underflow", 0)
    if exp == 0:
        return ("Ok", 1)
    if base == 0:
        return ("Ok", 0)
    if base == 1:
        return ("Ok", 1)
    if signed and base == -1:
        return ("Ok", -1 if (exp & 1) else 1)
    if exp >= 128:
        return ("Overflow", 0)
    lo, hi = int_bounds(128, signed)
    res = base ** exp
    if lo <= res <= hi:
        return ("Ok", res)
    return ("Overflow", 0)


def int128_clz(val: int) -> int:
    u = val & MASK128
    if u == 0:
        return 128
    return 128 - u.bit_length()


def int128_ctz(val: int) -> int:
    u = val & MASK128
    if u == 0:
        return 128
    return (u & -u).bit_length() - 1


def int128_popcount(val: int) -> int:
    return (val & MASK128).bit_count()


def int128_shl_wrap(val: int, count: int, signed: bool) -> int:
    c = count & 127
    return wrap_int((val & MASK128) << c, 128, signed)


def int128_shr_wrap(val: int, count: int, signed: bool) -> int:
    c = count & 127
    if signed:
        return val >> c
    return (val & MASK128) >> c


def int128_shr_zf_wrap(val: int, count: int, signed: bool) -> int:
    c = count & 127
    u = (val & MASK128) >> c
    return from_unsigned_bits(u, 128, signed)


def int128_from_str(s: str, signed: bool) -> int | None:
    if not s or s != s.strip():
        return None
    t = s
    sign = 1
    if t[0] in "+-":
        sign = -1 if t[0] == "-" else 1
        t = t[1:]
    if not t:
        return None
    if t.startswith("_") or t.endswith("_") or "__" in t:
        return None
    clean = t.replace("_", "")
    if not clean.isdigit():
        return None
    val = sign * int(clean)
    lo, hi = int_bounds(128, signed)
    if lo <= val <= hi:
        return val
    return None


# --------------------------------------------------------------------------------------------- Exact SIMD Reference

def simd_unpack(kind: str, bits: int) -> list[int]:
    lane_bits, lane_count, signed, _ = SIMD_SPECS[kind]
    mask = (1 << lane_bits) - 1
    out = []
    for i in range(lane_count):
        raw = (bits >> (i * lane_bits)) & mask
        out.append(from_unsigned_bits(raw, lane_bits, signed))
    return out


def simd_pack(kind: str, lanes: list[int]) -> int:
    lane_bits, lane_count, _, _ = SIMD_SPECS[kind]
    assert len(lanes) == lane_count
    mask = (1 << lane_bits) - 1
    bits = 0
    for i, v in enumerate(lanes):
        bits |= (v & mask) << (i * lane_bits)
    return bits & MASK128


def simd_splat(kind: str, lane_val: int) -> int:
    _, lane_count, _, _ = SIMD_SPECS[kind]
    return simd_pack(kind, [lane_val] * lane_count)


def simd_to_bitmask(kind: str, bits: int) -> int:
    lane_bits, lane_count, _, _ = SIMD_SPECS[kind]
    msb = lane_bits - 1
    mask = 0
    for i in range(lane_count):
        lane = (bits >> (i * lane_bits)) & ((1 << lane_bits) - 1)
        if (lane >> msb) & 1:
            mask |= 1 << i
    return mask


def _carryless_mul_64(a: int, b: int) -> int:
    a &= MASK64
    b &= MASK64
    res = 0
    for i in range(64):
        if (b >> i) & 1:
            res ^= a << i
    return res & MASK128


def simd_eval_op(op: str, kind: str, operands: list[Any]) -> tuple[str, Any]:
    """Evaluate a SIMD operation and return (result_kind, value).

    Vector results are returned as u128 bit patterns; scalar/list/try results as Python values.
    """
    lane_bits, lane_count, signed, _ = SIMD_SPECS[kind]
    all_ones_lane = -1 if signed else ((1 << lane_bits) - 1)

    if op == "default":
        return (kind, 0)
    if op == "splat":
        return (kind, simd_splat(kind, operands[0]))
    if op == "from_u128_bits":
        return (kind, operands[0] & MASK128)
    if op == "from_list":
        lanes = operands[0]
        if len(lanes) != lane_count:
            return ("WrongLength", None)
        return (kind, simd_pack(kind, lanes))
    if op == "bitcast":
        dst_kind = operands[1]
        return (dst_kind, operands[0] & MASK128)
    if op == "plus_wrap":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [wrap_int(a + b, lane_bits, signed) for a, b in zip(la, lb)]))
    if op == "minus_wrap":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [wrap_int(a - b, lane_bits, signed) for a, b in zip(la, lb)]))
    if op == "plus_saturated":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [clamp_int(a + b, lane_bits, signed) for a, b in zip(la, lb)]))
    if op == "minus_saturated":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [clamp_int(a - b, lane_bits, signed) for a, b in zip(la, lb)]))
    if op == "negate_wrap":
        la = simd_unpack(kind, operands[0])
        return (kind, simd_pack(kind, [wrap_int(-a, lane_bits, signed) for a in la]))
    if op == "abs_wrap":
        la = simd_unpack(kind, operands[0])
        return (kind, simd_pack(kind, [wrap_int(abs(a), lane_bits, signed) for a in la]))
    if op == "min":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [min(a, b) for a, b in zip(la, lb)]))
    if op == "max":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [max(a, b) for a, b in zip(la, lb)]))
    if op == "abs_diff":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [abs(a - b) for a, b in zip(la, lb)]))
    if op == "avg_rounded":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [(a + b + 1) >> 1 for a, b in zip(la, lb)]))
    if op == "times_wrap":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [wrap_int(a * b, lane_bits, signed) for a, b in zip(la, lb)]))
    if op == "times_high":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [wrap_int((a * b) >> lane_bits, lane_bits, signed) for a, b in zip(la, lb)]))
    if op == "times_fixed_q15_saturated":
        la, lb = simd_unpack("I16x8", operands[0]), simd_unpack("I16x8", operands[1])
        return ("I16x8", simd_pack("I16x8", [clamp_int((2 * a * b + 32768) >> 16, 16, True) for a, b in zip(la, lb)]))
    if op == "dot_pairs_saturated":
        lu, ls = simd_unpack("U8x16", operands[0]), simd_unpack("I8x16", operands[1])
        out = [clamp_int(lu[2 * i] * ls[2 * i] + lu[2 * i + 1] * ls[2 * i + 1], 16, True) for i in range(8)]
        return ("I16x8", simd_pack("I16x8", out))
    if op == "dot_pairs":
        la, lb = simd_unpack("I16x8", operands[0]), simd_unpack("I16x8", operands[1])
        out = [wrap_int(la[2 * i] * lb[2 * i] + la[2 * i + 1] * lb[2 * i + 1], 32, True) for i in range(4)]
        return ("I32x4", simd_pack("I32x4", out))
    if op == "sums_of_abs_diffs":
        la, lb = simd_unpack("U8x16", operands[0]), simd_unpack("U8x16", operands[1])
        s0 = sum(abs(la[i] - lb[i]) for i in range(8))
        s1 = sum(abs(la[i] - lb[i]) for i in range(8, 16))
        return ("U64x2", simd_pack("U64x2", [s0, s1]))
    if op == "carryless_times_lo":
        la, lb = simd_unpack("U64x2", operands[0]), simd_unpack("U64x2", operands[1])
        return ("U64x2", _carryless_mul_64(la[0], lb[0]))
    if op == "carryless_times_hi":
        la, lb = simd_unpack("U64x2", operands[0]), simd_unpack("U64x2", operands[1])
        return ("U64x2", _carryless_mul_64(la[1], lb[1]))
    if op == "bitwise_and":
        return (kind, (operands[0] & operands[1]) & MASK128)
    if op == "bitwise_or":
        return (kind, (operands[0] | operands[1]) & MASK128)
    if op == "bitwise_xor":
        return (kind, (operands[0] ^ operands[1]) & MASK128)
    if op == "bitwise_not":
        return (kind, (~operands[0]) & MASK128)
    if op == "bit_select":
        m, a, b = operands[0], operands[1], operands[2]
        return (kind, ((m & a) | ((~m & MASK128) & b)) & MASK128)
    if op == "eq_lanes":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [all_ones_lane if a == b else 0 for a, b in zip(la, lb)]))
    if op == "gt_lanes":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [all_ones_lane if a > b else 0 for a, b in zip(la, lb)]))
    if op == "lt_lanes":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [all_ones_lane if a < b else 0 for a, b in zip(la, lb)]))
    if op == "gte_lanes":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [all_ones_lane if a >= b else 0 for a, b in zip(la, lb)]))
    if op == "lte_lanes":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, [all_ones_lane if a <= b else 0 for a, b in zip(la, lb)]))
    if op == "shl_wrap":
        la = simd_unpack(kind, operands[0])
        c = operands[1] % lane_bits
        return (kind, simd_pack(kind, [wrap_int(to_unsigned_bits(a, lane_bits) << c, lane_bits, signed) for a in la]))
    if op == "shr_wrap":
        la = simd_unpack(kind, operands[0])
        c = operands[1] % lane_bits
        if signed:
            return (kind, simd_pack(kind, [a >> c for a in la]))
        return (kind, simd_pack(kind, [to_unsigned_bits(a, lane_bits) >> c for a in la]))
    if op == "shr_zf_wrap":
        la = simd_unpack(kind, operands[0])
        c = operands[1] % lane_bits
        return (kind, simd_pack(kind, [from_unsigned_bits(to_unsigned_bits(a, lane_bits) >> c, lane_bits, signed) for a in la]))
    if op == "shift_right_rounded_by":
        la = simd_unpack(kind, operands[0])
        c = operands[1]
        if c == 0:
            return (kind, operands[0] & MASK128)
        if c >= lane_bits:
            return (kind, 0)
        bias = 1 << (c - 1)
        return (kind, simd_pack(kind, [wrap_int((a + bias) >> c, lane_bits, True) for a in la]))
    if op == "with_lane":
        la = simd_unpack(kind, operands[0])
        la[operands[1]] = operands[2]
        return (kind, simd_pack(kind, la))
    if op == "broadcast_lane":
        la = simd_unpack(kind, operands[0])
        return (kind, simd_splat(kind, la[operands[1]]))
    if op == "interleave_lo":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        half = lane_count // 2
        out = []
        for i in range(half):
            out.append(la[i])
            out.append(lb[i])
        return (kind, simd_pack(kind, out))
    if op == "interleave_hi":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        half = lane_count // 2
        out = []
        for i in range(half, lane_count):
            out.append(la[i])
            out.append(lb[i])
        return (kind, simd_pack(kind, out))
    if op == "even_lanes":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, la[0::2] + lb[0::2]))
    if op == "odd_lanes":
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        return (kind, simd_pack(kind, la[1::2] + lb[1::2]))
    if op == "reverse_lanes":
        la = simd_unpack(kind, operands[0])
        return (kind, simd_pack(kind, list(reversed(la))))
    if op == "concat_shift_bytes":
        la, lb = simd_unpack("U8x16", operands[0]), simd_unpack("U8x16", operands[1])
        c = operands[2]
        assert 0 <= c <= 16
        return ("U8x16", simd_pack("U8x16", (la + lb)[c : c + 16]))
    if op == "table_lookup":
        tbl, idx = simd_unpack("U8x16", operands[0]), simd_unpack("U8x16", operands[1])
        return ("U8x16", simd_pack("U8x16", [tbl[i] if i < 16 else 0 for i in idx]))
    if op in ("widen_lo", "widen_hi"):
        dst_kind = operands[1]
        la = simd_unpack(kind, operands[0])
        half = lane_count // 2
        sl = la[:half] if op == "widen_lo" else la[half:]
        return (dst_kind, simd_pack(dst_kind, sl))
    if op == "pairwise_plus":
        dst_kind = operands[1]
        la = simd_unpack(kind, operands[0])
        return (dst_kind, simd_pack(dst_kind, [la[2 * i] + la[2 * i + 1] for i in range(lane_count // 2)]))
    if op in ("times_wide_lo", "times_wide_hi"):
        dst_kind = operands[2]
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        half = lane_count // 2
        if op == "times_wide_lo":
            out = [la[i] * lb[i] for i in range(half)]
        else:
            out = [la[i] * lb[i] for i in range(half, lane_count)]
        return (dst_kind, simd_pack(dst_kind, out))
    if op in ("narrow_wrap", "narrow_sat"):
        dst_kind = operands[2]
        dst_bits, _, dst_signed, _ = SIMD_SPECS[dst_kind]
        la, lb = simd_unpack(kind, operands[0]), simd_unpack(kind, operands[1])
        comb = la + lb
        if op == "narrow_wrap":
            out = [wrap_int(v, dst_bits, dst_signed) for v in comb]
        else:
            out = [clamp_int(v, dst_bits, dst_signed) for v in comb]
        return (dst_kind, simd_pack(dst_kind, out))
    raise ValueError(f"unknown simd op: {op}")


def simd_sum_lanes(kind: str, bits: int) -> int:
    la = simd_unpack(kind, bits)
    s = sum(la)
    if kind == "U64x2":
        return wrap_int(s, 64, False)
    if kind == "I64x2":
        return wrap_int(s, 64, True)
    return s


# --------------------------------------------------------------------------------------------- IR Dataclasses

@dataclass
class StaticSimd:
    name: str
    kind: str
    bits: int  # exact u128


@dataclass
class SimdStep:
    out_var: str
    kind: str  # output SIMD vector kind
    op: str
    args: tuple[Any, ...]


@dataclass
class SimdCase:
    steps: list[SimdStep]
    watch_vars: list[str]
    static_refs: list[str] = field(default_factory=list)
    lane_probes: list[tuple[str, int]] = field(default_factory=list)
    eq_pairs: list[tuple[str, str]] = field(default_factory=list)
    mem_checks: list[tuple[str, Any]] = field(default_factory=list)
    # mem_checks items:
    #   ("load_store", var_name, init_bytes: list[int], load_idx: int, store_idx: int, oob_idx: int)
    #   ("from_list_err", kind, bad_lanes: list[int])
    #   ("iter_list", init_bytes: list[int])
    #   ("load_units", kind, units: list[int], idx: int)


@dataclass
class StaticFloat:
    name: str
    width: int  # 32 or 64
    bits: int   # raw IEEE-754 bits (may be non-canonical NaN!)


@dataclass
class FloatStep:
    out_var: str
    width: int  # 32 or 64
    op: str
    args: tuple[Any, ...]


@dataclass
class FloatCase:
    steps: list[FloatStep]
    watch_vars: list[str]
    static_refs: list[str] = field(default_factory=list)
    cmp_pairs: list[tuple[str, str]] = field(default_factory=list)
    approx_checks: list[tuple[str, str, int, int]] = field(default_factory=list)  # (a, b, rel_bits, abs_bits)
    conv_checks: list[tuple[str, str, str]] = field(default_factory=list)  # (var, kind, dst_ty)
    str_checks: list[tuple[int, str]] = field(default_factory=list)  # (width, input_str)
    str_roundtrip_vars: list[str] = field(default_factory=list)
    ctfe_check: bool = False  # if True, also evaluate steps as compile-time constant expression


@dataclass
class StaticInt128:
    name: str
    signed: bool
    val: int


@dataclass
class Int128Step:
    out_var: str
    signed: bool
    op: str
    args: tuple[Any, ...]


@dataclass
class Int128Case:
    steps: list[Int128Step]
    watch_vars: list[str]
    static_refs: list[str] = field(default_factory=list)
    try_checks: list[tuple[str, str, str, Any]] = field(default_factory=list)
    # (op, a_var, b_var_or_none, extra)
    cmp_pairs: list[tuple[str, str]] = field(default_factory=list)
    conv_checks: list[tuple[str, str]] = field(default_factory=list)  # (var, method_name)
    str_checks: list[tuple[bool, str]] = field(default_factory=list)  # (signed, input_str)
    le_bytes_checks: list[tuple[bool, list[int], int]] = field(default_factory=list)


@dataclass
class AbiItem:
    tag: int  # 0..255 (misaligned U8 prefix)
    v_u8: int   # U8x16 u128 bits
    v_i32: int  # I32x4 u128 bits
    big_u: int  # U128
    big_i: int  # I128
    flt32: int  # F32 bits
    flt64: int  # F64 bits
    note: str


@dataclass
class AbiCase:
    items: list[AbiItem]
    cap_vec: int    # U8x16 u128 bits captured in closure
    cap_big: int    # U128 captured in closure
    cap_f64: int    # F64 bits captured in closure
    cap_tag: int    # U8 captured in closure
    cap_note: str   # Str captured in closure
    shift_amt: int  # U8 shift applied inside loop
    use_box: bool
    use_tag_union: bool


@dataclass
class Prog:
    static_simds: list[StaticSimd] = field(default_factory=list)
    static_floats: list[StaticFloat] = field(default_factory=list)
    static_int128s: list[StaticInt128] = field(default_factory=list)
    simd_cases: list[SimdCase] = field(default_factory=list)
    float_cases: list[FloatCase] = field(default_factory=list)
    int128_cases: list[Int128Case] = field(default_factory=list)
    abi_cases: list[AbiCase] = field(default_factory=list)


# --------------------------------------------------------------------------------------------- Evaluators

def _fmt_bool(b: bool) -> str:
    return "T" if b else "F"


def eval_simd_case(idx: int, case: SimdCase, statics: dict[str, tuple[str, int]]) -> str:
    env: dict[str, tuple[str, int]] = dict(statics)
    for st in case.steps:
        op = st.op
        args = st.args
        if op == "static":
            k, bits = statics[args[0]]
            assert k == st.kind
            env[st.out_var] = (k, bits)
        elif op == "default":
            env[st.out_var] = (st.kind, 0)
        elif op == "splat":
            env[st.out_var] = (st.kind, simd_splat(st.kind, args[0]))
        elif op == "from_u128_bits":
            env[st.out_var] = (st.kind, args[0] & MASK128)
        elif op == "from_list":
            env[st.out_var] = (st.kind, simd_pack(st.kind, list(args[0])))
        elif op == "bitcast":
            _, bits = env[args[0]]
            env[st.out_var] = (st.kind, bits & MASK128)
        elif op in ("negate_wrap", "abs_wrap", "bitwise_not", "reverse_lanes"):
            src_k, bits = env[args[0]]
            env[st.out_var] = simd_eval_op(op, src_k, [bits])
        elif op in ("widen_lo", "widen_hi", "pairwise_plus"):
            src_k, bits = env[args[0]]
            env[st.out_var] = simd_eval_op(op, src_k, [bits, st.kind])
        elif op in ("shl_wrap", "shr_wrap", "shr_zf_wrap", "shift_right_rounded_by", "broadcast_lane"):
            src_k, bits = env[args[0]]
            env[st.out_var] = simd_eval_op(op, src_k, [bits, args[1]])
        elif op == "with_lane":
            src_k, bits = env[args[0]]
            env[st.out_var] = simd_eval_op(op, src_k, [bits, args[1], args[2]])
        elif op == "bit_select":
            k0, b0 = env[args[0]]
            _, b1 = env[args[1]]
            _, b2 = env[args[2]]
            env[st.out_var] = simd_eval_op(op, k0, [b0, b1, b2])
        elif op == "concat_shift_bytes":
            _, b0 = env[args[0]]
            _, b1 = env[args[1]]
            env[st.out_var] = simd_eval_op(op, "U8x16", [b0, b1, args[2]])
        elif op in ("times_wide_lo", "times_wide_hi", "narrow_wrap", "narrow_sat"):
            k0, b0 = env[args[0]]
            _, b1 = env[args[1]]
            env[st.out_var] = simd_eval_op(op, k0, [b0, b1, st.kind])
        else:
            # Binary vector op
            k0, b0 = env[args[0]]
            _, b1 = env[args[1]]
            env[st.out_var] = simd_eval_op(op, k0, [b0, b1])

    parts = [f"simd{idx}"]
    observed = list(case.watch_vars) + [s for s in case.static_refs if s not in case.watch_vars]
    for w in observed:
        k, bits = env[w]
        lanes = simd_unpack(k, bits)
        bm = simd_to_bitmask(k, bits)
        _, nlanes, _, _ = SIMD_SPECS[k]
        any_s = bm != 0
        all_s = bm == ((1 << nlanes) - 1)
        sm = simd_sum_lanes(k, bits)
        lanes_s = ",".join(str(x) for x in lanes)
        parts.append(
            f"{w}=b:{bits}/l:[{lanes_s}]/m:{bm}/a:{_fmt_bool(any_s)}{_fmt_bool(all_s)}/s:{sm}"
        )

    for w, lane_i in case.lane_probes:
        k, bits = env[w]
        lv = simd_unpack(k, bits)[lane_i]
        parts.append(f"gl({w},{lane_i})={lv}")

    for w1, w2 in case.eq_pairs:
        _, b1 = env[w1]
        _, b2 = env[w2]
        parts.append(f"eq({w1},{w2})={_fmt_bool(b1 == b2)}")

    for mc in case.mem_checks:
        tag = mc[0]
        if tag == "load_store":
            _, var_name, init_bytes, load_idx, store_idx, oob_idx = mc
            k, bits = env[var_name]
            # Load at load_idx
            if load_idx + 16 <= len(init_bytes):
                lb = 0
                for bi in range(16):
                    lb |= (init_bytes[load_idx + bi] & 0xFF) << (bi * 8)
                ld_s = f"Ok({lb})"
            else:
                ld_s = "Err"
            # OOB load
            oob_s = "Ok" if oob_idx + 16 <= len(init_bytes) else "Err"
            # Store vec at store_idx into copy of init_bytes (check original unchanged too!)
            vec_bytes = [(bits >> (bi * 8)) & 0xFF for bi in range(16)]
            if store_idx + 16 <= len(init_bytes):
                stored = list(init_bytes)
                stored[store_idx : store_idx + 16] = vec_bytes
                st_s = f"Ok({','.join(str(x) for x in stored)})"
            else:
                st_s = "Err"
            appended = list(init_bytes) + vec_bytes
            orig_s = ",".join(str(x) for x in init_bytes)
            app_s = ",".join(str(x) for x in appended)
            parts.append(f"mem({var_name})=ld:{ld_s}/oob:{oob_s}/st:{st_s}/app:{app_s}/orig:{orig_s}")
        elif tag == "from_list_err":
            _, kind_err, bad_lanes = mc
            _, expected_len, _, _ = SIMD_SPECS[kind_err]
            res = "Ok" if len(bad_lanes) == expected_len else "Err"
            parts.append(f"fle({kind_err})={res}")
        elif tag == "iter_list":
            _, init_bytes = mc
            n_chunks = len(init_bytes) // 16
            xor_acc = 0
            for ci in range(n_chunks):
                chunk = 0
                for bi in range(16):
                    chunk |= (init_bytes[ci * 16 + bi] & 0xFF) << (bi * 8)
                xor_acc ^= chunk
            tail = init_bytes[n_chunks * 16 :]
            parts.append(f"iter=c:{n_chunks}/x:{xor_acc}/t:[{','.join(str(x) for x in tail)}]")
        elif tag == "load_units":
            _, kind_u, units, u_idx = mc
            ubits, ucount, _, _ = SIMD_SPECS[kind_u]
            if u_idx + ucount <= len(units):
                v = simd_pack(kind_u, units[u_idx : u_idx + ucount])
                parts.append(f"lu({kind_u})={v}")
            else:
                parts.append(f"lu({kind_u})=Err")

    return " ".join(parts)


def _eval_float_steps(steps: list[FloatStep], statics: dict[str, tuple[int, int]]) -> dict[str, tuple[int, int]]:
    env: dict[str, tuple[int, int]] = {k: (w, f_canon(b, w)) for k, (w, b) in statics.items()}
    for st in steps:
        op = st.op
        w = st.width
        args = st.args
        if op == "static":
            sw, sb = statics[args[0]]
            assert sw == w
            env[st.out_var] = (w, f_canon(sb, w))
        elif op == "from_bits":
            env[st.out_var] = (w, f_canon(args[0], w))
        elif op == "const_special":
            name = args[0]
            if w == 32:
                table = {
                    "highest": 0x7F7FFFFF,
                    "lowest": 0xFF7FFFFF,
                    "nan": F32_CANON_NAN_BITS,
                    "infinity": F32_POS_INF_BITS,
                    "e": 1076754516,
                    "pi": 1078530011,
                    "tau": 1086918619,
                }
            else:
                table = {
                    "highest": 0x7FEFFFFFFFFFFFFF,
                    "lowest": 0xFFEFFFFFFFFFFFFF,
                    "nan": F64_CANON_NAN_BITS,
                    "infinity": F64_POS_INF_BITS,
                    "e": 4613303445314885481,
                    "pi": 4614256656552045848,
                    "tau": 4618760256179416344,
                }
            env[st.out_var] = (w, table[name])
        elif op == "plus":
            _, ba = env[args[0]]
            _, bb = env[args[1]]
            env[st.out_var] = (w, f_add(ba, bb, w))
        elif op == "minus":
            _, ba = env[args[0]]
            _, bb = env[args[1]]
            env[st.out_var] = (w, f_sub(ba, bb, w))
        elif op == "times":
            _, ba = env[args[0]]
            _, bb = env[args[1]]
            env[st.out_var] = (w, f_mul(ba, bb, w))
        elif op == "div_by":
            _, ba = env[args[0]]
            _, bb = env[args[1]]
            env[st.out_var] = (w, f_div(ba, bb, w))
        elif op == "div_trunc_by":
            _, ba = env[args[0]]
            _, bb = env[args[1]]
            env[st.out_var] = (w, f_div_trunc(ba, bb, w))
        elif op == "div_floor_by":
            _, ba = env[args[0]]
            _, bb = env[args[1]]
            env[st.out_var] = (w, f_div_floor(ba, bb, w))
        elif op == "rem_by":
            _, ba = env[args[0]]
            _, bb = env[args[1]]
            env[st.out_var] = (w, f_rem(ba, bb, w))
        elif op == "abs_diff":
            _, ba = env[args[0]]
            _, bb = env[args[1]]
            env[st.out_var] = (w, f_abs_diff(ba, bb, w))
        elif op == "min":
            _, ba = env[args[0]]
            _, bb = env[args[1]]
            env[st.out_var] = (w, f_min(ba, bb, w))
        elif op == "max":
            _, ba = env[args[0]]
            _, bb = env[args[1]]
            env[st.out_var] = (w, f_max(ba, bb, w))
        elif op == "negate":
            _, ba = env[args[0]]
            env[st.out_var] = (w, f_negate(ba, w))
        elif op == "abs":
            _, ba = env[args[0]]
            env[st.out_var] = (w, f_abs(ba, w))
        elif op == "sqrt_or":
            _, ba = env[args[0]]
            r = f_sqrt_try(ba, w)
            # If Err(SqrtOfNegative), fallback to negate(0.0) sentinel so we observe both Ok and Err
            env[st.out_var] = (w, r if r is not None else f_zero(1, w))
        elif op == "sqrt_safe":
            _, ba = env[args[0]]
            # Guaranteed non-negative (or NaN) by generator via abs or known input
            env[st.out_var] = (w, f_sqrt_ieee(f_abs(ba, w), w))
        elif op == "to_f64":
            _, ba = env[args[0]]
            env[st.out_var] = (64, f32_to_f64_bits(ba))
        elif op == "to_f32_wrap":
            _, ba = env[args[0]]
            env[st.out_var] = (32, f64_to_f32_wrap_bits(ba))
        elif op == "to_f32_try_or":
            _, ba = env[args[0]]
            r = f64_to_f32_try_bits(ba)
            env[st.out_var] = (32, r if r is not None else F32_CANON_NAN_BITS)
        else:
            raise ValueError(f"unknown float op: {op}")
    return env


def eval_float_case(idx: int, case: FloatCase, statics: dict[str, tuple[int, int]]) -> str:
    env = _eval_float_steps(case.steps, statics)
    parts = [f"flt{idx}"]
    observed = list(case.watch_vars) + [s for s in case.static_refs if s not in case.watch_vars]
    for v in observed:
        w, b = env[v]
        cb = f_canon(b, w)
        flags = (
            _fmt_bool(f_is_nan(cb, w))
            + _fmt_bool(f_is_inf(cb, w) != 0)
            + _fmt_bool(f_is_finite(cb, w))
            + _fmt_bool(f_is_zero(cb, w))
            + _fmt_bool(f_cmp_lt(cb, f_zero(0, w), w))
            + _fmt_bool(f_cmp_gt(cb, f_zero(0, w), w))
        )
        sq = f_sqrt_try(cb, w)
        sq_s = f"Ok({sq})" if sq is not None else "Err"
        parts.append(f"{v}=b:{cb}/f:{flags}/sq:{sq_s}")

    if case.ctfe_check and case.watch_vars:
        # Static CTFE evaluation must match runtime bit-for-bit on watched vars!
        ctfe_bits = ",".join(str(f_canon(env[v][1], env[v][0])) for v in case.watch_vars)
        parts.append(f"ctfe=[{ctfe_bits}]")

    for a, b in case.cmp_pairs:
        w, ba = env[a]
        _, bb = env[b]
        cs = (
            _fmt_bool(f_cmp_eq(ba, bb, w))
            + _fmt_bool(f_cmp_lt(ba, bb, w))
            + _fmt_bool(f_cmp_lte(ba, bb, w))
            + _fmt_bool(f_cmp_gt(ba, bb, w))
            + _fmt_bool(f_cmp_gte(ba, bb, w))
        )
        parts.append(f"cmp({a},{b})={cs}")

    for a, b, rel_b, abs_b in case.approx_checks:
        w, ba = env[a]
        _, bb = env[b]
        parts.append(f"apx({a},{b})={_fmt_bool(f_is_approx_eq(ba, bb, rel_b, abs_b, w))}")

    for v, mode, dst_ty in case.conv_checks:
        w, bv = env[v]
        if mode == "wrap":
            r = f_to_int_wrap(bv, w, dst_ty)
            parts.append(f"cv({v},{mode},{dst_ty})={r}")
        elif mode == "try":
            r = f_to_int_try(bv, w, dst_ty)
            parts.append(f"cv({v},{mode},{dst_ty})={'Ok(' + str(r) + ')' if r is not None else 'Err'}")
        elif mode in ("round", "floor", "ceiling"):
            r = f_round_to_int_try(bv, w, mode, dst_ty)
            parts.append(f"cv({v},{mode},{dst_ty})={'Ok(' + str(r) + ')' if r is not None else 'Err'}")
        elif mode == "f64_to_f32_try":
            r = f64_to_f32_try_bits(bv)
            parts.append(f"cv({v},f32try)={'Ok(' + str(r) + ')' if r is not None else 'Err'}")
        else:
            raise ValueError(mode)

    for sw, s in case.str_checks:
        r = f_from_str(s, sw)
        parts.append(f"fs({sw},{s!r})={'Ok(' + str(r) + ')' if r is not None else 'Err'}")

    for v in case.str_roundtrip_vars:
        w, bv = env[v]
        cb = f_canon(bv, w)
        # Round-trip `to_str` -> `from_str` -> `to_bits` preserves exact IEEE-754 bits!
        parts.append(f"rt({v})=Ok({cb})")

    return " ".join(parts)


def eval_int128_case(idx: int, case: Int128Case, statics: dict[str, tuple[bool, int]]) -> str:
    env: dict[str, tuple[bool, int]] = dict(statics)
    for st in case.steps:
        op = st.op
        sg = st.signed
        args = st.args
        if op == "static":
            ssg, sv = statics[args[0]]
            assert ssg == sg
            env[st.out_var] = (sg, sv)
        elif op == "const":
            env[st.out_var] = (sg, args[0])
        elif op == "plus_wrap":
            env[st.out_var] = (sg, wrap_int(env[args[0]][1] + env[args[1]][1], 128, sg))
        elif op == "minus_wrap":
            env[st.out_var] = (sg, wrap_int(env[args[0]][1] - env[args[1]][1], 128, sg))
        elif op == "times_wrap":
            env[st.out_var] = (sg, wrap_int(env[args[0]][1] * env[args[1]][1], 128, sg))
        elif op == "plus_saturated":
            env[st.out_var] = (sg, clamp_int(env[args[0]][1] + env[args[1]][1], 128, sg))
        elif op == "minus_saturated":
            env[st.out_var] = (sg, clamp_int(env[args[0]][1] - env[args[1]][1], 128, sg))
        elif op == "times_saturated":
            env[st.out_var] = (sg, clamp_int(env[args[0]][1] * env[args[1]][1], 128, sg))
        elif op == "div_trunc_by":
            a, b = env[args[0]][1], env[args[1]][1]
            env[st.out_var] = (sg, i128_div_trunc(a, b) if sg else (a // b))
        elif op == "div_floor_by":
            a, b = env[args[0]][1], env[args[1]][1]
            env[st.out_var] = (sg, i128_div_floor(a, b) if sg else (a // b))
        elif op == "div_ceil_by":
            a, b = env[args[0]][1], env[args[1]][1]
            tag, res = i128_div_ceil_try(a, b, sg)
            assert tag == "Ok"
            env[st.out_var] = (sg, res)
        elif op == "rem_by":
            a, b = env[args[0]][1], env[args[1]][1]
            env[st.out_var] = (sg, i128_rem(a, b) if sg else (a % b))
        elif op == "mod_by":
            a, b = env[args[0]][1], env[args[1]][1]
            env[st.out_var] = (sg, a % b)
        elif op == "abs_diff":
            a, b = env[args[0]][1], env[args[1]][1]
            assert not sg  # abs_diff always returns U128
            env[st.out_var] = (False, abs(a - b))
        elif op == "shl_wrap":
            env[st.out_var] = (sg, int128_shl_wrap(env[args[0]][1], args[1], sg))
        elif op == "shr_wrap":
            env[st.out_var] = (sg, int128_shr_wrap(env[args[0]][1], args[1], sg))
        elif op == "shr_zf_wrap":
            env[st.out_var] = (sg, int128_shr_zf_wrap(env[args[0]][1], args[1], sg))
        elif op == "bitwise_and":
            env[st.out_var] = (sg, from_unsigned_bits((env[args[0]][1] & env[args[1]][1]) & MASK128, 128, sg))
        elif op == "bitwise_or":
            env[st.out_var] = (sg, from_unsigned_bits((env[args[0]][1] | env[args[1]][1]) & MASK128, 128, sg))
        elif op == "bitwise_xor":
            env[st.out_var] = (sg, from_unsigned_bits((env[args[0]][1] ^ env[args[1]][1]) & MASK128, 128, sg))
        elif op == "bitwise_not":
            env[st.out_var] = (sg, from_unsigned_bits((~env[args[0]][1]) & MASK128, 128, sg))
        elif op == "min":
            env[st.out_var] = (sg, min(env[args[0]][1], env[args[1]][1]))
        elif op == "max":
            env[st.out_var] = (sg, max(env[args[0]][1], env[args[1]][1]))
        elif op == "negate":
            a = env[args[0]][1]
            assert sg and a != I128_MIN
            env[st.out_var] = (True, -a)
        elif op == "abs":
            a = env[args[0]][1]
            assert sg and a != I128_MIN
            env[st.out_var] = (True, abs(a))
        elif op == "to_i128_wrap":
            env[st.out_var] = (True, wrap_int(env[args[0]][1], 128, True))
        elif op == "to_u128_wrap":
            env[st.out_var] = (False, wrap_int(env[args[0]][1], 128, False))
        else:
            raise ValueError(f"unknown int128 op: {op}")

    parts = [f"i128_{idx}"]
    observed = list(case.watch_vars) + [s for s in case.static_refs if s not in case.watch_vars]
    for v in observed:
        sg, val = env[v]
        clz = int128_clz(val)
        ctz = int128_ctz(val)
        pop = int128_popcount(val)
        fl = _fmt_bool(val == 0) + _fmt_bool(val % 2 == 0) + _fmt_bool(val % 2 != 0)
        if sg:
            fl += _fmt_bool(val < 0) + _fmt_bool(val > 0)
        parts.append(f"{v}={val}/b:{clz},{ctz},{pop}/f:{fl}")

    for op, av, bv, extra in case.try_checks:
        sg, a = env[av]
        lo, hi = int_bounds(128, sg)
        if op == "plus_try":
            b = env[bv][1]
            r = a + b
            ov = not (lo <= r <= hi)
            parts.append(f"t({op},{av},{bv})={'Err' if ov else f'Ok({r})'}/{_fmt_bool(ov)}")
        elif op == "minus_try":
            b = env[bv][1]
            r = a - b
            ov = not (lo <= r <= hi)
            parts.append(f"t({op},{av},{bv})={'Err' if ov else f'Ok({r})'}/{_fmt_bool(ov)}")
        elif op == "times_try":
            b = env[bv][1]
            r = a * b
            ov = not (lo <= r <= hi)
            parts.append(f"t({op},{av},{bv})={'Err' if ov else f'Ok({r})'}/{_fmt_bool(ov)}")
        elif op == "div_try":
            b = env[bv][1]
            tag, r = i128_div_try(a, b, sg)
            parts.append(f"t({op},{av},{bv})={f'Ok({r})' if tag == 'Ok' else tag}")
        elif op == "div_ceil_try":
            b = env[bv][1]
            tag, r = i128_div_ceil_try(a, b, sg)
            parts.append(f"t({op},{av},{bv})={f'Ok({r})' if tag == 'Ok' else tag}")
        elif op == "pow_try":
            tag, r = int128_pow_try(a, extra, sg)
            parts.append(f"t({op},{av},{extra})={f'Ok({r})' if tag == 'Ok' else tag}")
        elif op == "is_multiple_of":
            b = env[bv][1]
            if b == 0:
                res = (a == 0)
            elif sg and b == -1:
                res = True
            else:
                res = (a % b == 0)
            parts.append(f"m({av},{bv})={_fmt_bool(res)}")

    for a, b in case.cmp_pairs:
        _, va = env[a]
        _, vb = env[b]
        ord_s = "B" if va < vb else ("A" if va > vb else "S")
        cs = (
            _fmt_bool(va == vb)
            + _fmt_bool(va < vb)
            + _fmt_bool(va <= vb)
            + _fmt_bool(va > vb)
            + _fmt_bool(va >= vb)
            + ord_s
        )
        parts.append(f"cmp({a},{b})={cs}")

    for v, method in case.conv_checks:
        sg, val = env[v]
        if method == "to_f32":
            parts.append(f"cv({v},f32)={int_to_f32_bits(val)}")
        elif method == "to_f64":
            parts.append(f"cv({v},f64)={int_to_f64_bits(val)}")
        elif method.endswith("_wrap"):
            dst = method[3:-5].upper()
            db, dsg = INT_SPECS[dst]
            parts.append(f"cv({v},{method})={wrap_int(val, db, dsg)}")
        elif method.endswith("_try"):
            dst = method[3:-4].upper()
            db, dsg = INT_SPECS[dst]
            lo, hi = int_bounds(db, dsg)
            r = f"Ok({val})" if lo <= val <= hi else "Err"
            parts.append(f"cv({v},{method})={r}")
        else:
            raise ValueError(method)

    for sg_s, s in case.str_checks:
        r = int128_from_str(s, sg_s)
        parts.append(f"fs({'I' if sg_s else 'U'},{s!r})={'Ok(' + str(r) + ')' if r is not None else 'Err'}")

    for sg_b, bs, off in case.le_bytes_checks:
        if off + 16 <= len(bs):
            u = 0
            for bi in range(16):
                u |= (bs[off + bi] & 0xFF) << (bi * 8)
            val = from_unsigned_bits(u, 128, sg_b)
            parts.append(f"le({'I' if sg_b else 'U'},{off})=Ok({val})")
        else:
            parts.append(f"le({'I' if sg_b else 'U'},{off})=Err")

    return " ".join(parts)


def eval_abi_case(idx: int, case: AbiCase) -> str:
    """Reference evaluator for ABI / alignment / spilling / Boxy higher-order case."""
    # Step 1: polymorphic apply_twice on a closure capturing (cap_tag, cap_vec, cap_big, cap_f64, cap_note)
    def step_item(it: AbiItem) -> AbiItem:
        _, nv_u8 = simd_eval_op("plus_wrap", "U8x16", [it.v_u8, case.cap_vec])
        _, nv_u8 = simd_eval_op("bitwise_xor", "U8x16", [nv_u8, simd_splat("U8x16", (it.tag + case.cap_tag) & 0xFF)])
        _, nv_i32 = simd_eval_op("shl_wrap", "I32x4", [it.v_i32, case.shift_amt])
        _, nv_i32 = simd_eval_op("plus_wrap", "I32x4", [nv_i32, simd_splat("I32x4", it.tag)])
        nbig_u = wrap_int(it.big_u + case.cap_big, 128, False)
        nbig_i = wrap_int(it.big_i - wrap_int(case.cap_big, 128, True), 128, True)
        nflt32 = f_add(it.flt32, f64_to_f32_wrap_bits(case.cap_f64), 32)
        nflt64 = f_add(it.flt64, case.cap_f64, 64)
        ntag = wrap_int(it.tag + case.cap_tag + len(case.cap_note), 8, False)
        return AbiItem(ntag, nv_u8, nv_i32, nbig_u, nbig_i, nflt32, nflt64, it.note)

    mapped = [step_item(step_item(it)) for it in case.items]

    # Step 2: fold across mapped items (optionally via Box and/or Tag union)
    acc_u8 = 0
    acc_i32 = 0
    acc_u128 = 0
    acc_i128 = 0
    acc_f32 = F32_POS_ZERO_BITS
    acc_f64 = F64_POS_ZERO_BITS
    acc_tag = 0
    acc_len = 0

    for j, it in enumerate(mapped):
        if case.use_tag_union:
            kind_idx = j % 3
            if kind_idx == 0:
                _, acc_u8 = simd_eval_op("bitwise_xor", "U8x16", [acc_u8, it.v_u8])
                acc_u128 = wrap_int(acc_u128 + it.big_u, 128, False)
            elif kind_idx == 1:
                _, acc_i32 = simd_eval_op("plus_wrap", "I32x4", [acc_i32, it.v_i32])
                acc_i128 = wrap_int(acc_i128 + it.big_i, 128, True)
            else:
                acc_f32 = f_add(acc_f32, it.flt32, 32)
                acc_f64 = f_add(acc_f64, it.flt64, 64)
            acc_tag = wrap_int(acc_tag + it.tag, 8, False)
            acc_len += len(it.note)
        else:
            _, acc_u8 = simd_eval_op("bitwise_xor", "U8x16", [acc_u8, it.v_u8])
            _, acc_i32 = simd_eval_op("plus_wrap", "I32x4", [acc_i32, it.v_i32])
            acc_u128 = wrap_int(acc_u128 + it.big_u, 128, False)
            acc_i128 = wrap_int(acc_i128 + it.big_i, 128, True)
            acc_f32 = f_add(acc_f32, it.flt32, 32)
            acc_f64 = f_add(acc_f64, it.flt64, 64)
            acc_tag = wrap_int(acc_tag + it.tag, 8, False)
            acc_len += len(it.note)

    return (
        f"abi{idx} u8:{acc_u8} i32:{acc_i32} u128:{acc_u128} i128:{acc_i128} "
        f"f32:{f_canon(acc_f32, 32)} f64:{f_canon(acc_f64, 64)} tag:{acc_tag} len:{acc_len}"
    )


def expected_lines(prog: Prog) -> list[str]:
    s_simds = {s.name: (s.kind, s.bits) for s in prog.static_simds}
    s_floats = {s.name: (s.width, s.bits) for s in prog.static_floats}
    s_ints = {s.name: (s.signed, s.val) for s in prog.static_int128s}

    out: list[str] = []
    for i, c in enumerate(prog.simd_cases):
        out.append(eval_simd_case(i, c, s_simds))
    for i, c in enumerate(prog.float_cases):
        out.append(eval_float_case(i, c, s_floats))
    for i, c in enumerate(prog.int128_cases):
        out.append(eval_int128_case(i, c, s_ints))
    for i, c in enumerate(prog.abi_cases):
        out.append(eval_abi_case(i, c))
    return out
