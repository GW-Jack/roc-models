"""Compositional typed 2-module Roc generator and emitter for llvm-codegen-diff.

Generates random typed 2-module programs (Helper.roc + app.roc) targeting all five
LLVM backend codegen landmine surfaces:
  1. SlotLifetimes.zig stack-coloring (llvm.lifetime.start/end) across loops,
     nested if/match joins, early break/return, and deferred string-match captures
  2. ValuePlan.zig & calling-convention ABI stress (8-14 mixed-type params, sret
     large aggregates & nested tag unions, closures/HOFs, musttail & mutual recursion)
  3. Nested tag unions with unwritten tail padding & structural ==, 16-tag mixed
     unions, 264-tag BigEnum switches, and sparse signed I64 switches
  4. Zero-sized types ({}, Box({}), List({}), ZST-interleaved records) and
     single-tag nominal wrappers over ZST and U128/Str
  5. Cross-module out-of-line call boundaries with runtime barrier `seed` and
     recursion depth guards so LLVM cannot constant-fold away the program.
"""
from __future__ import annotations

import random
import struct
from typing import Any

import ref_eval as ref

# ---------------------------------------------------------------------------
# Constant pools & bit-exact random literal generators
# ---------------------------------------------------------------------------

F32_INTERESTING_BITS: list[int] = [
    0x00000000,  # +0.0
    0x80000000,  # -0.0
    0x3F800000,  # 1.0
    0xBF800000,  # -1.0
    0x40200000,  # 2.5
    0xC0700000,  # -3.75
    0x3DCCCCCD,  # ~0.1f
    0x00000001,  # min positive subnormal
    0x007FFFFF,  # max subnormal
    0x461C4000,  # 10000.0
    0xC37A8000,  # -250.5
]

F64_INTERESTING_BITS: list[int] = [
    0x0000000000000000,  # +0.0
    0x8000000000000000,  # -0.0
    0x3FF0000000000000,  # 1.0
    0xBFF0000000000000,  # -1.0
    0x4004000000000000,  # 2.5
    0xC00E000000000000,  # -3.75
    0x3FB999999999999A,  # ~0.1
    0x0000000000000001,  # min subnormal
    0x40C3880000000000,  # 10000.0
    0xC06F500000000000,  # -250.5
]

SPARSE_I64_POOL: list[int] = [
    ref.I64_MIN,
    -1000000000000,
    -1000000,
    -4096,
    -7,
    -1,
    0,
    1,
    7,
    42,
    255,
    65536,
    999999,
    1000000000000,
    ref.I64_MAX,
]

STR_WORDS: list[str] = [
    "alpha", "beta", "gamma", "delta", "omega", "heap_payload_0123456789abcdef",
    "long_str_slot_coloring_test_xyz", "k", "mid", "pre", "end", "tag", "",
]


def _rand_u8(rng: random.Random) -> int:
    return rng.choice([0, 1, 7, 42, 127, 128, 254, 255, rng.randrange(0, 256)])


def _rand_u16(rng: random.Random) -> int:
    return rng.choice([0, 1, 255, 256, 1024, 32767, 65535, rng.randrange(0, 65536)])


def _rand_u32(rng: random.Random) -> int:
    return rng.choice([0, 1, 65535, 0x12345678, 0x80000000, 0xFFFFFFFF, rng.randrange(0, 1 << 32)])


def _rand_u64(rng: random.Random) -> int:
    return rng.choice([0, 1, 42, 0xFFFFFFFF, 1 << 40, (1 << 63) + 7, (1 << 64) - 1, rng.randrange(0, 1 << 64)])


def _rand_i64(rng: random.Random) -> int:
    return rng.choice(SPARSE_I64_POOL + [rng.randrange(-(1 << 40), 1 << 40)])


def _rand_u128(rng: random.Random) -> int:
    return rng.choice([
        0, 1, 42,
        (1 << 64) - 1,
        1 << 64,
        (1 << 64) + 17,
        (1 << 96) + 0xDEADBEEF,
        ref.U128_MAX - 5,
        rng.randrange(0, 1 << 120),
    ])


def _rand_i128(rng: random.Random) -> int:
    return rng.choice([
        0, 1, -1, 42, -42,
        -(1 << 64) - 3,
        (1 << 64) + 9,
        -(1 << 96) + 12345,
        (1 << 96) - 12345,
        rng.randrange(-(1 << 100), 1 << 100),
    ])


def _rand_dec_attos(rng: random.Random) -> int:
    # Keep safe range (|attos| < 10^24) so +, -, * never overflow I128
    whole = rng.choice([-500, -13, -3, -1, 0, 1, 2, 12, 77, 250, rng.randint(-999, 999)])
    frac = rng.choice([0, 25 * 10**16, 5 * 10**17, 125 * 10**15, 1, 999999999999999999])
    if whole < 0:
        return whole * ref.DEC_SCALE - frac
    return whole * ref.DEC_SCALE + frac


def _rand_simd_bits(rng: random.Random) -> int:
    return rng.choice([
        0,
        ref.U128_MAX,
        0x0102030405060708090A0B0C0D0E0F10,
        0x807F01FE807F01FE807F01FE807F01FE,
        rng.randrange(0, 1 << 128),
    ])


def _rand_f32_bits(rng: random.Random) -> int:
    return rng.choice(F32_INTERESTING_BITS)


def _rand_f64_bits(rng: random.Random) -> int:
    return rng.choice(F64_INTERESTING_BITS)


def _rand_str(rng: random.Random) -> str:
    kind = rng.randrange(5)
    if kind == 0:
        return rng.choice(STR_WORDS)
    if kind == 1:
        a = rng.choice(["aa", "x1", "heap_chunk_0123456789", "foo"])
        b = rng.choice(["bb", "y2", "tail_segment_abcdef012345", "bar"])
        return f"pre{a}mid{b}"
    if kind == 2:
        a = rng.choice(["p1", "long_lhs_0123456789abcdef"])
        b = rng.choice(["p2", "mid_section", "p2end_extra"])
        return f"pre{a}mid{b}end"
    if kind == 3:
        return f"{rng.choice(['k1', 'alpha', 'long_key_012345'])}:{rng.choice(['v1', 'mid', 'val_heap_987654'])}:{rng.choice(['z1', 'tail', 'a:b'])}"
    return f"s_{rng.randrange(1000)}_{rng.choice(['short', 'heap_allocated_string_0123456789'])}"


# ---------------------------------------------------------------------------
# Runtime-barriered literal helpers (seed == 0 at runtime)
# ---------------------------------------------------------------------------

def seed_var() -> ref.Expr:
    return ref.Var("seed")


def rt_u64(val: int, seed_expr: ref.Expr | None = None) -> ref.Expr:
    base = ref.Lit("U64", ref.wrap_int("U64", val))
    if seed_expr is None:
        return base
    return ref.BinOp("add_wrap", "U64", base, seed_expr)


def rt_u8(val: int, seed_expr: ref.Expr | None = None) -> ref.Expr:
    base = ref.Lit("U8", ref.wrap_int("U8", val))
    if seed_expr is None:
        return base
    return ref.BinOp("add_wrap", "U8", base, ref.UnOp("to_u8_wrap", "U64", seed_expr))


def rt_u16(val: int, seed_expr: ref.Expr | None = None) -> ref.Expr:
    base = ref.Lit("U16", ref.wrap_int("U16", val))
    if seed_expr is None:
        return base
    return ref.BinOp("add_wrap", "U16", base, ref.UnOp("to_u16_wrap", "U64", seed_expr))


def rt_u32(val: int, seed_expr: ref.Expr | None = None) -> ref.Expr:
    base = ref.Lit("U32", ref.wrap_int("U32", val))
    if seed_expr is None:
        return base
    return ref.BinOp("add_wrap", "U32", base, ref.UnOp("to_u32_wrap", "U64", seed_expr))


def rt_i64(val: int, seed_expr: ref.Expr | None = None) -> ref.Expr:
    base = ref.Lit("I64", ref.wrap_int("I64", val))
    if seed_expr is None:
        return base
    return ref.BinOp("add_wrap", "I64", base, ref.UnOp("to_i64_wrap", "U64", seed_expr))


def rt_u128(val: int, seed_expr: ref.Expr | None = None) -> ref.Expr:
    base = ref.Lit("U128", ref.wrap_int("U128", val))
    if seed_expr is None:
        return base
    return ref.BinOp("add_wrap", "U128", base, ref.UnOp("to_u128", "U64", seed_expr))


def rt_i128(val: int, seed_expr: ref.Expr | None = None) -> ref.Expr:
    base = ref.Lit("I128", ref.wrap_int("I128", val))
    if seed_expr is None:
        return base
    return ref.BinOp("add_wrap", "I128", base, ref.UnOp("to_i128", "U64", seed_expr))


def rt_f32(bits: int, seed_expr: ref.Expr | None = None) -> ref.Expr:
    return ref.UnOp("f32_from_bits", "U32", rt_u32(bits, seed_expr))


def rt_f64(bits: int, seed_expr: ref.Expr | None = None) -> ref.Expr:
    return ref.UnOp("f64_from_bits", "U64", rt_u64(bits, seed_expr))


def rt_dec(attos: int, seed_expr: ref.Expr | None = None) -> ref.Expr:
    return ref.UnOp("dec_from_attos", "I128", rt_i128(attos, seed_expr))


def rt_simd(kind: str, bits: int, seed_expr: ref.Expr | None = None) -> ref.Expr:
    return ref.UnOp("simd_from_u128_bits", kind, rt_u128(bits, seed_expr))


def rt_str(s: str, seed_expr: ref.Expr | None = None) -> ref.Expr:
    base = ref.Lit("Str", s)
    if seed_expr is None:
        return base
    # Runtime-dependent empty suffix so LLVM cannot constant-fold string literals
    empty_if_zero = ref.IfExpr(
        ref.BinOp("eq", "U64", seed_expr, ref.Lit("U64", 0)),
        ref.Block((), ref.Lit("Str", "")),
        ref.Block((), ref.Lit("Str", "!")),
    )
    return ref.BinOp("str_concat", "Str", base, empty_if_zero)


# ---------------------------------------------------------------------------
# Type declarations shared across Helper.roc and app.roc
# ---------------------------------------------------------------------------

BIG_ENUM_COUNT = 264


def build_type_decls(rng: random.Random) -> tuple[ref.TypeDecl, ...]:
    # Randomize PadRec field ordering to stress struct padding/alignment every seed
    pad_fields = [
        ("a", ref.ScalarTy("U8")),
        ("b", ref.ScalarTy("U64")),
        ("c", ref.ScalarTy("U8")),
        ("d", ref.ScalarTy("U128")),
        ("e", ref.ScalarTy("U16")),
        ("s", ref.ScalarTy("Str")),
    ]
    rng.shuffle(pad_fields)

    pad_rec = ref.AliasRecDecl("PadRec", tuple(pad_fields))

    wide_rec = ref.NomRecDecl("WideRec", (
        ("f_u8", ref.ScalarTy("U8")),
        ("f_z0", ref.ScalarTy("Unit")),
        ("f_u16", ref.ScalarTy("U16")),
        ("f_u32", ref.ScalarTy("U32")),
        ("f_i64", ref.ScalarTy("I64")),
        ("f_u64", ref.ScalarTy("U64")),
        ("f_u128", ref.ScalarTy("U128")),
        ("f_i128", ref.ScalarTy("I128")),
        ("f_f32", ref.ScalarTy("F32")),
        ("f_f64", ref.ScalarTy("F64")),
        ("f_dec", ref.ScalarTy("Dec")),
        ("f_v8", ref.ScalarTy("U8x16")),
        ("f_v16", ref.ScalarTy("I16x8")),
        ("f_str", ref.ScalarTy("Str")),
        ("f_list", ref.ListTy(ref.ScalarTy("U64"))),
        ("f_zbox", ref.BoxTy(ref.ScalarTy("Unit"))),
        ("f_pad", ref.NamedTy("PadRec")),
    ))

    zst_rec = ref.AliasRecDecl("ZstRec", (
        ("a", ref.ScalarTy("Unit")),
        ("b", ref.ScalarTy("U8")),
        ("c", ref.ScalarTy("Unit")),
        ("d", ref.ScalarTy("U128")),
        ("e", ref.ScalarTy("Str")),
        ("f", ref.ScalarTy("Unit")),
    ))

    wrap_zst = ref.NomWrapDecl("WrapZst", "WrapZst", (ref.ScalarTy("Unit"),))
    wrap_big = ref.NomWrapDecl("WrapBig", "WrapBig", (ref.ScalarTy("U128"), ref.ScalarTy("Str")))

    nest_val = ref.AliasTryDecl(
        "NestVal",
        ok_variants=(
            ref.TagVariant("A", (ref.ScalarTy("U8"),)),
            ref.TagVariant("B", (ref.ScalarTy("U128"), ref.ScalarTy("Str"))),
            ref.TagVariant("C", (ref.RecordTy((
                ("x", ref.ScalarTy("U8")),
                ("y", ref.ScalarTy("U64")),
                ("z", ref.ScalarTy("U8")),
            )),)),
        ),
        err_variants=(
            ref.TagVariant("E1", (ref.ScalarTy("Dec"),)),
            ref.TagVariant("E2", (ref.ScalarTy("U8"), ref.ScalarTy("U8"), ref.ScalarTy("U8"))),
            ref.TagVariant("E3", ()),
        ),
    )

    mix16 = ref.AliasTagDecl("Mix16", (
        ref.TagVariant("M0", ()),
        ref.TagVariant("M1", (ref.ScalarTy("U8"),)),
        ref.TagVariant("M2", (ref.ScalarTy("U16"), ref.ScalarTy("U8"))),
        ref.TagVariant("M3", (ref.ScalarTy("U32"),)),
        ref.TagVariant("M4", (ref.ScalarTy("I64"),)),
        ref.TagVariant("M5", (ref.ScalarTy("U64"), ref.ScalarTy("Unit"))),
        ref.TagVariant("M6", (ref.ScalarTy("U128"),)),
        ref.TagVariant("M7", (ref.ScalarTy("I128"),)),
        ref.TagVariant("M8", (ref.ScalarTy("Dec"),)),
        ref.TagVariant("M9", (ref.ScalarTy("U8x16"),)),
        ref.TagVariant("M10", (ref.ScalarTy("Str"),)),
        ref.TagVariant("M11", (ref.NamedTy("PadRec"),)),
        ref.TagVariant("M12", (ref.NamedTy("ZstRec"),)),
        ref.TagVariant("M13", (ref.NamedTy("NestVal"),)),
        ref.TagVariant("M14", (ref.NamedTy("WrapZst"), ref.NamedTy("WrapBig"))),
        ref.TagVariant("M15", (ref.ListTy(ref.ScalarTy("U64")),)),
    ))

    big_enum = ref.AliasTagDecl(
        "BigEnum",
        tuple(ref.TagVariant(f"T{i}", ()) for i in range(BIG_ENUM_COUNT)),
    )

    return (pad_rec, wide_rec, zst_rec, wrap_zst, wrap_big, nest_val, mix16, big_enum)


# ---------------------------------------------------------------------------
# Compositional expression & aggregate synthesizer
# ---------------------------------------------------------------------------

class Synth:
    """Compositional typed AST builder shared across Helper.roc and app.roc."""

    def __init__(self, rng: random.Random, types: tuple[ref.TypeDecl, ...], in_helper: bool):
        self.rng = rng
        self.types = {t.name: t for t in types}
        self.in_helper = in_helper
        self._counter = 0

    def fresh(self, prefix: str = "v") -> str:
        self._counter += 1
        return f"{prefix}_{self._counter}"

    def nom(self, name: str) -> str:
        return name if self.in_helper else f"Helper.{name}"

    def _pick_var(self, env: dict[str, tuple[ref.Ty, bool]], want: ref.Ty) -> ref.Expr | None:
        cands = [
            ref.Var(k, is_mut)
            for k, (t, is_mut) in env.items()
            if t == want
        ]
        if not cands:
            return None
        return self.rng.choice(cands)

    def gen_expr(self, ty: ref.Ty, env: dict[str, tuple[ref.Ty, bool]], seed_expr: ref.Expr | None, depth: int = 2) -> ref.Expr:
        # Sometimes reuse an in-scope variable of the exact type
        if depth <= 0 or self.rng.random() < 0.35:
            v = self._pick_var(env, ty)
            if v is not None:
                return v

        if isinstance(ty, ref.ScalarTy):
            return self._gen_scalar(ty.name, env, seed_expr, depth)
        if isinstance(ty, ref.NamedTy):
            return self._gen_named(ty.name, env, seed_expr, depth)
        if isinstance(ty, ref.ListTy):
            if ty.elem == ref.ScalarTy("Unit"):
                n = self.rng.randint(1, 4)
                return ref.ListLit(ty.elem, tuple(ref.Lit("Unit", ref.UNIT) for _ in range(n)))
            n = self.rng.randint(1, 3)
            elems = tuple(self.gen_expr(ty.elem, env, seed_expr, max(0, depth - 1)) for _ in range(n))
            lst: ref.Expr = ref.ListLit(ty.elem, elems)
            if depth > 0 and self.rng.random() < 0.5:
                lst = ref.ListAppend(lst, self.gen_expr(ty.elem, env, seed_expr, max(0, depth - 1)))
            return lst
        if isinstance(ty, ref.BoxTy):
            return ref.BoxNew(self.gen_expr(ty.elem, env, seed_expr, max(0, depth - 1)))
        if isinstance(ty, ref.TupleTy):
            return ref.TupleLit(tuple(self.gen_expr(e, env, seed_expr, max(0, depth - 1)) for e in ty.elems))
        if isinstance(ty, ref.RecordTy):
            return ref.RecLit(tuple((k, self.gen_expr(ft, env, seed_expr, max(0, depth - 1))) for k, ft in ty.fields))
        raise TypeError(f"cannot gen_expr for {ty!r}")

    def _gen_scalar(self, name: str, env: dict[str, tuple[ref.Ty, bool]], seed_expr: ref.Expr | None, depth: int) -> ref.Expr:
        if name == "Unit":
            return ref.Lit("Unit", ref.UNIT)
        if name == "Bool":
            if depth > 0 and self.rng.random() < 0.5:
                a = self.gen_expr(ref.ScalarTy("U64"), env, seed_expr, depth - 1)
                b = self.gen_expr(ref.ScalarTy("U64"), env, seed_expr, depth - 1)
                return ref.BinOp(self.rng.choice(["lt", "gt", "eq", "neq"]), "U64", a, b)
            return ref.Lit("Bool", self.rng.choice([True, False]))

        if name in ref.INT_SPECS:
            if depth > 0 and self.rng.random() < 0.65:
                op = self.rng.choice(["add_wrap", "sub_wrap", "mul_wrap", "bit_xor"])
                a = self.gen_expr(ref.ScalarTy(name), env, seed_expr, depth - 1)
                b = self.gen_expr(ref.ScalarTy(name), env, seed_expr, depth - 1)
                return ref.BinOp(op, name, a, b)
            if name == "U8":
                return rt_u8(_rand_u8(self.rng), seed_expr)
            if name == "U16":
                return rt_u16(_rand_u16(self.rng), seed_expr)
            if name == "U32":
                return rt_u32(_rand_u32(self.rng), seed_expr)
            if name == "U64":
                return rt_u64(_rand_u64(self.rng), seed_expr)
            if name == "I64":
                return rt_i64(_rand_i64(self.rng), seed_expr)
            if name == "U128":
                return rt_u128(_rand_u128(self.rng), seed_expr)
            if name == "I128":
                return rt_i128(_rand_i128(self.rng), seed_expr)

        if name == "F32":
            if depth > 0 and self.rng.random() < 0.6:
                op = self.rng.choice(["f_add", "f_sub", "f_mul"])
                a = self.gen_expr(ref.ScalarTy("F32"), env, seed_expr, depth - 1)
                b = self.gen_expr(ref.ScalarTy("F32"), env, seed_expr, depth - 1)
                return ref.BinOp(op, "F32", a, b)
            return rt_f32(_rand_f32_bits(self.rng), seed_expr)

        if name == "F64":
            if depth > 0 and self.rng.random() < 0.6:
                op = self.rng.choice(["f_add", "f_sub", "f_mul"])
                a = self.gen_expr(ref.ScalarTy("F64"), env, seed_expr, depth - 1)
                b = self.gen_expr(ref.ScalarTy("F64"), env, seed_expr, depth - 1)
                return ref.BinOp(op, "F64", a, b)
            return rt_f64(_rand_f64_bits(self.rng), seed_expr)

        if name == "Dec":
            if depth > 0 and self.rng.random() < 0.55:
                # Use dec_add / dec_sub / dec_mul on bounded literals so no overflow
                op = self.rng.choice(["dec_add", "dec_sub", "dec_mul"])
                a = rt_dec(_rand_dec_attos(self.rng), seed_expr)
                b = rt_dec(_rand_dec_attos(self.rng), seed_expr)
                return ref.BinOp(op, "Dec", a, b)
            return rt_dec(_rand_dec_attos(self.rng), seed_expr)

        if name in ("U8x16", "I16x8"):
            if depth > 0 and self.rng.random() < 0.65:
                choice = self.rng.randrange(3)
                a = self.gen_expr(ref.ScalarTy(name), env, seed_expr, depth - 1)
                if choice == 0:
                    b = self.gen_expr(ref.ScalarTy(name), env, seed_expr, depth - 1)
                    op = self.rng.choice(["simd_add_wrap", "simd_sub_wrap", "simd_xor", "simd_min", "simd_max"])
                    return ref.BinOp(op, name, a, b)
                if choice == 1:
                    lane = self.rng.randrange(ref.SIMD_SPEC[name][0])
                    if name == "U8x16":
                        val = rt_u8(_rand_u8(self.rng), seed_expr)
                    else:
                        val = ref.Lit("I16", self.rng.choice([-32000, -17, -1, 0, 1, 42, 32000]))
                    return ref.SimdLaneOp("with_lane", name, a, lane, val)
                if name == "U8x16":
                    return ref.SimdLaneOp("splat", "U8x16", None, 0, rt_u8(_rand_u8(self.rng), seed_expr))
                return ref.SimdLaneOp("splat", "I16x8", None, 0, ref.Lit("I16", self.rng.choice([-123, -1, 0, 7, 512])))
            return rt_simd(name, _rand_simd_bits(self.rng), seed_expr)

        if name == "Str":
            if depth > 0 and self.rng.random() < 0.45:
                a = self.gen_expr(ref.ScalarTy("Str"), env, seed_expr, depth - 1)
                b = rt_str(_rand_str(self.rng), seed_expr)
                return ref.BinOp("str_concat", "Str", a, b)
            return rt_str(_rand_str(self.rng), seed_expr)

        raise ValueError(f"unknown scalar {name}")

    def _gen_named(self, name: str, env: dict[str, tuple[ref.Ty, bool]], seed_expr: ref.Expr | None, depth: int) -> ref.Expr:
        decl = self.types[name]
        sub_d = max(0, depth - 1)
        if isinstance(decl, ref.AliasRecDecl):
            return ref.RecLit(tuple((k, self.gen_expr(ft, env, seed_expr, sub_d)) for k, ft in decl.fields))
        if isinstance(decl, ref.NomRecDecl):
            return ref.RecLit(
                tuple((k, self.gen_expr(ft, env, seed_expr, sub_d)) for k, ft in decl.fields),
                nom_type=self.nom(decl.name),
            )
        if isinstance(decl, ref.NomWrapDecl):
            args = tuple(self.gen_expr(pt, env, seed_expr, sub_d) for pt in decl.payload)
            return ref.TagLit(decl.tag, args, nom_prefix=self.nom(decl.name))
        if isinstance(decl, ref.AliasTryDecl):
            if self.rng.random() < 0.55:
                v = self.rng.choice(decl.ok_variants)
                inner = ref.TagLit(v.tag, tuple(self.gen_expr(pt, env, seed_expr, sub_d) for pt in v.payload))
                return ref.TagLit("Ok", (inner,))
            v = self.rng.choice(decl.err_variants)
            inner = ref.TagLit(v.tag, tuple(self.gen_expr(pt, env, seed_expr, sub_d) for pt in v.payload))
            return ref.TagLit("Err", (inner,))
        if isinstance(decl, ref.AliasTagDecl):
            if decl.name == "BigEnum":
                idx = self.rng.choice([0, 1, 17, 127, 128, 254, 255, 256, 263, self.rng.randrange(BIG_ENUM_COUNT)])
                return ref.TagLit(f"T{idx}", ())
            v = self.rng.choice(decl.variants)
            return ref.TagLit(v.tag, tuple(self.gen_expr(pt, env, seed_expr, sub_d) for pt in v.payload))
        raise TypeError(f"unknown decl {decl!r}")


# ---------------------------------------------------------------------------
# Helper.roc compositional function builders
# ---------------------------------------------------------------------------

def _fmt_pad_expr(p: ref.Expr) -> ref.Expr:
    return ref.StrInterp((
        ref.UnOp("to_str", "U8", ref.FieldAccess(p, "a")), ":",
        ref.UnOp("to_str", "U64", ref.FieldAccess(p, "b")), ":",
        ref.UnOp("to_str", "U8", ref.FieldAccess(p, "c")), ":",
        ref.UnOp("to_str", "U128", ref.FieldAccess(p, "d")), ":",
        ref.UnOp("to_str", "U16", ref.FieldAccess(p, "e")), ":",
        ref.FieldAccess(p, "s"),
    ))


def _build_formatters(types: tuple[ref.TypeDecl, ...]) -> list[ref.FuncDef]:
    """Deterministic formatters in Helper.roc observing every byte/field."""
    # fmt_pad : PadRec -> Str
    fmt_pad = ref.FuncDef(
        "fmt_pad",
        (("p", ref.NamedTy("PadRec")),),
        ref.ScalarTy("Str"),
        ref.Block((), _fmt_pad_expr(ref.Var("p"))),
        category="fmt",
    )

    # fmt_zst : ZstRec -> Str
    z = ref.Var("z")
    fmt_zst = ref.FuncDef(
        "fmt_zst",
        (("z", ref.NamedTy("ZstRec")),),
        ref.ScalarTy("Str"),
        ref.Block(
            (
                ref.LetUnit(ref.FieldAccess(z, "a")),
                ref.LetUnit(ref.FieldAccess(z, "c")),
                ref.LetUnit(ref.FieldAccess(z, "f")),
            ),
            ref.StrInterp((
                ref.UnOp("to_str", "U8", ref.FieldAccess(z, "b")), "|",
                ref.UnOp("to_str", "U128", ref.FieldAccess(z, "d")), "|",
                ref.FieldAccess(z, "e"),
            )),
        ),
        category="fmt",
    )

    # fmt_wide : WideRec -> Str
    w = ref.Var("w")
    fmt_wide = ref.FuncDef(
        "fmt_wide",
        (("w", ref.NamedTy("WideRec")),),
        ref.ScalarTy("Str"),
        ref.Block(
            (
                ref.LetUnit(ref.FieldAccess(w, "f_z0")),
                ref.LetUnit(ref.BoxUnbox(ref.FieldAccess(w, "f_zbox"))),
            ),
            ref.StrInterp((
                ref.UnOp("to_str", "U8", ref.FieldAccess(w, "f_u8")), ",",
                ref.UnOp("to_str", "U16", ref.FieldAccess(w, "f_u16")), ",",
                ref.UnOp("to_str", "U32", ref.FieldAccess(w, "f_u32")), ",",
                ref.UnOp("to_str", "I64", ref.FieldAccess(w, "f_i64")), ",",
                ref.UnOp("to_str", "U64", ref.FieldAccess(w, "f_u64")), ",",
                ref.UnOp("to_str", "U128", ref.FieldAccess(w, "f_u128")), ",",
                ref.UnOp("to_str", "I128", ref.FieldAccess(w, "f_i128")), ",",
                ref.UnOp("to_str", "U32", ref.UnOp("f32_to_bits", "F32", ref.FieldAccess(w, "f_f32"))), ",",
                ref.UnOp("to_str", "U64", ref.UnOp("f64_to_bits", "F64", ref.FieldAccess(w, "f_f64"))), ",",
                ref.UnOp("to_str", "I128", ref.UnOp("dec_to_attos", "Dec", ref.FieldAccess(w, "f_dec"))), ",",
                ref.UnOp("to_str", "U128", ref.UnOp("simd_to_u128_bits", "U8x16", ref.FieldAccess(w, "f_v8"))), ",",
                ref.UnOp("to_str", "U128", ref.UnOp("simd_to_u128_bits", "I16x8", ref.FieldAccess(w, "f_v16"))), ",",
                ref.FieldAccess(w, "f_str"), ",",
                ref.UnOp("to_str", "U64", ref.UnOp("list_len", "List", ref.FieldAccess(w, "f_list"))), ",",
                ref.Call("Helper", "fmt_pad", (ref.FieldAccess(w, "f_pad"),)),
            )),
        ),
        category="fmt",
    )

    # fmt_nest : NestVal -> Str
    nv = ref.Var("nv")
    fmt_nest = ref.FuncDef(
        "fmt_nest",
        (("nv", ref.NamedTy("NestVal")),),
        ref.ScalarTy("Str"),
        ref.Block(
            (),
            ref.MatchTag(
                nv,
                arms=(
                    ref.TagArm(
                        ref.PatTag("Ok", (ref.PatTag("A", (ref.PatVar("u"),)),)),
                        ref.Block((), ref.StrInterp(("OkA(", ref.UnOp("to_str", "U8", ref.Var("u")), ")"))),
                    ),
                    ref.TagArm(
                        ref.PatTag("Ok", (ref.PatTag("B", (ref.PatVar("n"), ref.PatVar("s"))),)),
                        ref.Block((), ref.StrInterp(("OkB(", ref.UnOp("to_str", "U128", ref.Var("n")), ",", ref.Var("s"), ")"))),
                    ),
                    ref.TagArm(
                        ref.PatTag("Ok", (ref.PatTag("C", (ref.PatRec((("x", ref.PatVar("x")), ("y", ref.PatVar("y")), ("z", ref.PatVar("z")))),)),)),
                        ref.Block((), ref.StrInterp((
                            "OkC(",
                            ref.UnOp("to_str", "U8", ref.Var("x")), ",",
                            ref.UnOp("to_str", "U64", ref.Var("y")), ",",
                            ref.UnOp("to_str", "U8", ref.Var("z")), ")",
                        ))),
                    ),
                    ref.TagArm(
                        ref.PatTag("Err", (ref.PatTag("E1", (ref.PatVar("d"),)),)),
                        ref.Block((), ref.StrInterp(("Err1(", ref.UnOp("to_str", "I128", ref.UnOp("dec_to_attos", "Dec", ref.Var("d"))), ")"))),
                    ),
                    ref.TagArm(
                        ref.PatTag("Err", (ref.PatTag("E2", (ref.PatVar("a"), ref.PatVar("b"), ref.PatVar("c"))),)),
                        ref.Block((), ref.StrInterp((
                            "Err2(",
                            ref.UnOp("to_str", "U8", ref.Var("a")), ",",
                            ref.UnOp("to_str", "U8", ref.Var("b")), ",",
                            ref.UnOp("to_str", "U8", ref.Var("c")), ")",
                        ))),
                    ),
                    ref.TagArm(
                        ref.PatTag("Err", (ref.PatTag("E3", ()),)),
                        ref.Block((), ref.Lit("Str", "Err3")),
                    ),
                ),
            ),
        ),
        category="fmt",
    )

    # fmt_mix16 : Mix16 -> Str
    mx = ref.Var("mx")
    fmt_mix16 = ref.FuncDef(
        "fmt_mix16",
        (("mx", ref.NamedTy("Mix16")),),
        ref.ScalarTy("Str"),
        ref.Block(
            (),
            ref.MatchTag(
                mx,
                arms=(
                    ref.TagArm(ref.PatTag("M0"), ref.Block((), ref.Lit("Str", "M0"))),
                    ref.TagArm(ref.PatTag("M1", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M1:", ref.UnOp("to_str", "U8", ref.Var("v")))))),
                    ref.TagArm(ref.PatTag("M2", (ref.PatVar("a"), ref.PatVar("b"))), ref.Block((), ref.StrInterp(("M2:", ref.UnOp("to_str", "U16", ref.Var("a")), "/", ref.UnOp("to_str", "U8", ref.Var("b")))))),
                    ref.TagArm(ref.PatTag("M3", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M3:", ref.UnOp("to_str", "U32", ref.Var("v")))))),
                    ref.TagArm(ref.PatTag("M4", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M4:", ref.UnOp("to_str", "I64", ref.Var("v")))))),
                    ref.TagArm(ref.PatTag("M5", (ref.PatVar("v"), ref.PatUnit())), ref.Block((), ref.StrInterp(("M5:", ref.UnOp("to_str", "U64", ref.Var("v")))))),
                    ref.TagArm(ref.PatTag("M6", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M6:", ref.UnOp("to_str", "U128", ref.Var("v")))))),
                    ref.TagArm(ref.PatTag("M7", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M7:", ref.UnOp("to_str", "I128", ref.Var("v")))))),
                    ref.TagArm(ref.PatTag("M8", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M8:", ref.UnOp("to_str", "I128", ref.UnOp("dec_to_attos", "Dec", ref.Var("v"))))))),
                    ref.TagArm(ref.PatTag("M9", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M9:", ref.UnOp("to_str", "U128", ref.UnOp("simd_to_u128_bits", "U8x16", ref.Var("v"))))))),
                    ref.TagArm(ref.PatTag("M10", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M10:", ref.Var("v"))))),
                    ref.TagArm(ref.PatTag("M11", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M11:", ref.Call("Helper", "fmt_pad", (ref.Var("v"),)))))),
                    ref.TagArm(ref.PatTag("M12", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M12:", ref.Call("Helper", "fmt_zst", (ref.Var("v"),)))))),
                    ref.TagArm(ref.PatTag("M13", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M13:", ref.Call("Helper", "fmt_nest", (ref.Var("v"),)))))),
                    ref.TagArm(
                        ref.PatTag("M14", (
                            ref.PatTag("WrapZst", (ref.PatUnit(),), nom_prefix="WrapZst"),
                            ref.PatTag("WrapBig", (ref.PatVar("bn"), ref.PatVar("bs")), nom_prefix="WrapBig"),
                        )),
                        ref.Block((), ref.StrInterp(("M14:", ref.UnOp("to_str", "U128", ref.Var("bn")), ":", ref.Var("bs")))),
                    ),
                    ref.TagArm(ref.PatTag("M15", (ref.PatVar("v"),)), ref.Block((), ref.StrInterp(("M15:", ref.UnOp("to_str", "U64", ref.UnOp("list_len", "List", ref.Var("v"))))))),
                ),
            ),
        ),
        category="fmt",
    )
    return [fmt_pad, fmt_zst, fmt_wide, fmt_nest, fmt_mix16]


def _build_wide_abi_funcs(rng: random.Random, synth: Synth) -> list[ref.FuncDef]:
    """Generate two 10-to-14 parameter out-of-line functions returning large sret aggregates."""
    # Function 1: wide_abi_rec — 14 mixed-type parameters returning WideRec (sret)
    base_params: list[tuple[str, ref.Ty]] = [
        ("p_u8", ref.ScalarTy("U8")),
        ("p_z0", ref.ScalarTy("Unit")),
        ("p_u16", ref.ScalarTy("U16")),
        ("p_u32", ref.ScalarTy("U32")),
        ("p_i64", ref.ScalarTy("I64")),
        ("p_u64", ref.ScalarTy("U64")),
        ("p_u128", ref.ScalarTy("U128")),
        ("p_i128", ref.ScalarTy("I128")),
        ("p_f32", ref.ScalarTy("F32")),
        ("p_f64", ref.ScalarTy("F64")),
        ("p_dec", ref.ScalarTy("Dec")),
        ("p_v8", ref.ScalarTy("U8x16")),
        ("p_v16", ref.ScalarTy("I16x8")),
        ("p_str", ref.ScalarTy("Str")),
        ("p_lst", ref.ListTy(ref.ScalarTy("U64"))),
        ("p_pad", ref.NamedTy("PadRec")),
        ("p_nv", ref.NamedTy("NestVal")),
    ]
    # Keep 12-14 params by shuffling non-essential ones while guaranteeing all scalar/SIMD/aggregate kinds appear
    # Actually keep a shuffled subset of size 11-14, always including the core fields needed to build WideRec!
    # Even simpler: shuffle ALL 14 distinct parameter slots!
    chosen_params = [
        ("p_u8", ref.ScalarTy("U8")),
        ("p_z0", ref.ScalarTy("Unit")),
        ("p_u16", ref.ScalarTy("U16")),
        ("p_u32", ref.ScalarTy("U32")),
        ("p_i64", ref.ScalarTy("I64")),
        ("p_u64", ref.ScalarTy("U64")),
        ("p_u128", ref.ScalarTy("U128")),
        ("p_i128", ref.ScalarTy("I128")),
        ("p_f32", ref.ScalarTy("F32")),
        ("p_f64", ref.ScalarTy("F64")),
        ("p_dec", ref.ScalarTy("Dec")),
        ("p_v8", ref.ScalarTy("U8x16")),
        ("p_v16", ref.ScalarTy("I16x8")),
        ("p_str", ref.ScalarTy("Str")),
        ("p_lst", ref.ListTy(ref.ScalarTy("U64"))),
        ("p_pad", ref.NamedTy("PadRec")),
    ]
    # Pick 12..14 parameters in random order! (Wait: let's keep 14 params in random order so every ABI class is in every call!)
    # Actually vary between 10..14 by keeping 10 core + 0..4 extras in random order!
    extra_pool = [
        ("p_nv", ref.NamedTy("NestVal")),
        ("p_wz", ref.NamedTy("WrapZst")),
    ]
    n_drop = rng.randint(0, 2)
    params1 = list(chosen_params[:14 - n_drop]) + extra_pool[:rng.randint(0, 2)]
    rng.shuffle(params1)
    pnames1 = {k for k, _ in params1}

    def p_or(name: str, fallback: ref.Expr) -> ref.Expr:
        return ref.Var(name) if name in pnames1 else fallback

    stmts1: list[ref.Stmt] = []
    if "p_z0" in pnames1:
        stmts1.append(ref.LetUnit(ref.Var("p_z0")))
    if "p_wz" in pnames1:
        stmts1.append(ref.LetUnit(ref.MatchTag(
            ref.Var("p_wz"),
            (ref.TagArm(ref.PatTag("WrapZst", (ref.PatVar("zu"),), nom_prefix="WrapZst"), ref.Block((), ref.Var("zu"))),),
        )))

    # Mix all parameters into WideRec fields using random ops
    u8_e = ref.BinOp("add_wrap", "U8", p_or("p_u8", ref.Lit("U8", 3)), ref.Lit("U8", rng.randint(1, 17)))
    u16_e = ref.BinOp("bit_xor", "U16", p_or("p_u16", ref.Lit("U16", 9)), ref.Lit("U16", rng.randint(1, 500)))
    u32_e = ref.BinOp("add_wrap", "U32", p_or("p_u32", ref.Lit("U32", 11)), ref.UnOp("f32_to_bits", "F32", p_or("p_f32", ref.UnOp("f32_from_bits", "U32", ref.Lit("U32", 0x3F800000)))))
    i64_e = ref.BinOp("sub_wrap", "I64", p_or("p_i64", ref.Lit("I64", -7)), ref.Lit("I64", rng.randint(-50, 50)))
    u64_e = ref.BinOp("add_wrap", "U64", p_or("p_u64", ref.Lit("U64", 13)), ref.UnOp("f64_to_bits", "F64", p_or("p_f64", ref.UnOp("f64_from_bits", "U64", ref.Lit("U64", 0x3FF0000000000000)))))
    u128_e = ref.BinOp("add_wrap", "U128", p_or("p_u128", ref.Lit("U128", 100)), ref.UnOp("simd_to_u128_bits", "U8x16", p_or("p_v8", ref.UnOp("simd_from_u128_bits", "U8x16", ref.Lit("U128", 5)))))
    i128_e = ref.BinOp("sub_wrap", "I128", p_or("p_i128", ref.Lit("I128", -100)), ref.UnOp("dec_to_attos", "Dec", p_or("p_dec", ref.UnOp("dec_from_attos", "I128", ref.Lit("I128", 0)))))
    f32_e = ref.BinOp(rng.choice(["f_add", "f_sub", "f_mul"]), "F32", p_or("p_f32", ref.UnOp("f32_from_bits", "U32", ref.Lit("U32", 0x3F800000))), ref.UnOp("f32_from_bits", "U32", ref.Lit("U32", _rand_f32_bits(rng))))
    f64_e = ref.BinOp(rng.choice(["f_add", "f_sub", "f_mul"]), "F64", p_or("p_f64", ref.UnOp("f64_from_bits", "U64", ref.Lit("U64", 0x3FF0000000000000))), ref.UnOp("f64_from_bits", "U64", ref.Lit("U64", _rand_f64_bits(rng))))
    dec_e = ref.BinOp(rng.choice(["dec_add", "dec_sub"]), "Dec", p_or("p_dec", ref.UnOp("dec_from_attos", "I128", ref.Lit("I128", 0))), ref.UnOp("dec_from_attos", "I128", ref.Lit("I128", _rand_dec_attos(rng))))
    v8_e = ref.BinOp(rng.choice(["simd_add_wrap", "simd_xor", "simd_min"]), "U8x16", p_or("p_v8", ref.UnOp("simd_from_u128_bits", "U8x16", ref.Lit("U128", 1))), ref.SimdLaneOp("splat", "U8x16", None, 0, u8_e))
    v16_e = ref.BinOp(rng.choice(["simd_sub_wrap", "simd_xor", "simd_max"]), "I16x8", p_or("p_v16", ref.UnOp("simd_from_u128_bits", "I16x8", ref.Lit("U128", 2))), ref.SimdLaneOp("splat", "I16x8", None, 0, ref.Lit("I16", rng.choice([-9, 5, 19]))))

    str_e: ref.Expr = ref.BinOp("str_concat", "Str", p_or("p_str", ref.Lit("Str", "w")), ref.Lit("Str", "_abi"))
    if "p_nv" in pnames1:
        str_e = ref.BinOp("str_concat", "Str", str_e, ref.Call("Helper", "fmt_nest", (ref.Var("p_nv"),)))
    lst_e = ref.ListAppend(p_or("p_lst", ref.ListLit(ref.ScalarTy("U64"), (ref.Lit("U64", 1),))), u64_e)
    pad_base = p_or("p_pad", ref.RecLit((
        ("a", u8_e), ("b", u64_e), ("c", ref.Lit("U8", 2)), ("d", u128_e), ("e", u16_e), ("s", str_e),
    )))
    pad_e = ref.RecUpdate(pad_base, (("a", u8_e), ("b", u64_e)))

    wide_ret = ref.RecLit(
        (
            ("f_u8", u8_e),
            ("f_z0", ref.Lit("Unit", ref.UNIT)),
            ("f_u16", u16_e),
            ("f_u32", u32_e),
            ("f_i64", i64_e),
            ("f_u64", u64_e),
            ("f_u128", u128_e),
            ("f_i128", i128_e),
            ("f_f32", f32_e),
            ("f_f64", f64_e),
            ("f_dec", dec_e),
            ("f_v8", v8_e),
            ("f_v16", v16_e),
            ("f_str", str_e),
            ("f_list", lst_e),
            ("f_zbox", ref.BoxNew(ref.Lit("Unit", ref.UNIT))),
            ("f_pad", pad_e),
        ),
        nom_type="WideRec",
    )

    fn1 = ref.FuncDef(
        "wide_abi_rec",
        tuple(params1),
        ref.NamedTy("WideRec"),
        ref.Block(tuple(stmts1), wide_ret),
        category="wide-abi",
    )

    # Function 2: wide_abi_nest — 10 mixed parameters returning NestVal (sret nested tag union)
    params2 = [
        ("n_u8", ref.ScalarTy("U8")),
        ("n_z", ref.ScalarTy("Unit")),
        ("n_u32", ref.ScalarTy("U32")),
        ("n_i64", ref.ScalarTy("I64")),
        ("n_u128", ref.ScalarTy("U128")),
        ("n_dec", ref.ScalarTy("Dec")),
        ("n_v8", ref.ScalarTy("U8x16")),
        ("n_str", ref.ScalarTy("Str")),
        ("n_pad", ref.NamedTy("PadRec")),
        ("n_nv", ref.NamedTy("NestVal")),
    ]
    rng.shuffle(params2)
    stmts2: list[ref.Stmt] = [ref.LetUnit(ref.Var("n_z"))]
    sel = ref.BinOp("bit_and", "U8",
        ref.BinOp("add_wrap", "U8", ref.Var("n_u8"), ref.UnOp("to_u8_wrap", "U32", ref.Var("n_u32"))),
        ref.Lit("U8", 3),
    )
    lane0 = ref.SimdLaneOp("get_lane", "U8x16", ref.Var("n_v8"), rng.randrange(16), None)
    body2 = ref.MatchInt(
        sel,
        "U8",
        arms=(
            (0, ref.Block((), ref.TagLit("Ok", (ref.TagLit("B", (
                ref.BinOp("add_wrap", "U128", ref.Var("n_u128"), ref.FieldAccess(ref.Var("n_pad"), "d")),
                ref.BinOp("str_concat", "Str", ref.Var("n_str"), ref.Call("Helper", "fmt_nest", (ref.Var("n_nv"),))),
            )),)))),
            (1, ref.Block((), ref.TagLit("Ok", (ref.TagLit("C", (ref.RecLit((
                ("x", lane0),
                ("y", ref.BinOp("add_wrap", "U64", ref.FieldAccess(ref.Var("n_pad"), "b"), ref.UnOp("to_u64_wrap", "I64", ref.Var("n_i64")))),
                ("z", ref.Var("n_u8")),
            )),)),)))),
            (2, ref.Block((), ref.TagLit("Err", (ref.TagLit("E1", (ref.BinOp("dec_add", "Dec", ref.Var("n_dec"), ref.UnOp("dec_from_attos", "I128", ref.Lit("I128", 5 * ref.DEC_SCALE))),)),)))),
        ),
        default=ref.Block((), ref.TagLit("Err", (ref.TagLit("E2", (ref.Var("n_u8"), lane0, ref.FieldAccess(ref.Var("n_pad"), "a"))),))),
    )
    fn2 = ref.FuncDef(
        "wide_abi_nest",
        tuple(params2),
        ref.NamedTy("NestVal"),
        ref.Block(tuple(stmts2), body2),
        category="wide-abi",
    )
    return [fn1, fn2]


def _build_tail_and_mutual_funcs(rng: random.Random) -> list[ref.FuncDef]:
    """Self-tail-recursive and mutually tail-recursive functions passing large aggregates."""
    # tail_agg : U64, WideRec, NestVal, PadRec, Str, U8x16, Dec, U64 -> WideRec
    step_suffix = rng.choice([":t", "/r", "_m"])
    tail_fn = ref.FuncDef(
        "tail_agg",
        (
            ("n", ref.ScalarTy("U64")),
            ("acc", ref.NamedTy("WideRec")),
            ("nv", ref.NamedTy("NestVal")),
            ("pad", ref.NamedTy("PadRec")),
            ("tag", ref.ScalarTy("Str")),
            ("vec", ref.ScalarTy("U8x16")),
            ("dc", ref.ScalarTy("Dec")),
            ("salt", ref.ScalarTy("U64")),
        ),
        ref.NamedTy("WideRec"),
        ref.Block(
            (),
            ref.IfExpr(
                ref.BinOp("eq", "U64", ref.Var("n"), ref.Lit("U64", 0)),
                ref.Block((), ref.RecUpdate(ref.Var("acc"), (
                    ("f_str", ref.BinOp("str_concat", "Str", ref.FieldAccess(ref.Var("acc"), "f_str"), ref.BinOp("str_concat", "Str", ref.Var("tag"), ref.Call("Helper", "fmt_nest", (ref.Var("nv"),))))),
                    ("f_pad", ref.Var("pad")),
                    ("f_v8", ref.BinOp("simd_xor", "U8x16", ref.FieldAccess(ref.Var("acc"), "f_v8"), ref.Var("vec"))),
                    ("f_dec", ref.BinOp("dec_add", "Dec", ref.FieldAccess(ref.Var("acc"), "f_dec"), ref.Var("dc"))),
                    ("f_u64", ref.BinOp("add_wrap", "U64", ref.FieldAccess(ref.Var("acc"), "f_u64"), ref.Var("salt"))),
                ))),
                ref.Block(
                    (
                        ref.Let("next_acc", None, ref.RecUpdate(ref.Var("acc"), (
                            ("f_u8", ref.BinOp("add_wrap", "U8", ref.FieldAccess(ref.Var("acc"), "f_u8"), ref.Lit("U8", 3))),
                            ("f_u64", ref.BinOp("add_wrap", "U64", ref.FieldAccess(ref.Var("acc"), "f_u64"), ref.Var("n"))),
                            ("f_str", ref.BinOp("str_concat", "Str", ref.FieldAccess(ref.Var("acc"), "f_str"), ref.Lit("Str", step_suffix))),
                            ("f_list", ref.ListAppend(ref.FieldAccess(ref.Var("acc"), "f_list"), ref.Var("n"))),
                        ))),
                        ref.Let("next_pad", None, ref.RecUpdate(ref.Var("pad"), (
                            ("b", ref.BinOp("add_wrap", "U64", ref.FieldAccess(ref.Var("pad"), "b"), ref.Var("n"))),
                            ("d", ref.BinOp("add_wrap", "U128", ref.FieldAccess(ref.Var("pad"), "d"), ref.UnOp("to_u128", "U64", ref.Var("n")))),
                        ))),
                    ),
                    ref.Call("Helper", "tail_agg", (
                        ref.BinOp("sub_wrap", "U64", ref.Var("n"), ref.Lit("U64", 1)),
                        ref.Var("next_acc"),
                        ref.Var("nv"),
                        ref.Var("next_pad"),
                        ref.Var("tag"),
                        ref.BinOp("simd_add_wrap", "U8x16", ref.Var("vec"), ref.SimdLaneOp("splat", "U8x16", None, 0, ref.Lit("U8", 1))),
                        ref.BinOp("dec_add", "Dec", ref.Var("dc"), ref.UnOp("dec_from_attos", "I128", ref.Lit("I128", ref.DEC_SCALE // 4))),
                        ref.BinOp("add_wrap", "U64", ref.Var("salt"), ref.Lit("U64", 7)),
                    )),
                ),
            ),
        ),
        category="musttail",
    )

    # Mutual recursion: mut_even <-> mut_odd passing 8 args including PadRec, NestVal, ZstRec, I16x8
    mut_params = (
        ("n", ref.ScalarTy("U64")),
        ("pad", ref.NamedTy("PadRec")),
        ("nv", ref.NamedTy("NestVal")),
        ("zr", ref.NamedTy("ZstRec")),
        ("s", ref.ScalarTy("Str")),
        ("big", ref.ScalarTy("U128")),
        ("v16", ref.ScalarTy("I16x8")),
        ("acc", ref.ScalarTy("U64")),
    )
    mut_even = ref.FuncDef(
        "mut_even",
        mut_params,
        ref.NamedTy("NestVal"),
        ref.Block(
            (),
            ref.IfExpr(
                ref.BinOp("eq", "U64", ref.Var("n"), ref.Lit("U64", 0)),
                ref.Block((), ref.TagLit("Ok", (ref.TagLit("B", (
                    ref.BinOp("add_wrap", "U128", ref.Var("big"), ref.UnOp("simd_to_u128_bits", "I16x8", ref.Var("v16"))),
                    ref.StrInterp((ref.Var("s"), "|", ref.Call("Helper", "fmt_pad", (ref.Var("pad"),)), "|", ref.Call("Helper", "fmt_zst", (ref.Var("zr"),)), "|", ref.Call("Helper", "fmt_nest", (ref.Var("nv"),)), "|", ref.UnOp("to_str", "U64", ref.Var("acc")))),
                )),))),
                ref.Block(
                    (),
                    ref.Call("Helper", "mut_odd", (
                        ref.BinOp("sub_wrap", "U64", ref.Var("n"), ref.Lit("U64", 1)),
                        ref.RecUpdate(ref.Var("pad"), (("a", ref.BinOp("add_wrap", "U8", ref.FieldAccess(ref.Var("pad"), "a"), ref.Lit("U8", 1))),)),
                        ref.TagLit("Ok", (ref.TagLit("C", (ref.RecLit((
                            ("x", ref.FieldAccess(ref.Var("pad"), "a")),
                            ("y", ref.BinOp("add_wrap", "U64", ref.Var("acc"), ref.Var("n"))),
                            ("z", ref.FieldAccess(ref.Var("zr"), "b")),
                        )),)),)),
                        ref.RecUpdate(ref.Var("zr"), (("b", ref.BinOp("add_wrap", "U8", ref.FieldAccess(ref.Var("zr"), "b"), ref.Lit("U8", 2))),)),
                        ref.BinOp("str_concat", "Str", ref.Var("s"), ref.Lit("Str", "-E")),
                        ref.BinOp("add_wrap", "U128", ref.Var("big"), ref.UnOp("to_u128", "U64", ref.Var("n"))),
                        ref.BinOp("simd_add_wrap", "I16x8", ref.Var("v16"), ref.SimdLaneOp("splat", "I16x8", None, 0, ref.Lit("I16", 3))),
                        ref.BinOp("add_wrap", "U64", ref.Var("acc"), ref.Var("n")),
                    )),
                ),
            ),
        ),
        category="musttail",
    )

    mut_odd = ref.FuncDef(
        "mut_odd",
        mut_params,
        ref.NamedTy("NestVal"),
        ref.Block(
            (),
            ref.IfExpr(
                ref.BinOp("eq", "U64", ref.Var("n"), ref.Lit("U64", 0)),
                ref.Block((), ref.TagLit("Err", (ref.TagLit("E1", (
                    ref.UnOp("dec_from_attos", "I128", ref.UnOp("to_i128", "U64", ref.BinOp("add_wrap", "U64", ref.Var("acc"), ref.UnOp("str_len", "Str", ref.BinOp("str_concat", "Str", ref.Var("s"), ref.Call("Helper", "fmt_nest", (ref.Var("nv"),))))))),
                )),))),
                ref.Block(
                    (),
                    ref.Call("Helper", "mut_even", (
                        ref.BinOp("sub_wrap", "U64", ref.Var("n"), ref.Lit("U64", 1)),
                        ref.RecUpdate(ref.Var("pad"), (("b", ref.BinOp("add_wrap", "U64", ref.FieldAccess(ref.Var("pad"), "b"), ref.Lit("U64", 5))),)),
                        ref.TagLit("Err", (ref.TagLit("E2", (ref.FieldAccess(ref.Var("pad"), "a"), ref.FieldAccess(ref.Var("pad"), "c"), ref.FieldAccess(ref.Var("zr"), "b"))),)),
                        ref.RecUpdate(ref.Var("zr"), (("e", ref.BinOp("str_concat", "Str", ref.FieldAccess(ref.Var("zr"), "e"), ref.Lit("Str", "+o"))),)),
                        ref.BinOp("str_concat", "Str", ref.Var("s"), ref.Lit("Str", "-O")),
                        ref.BinOp("bit_xor", "U128", ref.Var("big"), ref.FieldAccess(ref.Var("zr"), "d")),
                        ref.BinOp("simd_sub_wrap", "I16x8", ref.Var("v16"), ref.SimdLaneOp("splat", "I16x8", None, 0, ref.Lit("I16", 1))),
                        ref.BinOp("add_wrap", "U64", ref.Var("acc"), ref.Lit("U64", 2)),
                    )),
                ),
            ),
        ),
        category="musttail",
    )
    return [tail_fn, mut_even, mut_odd]


def _build_slot_lifetime_and_str_funcs(rng: random.Random) -> list[ref.FuncDef]:
    """Stress SlotLifetimes.zig stack-coloring + deferred string-match captures + loops + break/return."""
    loop_limit = rng.randint(4, 7)
    break_at = rng.randint(3, loop_limit)
    early_ret_len = rng.randint(120, 400)

    # slot_loop_fn : WideRec, PadRec, NestVal, List(Str), U64 -> Str
    # Multiple large aggregate locals (>128 bytes) passed by address to out-of-line helpers,
    # reassigned across while + for loops, if/match joins, deferred string-match captures,
    # and break/return!
    stmts: list[ref.Stmt] = [
        ref.VarDecl("i", ref.ScalarTy("U64"), ref.Lit("U64", 0)),
        ref.VarDecl("w_a", ref.NamedTy("WideRec"), ref.Var("w0")),
        ref.VarDecl("w_b", ref.NamedTy("WideRec"), ref.Var("w0")),
        ref.VarDecl("p_a", ref.NamedTy("PadRec"), ref.Var("p0")),
        ref.VarDecl("nv_a", ref.NamedTy("NestVal"), ref.Var("nv0")),
        ref.VarDecl("log", ref.ScalarTy("Str"), ref.Lit("Str", "SL:")),
        ref.WhileLoop(
            ref.BinOp("lt", "U64", ref.Var("i", True), ref.BinOp("add_wrap", "U64", ref.Lit("U64", loop_limit), ref.Var("z"))),
            (
                ref.VarAssign("i", ref.BinOp("add_wrap", "U64", ref.Var("i", True), ref.Lit("U64", 1))),
                # Two distinct large aggregate locals built in alternating branches to force overlapping slots
                ref.IfStmt(
                    ref.BinOp("eq", "U64", ref.BinOp("bit_and", "U64", ref.Var("i", True), ref.Lit("U64", 1)), ref.Lit("U64", 1)),
                    (
                        ref.Let("tmp_p1", ref.NamedTy("PadRec"), ref.RecUpdate(ref.Var("p_a", True), (
                            ("b", ref.BinOp("add_wrap", "U64", ref.FieldAccess(ref.Var("p_a", True), "b"), ref.Var("i", True))),
                            ("s", ref.BinOp("str_concat", "Str", ref.FieldAccess(ref.Var("p_a", True), "s"), ref.Lit("Str", "_odd"))),
                        ))),
                        ref.Let("tmp_w1", ref.NamedTy("WideRec"), ref.RecUpdate(ref.Var("w_a", True), (
                            ("f_u64", ref.BinOp("add_wrap", "U64", ref.FieldAccess(ref.Var("w_a", True), "f_u64"), ref.Var("i", True))),
                            ("f_pad", ref.Var("tmp_p1")),
                            ("f_list", ref.ListAppend(ref.FieldAccess(ref.Var("w_a", True), "f_list"), ref.Var("i", True))),
                        ))),
                        ref.VarAssign("w_a", ref.Var("tmp_w1")),
                        ref.VarAssign("p_a", ref.Var("tmp_p1")),
                        ref.VarAssign("nv_a", ref.TagLit("Ok", (ref.TagLit("B", (
                            ref.FieldAccess(ref.Var("tmp_p1"), "d"),
                            ref.Call("Helper", "fmt_pad", (ref.Var("tmp_p1"),)),
                        )),))),
                    ),
                    (
                        ref.Let("tmp_w2", ref.NamedTy("WideRec"), ref.RecUpdate(ref.Var("w_b", True), (
                            ("f_u8", ref.BinOp("add_wrap", "U8", ref.FieldAccess(ref.Var("w_b", True), "f_u8"), ref.UnOp("to_u8_wrap", "U64", ref.Var("i", True)))),
                            ("f_str", ref.BinOp("str_concat", "Str", ref.FieldAccess(ref.Var("w_b", True), "f_str"), ref.Call("Helper", "fmt_nest", (ref.Var("nv_a", True),)))),
                        ))),
                        ref.VarAssign("w_b", ref.Var("tmp_w2")),
                        ref.VarAssign("nv_a", ref.TagLit("Err", (ref.TagLit("E1", (
                            ref.BinOp("dec_add", "Dec", ref.FieldAccess(ref.Var("tmp_w2"), "f_dec"), ref.UnOp("dec_from_attos", "I128", ref.Lit("I128", ref.DEC_SCALE))),
                        )),))),
                    ),
                ),
                # Deferred string-match capture inside the loop, calling out-of-line helpers and updating aggregates
                ref.Let("probe_s", ref.ScalarTy("Str"), ref.StrInterp((
                    "pre", ref.UnOp("to_str", "U64", ref.Var("i", True)), "mid", ref.FieldAccess(ref.Var("p_a", True), "s"),
                ))),
                ref.MatchStrStmt(
                    ref.Var("probe_s"),
                    arms=(
                        ref.StrPatStmtArm(
                            ref.StrPat(("pre", "mid", ""), ("cap_a", "cap_b")),
                            guard=ref.BinOp("gt", "U64", ref.UnOp("str_len", "Str", ref.Var("cap_b")), ref.Lit("U64", 1)),
                            stmts=(
                                ref.Let("cap_nv", ref.NamedTy("NestVal"), ref.TagLit("Ok", (ref.TagLit("B", (
                                    ref.FieldAccess(ref.Var("w_a", True), "f_u128"),
                                    ref.StrInterp((ref.Var("cap_a"), "#", ref.Var("cap_b"))),
                                )),))),
                                ref.VarAssign("log", ref.StrInterp((
                                    ref.Var("log", True), "|", ref.Call("Helper", "fmt_nest", (ref.Var("cap_nv"),)),
                                ))),
                            ),
                        ),
                    ),
                    default=(
                        ref.VarAssign("log", ref.BinOp("str_concat", "Str", ref.Var("log", True), ref.Lit("Str", "|miss"))),
                    ),
                ),
                ref.IfStmt(
                    ref.BinOp("eq", "U64", ref.Var("i", True), ref.Lit("U64", break_at)),
                    (ref.BreakStmt(),),
                    (),
                ),
            ),
        ),
        # Second loop (for loop over List(Str)) with deferred string-match captures and optional early return
        ref.ForLoop(
            "item",
            ref.Var("strs"),
            (
                ref.MatchStrStmt(
                    ref.Var("item"),
                    arms=(
                        ref.StrPatStmtArm(
                            ref.StrPat(("pre", "mid", "end"), ("sa", "sb")),
                            guard=None,
                            stmts=(
                                ref.Let("p_cap", ref.NamedTy("PadRec"), ref.RecUpdate(ref.Var("p_a", True), (("s", ref.StrInterp((ref.Var("sa"), "/", ref.Var("sb")))),))),
                                ref.VarAssign("log", ref.StrInterp((ref.Var("log", True), ";E=", ref.Call("Helper", "fmt_pad", (ref.Var("p_cap"),))))),
                            ),
                        ),
                        ref.StrPatStmtArm(
                            ref.StrPat(("", ":", ":", ""), ("ka", "kb", "kc")),
                            guard=ref.BinOp("gte", "U64", ref.UnOp("str_len", "Str", ref.Var("kb")), ref.Lit("U64", 2)),
                            stmts=(
                                ref.VarAssign("log", ref.StrInterp((ref.Var("log", True), ";K=", ref.Var("ka"), "~", ref.Var("kb"), "~", ref.Var("kc")))),
                            ),
                        ),
                    ),
                    default=(
                        ref.VarAssign("log", ref.StrInterp((ref.Var("log", True), ";D=", ref.Var("item")))),
                    ),
                ),
                ref.IfStmt(
                    ref.BinOp("gt", "U64", ref.UnOp("str_len", "Str", ref.Var("log", True)), ref.Lit("U64", early_ret_len)),
                    (
                        ref.ReturnStmt(ref.StrDropPrefix(
                            ref.StrInterp(("SLICE:", "EARLY:", ref.Var("log", True), ":", ref.Call("Helper", "fmt_wide", (ref.Var("w_a", True),)))),
                            "SLICE:",
                        )),
                    ),
                    (),
                ),
            ),
        ),
    ]

    slot_fn = ref.FuncDef(
        "slot_loop_fn",
        (
            ("w0", ref.NamedTy("WideRec")),
            ("p0", ref.NamedTy("PadRec")),
            ("nv0", ref.NamedTy("NestVal")),
            ("strs", ref.ListTy(ref.ScalarTy("Str"))),
            ("z", ref.ScalarTy("U64")),
        ),
        ref.ScalarTy("Str"),
        ref.Block(
            tuple(stmts),
            ref.StrDropPrefix(
                ref.StrInterp((
                    "SLICE:",
                    ref.Var("log", True),
                    "::WA=", ref.Call("Helper", "fmt_wide", (ref.Var("w_a", True),)),
                    "::WB=", ref.Call("Helper", "fmt_wide", (ref.Var("w_b", True),)),
                    "::NV=", ref.Call("Helper", "fmt_nest", (ref.Var("nv_a", True),)),
                )),
                "SLICE:",
            ),
        ),
        category="slot-lifetimes",
    )
    return [slot_fn]


def _build_hof_bigswitch_zst_funcs(rng: random.Random) -> list[ref.FuncDef]:
    """Higher-order closure dispatcher, BigEnum + sparse I64 switch + NestVal ==, and ZST wrapper ops."""
    # hof_dispatch: calls two closures with wide ABI & sret return inside a loop
    f_wide_ty = ref.FnTy(
        (
            ref.NamedTy("WideRec"), ref.NamedTy("NestVal"),
            ref.ScalarTy("U8"), ref.ScalarTy("U16"), ref.ScalarTy("U32"),
            ref.ScalarTy("I64"), ref.ScalarTy("U128"), ref.ScalarTy("Str"),
        ),
        ref.NamedTy("WideRec"),
    )
    f_nest_ty = ref.FnTy(
        (ref.NamedTy("PadRec"), ref.ScalarTy("Dec"), ref.ScalarTy("U8x16"), ref.ScalarTy("Unit")),
        ref.NamedTy("NestVal"),
    )
    hof_fn = ref.FuncDef(
        "hof_dispatch",
        (
            ("f_wide", f_wide_ty),
            ("f_nest", f_nest_ty),
            ("w0", ref.NamedTy("WideRec")),
            ("nv0", ref.NamedTy("NestVal")),
            ("rounds", ref.ScalarTy("U64")),
        ),
        ref.TupleTy((ref.NamedTy("WideRec"), ref.NamedTy("NestVal"))),
        ref.Block(
            (
                ref.VarDecl("k", ref.ScalarTy("U64"), ref.Lit("U64", 0)),
                ref.VarDecl("w", ref.NamedTy("WideRec"), ref.Var("w0")),
                ref.VarDecl("nv", ref.NamedTy("NestVal"), ref.Var("nv0")),
                ref.WhileLoop(
                    ref.BinOp("lt", "U64", ref.Var("k", True), ref.Var("rounds")),
                    (
                        ref.VarAssign("nv", ref.CallClosure(
                            ref.Var("f_nest"),
                            (
                                ref.FieldAccess(ref.Var("w", True), "f_pad"),
                                ref.FieldAccess(ref.Var("w", True), "f_dec"),
                                ref.FieldAccess(ref.Var("w", True), "f_v8"),
                                ref.Lit("Unit", ref.UNIT),
                            ),
                        )),
                        ref.VarAssign("w", ref.CallClosure(
                            ref.Var("f_wide"),
                            (
                                ref.Var("w", True),
                                ref.Var("nv", True),
                                ref.FieldAccess(ref.Var("w", True), "f_u8"),
                                ref.FieldAccess(ref.Var("w", True), "f_u16"),
                                ref.FieldAccess(ref.Var("w", True), "f_u32"),
                                ref.FieldAccess(ref.Var("w", True), "f_i64"),
                                ref.FieldAccess(ref.Var("w", True), "f_u128"),
                                ref.FieldAccess(ref.Var("w", True), "f_str"),
                            ),
                        )),
                        ref.VarAssign("k", ref.BinOp("add_wrap", "U64", ref.Var("k", True), ref.Lit("U64", 1))),
                    ),
                ),
            ),
            ref.TupleLit((ref.Var("w", True), ref.Var("nv", True))),
        ),
        category="hof-abi",
    )

    # big_enum_score : BigEnum -> U64 (switches over 20+ sparse tags across 0..263)
    picked_tags = sorted(set([0, 1, 127, 128, 255, 256, 263] + [rng.randrange(BIG_ENUM_COUNT) for _ in range(18)]))
    big_arms = tuple(
        ref.TagArm(ref.PatTag(f"T{t}"), ref.Block((), ref.Lit("U64", (t * 37 + 11) % 65521)))
        for t in picked_tags
    )
    big_enum_fn = ref.FuncDef(
        "big_enum_score",
        (("e", ref.NamedTy("BigEnum")),),
        ref.ScalarTy("U64"),
        ref.Block((), ref.MatchTag(ref.Var("e"), arms=big_arms, default=ref.Block((), ref.Lit("U64", 99991)))),
        category="big-switch",
    )

    # sparse_i64_switch : I64 -> Str
    sparse_keys = sorted(set([ref.I64_MIN, -1000000, -7, 0, 1, 42, 999999, ref.I64_MAX] + [rng.choice(SPARSE_I64_POOL) for _ in range(4)]))
    sparse_arms = tuple(
        (k, ref.Block((), ref.Lit("Str", f"K({k})")))
        for k in sparse_keys
    )
    sparse_fn = ref.FuncDef(
        "sparse_i64_switch",
        (("x", ref.ScalarTy("I64")),),
        ref.ScalarTy("Str"),
        ref.Block((), ref.MatchInt(ref.Var("x"), "I64", sparse_arms, ref.Block((), ref.StrInterp(("D(", ref.UnOp("to_str", "I64", ref.Var("x")), ")"))))),
        category="big-switch",
    )

    # nest_eq_check : NestVal, NestVal, List(NestVal) -> Str
    # Copies nested tag unions through records and lists and tests structural `==`
    # (stresses LLVM SROA / InstCombine discriminant & unwritten tail padding!)
    nest_eq_fn = ref.FuncDef(
        "nest_eq_check",
        (
            ("a", ref.NamedTy("NestVal")),
            ("b", ref.NamedTy("NestVal")),
            ("xs", ref.ListTy(ref.NamedTy("NestVal"))),
        ),
        ref.ScalarTy("Str"),
        ref.Block(
            (
                ref.Let("box_a", None, ref.RecLit((("pad0", ref.Lit("U8", 1)), ("v", ref.Var("a")), ("pad1", ref.Lit("U8", 2))))),
                ref.Let("box_b", None, ref.RecLit((("pad0", ref.Lit("U8", 1)), ("v", ref.Var("b")), ("pad1", ref.Lit("U8", 2))))),
                ref.Let("eq_direct", ref.ScalarTy("Bool"), ref.BinOp("eq", "NestVal", ref.Var("a"), ref.Var("b"))),
                ref.Let("eq_rec", ref.ScalarTy("Bool"), ref.BinOp("eq", "Rec", ref.Var("box_a"), ref.Var("box_b"))),
                ref.Let("xs2", None, ref.ListAppend(ref.Var("xs"), ref.Var("a"))),
                ref.VarDecl("matches", ref.ScalarTy("U64"), ref.Lit("U64", 0)),
                ref.ForLoop(
                    "el",
                    ref.Var("xs2"),
                    (
                        ref.IfStmt(
                            ref.BinOp("eq", "NestVal", ref.Var("el"), ref.Var("a")),
                            (ref.VarAssign("matches", ref.BinOp("add_wrap", "U64", ref.Var("matches", True), ref.Lit("U64", 1))),),
                            (),
                        ),
                    ),
                ),
            ),
            ref.StrInterp((
                ref.UnOp("bool_str", "Bool", ref.Var("eq_direct")), "/",
                ref.UnOp("bool_str", "Bool", ref.Var("eq_rec")), "/",
                ref.UnOp("to_str", "U64", ref.Var("matches", True)), "/",
                ref.Call("Helper", "fmt_nest", (ref.FieldAccess(ref.Var("box_a"), "v"),)),
            )),
        ),
        category="nested-tags",
    )

    # zst_wrap_fn : ZstRec, WrapZst, WrapBig, Box({}), List({}), {} -> Tuple(ZstRec, WrapBig, U64)
    zst_fn = ref.FuncDef(
        "zst_wrap_fn",
        (
            ("zr", ref.NamedTy("ZstRec")),
            ("wz", ref.NamedTy("WrapZst")),
            ("wb", ref.NamedTy("WrapBig")),
            ("bz", ref.BoxTy(ref.ScalarTy("Unit"))),
            ("lz", ref.ListTy(ref.ScalarTy("Unit"))),
            ("u", ref.ScalarTy("Unit")),
        ),
        ref.TupleTy((ref.NamedTy("ZstRec"), ref.NamedTy("WrapBig"), ref.ScalarTy("U64"))),
        ref.Block(
            (
                ref.LetUnit(ref.Var("u")),
                ref.LetUnit(ref.BoxUnbox(ref.Var("bz"))),
                ref.LetUnit(ref.MatchTag(
                    ref.Var("wz"),
                    (ref.TagArm(ref.PatTag("WrapZst", (ref.PatVar("zu"),), nom_prefix="WrapZst"), ref.Block((), ref.Var("zu"))),),
                )),
                ref.Let("lz2", None, ref.ListAppend(ref.ListDropLast(ref.Var("lz"), ref.Lit("U64", 1)), ref.Lit("Unit", ref.UNIT))),
                ref.Let("lz3", None, ref.ListAppend(ref.Var("lz2"), ref.Lit("Unit", ref.UNIT))),
                ref.Let("wb_out", ref.NamedTy("WrapBig"), ref.MatchTag(
                    ref.Var("wb"),
                    (ref.TagArm(
                        ref.PatTag("WrapBig", (ref.PatVar("bn"), ref.PatVar("bs")), nom_prefix="WrapBig"),
                        ref.Block((), ref.TagLit(
                            "WrapBig",
                            (
                                ref.BinOp("add_wrap", "U128", ref.Var("bn"), ref.FieldAccess(ref.Var("zr"), "d")),
                                ref.BinOp("str_concat", "Str", ref.Var("bs"), ref.FieldAccess(ref.Var("zr"), "e")),
                            ),
                            nom_prefix="WrapBig",
                        )),
                    ),),
                )),
                ref.Let("zr_out", ref.NamedTy("ZstRec"), ref.RecUpdate(ref.Var("zr"), (
                    ("b", ref.BinOp("add_wrap", "U8", ref.FieldAccess(ref.Var("zr"), "b"), ref.UnOp("to_u8_wrap", "U64", ref.UnOp("list_len", "List", ref.Var("lz3"))))),
                    ("e", ref.BinOp("str_concat", "Str", ref.FieldAccess(ref.Var("zr"), "e"), ref.Lit("Str", "_zst"))),
                ))),
            ),
            ref.TupleLit((ref.Var("zr_out"), ref.Var("wb_out"), ref.UnOp("list_len", "List", ref.Var("lz3")))),
        ),
        category="zst-wrappers",
    )

    # poly_apply_n : (a -> a), U64, a -> a (stresses Boxy dynamic boxing vs Monotype specialization!)
    pa = ref.PolyTy("a")
    pb = ref.PolyTy("b")
    poly_apply_fn = ref.FuncDef(
        "poly_apply_n",
        (
            ("f", ref.FnTy((pa,), pa)),
            ("n", ref.ScalarTy("U64")),
            ("x", pa),
        ),
        pa,
        ref.Block(
            (),
            ref.IfExpr(
                ref.BinOp("eq", "U64", ref.Var("n"), ref.Lit("U64", 0)),
                ref.Block((), ref.Var("x")),
                ref.Block((), ref.Call("Helper", "poly_apply_n", (
                    ref.Var("f"),
                    ref.BinOp("sub_wrap", "U64", ref.Var("n"), ref.Lit("U64", 1)),
                    ref.CallClosure(ref.Var("f"), (ref.Var("x"),)),
                ))),
            ),
        ),
        category="poly-boxy",
    )

    poly_swap_fn = ref.FuncDef(
        "poly_swap",
        (("pair", ref.TupleTy((pa, pb))),),
        ref.TupleTy((pb, pa)),
        ref.Block((), ref.TupleLit((ref.TupleAccess(ref.Var("pair"), 1), ref.TupleAccess(ref.Var("pair"), 0)))),
        category="poly-boxy",
    )

    return [hof_fn, poly_apply_fn, poly_swap_fn, big_enum_fn, sparse_fn, nest_eq_fn, zst_fn]


# ---------------------------------------------------------------------------
# app.roc compositional case generators
# ---------------------------------------------------------------------------

def _gen_case_wide_abi_and_tail(rng: random.Random, synth: Synth, helper_map: dict[str, ref.FuncDef], idx: int) -> ref.CaseDef:
    """Composes wide-ABI (10-14 params) calls feeding into tail_agg and mut_even/mut_odd."""
    s = seed_var()
    env: dict[str, tuple[ref.Ty, bool]] = {"seed": (ref.ScalarTy("U64"), False)}

    fn_w = helper_map["wide_abi_rec"]
    fn_n = helper_map["wide_abi_nest"]
    args_w = tuple(synth.gen_expr(pt, env, s, depth=1) for _, pt in fn_w.params)
    args_n = tuple(synth.gen_expr(pt, env, s, depth=1) for _, pt in fn_n.params)

    tail_depth = rng.randint(3, 6)
    mut_depth = rng.randint(4, 7)

    stmts: list[ref.Stmt] = [
        ref.Let("w1", ref.NamedTy("WideRec"), ref.Call("Helper", "wide_abi_rec", args_w)),
        ref.Let("nv1", ref.NamedTy("NestVal"), ref.Call("Helper", "wide_abi_nest", args_n)),
        ref.Let("w2", ref.NamedTy("WideRec"), ref.Call("Helper", "tail_agg", (
            ref.BinOp("add_wrap", "U64", ref.Lit("U64", tail_depth), s),
            ref.Var("w1"),
            ref.Var("nv1"),
            ref.FieldAccess(ref.Var("w1"), "f_pad"),
            rt_str(_rand_str(rng), s),
            synth.gen_expr(ref.ScalarTy("U8x16"), env, s, depth=1),
            synth.gen_expr(ref.ScalarTy("Dec"), env, s, depth=1),
            rt_u64(rng.randint(1, 99), s),
        ))),
        ref.Let("nv2", ref.NamedTy("NestVal"), ref.Call("Helper", "mut_even", (
            ref.BinOp("add_wrap", "U64", ref.Lit("U64", mut_depth), s),
            ref.FieldAccess(ref.Var("w2"), "f_pad"),
            ref.Var("nv1"),
            synth.gen_expr(ref.NamedTy("ZstRec"), env, s, depth=1),
            rt_str("mut", s),
            ref.FieldAccess(ref.Var("w2"), "f_u128"),
            ref.FieldAccess(ref.Var("w2"), "f_v16"),
            ref.FieldAccess(ref.Var("w2"), "f_u64"),
        ))),
    ]
    tail = ref.StrInterp((
        f"C{idx}:",
        ref.Call("Helper", "fmt_wide", (ref.Var("w2"),)),
        "||",
        ref.Call("Helper", "fmt_nest", (ref.Var("nv2"),)),
    ))
    return ref.CaseDef(f"case_{idx}", ref.Block(tuple(stmts), tail), category="wide-abi+musttail")


def _gen_case_slot_lifetimes(rng: random.Random, synth: Synth, helper_map: dict[str, ref.FuncDef], idx: int) -> ref.CaseDef:
    """Composes SlotLifetimes.zig stack-coloring loops + deferred string-match captures."""
    s = seed_var()
    env: dict[str, tuple[ref.Ty, bool]] = {"seed": (ref.ScalarTy("U64"), False)}
    fn_w = helper_map["wide_abi_rec"]
    args_w = tuple(synth.gen_expr(pt, env, s, depth=1) for _, pt in fn_w.params)

    # Mix matching, non-backtracking tricky, guarded, and miss strings
    str_inputs = (
        rt_str(f"pre{rng.choice(['AA', 'heap_a_0123456789'])}mid{rng.choice(['BB', 'CCendDD'])}end", s),
        rt_str(f"pre1mid2end3end", s),  # non-backtracking test!
        rt_str(f"k1:long_mid_val:tail:extra", s),
        rt_str(f"k2:x:short_guard_fail", s),
        rt_str(_rand_str(rng), s),
    )
    stmts: list[ref.Stmt] = [
        ref.Let("w0", ref.NamedTy("WideRec"), ref.Call("Helper", "wide_abi_rec", args_w)),
        ref.Let("p0", ref.NamedTy("PadRec"), synth.gen_expr(ref.NamedTy("PadRec"), env, s, depth=1)),
        ref.Let("nv0", ref.NamedTy("NestVal"), synth.gen_expr(ref.NamedTy("NestVal"), env, s, depth=1)),
        ref.Let("sl_out", ref.ScalarTy("Str"), ref.Call("Helper", "slot_loop_fn", (
            ref.Var("w0"),
            ref.Var("p0"),
            ref.Var("nv0"),
            ref.ListLit(ref.ScalarTy("Str"), str_inputs),
            s,
        ))),
        # Local re-entered loop with large tuple & deferred string-match capture + closure snapshot
        ref.VarDecl("tup", ref.TupleTy((ref.NamedTy("PadRec"), ref.NamedTy("NestVal"), ref.ScalarTy("U128"))),
                    ref.TupleLit((ref.Var("p0"), ref.Var("nv0"), ref.FieldAccess(ref.Var("w0"), "f_u128")))),
        ref.VarDecl("cnt", ref.ScalarTy("U64"), s),
        ref.VarDecl("acc_s", ref.ScalarTy("Str"), ref.Lit("Str", "")),
        ref.WhileLoop(
            ref.BinOp("lt", "U64", ref.Var("cnt", True), ref.Lit("U64", rng.randint(3, 5))),
            (
                ref.VarAssign("cnt", ref.BinOp("add_wrap", "U64", ref.Var("cnt", True), ref.Lit("U64", 1))),
                ref.Let("cur_p", ref.NamedTy("PadRec"), ref.TupleAccess(ref.Var("tup", True), 0)),
                ref.Let("cur_nv", ref.NamedTy("NestVal"), ref.TupleAccess(ref.Var("tup", True), 1)),
                ref.Let("cur_u", ref.ScalarTy("U128"), ref.TupleAccess(ref.Var("tup", True), 2)),
                ref.Let("upd_p", ref.NamedTy("PadRec"), ref.RecUpdate(ref.Var("cur_p"), (
                    ("a", ref.BinOp("add_wrap", "U8", ref.FieldAccess(ref.Var("cur_p"), "a"), ref.UnOp("to_u8_wrap", "U64", ref.Var("cnt", True)))),
                    ("s", ref.StrInterp(("pre", ref.UnOp("to_str", "U64", ref.Var("cnt", True)), "mid", ref.FieldAccess(ref.Var("cur_p"), "s")))),
                ))),
                ref.VarAssign("tup", ref.TupleLit((ref.Var("upd_p"), ref.Var("cur_nv"), ref.BinOp("add_wrap", "U128", ref.Var("cur_u"), ref.Lit("U128", 19))))),
                ref.MatchStrStmt(
                    ref.FieldAccess(ref.Var("upd_p"), "s"),
                    arms=(
                        ref.StrPatStmtArm(
                            ref.StrPat(("pre", "mid", ""), ("ca", "cb")),
                            guard=None,
                            stmts=(
                                ref.VarAssign("acc_s", ref.StrInterp((ref.Var("acc_s", True), "[", ref.Var("ca"), ":", ref.Var("cb"), "]"))),
                            ),
                        ),
                    ),
                    default=(),
                ),
            ),
        ),
    ]
    tail = ref.StrInterp((
        f"C{idx}:",
        ref.Var("sl_out"),
        "||L=", ref.Var("acc_s", True),
        "||T=", ref.UnOp("to_str", "U128", ref.TupleAccess(ref.Var("tup", True), 2)),
    ))
    return ref.CaseDef(f"case_{idx}", ref.Block(tuple(stmts), tail), category="slot-lifetimes")


def _gen_case_hof_closures(rng: random.Random, synth: Synth, helper_map: dict[str, ref.FuncDef], idx: int) -> ref.CaseDef:
    """Composes closures capturing mutated $vars + large aggregates + SIMD/Dec passed into Helper.hof_dispatch."""
    s = seed_var()
    env: dict[str, tuple[ref.Ty, bool]] = {"seed": (ref.ScalarTy("U64"), False)}
    fn_w = helper_map["wide_abi_rec"]
    args_w = tuple(synth.gen_expr(pt, env, s, depth=1) for _, pt in fn_w.params)

    cap_u128_v = _rand_u128(rng)
    cap_vec_v = _rand_simd_bits(rng)
    rounds = rng.randint(2, 4)

    f_wide_lam = ref.Lambda(
        (
            ("lw", ref.NamedTy("WideRec")),
            ("lnv", ref.NamedTy("NestVal")),
            ("lu8", ref.ScalarTy("U8")),
            ("lu16", ref.ScalarTy("U16")),
            ("lu32", ref.ScalarTy("U32")),
            ("li64", ref.ScalarTy("I64")),
            ("lu128", ref.ScalarTy("U128")),
            ("lstr", ref.ScalarTy("Str")),
        ),
        ref.NamedTy("WideRec"),
        ref.Block(
            (ref.LetUnit(ref.Var("cap_z")),),
            ref.RecUpdate(ref.Var("lw"), (
                ("f_u8", ref.BinOp("add_wrap", "U8", ref.Var("lu8"), ref.Lit("U8", 5))),
                ("f_u16", ref.BinOp("add_wrap", "U16", ref.Var("lu16"), ref.Lit("U16", 13))),
                ("f_u32", ref.BinOp("bit_xor", "U32", ref.Var("lu32"), ref.Lit("U32", 0xA5A5))),
                ("f_i64", ref.BinOp("sub_wrap", "I64", ref.Var("li64"), ref.Lit("I64", 11))),
                ("f_u128", ref.BinOp("add_wrap", "U128", ref.Var("lu128"), ref.Var("cap_u128", True))),
                ("f_v8", ref.BinOp("simd_xor", "U8x16", ref.FieldAccess(ref.Var("lw"), "f_v8"), ref.Var("cap_vec"))),
                ("f_str", ref.StrInterp((ref.Var("lstr"), "/", ref.Var("cap_str", True), "/", ref.Call("Helper", "fmt_nest", (ref.Var("lnv"),))))),
            )),
        ),
    )

    f_nest_lam = ref.Lambda(
        (
            ("np", ref.NamedTy("PadRec")),
            ("nd", ref.ScalarTy("Dec")),
            ("nv8", ref.ScalarTy("U8x16")),
            ("nu", ref.ScalarTy("Unit")),
        ),
        ref.NamedTy("NestVal"),
        ref.Block(
            (ref.LetUnit(ref.Var("nu")),),
            ref.IfExpr(
                ref.BinOp("eq", "U8", ref.BinOp("bit_and", "U8", ref.FieldAccess(ref.Var("np"), "a"), ref.Lit("U8", 1)), ref.Lit("U8", 0)),
                ref.Block((), ref.TagLit("Ok", (ref.TagLit("B", (
                    ref.BinOp("add_wrap", "U128", ref.FieldAccess(ref.Var("np"), "d"), ref.UnOp("simd_to_u128_bits", "U8x16", ref.Var("nv8"))),
                    ref.BinOp("str_concat", "Str", ref.FieldAccess(ref.Var("np"), "s"), ref.Var("cap_str", True)),
                )),))),
                ref.Block((), ref.TagLit("Err", (ref.TagLit("E1", (
                    ref.BinOp("dec_add", "Dec", ref.Var("nd"), ref.Var("cap_dec")),
                )),))),
            ),
        ),
    )

    stmts: list[ref.Stmt] = [
        ref.Let("w0", ref.NamedTy("WideRec"), ref.Call("Helper", "wide_abi_rec", args_w)),
        ref.Let("nv0", ref.NamedTy("NestVal"), synth.gen_expr(ref.NamedTy("NestVal"), env, s, depth=1)),
        ref.Let("cap_z", ref.ScalarTy("Unit"), ref.Lit("Unit", ref.UNIT)),
        ref.Let("cap_vec", ref.ScalarTy("U8x16"), rt_simd("U8x16", cap_vec_v, s)),
        ref.Let("cap_dec", ref.ScalarTy("Dec"), rt_dec(_rand_dec_attos(rng), s)),
        ref.VarDecl("cap_u128", ref.ScalarTy("U128"), rt_u128(cap_u128_v, s)),
        ref.VarDecl("cap_str", ref.ScalarTy("Str"), rt_str("snap_before_mut", s)),
        ref.Let("fw", None, f_wide_lam),
        ref.Let("fn_n", None, f_nest_lam),
        # Mutate $cap_u128 and $cap_str AFTER creating closures to verify snapshot capture semantics!
        ref.VarAssign("cap_u128", ref.BinOp("add_wrap", "U128", ref.Var("cap_u128", True), ref.Lit("U128", 999999))),
        ref.VarAssign("cap_str", rt_str("mutated_after_capture", s)),
        ref.Let("res_pair", None, ref.Call("Helper", "hof_dispatch", (
            ref.Var("fw"),
            ref.Var("fn_n"),
            ref.Var("w0"),
            ref.Var("nv0"),
            ref.BinOp("add_wrap", "U64", ref.Lit("U64", rounds), s),
        ))),
        # Polymorphic tail-recursive HOF + polymorphic tuple swap (Boxy vs Monotype stress!)
        ref.Let("swapped", None, ref.Call("Helper", "poly_swap", (ref.Var("res_pair"),))),
        ref.Let("poly_w", ref.NamedTy("WideRec"), ref.Call("Helper", "poly_apply_n", (
            ref.Lambda(
                (("pw", ref.NamedTy("WideRec")),),
                ref.NamedTy("WideRec"),
                ref.Block((), ref.RecUpdate(ref.Var("pw"), (
                    ("f_u64", ref.BinOp("add_wrap", "U64", ref.FieldAccess(ref.Var("pw"), "f_u64"), ref.Lit("U64", 17))),
                    ("f_v8", ref.BinOp("simd_add_wrap", "U8x16", ref.FieldAccess(ref.Var("pw"), "f_v8"), ref.Var("cap_vec"))),
                    ("f_str", ref.BinOp("str_concat", "Str", ref.FieldAccess(ref.Var("pw"), "f_str"), ref.Lit("Str", ":P"))),
                ))),
            ),
            ref.BinOp("add_wrap", "U64", ref.Lit("U64", 2), s),
            ref.TupleAccess(ref.Var("swapped"), 1),
        ))),
        ref.Let("poly_v8", ref.ScalarTy("U8x16"), ref.Call("Helper", "poly_apply_n", (
            ref.Lambda(
                (("pv", ref.ScalarTy("U8x16")),),
                ref.ScalarTy("U8x16"),
                ref.Block((), ref.BinOp("simd_xor", "U8x16", ref.Var("pv"), ref.Var("cap_vec"))),
            ),
            ref.BinOp("add_wrap", "U64", ref.Lit("U64", 3), s),
            ref.FieldAccess(ref.Var("poly_w"), "f_v8"),
        ))),
    ]
    tail = ref.StrInterp((
        f"C{idx}:",
        ref.Call("Helper", "fmt_wide", (ref.Var("poly_w"),)),
        "||",
        ref.Call("Helper", "fmt_nest", (ref.TupleAccess(ref.Var("swapped"), 0),)),
        "||V8=", ref.UnOp("to_str", "U128", ref.UnOp("simd_to_u128_bits", "U8x16", ref.Var("poly_v8"))),
        "||POST=", ref.UnOp("to_str", "U128", ref.Var("cap_u128", True)),
        ":", ref.Var("cap_str", True),
    ))
    return ref.CaseDef(f"case_{idx}", ref.Block(tuple(stmts), tail), category="hof-closures")


def _gen_case_nested_tags_and_switches(rng: random.Random, synth: Synth, idx: int) -> ref.CaseDef:
    """Composes NestVal structural ==, Mix16 16-tag switches, 264-tag BigEnum, and sparse I64 switches."""
    s = seed_var()
    env: dict[str, tuple[ref.Ty, bool]] = {"seed": (ref.ScalarTy("U64"), False)}

    # Construct two independently built NestVal values (one equal pair, one unequal pair)
    nv_equal_kind = rng.randrange(4)
    if nv_equal_kind == 0:
        u = rng.randrange(256)
        nv_a = ref.TagLit("Ok", (ref.TagLit("A", (rt_u8(u, s),)),))
        nv_a_copy = ref.TagLit("Ok", (ref.TagLit("A", (rt_u8(u, s),)),))
    elif nv_equal_kind == 1:
        n128 = _rand_u128(rng)
        txt = _rand_str(rng)
        nv_a = ref.TagLit("Ok", (ref.TagLit("B", (rt_u128(n128, s), rt_str(txt, s))),))
        nv_a_copy = ref.TagLit("Ok", (ref.TagLit("B", (rt_u128(n128, s), rt_str(txt, s))),))
    elif nv_equal_kind == 2:
        rx, ry, rz = _rand_u8(rng), _rand_u64(rng), _rand_u8(rng)
        nv_a = ref.TagLit("Ok", (ref.TagLit("C", (ref.RecLit((("x", rt_u8(rx, s)), ("y", rt_u64(ry, s)), ("z", rt_u8(rz, s)))),)),))
        nv_a_copy = ref.TagLit("Ok", (ref.TagLit("C", (ref.RecLit((("x", rt_u8(rx, s)), ("y", rt_u64(ry, s)), ("z", rt_u8(rz, s)))),)),))
    else:
        a, b, c = _rand_u8(rng), _rand_u8(rng), _rand_u8(rng)
        nv_a = ref.TagLit("Err", (ref.TagLit("E2", (rt_u8(a, s), rt_u8(b, s), rt_u8(c, s))),))
        nv_a_copy = ref.TagLit("Err", (ref.TagLit("E2", (rt_u8(a, s), rt_u8(b, s), rt_u8(c, s))),))

    nv_b = synth.gen_expr(ref.NamedTy("NestVal"), env, s, depth=1)
    nv_list = ref.ListLit(ref.NamedTy("NestVal"), (nv_a_copy, nv_b, synth.gen_expr(ref.NamedTy("NestVal"), env, s, depth=1)))

    # BigEnum values (runtime-selected via `if seed == 0` so LLVM can't fold the switch)
    t_idxs = [rng.choice([0, 1, 127, 128, 255, 256, 263, rng.randrange(BIG_ENUM_COUNT)]) for _ in range(4)]
    big_list = ref.ListLit(
        ref.NamedTy("BigEnum"),
        tuple(
            ref.IfExpr(
                ref.BinOp("eq", "U64", s, ref.Lit("U64", 0)),
                ref.Block((), ref.TagLit(f"T{ti}")),
                ref.Block((), ref.TagLit(f"T{(ti + 1) % BIG_ENUM_COUNT}")),
            )
            for ti in t_idxs
        ),
    )

    # Sparse signed I64 values
    i64_vals = [rng.choice(SPARSE_I64_POOL) for _ in range(4)]
    i64_list = ref.ListLit(ref.ScalarTy("I64"), tuple(rt_i64(v, s) for v in i64_vals))

    # Mix16 list (4 randomly chosen variants from all 16)
    mix_list = ref.ListLit(ref.NamedTy("Mix16"), tuple(synth.gen_expr(ref.NamedTy("Mix16"), env, s, depth=1) for _ in range(4)))

    stmts: list[ref.Stmt] = [
        ref.Let("eq1", ref.ScalarTy("Str"), ref.Call("Helper", "nest_eq_check", (nv_a, nv_a_copy, nv_list))),
        ref.Let("eq2", ref.ScalarTy("Str"), ref.Call("Helper", "nest_eq_check", (nv_a, nv_b, nv_list))),
        ref.VarDecl("be_sum", ref.ScalarTy("U64"), ref.Lit("U64", 0)),
        ref.ForLoop("be", big_list, (
            ref.VarAssign("be_sum", ref.BinOp("add_wrap", "U64", ref.Var("be_sum", True), ref.Call("Helper", "big_enum_score", (ref.Var("be"),)))),
        )),
        ref.VarDecl("sp_out", ref.ScalarTy("Str"), ref.Lit("Str", "")),
        ref.ForLoop("sv", i64_list, (
            ref.VarAssign("sp_out", ref.StrInterp((ref.Var("sp_out", True), "|", ref.Call("Helper", "sparse_i64_switch", (ref.Var("sv"),))))),
        )),
        ref.VarDecl("mx_out", ref.ScalarTy("Str"), ref.Lit("Str", "")),
        ref.ForLoop("mv", mix_list, (
            ref.VarAssign("mx_out", ref.StrInterp((ref.Var("mx_out", True), ";", ref.Call("Helper", "fmt_mix16", (ref.Var("mv"),))))),
        )),
    ]
    tail = ref.StrInterp((
        f"C{idx}:EQ1=", ref.Var("eq1"),
        "|EQ2=", ref.Var("eq2"),
        "|BE=", ref.UnOp("to_str", "U64", ref.Var("be_sum", True)),
        "|SP=", ref.Var("sp_out", True),
        "|MX=", ref.Var("mx_out", True),
    ))
    return ref.CaseDef(f"case_{idx}", ref.Block(tuple(stmts), tail), category="nested-tags+switches")


def _gen_case_zst_and_wrappers(rng: random.Random, synth: Synth, idx: int) -> ref.CaseDef:
    """Composes ZST-interleaved records, Box({}), List({}), WrapZst, WrapBig across module calls & loops."""
    s = seed_var()
    env: dict[str, tuple[ref.Ty, bool]] = {"seed": (ref.ScalarTy("U64"), False)}

    zr0 = synth.gen_expr(ref.NamedTy("ZstRec"), env, s, depth=1)
    wz0 = ref.TagLit("WrapZst", (ref.Lit("Unit", ref.UNIT),), nom_prefix="Helper.WrapZst")
    wb0 = ref.TagLit("WrapBig", (rt_u128(_rand_u128(rng), s), rt_str(_rand_str(rng), s)), nom_prefix="Helper.WrapBig")
    lz0 = ref.ListLit(ref.ScalarTy("Unit"), tuple(ref.Lit("Unit", ref.UNIT) for _ in range(rng.randint(2, 5))))

    stmts: list[ref.Stmt] = [
        ref.Let("ztup", None, ref.Call("Helper", "zst_wrap_fn", (
            zr0, wz0, wb0, ref.BoxNew(ref.Lit("Unit", ref.UNIT)), lz0, ref.Lit("Unit", ref.UNIT),
        ))),
        ref.Let("zr1", ref.NamedTy("ZstRec"), ref.TupleAccess(ref.Var("ztup"), 0)),
        ref.Let("wb1", ref.NamedTy("WrapBig"), ref.TupleAccess(ref.Var("ztup"), 1)),
        ref.Let("zlen", ref.ScalarTy("U64"), ref.TupleAccess(ref.Var("ztup"), 2)),
        ref.Let("wb_str", ref.ScalarTy("Str"), ref.MatchTag(
            ref.Var("wb1"),
            (ref.TagArm(
                ref.PatTag("WrapBig", (ref.PatVar("wn"), ref.PatVar("ws")), nom_prefix="Helper.WrapBig"),
                ref.Block((), ref.StrInterp((ref.UnOp("to_str", "U128", ref.Var("wn")), "#", ref.Var("ws")))),
            ),),
        )),
        # Loop over List({}) and compare ZstRec copies with ==
        ref.VarDecl("z_iters", ref.ScalarTy("U64"), ref.Lit("U64", 0)),
        ref.ForLoop("zu", lz0, (
            ref.LetUnit(ref.Var("zu")),
            ref.VarAssign("z_iters", ref.BinOp("add_wrap", "U64", ref.Var("z_iters", True), ref.Lit("U64", 1))),
        )),
        ref.Let("zr_copy", ref.NamedTy("ZstRec"), ref.RecUpdate(ref.Var("zr1"), (("b", ref.FieldAccess(ref.Var("zr1"), "b")),))),
        ref.Let("zr_eq", ref.ScalarTy("Bool"), ref.BinOp("eq", "ZstRec", ref.Var("zr1"), ref.Var("zr_copy"))),
        # Pass ZstRec + Unit and WrapBig through polymorphic Boxy helpers
        ref.Let("z_swapped", None, ref.Call("Helper", "poly_swap", (ref.TupleLit((ref.Var("zr1"), ref.Lit("Unit", ref.UNIT))),))),
        ref.LetUnit(ref.TupleAccess(ref.Var("z_swapped"), 0)),
        ref.Let("zr_post", ref.NamedTy("ZstRec"), ref.TupleAccess(ref.Var("z_swapped"), 1)),
        ref.Let("wb_poly", ref.NamedTy("WrapBig"), ref.Call("Helper", "poly_apply_n", (
            ref.Lambda(
                (("pwb", ref.NamedTy("WrapBig")),),
                ref.NamedTy("WrapBig"),
                ref.Block((), ref.MatchTag(
                    ref.Var("pwb"),
                    (ref.TagArm(
                        ref.PatTag("WrapBig", (ref.PatVar("pn"), ref.PatVar("ps")), nom_prefix="Helper.WrapBig"),
                        ref.Block((), ref.TagLit(
                            "WrapBig",
                            (ref.BinOp("add_wrap", "U128", ref.Var("pn"), ref.Lit("U128", 11)), ref.BinOp("str_concat", "Str", ref.Var("ps"), ref.Lit("Str", "+w"))),
                            nom_prefix="Helper.WrapBig",
                        )),
                    ),),
                )),
            ),
            ref.BinOp("add_wrap", "U64", ref.Lit("U64", 2), s),
            ref.Var("wb1"),
        ))),
        ref.Let("wb_poly_str", ref.ScalarTy("Str"), ref.MatchTag(
            ref.Var("wb_poly"),
            (ref.TagArm(
                ref.PatTag("WrapBig", (ref.PatVar("wn2"), ref.PatVar("ws2")), nom_prefix="Helper.WrapBig"),
                ref.Block((), ref.StrInterp((ref.UnOp("to_str", "U128", ref.Var("wn2")), "#", ref.Var("ws2")))),
            ),),
        )),
    ]
    tail = ref.StrInterp((
        f"C{idx}:Z=", ref.Call("Helper", "fmt_zst", (ref.Var("zr_post"),)),
        "|WB=", ref.Var("wb_str"),
        "|WBP=", ref.Var("wb_poly_str"),
        "|LEN=", ref.UnOp("to_str", "U64", ref.Var("zlen")),
        "|IT=", ref.UnOp("to_str", "U64", ref.Var("z_iters", True)),
        "|EQ=", ref.UnOp("bool_str", "Bool", ref.Var("zr_eq")),
    ))
    return ref.CaseDef(f"case_{idx}", ref.Block(tuple(stmts), tail), category="zst-wrappers")


def generate_program(seed: int, num_cases: int = 5) -> ref.Program:
    """Generate a complete compositional 2-module Program from `seed`."""
    rng = random.Random(seed)
    types = build_type_decls(rng)
    helper_synth = Synth(rng, types, in_helper=True)

    helper_funcs: list[ref.FuncDef] = []
    helper_funcs.extend(_build_formatters(types))
    helper_funcs.extend(_build_wide_abi_funcs(rng, helper_synth))
    helper_funcs.extend(_build_tail_and_mutual_funcs(rng))
    helper_funcs.extend(_build_slot_lifetime_and_str_funcs(rng))
    helper_funcs.extend(_build_hof_bigswitch_zst_funcs(rng))
    helper_map = {f.name: f for f in helper_funcs}

    app_synth = Synth(rng, types, in_helper=False)
    builders = [
        lambda i: _gen_case_wide_abi_and_tail(rng, app_synth, helper_map, i),
        lambda i: _gen_case_slot_lifetimes(rng, app_synth, helper_map, i),
        lambda i: _gen_case_hof_closures(rng, app_synth, helper_map, i),
        lambda i: _gen_case_nested_tags_and_switches(rng, app_synth, i),
        lambda i: _gen_case_zst_and_wrappers(rng, app_synth, i),
    ]
    cases: list[ref.CaseDef] = []
    for i in range(num_cases):
        b = builders[i % len(builders)] if i < len(builders) else rng.choice(builders)
        cases.append(b(i))

    return ref.Program(
        seed=seed,
        types=types,
        helper_funcs=tuple(helper_funcs),
        cases=tuple(cases),
    )


# ---------------------------------------------------------------------------
# Roc source code emitter
# ---------------------------------------------------------------------------

def _esc_str(s: str) -> str:
    return (
        s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
        .replace("$", "\\$")
    )


class Emitter:
    def __init__(self, prog: ref.Program):
        self.prog = prog

    def emit_ty(self, ty: ref.Ty, in_helper: bool) -> str:
        if isinstance(ty, ref.ScalarTy):
            return "{}" if ty.name == "Unit" else ty.name
        if isinstance(ty, ref.NamedTy):
            return ty.name if in_helper else f"Helper.{ty.name}"
        if isinstance(ty, ref.ListTy):
            return f"List({self.emit_ty(ty.elem, in_helper)})"
        if isinstance(ty, ref.BoxTy):
            return f"Box({self.emit_ty(ty.elem, in_helper)})"
        if isinstance(ty, ref.TupleTy):
            inner = ", ".join(self.emit_ty(e, in_helper) for e in ty.elems)
            return f"({inner})"
        if isinstance(ty, ref.RecordTy):
            inner = ", ".join(f"{k} : {self.emit_ty(ft, in_helper)}" for k, ft in ty.fields)
            return f"{{ {inner} }}"
        if isinstance(ty, ref.FnTy):
            ps = ", ".join(self.emit_ty(p, in_helper) for p in ty.params)
            return f"({ps} -> {self.emit_ty(ty.ret, in_helper)})"
        if isinstance(ty, ref.PolyTy):
            return ty.name
        raise TypeError(f"unknown ty {ty!r}")

    def emit_variant(self, v: ref.TagVariant, in_helper: bool) -> str:
        if not v.payload:
            return v.tag
        ps = ", ".join(self.emit_ty(p, in_helper) for p in v.payload)
        return f"{v.tag}({ps})"

    def emit_type_decl(self, d: ref.TypeDecl) -> str:
        if isinstance(d, ref.AliasRecDecl):
            fields = ", ".join(f"{k} : {self.emit_ty(ft, True)}" for k, ft in d.fields)
            return f"\t{d.name} : {{ {fields} }}"
        if isinstance(d, ref.NomRecDecl):
            lines = [f"\t{d.name} := {{"]
            for k, ft in d.fields:
                lines.append(f"\t\t{k} : {self.emit_ty(ft, True)},")
            lines.append("\t}")
            return "\n".join(lines)
        if isinstance(d, ref.NomWrapDecl):
            ps = ", ".join(self.emit_ty(p, True) for p in d.payload)
            return f"\t{d.name} := [{d.tag}({ps})]"
        if isinstance(d, ref.AliasTryDecl):
            oks = ", ".join(self.emit_variant(v, True) for v in d.ok_variants)
            errs = ", ".join(self.emit_variant(v, True) for v in d.err_variants)
            return f"\t{d.name} : Try([{oks}], [{errs}])"
        if isinstance(d, ref.AliasTagDecl):
            vs = ", ".join(self.emit_variant(v, True) for v in d.variants)
            return f"\t{d.name} : [{vs}]"
        raise TypeError(f"unknown decl {d!r}")

    def emit_pat(self, pat: ref.Pat) -> str:
        if isinstance(pat, ref.PatWild):
            return "_"
        if isinstance(pat, ref.PatUnit):
            return "{}"
        if isinstance(pat, ref.PatVar):
            return pat.name
        if isinstance(pat, ref.PatRec):
            parts = [f"{k}: {self.emit_pat(p)}" for k, p in pat.fields]
            if pat.has_rest:
                parts.append("..")
            return "{ " + ", ".join(parts) + " }"
        if isinstance(pat, ref.PatTag):
            head = f"{pat.nom_prefix}.{pat.tag}" if pat.nom_prefix else pat.tag
            if not pat.args:
                return head
            args = ", ".join(self.emit_pat(a) for a in pat.args)
            return f"{head}({args})"
        raise TypeError(f"unknown pat {pat!r}")

    def emit_str_pat(self, pat: ref.StrPat) -> str:
        out = ['"']
        for i, v in enumerate(pat.vars):
            out.append(_esc_str(pat.lits[i]))
            out.append(f"${{{v}}}")
        out.append(_esc_str(pat.lits[-1]))
        out.append('"')
        return "".join(out)

    def emit_lit(self, lit: ref.Lit) -> str:
        ty, v = lit.ty, lit.val
        if ty == "Unit":
            return "{}"
        if ty == "Bool":
            return "True" if v else "False"
        if ty in ref.INT_SPECS or ty == "I16":
            if v < 0:
                return f"({v}.{ty})"
            return f"{v}.{ty}"
        if ty == "Str":
            return f'"{_esc_str(v)}"'
        raise TypeError(f"cannot emit raw Lit({ty}, {v!r})")

    def emit_expr(self, expr: ref.Expr, in_helper: bool, indent: int) -> str:
        tab = "\t" * indent
        if isinstance(expr, ref.Lit):
            return self.emit_lit(expr)
        if isinstance(expr, ref.Var):
            return f"${expr.name}" if expr.is_mut else expr.name
        if isinstance(expr, ref.BinOp):
            l = self.emit_expr(expr.lhs, in_helper, indent)
            r = self.emit_expr(expr.rhs, in_helper, indent)
            op, ty = expr.op, expr.ty
            if op == "add_wrap":
                return f"{ty}.plus_wrap({l}, {r})"
            if op == "sub_wrap":
                return f"{ty}.minus_wrap({l}, {r})"
            if op == "mul_wrap":
                return f"{ty}.times_wrap({l}, {r})"
            if op == "bit_xor":
                return f"{ty}.bitwise_xor({l}, {r})"
            if op == "bit_and":
                return f"{ty}.bitwise_and({l}, {r})"
            if op == "bit_or":
                return f"{ty}.bitwise_or({l}, {r})"
            if op == "f_add" or op == "dec_add":
                return f"({l} + {r})"
            if op == "f_sub" or op == "dec_sub":
                return f"({l} - {r})"
            if op == "f_mul" or op == "dec_mul":
                return f"({l} * {r})"
            if op == "simd_add_wrap":
                return f"{ty}.plus_wrap({l}, {r})"
            if op == "simd_sub_wrap":
                return f"{ty}.minus_wrap({l}, {r})"
            if op == "simd_xor":
                return f"{ty}.bitwise_xor({l}, {r})"
            if op == "simd_and":
                return f"{ty}.bitwise_and({l}, {r})"
            if op == "simd_or":
                return f"{ty}.bitwise_or({l}, {r})"
            if op == "simd_min":
                return f"{ty}.min({l}, {r})"
            if op == "simd_max":
                return f"{ty}.max({l}, {r})"
            if op == "eq":
                return f"({l} == {r})"
            if op == "neq":
                return f"({l} != {r})"
            if op == "lt":
                return f"({l} < {r})"
            if op == "gt":
                return f"({l} > {r})"
            if op == "lte":
                return f"({l} <= {r})"
            if op == "gte":
                return f"({l} >= {r})"
            if op == "bool_and":
                return f"({l} and {r})"
            if op == "bool_or":
                return f"({l} or {r})"
            if op == "str_concat":
                return f"Str.concat({l}, {r})"
            raise ValueError(f"unknown BinOp {op}")
        if isinstance(expr, ref.UnOp):
            a = self.emit_expr(expr.arg, in_helper, indent)
            op, ty = expr.op, expr.ty
            if op == "bool_not":
                return f"(not {a})"
            if op in ("to_u8_wrap", "to_u16_wrap", "to_u32_wrap", "to_u64_wrap", "to_i64_wrap", "to_u128", "to_i128"):
                return f"{ty}.{op}({a})"
            if op == "f32_to_bits":
                return f"F32.to_bits({a})"
            if op == "f64_to_bits":
                return f"F64.to_bits({a})"
            if op == "f32_from_bits":
                return f"F32.from_bits({a})"
            if op == "f64_from_bits":
                return f"F64.from_bits({a})"
            if op == "dec_to_attos":
                return f"Dec.to_attos({a})"
            if op == "dec_from_attos":
                return f"Dec.from_attos({a})"
            if op == "simd_to_u128_bits":
                return f"{ty}.to_u128_bits({a})"
            if op == "simd_from_u128_bits":
                return f"{ty}.from_u128_bits({a})"
            if op == "str_len":
                return f"Str.count_utf8_bytes({a})"
            if op == "list_len":
                return f"List.len({a})"
            if op == "to_str":
                return f"{ty}.to_str({a})"
            if op == "bool_str":
                return f"Str.inspect({a})"
            raise ValueError(f"unknown UnOp {op}")
        if isinstance(expr, ref.SimdLaneOp):
            if expr.op == "splat":
                v = self.emit_expr(expr.val, in_helper, indent)  # type: ignore[arg-type]
                return f"{expr.kind}.splat({v})"
            vec = self.emit_expr(expr.vec, in_helper, indent)  # type: ignore[arg-type]
            if expr.op == "get_lane":
                return f"{expr.kind}.get_lane({vec}, {expr.lane}.U64)"
            if expr.op == "with_lane":
                v = self.emit_expr(expr.val, in_helper, indent)  # type: ignore[arg-type]
                return f"{expr.kind}.with_lane({vec}, {expr.lane}.U64, {v})"
            raise ValueError(f"unknown SimdLaneOp {expr.op}")
        if isinstance(expr, ref.RecLit):
            inner = ", ".join(f"{k}: {self.emit_expr(e, in_helper, indent)}" for k, e in expr.fields)
            if expr.nom_type:
                return f"{expr.nom_type}.{{ {inner} }}"
            return f"{{ {inner} }}"
        if isinstance(expr, ref.RecUpdate):
            b = self.emit_expr(expr.base, in_helper, indent)
            ups = ", ".join(f"{k}: {self.emit_expr(e, in_helper, indent)}" for k, e in expr.updates)
            return f"{{ ..{b}, {ups} }}"
        if isinstance(expr, ref.FieldAccess):
            return f"({self.emit_expr(expr.base, in_helper, indent)}).{expr.field}"
        if isinstance(expr, ref.TupleLit):
            inner = ", ".join(self.emit_expr(e, in_helper, indent) for e in expr.elems)
            return f"({inner})"
        if isinstance(expr, ref.TupleAccess):
            return f"({self.emit_expr(expr.base, in_helper, indent)}).{expr.idx}"
        if isinstance(expr, ref.ListLit):
            inner = ", ".join(self.emit_expr(e, in_helper, indent) for e in expr.elems)
            return f"[{inner}]"
        if isinstance(expr, ref.ListAppend):
            return f"List.append({self.emit_expr(expr.lst, in_helper, indent)}, {self.emit_expr(expr.item, in_helper, indent)})"
        if isinstance(expr, ref.ListDropLast):
            return f"List.drop_last({self.emit_expr(expr.lst, in_helper, indent)}, {self.emit_expr(expr.n, in_helper, indent)})"
        if isinstance(expr, ref.BoxNew):
            return f"Box.box({self.emit_expr(expr.inner, in_helper, indent)})"
        if isinstance(expr, ref.BoxUnbox):
            return f"Box.unbox({self.emit_expr(expr.boxed, in_helper, indent)})"
        if isinstance(expr, ref.TagLit):
            head = f"{expr.nom_prefix}.{expr.tag}" if expr.nom_prefix else expr.tag
            if not expr.args:
                return head
            args = ", ".join(self.emit_expr(a, in_helper, indent) for a in expr.args)
            return f"{head}({args})"
        if isinstance(expr, ref.Call):
            fn = f"{expr.module}.{expr.fn_name}" if expr.module else expr.fn_name
            args = ", ".join(self.emit_expr(a, in_helper, indent) for a in expr.args)
            return f"{fn}({args})"
        if isinstance(expr, ref.CallClosure):
            fn = self.emit_expr(expr.fn_expr, in_helper, indent)
            args = ", ".join(self.emit_expr(a, in_helper, indent) for a in expr.args)
            return f"({fn})({args})"
        if isinstance(expr, ref.Lambda):
            ps = ", ".join(p for p, _ in expr.params)
            body = self.emit_block(expr.body, in_helper, indent + 1)
            return f"|{ps}| {body}"
        if isinstance(expr, ref.IfExpr):
            c = self.emit_expr(expr.cond, in_helper, indent)
            tb = self.emit_block(expr.then_blk, in_helper, indent + 1)
            eb = self.emit_block(expr.else_blk, in_helper, indent + 1)
            return f"if {c} {tb} else {eb}"
        if isinstance(expr, ref.MatchInt):
            sc = self.emit_expr(expr.scrut, in_helper, indent)
            lines = [f"match {sc} {{"]
            for k, blk in expr.arms:
                lines.append(f"{tab}\t{k} => {self.emit_block(blk, in_helper, indent + 2)}")
            lines.append(f"{tab}\t_ => {self.emit_block(expr.default, in_helper, indent + 2)}")
            lines.append(f"{tab}}}")
            return "\n".join(lines)
        if isinstance(expr, ref.MatchTag):
            sc = self.emit_expr(expr.scrut, in_helper, indent)
            lines = [f"match {sc} {{"]
            for arm in expr.arms:
                lines.append(f"{tab}\t{self.emit_pat(arm.pat)} => {self.emit_block(arm.body, in_helper, indent + 2)}")
            if expr.default is not None:
                lines.append(f"{tab}\t_ => {self.emit_block(expr.default, in_helper, indent + 2)}")
            lines.append(f"{tab}}}")
            return "\n".join(lines)
        if isinstance(expr, ref.MatchStr):
            sc = self.emit_expr(expr.scrut, in_helper, indent)
            lines = [f"match {sc} {{"]
            for arm in expr.arms:
                g = f" if {self.emit_expr(arm.guard, in_helper, indent + 1)}" if arm.guard is not None else ""
                lines.append(f"{tab}\t{self.emit_str_pat(arm.pat)}{g} => {self.emit_block(arm.body, in_helper, indent + 2)}")
            lines.append(f"{tab}\t_ => {self.emit_block(expr.default, in_helper, indent + 2)}")
            lines.append(f"{tab}}}")
            return "\n".join(lines)
        if isinstance(expr, ref.BlockExpr):
            return self.emit_block(expr.block, in_helper, indent + 1)
        if isinstance(expr, ref.StrInterp):
            out = ['"']
            for p in expr.parts:
                if isinstance(p, str):
                    out.append(_esc_str(p))
                else:
                    out.append(f"${{{self.emit_expr(p, in_helper, indent)}}}")
            out.append('"')
            return "".join(out)
        if isinstance(expr, ref.StrDropPrefix):
            return f'Str.drop_prefix({self.emit_expr(expr.s, in_helper, indent)}, "{_esc_str(expr.prefix)}")'
        raise TypeError(f"unknown Expr {expr!r}")

    def emit_stmt_block(self, stmts: tuple[ref.Stmt, ...], in_helper: bool, indent: int, ensure_unit: bool = True) -> str:
        tab = "\t" * indent
        outer = "\t" * max(0, indent - 1)
        lines = ["{"]
        for st in stmts:
            lines.append(self.emit_stmt(st, in_helper, indent))
        if ensure_unit and (not stmts or not isinstance(stmts[-1], (ref.BreakStmt, ref.ReturnStmt))):
            lines.append(f"{tab}{{}}")
        lines.append(f"{outer}}}")
        return "\n".join(lines)

    def emit_stmt(self, st: ref.Stmt, in_helper: bool, indent: int) -> str:
        tab = "\t" * indent
        if isinstance(st, ref.Let):
            e = self.emit_expr(st.expr, in_helper, indent)
            if st.ty is not None:
                return f"{tab}{st.name} : {self.emit_ty(st.ty, in_helper)}\n{tab}{st.name} = {e}"
            return f"{tab}{st.name} = {e}"
        if isinstance(st, ref.LetUnit):
            return f"{tab}{{}} = {self.emit_expr(st.expr, in_helper, indent)}"
        if isinstance(st, ref.VarDecl):
            e = self.emit_expr(st.expr, in_helper, indent)
            if st.ty is not None:
                return f"{tab}var ${st.name} : {self.emit_ty(st.ty, in_helper)}\n{tab}var ${st.name} = {e}"
            return f"{tab}var ${st.name} = {e}"
        if isinstance(st, ref.VarAssign):
            return f"{tab}${st.name} = {self.emit_expr(st.expr, in_helper, indent)}"
        if isinstance(st, ref.WhileLoop):
            c = self.emit_expr(st.cond, in_helper, indent)
            body = self.emit_stmt_block(st.body, in_helper, indent + 1, ensure_unit=False)
            return f"{tab}while {c} {body}"
        if isinstance(st, ref.ForLoop):
            lst = self.emit_expr(st.list_expr, in_helper, indent)
            body = self.emit_stmt_block(st.body, in_helper, indent + 1, ensure_unit=False)
            return f"{tab}for {st.item_var} in {lst} {body}"
        if isinstance(st, ref.IfStmt):
            c = self.emit_expr(st.cond, in_helper, indent)
            tb = self.emit_stmt_block(st.then_stmts, in_helper, indent + 1, ensure_unit=True)
            eb = self.emit_stmt_block(st.else_stmts, in_helper, indent + 1, ensure_unit=True)
            return f"{tab}if {c} {tb} else {eb}"
        if isinstance(st, ref.MatchStrStmt):
            sc = self.emit_expr(st.scrut, in_helper, indent)
            lines = [f"{tab}match {sc} {{"]
            for arm in st.arms:
                g = f" if {self.emit_expr(arm.guard, in_helper, indent + 1)}" if arm.guard is not None else ""
                ab = self.emit_stmt_block(arm.stmts, in_helper, indent + 2, ensure_unit=True)
                lines.append(f"{tab}\t{self.emit_str_pat(arm.pat)}{g} => {ab}")
            db = self.emit_stmt_block(st.default, in_helper, indent + 2, ensure_unit=True)
            lines.append(f"{tab}\t_ => {db}")
            lines.append(f"{tab}}}")
            return "\n".join(lines)
        if isinstance(st, ref.BreakStmt):
            return f"{tab}break"
        if isinstance(st, ref.ReturnStmt):
            return f"{tab}return {self.emit_expr(st.expr, in_helper, indent)}"
        raise TypeError(f"unknown Stmt {st!r}")

    def emit_block(self, blk: ref.Block, in_helper: bool, indent: int) -> str:
        if not blk.stmts:
            return self.emit_expr(blk.tail, in_helper, indent)
        tab = "\t" * indent
        outer = "\t" * max(0, indent - 1)
        lines = ["{"]
        for st in blk.stmts:
            lines.append(self.emit_stmt(st, in_helper, indent))
        lines.append(f"{tab}{self.emit_expr(blk.tail, in_helper, indent)}")
        lines.append(f"{outer}}}")
        return "\n".join(lines)

    def emit_func(self, fn: ref.FuncDef, in_helper: bool) -> str:
        tab = "\t" if in_helper else ""
        ptys = ", ".join(self.emit_ty(pt, in_helper) for _, pt in fn.params)
        rty = self.emit_ty(fn.ret_ty, in_helper)
        pnames = ", ".join(p for p, _ in fn.params)
        body = self.emit_block(fn.body, in_helper, 2 if in_helper else 1)
        return f"{tab}{fn.name} : {ptys} -> {rty}\n{tab}{fn.name} = |{pnames}| {body}"

    def emit_helper(self) -> str:
        lines = [f"# Generated by llvm-codegen-diff (seed={self.prog.seed})", "Helper :: [].{"]
        for td in self.prog.types:
            lines.append(self.emit_type_decl(td))
            lines.append("")
        for fn in self.prog.helper_funcs:
            lines.append(self.emit_func(fn, in_helper=True))
            lines.append("")
        lines.append("}")
        return "\n".join(lines) + "\n"

    def emit_app(self, target: str) -> str:
        lines = [f"# Generated by llvm-codegen-diff (seed={self.prog.seed}, target={target})"]
        if target == "wasm":
            lines.append('app [main!] { pf: platform "./platform/main.roc" }')
            lines.append("")
        lines.append("import Helper")
        lines.append("")
        for c in self.prog.cases:
            body = self.emit_block(c.body, in_helper=False, indent=1)
            lines.append(f"{c.name} : U64 -> Str")
            lines.append(f"{c.name} = |seed| {body}")
            lines.append("")

        lines.append("compute : U64 -> Str")
        if self.prog.cases:
            calls = ", ".join(f"{c.name}(seed)" for c in self.prog.cases)
            lines.append(f'compute = |seed| Str.join_with([{calls}], "\\n")')
        else:
            lines.append('compute = |_seed| ""')
        lines.append("")

        if target == "wasm":
            lines.append("main! : U64 => Str")
            lines.append("main! = |seed| compute(seed)")
        else:
            lines.append("main! = |args| {")
            lines.append("\tseed = args.len() * 0")
            lines.append('\techo!(Str.concat(compute(seed), "\\u(001e)END"))')
            lines.append("\tOk({})")
            lines.append("}")
        return "\n".join(lines) + "\n"

    def files(self, target: str) -> dict[str, str]:
        return {
            "Helper.roc": self.emit_helper(),
            "app.roc": self.emit_app(target),
        }
