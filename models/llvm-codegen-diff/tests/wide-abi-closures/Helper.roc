Helper :: [].{
	Pad : { a : U8, b : U64, c : U8, d : U128 }

	OutRec := {
		u8v : U8,
		u16v : U16,
		u32v : U32,
		i64v : I64,
		u64v : U64,
		u128v : U128,
		i128v : I128,
		f32b : U32,
		f64b : U64,
		deca : I128,
		v8b : U128,
		v16b : U128,
		s : Str,
		llen : U64,
		pad : Pad,
	}

	wide_14 : U8, {}, U16, U32, I64, U64, U128, I128, F32, F64, Dec, U8x16, I16x8, Str, List(U64), Pad -> OutRec
	wide_14 = |a, z, b, c, d, e, f, g, f32v, f64v, decv, v8, v16, s, xs, p| {
		{} = z
		v8_2 = U8x16.plus_wrap(v8, U8x16.splat(a))
		v16_2 = I16x8.minus_wrap(v16, I16x8.splat(-3.I16))
		OutRec.{
			u8v: U8.plus_wrap(a, p.a),
			u16v: U16.plus_wrap(b, 7.U16),
			u32v: U32.bitwise_xor(c, F32.to_bits(f32v)),
			i64v: I64.minus_wrap(d, 5.I64),
			u64v: U64.plus_wrap(e, p.b),
			u128v: U128.plus_wrap(f, p.d),
			i128v: I128.plus_wrap(g, Dec.to_attos(decv)),
			f32b: F32.to_bits(f32v + F32.from_bits(0x3f800000.U32)),
			f64b: F64.to_bits(f64v * F64.from_bits(0x4004000000000000.U64)),
			deca: Dec.to_attos(decv + Dec.from_attos(500000000000000000.I128)),
			v8b: U8x16.to_u128_bits(v8_2),
			v16b: I16x8.to_u128_bits(v16_2),
			s: Str.concat(s, "_wide"),
			llen: List.len(List.append(xs, e)),
			pad: { ..p, c: U8.plus_wrap(p.c, 1.U8) },
		}
	}

	poly_twice : (a -> a), a -> a
	poly_twice = |f, x| f(f(x))

	fmt_out : OutRec -> Str
	fmt_out = |o| "${o.u8v.to_str()}|${o.u16v.to_str()}|${o.u32v.to_str()}|${o.i64v.to_str()}|${o.u64v.to_str()}|${o.u128v.to_str()}|${o.i128v.to_str()}|${o.f32b.to_str()}|${o.f64b.to_str()}|${o.deca.to_str()}|${o.v8b.to_str()}|${o.v16b.to_str()}|${o.s}|${o.llen.to_str()}|${o.pad.c.to_str()}"
}
