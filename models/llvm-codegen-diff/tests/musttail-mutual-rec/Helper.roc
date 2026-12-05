Helper :: [].{
	Acc := {
		a : U8,
		b : U64,
		c : U128,
		d : Dec,
		v : U8x16,
		s : Str,
		xs : List(U64),
	}

	ev : U64, Acc, Str, U64 -> Acc
	ev = |n, acc, tag, salt| if n == 0 {
		{ ..acc, s: Str.concat(acc.s, tag), b: U64.plus_wrap(acc.b, salt) }
	} else {
		Helper.od(
			n - 1,
			{
				..acc,
				a: U8.plus_wrap(acc.a, 1.U8),
				b: U64.plus_wrap(acc.b, n),
				c: U128.plus_wrap(acc.c, U64.to_u128(n)),
				d: acc.d + Dec.from_attos(250000000000000000.I128),
				v: U8x16.plus_wrap(acc.v, U8x16.splat(1.U8)),
				s: Str.concat(acc.s, ":E"),
				xs: List.append(acc.xs, n),
			},
			tag,
			U64.plus_wrap(salt, 3.U64),
		)
	}

	od : U64, Acc, Str, U64 -> Acc
	od = |n, acc, tag, salt| if n == 0 {
		{ ..acc, s: Str.concat(tag, acc.s), b: U64.plus_wrap(acc.b, salt) }
	} else {
		Helper.ev(
			n - 1,
			{
				..acc,
				a: U8.plus_wrap(acc.a, 2.U8),
				b: U64.plus_wrap(acc.b, n * 2),
				c: U128.bitwise_xor(acc.c, U64.to_u128(salt)),
				d: acc.d - Dec.from_attos(125000000000000000.I128),
				v: U8x16.bitwise_xor(acc.v, U8x16.splat(2.U8)),
				s: Str.concat(acc.s, "-O"),
				xs: List.append(acc.xs, salt),
			},
			tag,
			U64.plus_wrap(salt, 5.U64),
		)
	}

	fmt_acc : Acc -> Str
	fmt_acc = |r| "${r.a.to_str()}|${r.b.to_str()}|${r.c.to_str()}|${Dec.to_attos(r.d).to_str()}|${U8x16.to_u128_bits(r.v).to_str()}|${r.s}|${r.xs.len().to_str()}"
}
