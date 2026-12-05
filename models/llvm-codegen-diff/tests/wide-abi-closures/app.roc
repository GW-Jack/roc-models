import Helper

compute : U64 -> Str
compute = |seed| {
	p0 : Helper.Pad
	p0 = { a: U64.to_u8_wrap(seed + 3), b: seed + 40, c: 9.U8, d: 18446744073709551617.U128 + U64.to_u128(seed) }
	o0 = Helper.wide_14(
		U64.to_u8_wrap(seed + 11),
		{},
		U64.to_u16_wrap(seed + 500),
		U64.to_u32_wrap(seed + 100000),
		I64.plus_wrap(-42.I64, U64.to_i64_wrap(seed)),
		seed + 99,
		U128.plus_wrap(340282366920938463463.U128, U64.to_u128(seed)),
		I128.plus_wrap(-99999999999999999999.I128, U64.to_i128(seed)),
		F32.from_bits(U32.plus_wrap(0x40200000.U32, U64.to_u32_wrap(seed))),
		F64.from_bits(U64.plus_wrap(0xc00e000000000000.U64, seed)),
		Dec.from_attos(1250000000000000000.I128 + U64.to_i128(seed)),
		U8x16.from_u128_bits(0x0102030405060708090a0b0c0d0e0f10.U128 + U64.to_u128(seed)),
		I16x8.from_u128_bits(0x00100020003000400050006000700080.U128 + U64.to_u128(seed)),
		Str.concat("abi_heap_str_0123456789", if seed == 0 "" else "!"),
		[1.U64, 2.U64, 3.U64],
		p0,
	)
	var $cap = Str.concat("snap", if seed == 0 "" else "!")
	step = |r| { ..r, u64v: U64.plus_wrap(r.u64v, 10.U64), s: Str.concat(r.s, $cap) }
	$cap = "mutated_after"
	o1 = Helper.poly_twice(step, o0)
	"${Helper.fmt_out(o1)}|${$cap}"
}

main! = |args| {
	seed = args.len() * 0
	echo!(compute(seed))
	Ok({})
}
