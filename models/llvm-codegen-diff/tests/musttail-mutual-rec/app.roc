import Helper

compute : U64 -> Str
compute = |seed| {
	base = Helper.Acc.{
		a: U64.to_u8_wrap(seed + 1),
		b: seed,
		c: 100000000000000000000.U128 + U64.to_u128(seed),
		d: Dec.from_attos(1000000000000000000.I128),
		v: U8x16.from_u128_bits(0x112233445566778899aabbccddeeff00.U128 + U64.to_u128(seed)),
		s: Str.concat("init", if seed == 0 "" else "!"),
		xs: [],
	}
	r1 = Helper.ev(7 + seed, base, "_END", 10 + seed)
	r2 = Helper.od(6 + seed, base, "PRE_", 20 + seed)
	"${Helper.fmt_acc(r1)}\n${Helper.fmt_acc(r2)}"
}

main! = |args| {
	seed = args.len() * 0
	echo!(compute(seed))
	Ok({})
}
