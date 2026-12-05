import Helper

compute : U64 -> Str
compute = |seed| {
	p0 : Helper.PadRec
	p0 = {
		a: (seed + 7).to_u8_wrap(),
		b: seed + 42,
		c: (seed + 250).to_u8_wrap(),
		d: 1000000000000000000000.U128 + seed.to_u128(),
	}
	p1 = Helper.bump_pad(p0, seed)
	w : Helper.Wide16
	w = Helper.Wide16.{
		f0: p1.a,
		f1: p1.b,
		f2: p1.c,
		f3: p1.d,
		f4: (-18446744073709551619.I128) + seed.to_i128(),
		f5: 12.5.Dec + seed.to_dec(),
		f6: Str.concat("heap_wide_field_alpha_", seed.to_str()),
		f7: Box.box({}),
		f8: 9.U8,
		f9: 77.U64 + seed,
		f10: -13.I64,
		f11: Str.concat("heap_wide_field_beta_", p1.b.to_str()),
		f12: 340282366920938463463.U128,
		f13: p1.b > 100,
		f14: -3.25.Dec,
		f15: 2.U8,
	}
	"${p1.a.to_str()}:${p1.b.to_str()}:${p1.c.to_str()}:${p1.d.to_str()}\n${Helper.summarize_wide(w)}"
}

main! = |args| {
	seed = args.len() * 0
	echo!(compute(seed))
	Ok({})
}
