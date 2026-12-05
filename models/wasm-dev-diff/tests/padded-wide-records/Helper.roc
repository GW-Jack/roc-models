Helper :: [].{
	PadRec : { a : U8, b : U64, c : U8, d : U128 }

	Wide16 := {
		f0 : U8,
		f1 : U64,
		f2 : U8,
		f3 : U128,
		f4 : I128,
		f5 : Dec,
		f6 : Str,
		f7 : Box({}),
		f8 : U8,
		f9 : U64,
		f10 : I64,
		f11 : Str,
		f12 : U128,
		f13 : Bool,
		f14 : Dec,
		f15 : U8,
	}

	bump_pad : PadRec, U64 -> PadRec
	bump_pad = |r, seed| {
		a: (r.a.to_u64() + seed + 3).to_u8_wrap(),
		b: r.b + seed + 100,
		c: (r.c.to_u64() + 5).to_u8_wrap(),
		d: r.d + 18446744073709551617.U128 + seed.to_u128(),
	}

	summarize_wide : Wide16 -> Str
	summarize_wide = |w| {
		{} = Box.unbox(w.f7)
		s1 = (w.f0.to_u64() + w.f1 + w.f2.to_u64() + w.f8.to_u64() + w.f9 + w.f15.to_u64()).to_str()
		s2 = (w.f3 + w.f12).to_str()
		s3 = (w.f4 - 1000000000000.I128).to_str()
		s4 = (w.f5 + w.f14).to_str()
		"${s1}|${s2}|${s3}|${s4}|${w.f6}|${w.f11}|${w.f10.to_str()}|${Str.inspect(w.f13)}"
	}
}
