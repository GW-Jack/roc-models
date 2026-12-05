Helper :: [].{
	PairNR : { a : U64, b : U8 }

	bump_u64 : Box(U64) -> Box(U64)
	bump_u64 = |b| Box.box(U64.plus_wrap(Box.unbox(b), 7.U64))

	bump_str : Box(Str) -> Box(Str)
	bump_str = |b| Box.box(Str.concat(Box.unbox(b), "_updated_heap_str"))

	overwrite_str : Box(Str) -> Box(Str)
	overwrite_str = |b| {
		_ = Box.unbox(b)
		Box.box("fresh_overwritten_heap_string_val")
	}

	bump_box_str : Box(Box(Str)) -> Box(Box(Str))
	bump_box_str = |bb| Box.box(Helper.bump_str(Box.unbox(bb)))

	bump_pair : Box(PairNR) -> Box(PairNR)
	bump_pair = |bp| {
		p = Box.unbox(bp)
		Box.box({ a: U64.plus_wrap(p.a, 10.U64), b: U8.plus_wrap(p.b, 3.U8) })
	}

	bump_zst : Box({}) -> Box({})
	bump_zst = |bz| {
		u = Box.unbox(bz)
		Box.box(u)
	}
}
