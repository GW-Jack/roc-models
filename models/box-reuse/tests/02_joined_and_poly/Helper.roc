Helper :: [].{
	RecRC : { s : Str, xs : List(U64) }
	TagRC := [A(Str), B(List(U64))]

	poly_map : Box(a), (a -> a) -> Box(a)
	poly_map = |b, f| Box.box(f(Box.unbox(b)))

	step_u64 : U64 -> U64
	step_u64 = |x| if x > 10.U64 U64.plus_wrap(x, 3.U64) else U64.plus_wrap(x * 2.U64, 1.U64)

	join_var_u64 : Box(U64) -> Box(U64)
	join_var_u64 = |b| {
		x = Box.unbox(b)
		var $y = 0.U64
		$y = Helper.step_u64(x)
		Box.box($y)
	}

	step_str : Str -> Str
	step_str = |s| Str.concat(s, ":joined")

	join_var_str : Box(Str) -> Box(Str)
	join_var_str = |b| {
		x = Box.unbox(b)
		var $y = ""
		$y = Helper.step_str(x)
		Box.box($y)
	}

	join_if_str : Box(Str) -> Box(Str)
	join_if_str = |b| {
		x = Box.unbox(b)
		Box.box(if Str.count_utf8_bytes(x) > 5.U64 Str.concat(x, ":long") else Str.concat(x, ":short"))
	}

	update_rc_rec : Box(RecRC) -> Box(RecRC)
	update_rc_rec = |br| {
		r = Box.unbox(br)
		Box.box({ s: Str.concat(r.s, "!"), xs: List.append(r.xs, 99.U64) })
	}

	update_rc_tag : Box(TagRC) -> Box(TagRC)
	update_rc_tag = |bt| {
		t = Box.unbox(bt)
		Box.box(
			match t {
				A(s) => Helper.TagRC.B([Str.count_utf8_bytes(s), 7.U64])
				B(xs) => Helper.TagRC.A(Str.concat("n=", U64.to_str(List.len(xs))))
			},
		)
	}
}
