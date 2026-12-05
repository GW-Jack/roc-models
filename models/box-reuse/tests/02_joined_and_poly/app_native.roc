import Helper

fmt_rec : Helper.RecRC -> Str
fmt_rec = |r| Str.concat(r.s, Str.concat("|", Str.join_with(List.map(r.xs, U64.to_str), ",")))

fmt_tag : Helper.TagRC -> Str
fmt_tag = |t|
	match t {
		A(s) => Str.concat("A:", s)
		B(xs) => Str.concat("B:", Str.join_with(List.map(xs, U64.to_str), ","))
	}

compute : U64 -> Str
compute = |seed| {
	u1 = Helper.join_var_u64(Box.box(U64.plus_wrap(5.U64, seed)))
	u2 = Helper.join_var_u64(Box.box(U64.plus_wrap(12.U64, seed)))
	s1 = Helper.join_var_str(Box.box("heap_str_for_join_var_test"))
	s2 = Helper.join_if_str(Box.box("hi"))
	s3 = Helper.join_if_str(Box.box("long_heap_string_branch"))

	p_u = Helper.poly_map(Box.box(U64.plus_wrap(20.U64, seed)), |x| U64.plus_wrap(x, 5.U64))
	p_s = Helper.poly_map(Box.box("poly_heap_payload_0123456"), |s| Str.concat(s, "_p"))
	p_ls = Helper.poly_map(Box.box(["alpha_heap_012345", "beta"]), |xs| List.append(xs, "gamma"))

	# RC aggregates inside Box (payloadNeedsOwnedUnbox == true): unique AND shared
	rr_orig = Box.box({ s: "rec_heap_str_012345", xs: [1.U64, 2.U64] })
	rr_upd = Helper.update_rc_rec(rr_orig)
	rt_upd = Helper.update_rc_tag(Helper.update_rc_tag(Box.box(Helper.TagRC.A("hello_rc_tag_heap"))))

	lines = [
		Str.concat("u1=", U64.to_str(Box.unbox(u1))),
		Str.concat("u2=", U64.to_str(Box.unbox(u2))),
		Str.concat("s1=", Box.unbox(s1)),
		Str.concat("s2=", Box.unbox(s2)),
		Str.concat("s3=", Box.unbox(s3)),
		Str.concat("p_u=", U64.to_str(Box.unbox(p_u))),
		Str.concat("p_s=", Box.unbox(p_s)),
		Str.concat("p_ls=", Str.join_with(Box.unbox(p_ls), ",")),
		Str.concat("rr_orig=", fmt_rec(Box.unbox(rr_orig))),
		Str.concat("rr_upd=", fmt_rec(Box.unbox(rr_upd))),
		Str.concat("rt_upd=", fmt_tag(Box.unbox(rt_upd))),
	]
	Str.join_with(lines, "\n")
}

main! = |args| {
	seed = List.len(args) * 0.U64
	echo!(Str.concat(compute(seed), "\u(001e)END"))
	Ok({})
}
