import Helper

compute : U64 -> Str
compute = |seed| {
	r1 = Helper.run_step(Helper.repack_u64(U64.plus_wrap(3.U64, seed), U64.plus_wrap(7.U64, seed)), 2.U64)
	r2 = Helper.run_step(Helper.repack_u64(U64.plus_wrap(5.U64, seed), U64.plus_wrap(11.U64, seed)), 3.U64)
	r3 = Helper.run_step(Helper.repack_str("discard_heap_str_012345", "keep_heap_str_987654321"), 2.U64)
	r4 = Helper.run_step(Helper.repack_box_str(Box.box("discard_box_heap_01234"), Box.box("keep_box_heap_5678901")), 2.U64)
	n1 = Helper.neg_call_both("first_heap_cap_01234:", "second_heap_cap_56789:", U64.plus_wrap(4.U64, seed))
	n2 = Box.unbox(Helper.neg_capture_first("inner_heap_01234:", "outer_heap_56789"))(U64.plus_wrap(6.U64, seed))
	n3 = Box.unbox(Helper.neg_diff_layout(U64.plus_wrap(9.U64, seed), { s: "rec_cap_heap_01234", xs: [2.U64, 5.U64, 8.U64] }))(U64.plus_wrap(3.U64, seed))

	lines = [
		Str.concat("r1=", r1),
		Str.concat("r2=", r2),
		Str.concat("r3=", r3),
		Str.concat("r4=", r4),
		Str.concat("n1=", n1),
		Str.concat("n2=", n2),
		Str.concat("n3=", n3),
	]
	Str.join_with(lines, "\n")
}

main! = |args| {
	seed = List.len(args) * 0.U64
	echo!(Str.concat(compute(seed), "\u(001e)END"))
	Ok({})
}
