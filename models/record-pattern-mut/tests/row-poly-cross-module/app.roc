import Helper

mk_str : Str -> Str
mk_str = |s| s

fmt_bool : Bool -> Str
fmt_bool = |b| if b "T" else "F"

main! = |args| {
	z = args.len() * 0.U64
	r1 = { a_pad: 5.U8, b: 10.U8, flag: Bool.True, k: 7.U64 + z, lbl: mk_str("heap_row_alpha_0123456789abcdef"), z_nums: [1.U64, 2.U64] }
	r2 = { a_txt: mk_str("heap_lead_0123456789abcdef"), b: 20.U8, flag: Bool.False, k: 3.U64 + z, lbl: mk_str("hi"), z_flag: Bool.True }

	r1_u = Helper.upd_multi(r1, 4.U64, mk_str("_x"))
	r1_f = Helper.fold_rec(r1_u, [2.U64, 3.U64], |acc, v| { ..acc, k: acc.k + v, z_nums: acc.z_nums.append(v) })
	r1_rest = Helper.drop_k(r1_f)

	r2_t = Helper.apply_twice(r2, |rec| Helper.upd_multi(rec, 5.U64, mk_str("!")))
	r2_rest = Helper.drop_k(r2_t)

	# Verify both original snapshots remain intact and updated/rest records preserve all open-row fields
	l1 = "${r1.a_pad.to_str()}:${r1.b.to_str()}:${fmt_bool(r1.flag)}:${r1.k.to_str()}:${r1.lbl}:${r1.z_nums.len().to_str()}"
	l2 = "${r1_rest.a_pad.to_str()}:${r1_rest.b.to_str()}:${fmt_bool(r1_rest.flag)}:${r1_f.k.to_str()}:${r1_rest.lbl}:${r1_rest.z_nums.len().to_str()}"
	l3 = "${r2.a_txt}:${r2.b.to_str()}:${fmt_bool(r2.flag)}:${r2.k.to_str()}:${r2.lbl}:${fmt_bool(r2.z_flag)}"
	l4 = "${r2_rest.a_txt}:${r2_rest.b.to_str()}:${fmt_bool(r2_rest.flag)}:${r2_t.k.to_str()}:${r2_rest.lbl}:${fmt_bool(r2_rest.z_flag)}"
	echo!(Str.join_with([l1, l2, l3, l4], "\n"))
	Ok({})
}
