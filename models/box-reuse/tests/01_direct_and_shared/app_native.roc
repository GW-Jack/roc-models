import Helper

bump_f64 : Box(F64) -> Box(F64)
bump_f64 = |bf| Box.box(Box.unbox(bf) + F64.from_bits(0x3FE0000000000000.U64))

bump_vec : Box(U8x16) -> Box(U8x16)
bump_vec = |bv| Box.box(U8x16.plus_wrap(Box.unbox(bv), U8x16.splat(2.U8)))

bump_dec : Box(Dec) -> Box(Dec)
bump_dec = |bd| Box.box(Box.unbox(bd) + 0.25.Dec)

bump_i128 : Box(I128) -> Box(I128)
bump_i128 = |bi| Box.box(I128.plus_wrap(Box.unbox(bi), 10000000000000000001.I128))

compute : U64 -> Str
compute = |seed| {
	# Unique updates
	u1 = Helper.bump_u64(Box.box(U64.plus_wrap(10.U64, seed)))
	u2 = Helper.bump_u64(u1)

	# Shared update: s_orig MUST stay unchanged after bump_str and overwrite_str!
	s_orig = Box.box(Str.drop_prefix(Str.concat("HDR:", "long_heap_payload_original_0123"), "HDR:"))
	s_upd = Helper.bump_str(s_orig)
	s_ovw = Helper.overwrite_str(s_orig)

	# Unique overwrite of Box(Str) and nested Box(Box(Str))
	s_uniq_ovw = Helper.overwrite_str(Box.box("discarded_unique_heap_string_payload"))
	bb_orig = Box.box(Box.box("nested_box_heap_string_payload_01"))
	bb_upd = Helper.bump_box_str(bb_orig)

	# Non-RC struct, ZST, F64, U8x16, Dec, I128
	p_orig = Box.box({ a: U64.plus_wrap(5.U64, seed), b: 4.U8 })
	p_upd = Helper.bump_pair(p_orig)
	z_upd = Helper.bump_zst(Box.box({}))
	_ = Box.unbox(z_upd)
	f_upd = bump_f64(bump_f64(Box.box(F64.from_bits(U64.plus_wrap(0x3FF0000000000000.U64, seed)))))
	v_upd = bump_vec(bump_vec(Box.box(U8x16.from_u128_bits(U128.plus_wrap(1.U128, U64.to_u128(seed))))))
	d_upd = bump_dec(bump_dec(Box.box(1.5.Dec)))
	i_upd = bump_i128(Box.box(I128.plus_wrap((-5.I128), U64.to_i128(seed))))

	lines = [
		Str.concat("u2=", U64.to_str(Box.unbox(u2))),
		Str.concat("s_orig=", Box.unbox(s_orig)),
		Str.concat("s_upd=", Box.unbox(s_upd)),
		Str.concat("s_ovw=", Box.unbox(s_ovw)),
		Str.concat("s_uniq_ovw=", Box.unbox(s_uniq_ovw)),
		Str.concat("bb_orig=", Box.unbox(Box.unbox(bb_orig))),
		Str.concat("bb_upd=", Box.unbox(Box.unbox(bb_upd))),
		Str.concat("p_orig=", Str.concat(U64.to_str(Box.unbox(p_orig).a), Str.concat(",", U8.to_str(Box.unbox(p_orig).b)))),
		Str.concat("p_upd=", Str.concat(U64.to_str(Box.unbox(p_upd).a), Str.concat(",", U8.to_str(Box.unbox(p_upd).b)))),
		Str.concat("f_upd=", U64.to_str(F64.to_bits(Box.unbox(f_upd)))),
		Str.concat("v_upd=", U128.to_str(U8x16.to_u128_bits(Box.unbox(v_upd)))),
		Str.concat("d_upd=", Dec.to_str(Box.unbox(d_upd))),
		Str.concat("i_upd=", I128.to_str(Box.unbox(i_upd))),
	]
	Str.join_with(lines, "\n")
}

main! = |args| {
	seed = List.len(args) * 0.U64
	echo!(Str.concat(compute(seed), "\u(001e)END"))
	Ok({})
}
