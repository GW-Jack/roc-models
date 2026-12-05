import Helper

compute : U64 -> Str
compute = |seed| {
	zr0 : Helper.ZstRec
	zr0 = {
		a: {},
		b: U64.to_u8_wrap(seed + 10),
		c: {},
		d: 18446744073709551616.U128 + U64.to_u128(seed),
		e: Str.concat("zst_heap_payload_", if seed == 0 "" else "!"),
		f: {},
	}
	wz0 = Helper.WrapZst.WrapZst({})
	wb0 = Helper.WrapBig.WrapBig(999.U128 + U64.to_u128(seed), Str.concat("wrap_", if seed == 0 "" else "!"))
	lz0 : List({})
	lz0 = [{}, {}, {}, {}]
	(zr1, wb1, zlen) = Helper.transform_zst(zr0, wz0, wb0, Box.box({}), lz0, {})
	(u_back, zr2) = Helper.poly_swap((zr1, {}))
	{} = u_back
	wb_txt = match wb1 { Helper.WrapBig.WrapBig(n, s) => "${n.to_str()}:${s}" }
	p1 = Helper.parse_multi(Str.concat("preXXmidYYmidZZ", if seed == 0 "" else "!"))
	p2 = Helper.parse_multi(Str.concat("pre1mid2end3end", if seed == 0 "" else "!"))
	p3 = Helper.parse_multi(Str.concat("pre1mid2mid3end", if seed == 0 "" else "!"))
	"${zr2.b.to_str()}|${zr2.d.to_str()}|${zr2.e}|${wb_txt}|${zlen.to_str()}|${p1}|${p2}|${p3}"
}

main! = |args| {
	seed = args.len() * 0
	echo!(compute(seed))
	Ok({})
}
