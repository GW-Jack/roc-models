Helper :: [].{
	ZstRec : { a : {}, b : U8, c : {}, d : U128, e : Str, f : {} }
	WrapZst := [WrapZst({})]
	WrapBig := [WrapBig(U128, Str)]

	poly_swap : (a, b) -> (b, a)
	poly_swap = |pair| (pair.1, pair.0)

	transform_zst : ZstRec, WrapZst, WrapBig, Box({}), List({}), {} -> (ZstRec, WrapBig, U64)
	transform_zst = |zr, wz, wb, bz, lz, u| {
		{} = u
		{} = Box.unbox(bz)
		{} = match wz { WrapZst.WrapZst(x) => x }
		lz2 = List.append(List.drop_last(lz, 1.U64), {})
		wb2 = match wb {
			WrapBig.WrapBig(n, s) => WrapBig.WrapBig(U128.plus_wrap(n, zr.d), Str.concat(s, zr.e))
		}
		zr2 = { ..zr, b: U8.plus_wrap(zr.b, U64.to_u8_wrap(List.len(lz2))), e: Str.concat(zr.e, "_ok") }
		(zr2, wb2, List.len(lz2))
	}

	parse_multi : Str -> Str
	parse_multi = |s| match s {
		"pre${a}mid${b}end" => "END(${a}|${b})"
		"pre${a}mid${b}" => "OPEN(${a}|${b})"
		_ => "MISS(${s})"
	}
}
