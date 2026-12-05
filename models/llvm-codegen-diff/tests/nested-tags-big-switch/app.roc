import Helper

compute : U64 -> Str
compute = |seed| {
	v1 : Helper.NestVal
	v1 = Ok(C({ x: U64.to_u8_wrap(seed + 7), y: seed + 123456789, z: 99.U8 }))
	v2 : Helper.NestVal
	v2 = Ok(C({ x: U64.to_u8_wrap(seed + 7), y: seed + 123456789, z: 99.U8 }))
	v3 : Helper.NestVal
	v3 = Ok(B(18446744073709551619.U128 + U64.to_u128(seed), Str.concat("heap_nest_", if seed == 0 "" else "!")))
	v4 : Helper.NestVal
	v4 = Err(E2(1.U8, 2.U8, U64.to_u8_wrap(seed + 3)))
	v5 : Helper.NestVal
	v5 = Err(E1(Dec.from_attos(-500000000000000000.I128)))
	v6 : Helper.NestVal
	v6 = Err(E3)

	c1 = Helper.check_nest(v1, v2, [v2, v3, v4, v5, v6])
	c2 = Helper.check_nest(v3, v4, [v1, v3, v6])

	b_list : List(Helper.BigEnum)
	b_list = [
		if seed == 0 T0 else T1,
		if seed == 0 T128 else T127,
		if seed == 0 T255 else T256,
		if seed == 0 T263 else T2,
		if seed == 0 T199 else T0,
	]
	var $bsum = 0.U64
	for b in b_list {
		$bsum = $bsum + Helper.score_big(b)
	}

	i_list = [
		I64.plus_wrap(-9223372036854775808.I64, U64.to_i64_wrap(seed)),
		I64.plus_wrap(-7.I64, U64.to_i64_wrap(seed)),
		U64.to_i64_wrap(seed),
		I64.plus_wrap(9223372036854775807.I64, U64.to_i64_wrap(seed)),
		I64.plus_wrap(12345.I64, U64.to_i64_wrap(seed)),
	]
	var $sp = ""
	for n in i_list {
		$sp = "${$sp}|${Helper.switch_i64(n)}"
	}
	"${c1}\n${c2}\n${$bsum.to_str()}\n${$sp}"
}

main! = |args| {
	seed = args.len() * 0
	echo!(compute(seed))
	Ok({})
}
