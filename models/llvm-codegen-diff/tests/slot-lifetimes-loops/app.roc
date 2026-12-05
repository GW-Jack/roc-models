import Helper

compute : U64 -> Str
compute = |seed| {
	r0 = Helper.BigRec.{
		a: U64.to_u8_wrap(seed + 5),
		b: seed + 10,
		c: U128.plus_wrap(100000000000000000000.U128, U64.to_u128(seed)),
		d: Dec.from_attos(2500000000000000000.I128 + U64.to_i128(seed)),
		s: Str.concat("heap_init_slot_", if seed == 0 "" else "!"),
		xs: [1.U64, 2.U64],
	}
	items = [
		Str.concat("preAAmidBBend", if seed == 0 "" else "!"),
		Str.concat("pre1mid2end3end", if seed == 0 "" else "!"),
		Str.concat("STOP", if seed == 0 "" else "!"),
		Str.concat("NEVER_REACHED", if seed == 0 "" else "!"),
	]
	Helper.loop_slots(r0, items, seed)
}

main! = |args| {
	seed = args.len() * 0
	echo!(compute(seed))
	Ok({})
}
