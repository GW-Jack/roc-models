import Helper

compute : U64 -> Str
compute = |seed| {
	# Seamless slices + split_on + guarded string patterns (#13426)
	raw1 = Str.concat("alpha:middle_heap_seg:omega_", seed.to_str())
	raw2 = Str.concat("head-tail_long_payload_", seed.to_str())
	raw3 = Str.concat("no_delim_here_", seed.to_str())
	p1 = Helper.parse_guarded(raw1)
	p2 = Helper.parse_guarded(raw2)
	p3 = Helper.parse_guarded(raw3)
	parts = Str.split_on(raw1, ":")
	sm = Helper.slice_middle(parts)

	# Nested List(List(U8)) drop_last + alias uniqueness (#13020)
	inner = List.with_capacity(8).append(seed.to_u8_wrap()).append(42.U8)
	outer = [[1.U8, 2.U8], [3.U8], inner]
	dropped = List.drop_last(outer, 1 + seed)
	grown = List.append(inner, 99.U8)
	rest_view = match outer {
		[a, .. as mid, b] => "${List.len(a).to_str()}:${List.len(mid).to_str()}:${List.len(b).to_str()}"
		_ => "short"
	}

	# Return a seamless slice of a heap-allocated string to stress host wasm_free_result
	full = Str.concat("SLICE_PREFIX:", "${p1}\n${p2}\n${p3}\n${sm}\n${List.len(dropped).to_str()}:${List.len(grown).to_str()}:${rest_view}")
	Str.drop_prefix(full, "SLICE_PREFIX:")
}

main! = |args| {
	seed = args.len() * 0
	echo!(compute(seed))
	Ok({})
}
