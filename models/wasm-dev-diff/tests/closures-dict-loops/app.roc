import Helper

compute : U64 -> Str
compute = |seed| {
	# Closures capturing refcounted strings passed to polymorphic Boxy HOF
	f1 = Helper.mk_adder(Str.concat("captured_heap_str_", seed.to_str()), 7.I64)
	f2 = Helper.mk_wrapper(Str.concat("wrap_", seed.to_str()))
	r1 = Helper.apply_twice(f1, 10.I64)
	r2 = Helper.apply_twice(f2, "payload_long_string")

	# Dict with derived is_eq / to_hash keys, observed canonically (order-independent)
	k1 = Helper.Key.{ tag: (seed + 1).to_u8_wrap(), name: Str.concat("key_alpha_", seed.to_str()) }
	k2 = Helper.Key.{ tag: 2.U8, name: "key_beta_long_heap" }
	k3 = Helper.Key.{ tag: 3.U8, name: "key_gamma_long_heap" }
	d0 = Dict.empty().insert(k1, "v1_heap_value").insert(k2, "v2_heap_value")
	d1 = d0.insert(k3, "v3_heap_value").remove(k1)
	d_sum = Dict.fold(d1, 0.U64, |acc, k, v| acc + k.tag.to_u64() + Str.count_utf8_bytes(k.name) + Str.count_utf8_bytes(v))
	d0_has_k1 = Dict.contains(d0, k1)
	d1_has_k1 = Dict.contains(d1, k1)

	# for / while / var $... loops including iterator adapters
	var $iter_sum = 0.U64
	for n in [1.U64 + seed, 2, 3, 4].iter().map(|x| x * 2).append(10.U64) {
		$iter_sum = $iter_sum + n
	}

	var $wacc = Str.concat("loop_", seed.to_str())
	var $i = 0.U64
	while $i < 4 + seed {
		$wacc = Str.concat($wacc, ":${$i.to_str()}")
		$i = $i + 1
	}

	"${r1.to_str()}|${r2}\n${Dict.len(d0).to_str()}:${Dict.len(d1).to_str()}:${d_sum.to_str()}:${Str.inspect(d0_has_k1)}:${Str.inspect(d1_has_k1)}\n${$iter_sum.to_str()}|${$wacc}"
}

main! = |args| {
	seed = args.len() * 0
	echo!(compute(seed))
	Ok({})
}
