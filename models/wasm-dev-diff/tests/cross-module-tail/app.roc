import Helper

compute : U64 -> Str
compute = |seed| {
	r0 = Helper.even_rec(7 + seed, { a: 1.U8, b: seed, s: "start" }, "_END_HEAP_TAG")
	r1 = Helper.odd_rec(6 + seed, { a: 2.U8, b: seed + 1, s: "go" }, "PRE_HEAP_")
	st = Helper.self_tail(5 + seed, "base")
	poly_s = Helper.apply_n(|x| Str.concat(x, ":p"), 4 + seed, Str.concat("init_", seed.to_str()))
	poly_rec = Helper.apply_n(|r| { ..r, b: r.b + 10 }, 3 + seed, r0)
	"${r0.a.to_str()}|${r0.b.to_str()}|${r0.s}\n${r1.a.to_str()}|${r1.b.to_str()}|${r1.s}\n${st}\n${poly_s}\n${poly_rec.b.to_str()}"
}

main! = |args| {
	seed = args.len() * 0
	echo!(compute(seed))
	Ok({})
}
