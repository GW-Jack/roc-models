import Helper

compute : U64 -> Str
compute = |seed| {
	c1 = Helper.build_chain(5 + seed, Helper.Chain.Nil)
	c2 = Helper.build_chain(5 + seed, Helper.Chain.Nil)
	c3 = Helper.Chain.Cons(99, "extra_heap_string_tail", c1)
	t1 = Helper.build_tree(3 + seed, 1.U8)
	t2 = Helper.build_tree(3 + seed, 1.U8)
	n1 = Helper.Note.Loud(Str.concat("alert_", seed.to_str()), 42 + seed)
	n2 = Helper.Note.Quiet(7.U8)
	eqs = "${Str.inspect(c1 == c2)}:${Str.inspect(c1 == c3)}:${Str.inspect(t1 == t2)}:${Str.inspect(n1 == n2)}"
	"${eqs}\n${Helper.sum_tree(t1).to_str()}\n${Str.inspect(n1)}|${Str.inspect(n2)}\n${Str.inspect(c1)}"
}

main! = |args| {
	seed = args.len() * 0
	echo!(compute(seed))
	Ok({})
}
