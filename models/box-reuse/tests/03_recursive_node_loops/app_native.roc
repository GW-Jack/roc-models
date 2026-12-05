import Helper

compute : U64 -> Str
compute = |seed| {
	var $n = Box.box(Helper.Node.Cons("root_heap_str_0123", Box.box(Helper.Node.Cons("mid", Box.box(Helper.Node.Leaf("leaf_heap_str_4567"))))))
	var $snap = $n
	var $i = 0.U64
	while $i < 3.U64 {
		$n = Helper.upd_box_node($n, "!")
		if $i == 0.U64 {
			$snap = $n
		}
		$i = $i + 1.U64
	}

	var $bu = Box.box(U64.plus_wrap(10.U64, seed))
	var $usnap = $bu
	var $j = 0.U64
	while $j < 4.U64 {
		$bu = Helper.bump_u64($bu)
		if $j == 1.U64 {
			$usnap = $bu
		}
		$j = $j + 1.U64
	}

	lines = [
		Str.concat("snap=", Helper.fmt_node(Box.unbox($snap))),
		Str.concat("final=", Helper.fmt_node(Box.unbox($n))),
		Str.concat("usnap=", U64.to_str(Box.unbox($usnap))),
		Str.concat("ufinal=", U64.to_str(Box.unbox($bu))),
	]
	Str.join_with(lines, "\n")
}

main! = |args| {
	seed = List.len(args) * 0.U64
	echo!(Str.concat(compute(seed), "\u(001e)END"))
	Ok({})
}
