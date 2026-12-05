Helper :: [].{
	Node := [Leaf(Str), Cons(Str, Box(Node))]

	map_node : Node, Str -> Node
	map_node = |node, suf|
		match node {
			Leaf(s) => Helper.Node.Leaf(Str.concat(s, suf))
			Cons(s, rest) => Helper.Node.Cons(Str.concat(s, suf), Helper.upd_box_node(rest, suf))
		}

	upd_box_node : Box(Node), Str -> Box(Node)
	upd_box_node = |bn, suf| Box.box(Helper.map_node(Box.unbox(bn), suf))

	bump_u64 : Box(U64) -> Box(U64)
	bump_u64 = |b| Box.box(U64.plus_wrap(Box.unbox(b), 3.U64))

	fmt_node : Node -> Str
	fmt_node = |n|
		match n {
			Leaf(s) => Str.concat("Leaf(", Str.concat(s, ")"))
			Cons(s, rest) => Str.concat("Cons(", Str.concat(s, Str.concat(",", Str.concat(Helper.fmt_node(Box.unbox(rest)), ")"))))
		}
}
