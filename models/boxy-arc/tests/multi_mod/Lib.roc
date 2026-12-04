Lib :: [].{
	BoxTree := [Tip(Str), Fork(BoxTree, BoxTree)]

	poly_apply : (a -> b), a -> b
	poly_apply = |f, x| f(x)

	poly_map_box : Box(a), (a -> b) -> Box(b)
	poly_map_box = |bx, f| Box.box(f(Box.unbox(bx)))

	poly_update_a : { a : a, ..rest }, (a -> a) -> { a : a, ..rest }
	poly_update_a = |rec, f| { ..rec, a: f(rec.a) }

	join_tree : BoxTree -> Str
	join_tree = |t| match t {
		Tip(s) => s
		Fork(l, r) => "${join_tree(l)}/${join_tree(r)}"
	}
}
