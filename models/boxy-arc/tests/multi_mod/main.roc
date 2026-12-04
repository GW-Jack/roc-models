import Lib

expect {
	tree = Lib.BoxTree.Fork(
		Lib.BoxTree.Tip("cross-module-left-heap-allocated-string"),
		Lib.BoxTree.Tip("cross-module-right-heap-allocated-string"),
	)
	rec = Lib.poly_update_a({ a: Lib.join_tree(tree), b: [1.U64, 2.U64], z: {} }, |s| "(${s})")
	bx = Lib.poly_map_box(Box.box(rec.a), |s| "${s}!")
	bz = Lib.poly_map_box(Box.box({}), |u| u)
	out = Lib.poly_apply(|s| s, Box.unbox(bx))
	(out == "(cross-module-left-heap-allocated-string/cross-module-right-heap-allocated-string)!") and (Box.unbox(bz) == {})
}
