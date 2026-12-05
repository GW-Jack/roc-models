import Leaf

main! = |_| {
	sl = Leaf.leaf_seal
	echo!(sl.extra.to_str())
	Ok({})
}
