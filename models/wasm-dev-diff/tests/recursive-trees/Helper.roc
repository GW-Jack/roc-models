Helper :: [].{
	Chain := [Nil, Cons(U64, Str, Chain)].{
		is_eq : _
	}

	Tree := [Leaf(U8, U128), Branch(Str, Tree, Tree)].{
		is_eq : _
	}

	Note := [Quiet(U8), Loud(Str, U64)].{
		is_eq : _
		to_inspect : Note -> Str
		to_inspect = |n| match n {
			Quiet(b) => "Q(${b.to_str()})"
			Loud(s, k) => "L(${s}:${k.to_str()})"
		}
	}

	build_chain : U64, Chain -> Chain
	build_chain = |n, acc| if n == 0 acc else Helper.build_chain(n - 1, Chain.Cons(n, Str.concat("node_payload_", n.to_str()), acc))

	build_tree : U64, U8 -> Tree
	build_tree = |depth, tag| if depth == 0 {
		Tree.Leaf(tag, (tag.to_u128() + 1) * 1000000000000000000.U128)
	} else {
		left = Helper.build_tree(depth - 1, (tag.to_u64() + 1).to_u8_wrap())
		right = Helper.build_tree(depth - 1, (tag.to_u64() + 2).to_u8_wrap())
		Tree.Branch(Str.concat("branch_depth_", depth.to_str()), left, right)
	}

	sum_tree : Tree -> U128
	sum_tree = |t| match t {
		Tree.Leaf(b, n) => b.to_u128() + n
		Tree.Branch(s, l, r) => Str.count_utf8_bytes(s).to_u128() + Helper.sum_tree(l) + Helper.sum_tree(r)
	}
}
