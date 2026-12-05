# Well-formed helper module with an opaque type and a recursive transparent nominal.

Helper :: [].{
	Secret :: [Secret(I64, Str)].{
		make : I64, Str -> Secret
		make = |n, s| Secret(n, s)

		score : Secret -> I64
		score = |Secret(n, _)| n
	}

	Tree := [Leaf(I64), Node(Tree, Tree)].{
		sum : Tree -> I64
		sum = |t| match t {
			Leaf(n) => n
			Node(l, r) => l.sum() + r.sum()
		}
	}

	safe_inc : I64 -> Try(I64, [Oops])
	safe_inc = |n| if n < 0.I64 { Err(Oops) } else { Ok(n + 1.I64) }
}
