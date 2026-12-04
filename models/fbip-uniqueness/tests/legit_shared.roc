keep_both : List(U64), U64 -> (List(U64), List(U64))
keep_both = |xs, v| {
	ys = List.append(xs, v)
	(xs, ys)
}

run : U64 -> U64
run = |n| {
	xs = List.append(List.with_capacity(4), n)
	(a, b) = keep_both(xs, n + 1)
	List.len(a) + List.len(b)
}

expect run(3) == 3
