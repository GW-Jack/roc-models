# Clean `.boxy` fixture exercising recursive nominals, nested destructuring, field takes,
# recursion-box releases, and residual shells.

Tree := [Leaf({ label : Str, weight : U64 }), Node(Tree, Str, Tree)]

map_pair : (a -> b), { first : a, second : a } -> { first : b, second : b }
map_pair = |f, p| { first: f(p.first), second: f(p.second) }

flatten : Tree -> Str
flatten = |t| match t {
	Leaf(info) => "${info.label}:${Str.inspect(info.weight)}"
	Node(l, mid, r) => "${flatten(l)}-${mid}-${flatten(r)}"
}

unwrap_tag : [Some(a), None], a -> a
unwrap_tag = |m, fallback| match m {
	Some(x) => x
	None => fallback
}

expect {
	t = Tree.Node(
		Tree.Leaf({ label: "left-branch-heap-allocated-string-0123456789", weight: 1.U64 }),
		"center-heap-allocated-string",
		Tree.Leaf({ label: "right-branch-heap-allocated-string-9876543210", weight: 2.U64 }),
	)
	p = map_pair(|s| "[${s}]", { first: flatten(t), second: "sibling-long-heap-allocated-string" })
	chosen = unwrap_tag(Some(p.first), "default-long-string")
	chosen == "[left-branch-heap-allocated-string-0123456789:1-center-heap-allocated-string-right-branch-heap-allocated-string-9876543210:2]"
}
