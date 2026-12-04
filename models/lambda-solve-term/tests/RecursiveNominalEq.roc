RecursiveNominalEq := [].{}

# Parameterized recursive nominal with derived equality (`is_eq : _`),
# polymorphic top-level constants read by `where`-constrained helpers,
# and closures capturing constrained values.

RecTree(a) := [Leaf(a), Node(RecTree(a), RecTree(a))].{
	is_eq : _
}

c_id = |x| x

c_pair = { f: |x| x, g: |x| c_id(x) }

eq_via_poly : a, a -> Bool where [a.is_eq : a, a -> Bool]
eq_via_poly = |x, y| (c_pair.f)(x) == c_id(y)

mk_matcher : a -> (a -> Bool) where [a.is_eq : a, a -> Bool]
mk_matcher = |target| |other| (c_pair.g)(other) == c_id(target)

expect {
	t1 = RecTree.Node(RecTree.Leaf(1.I64), RecTree.Node(RecTree.Leaf(2.I64), RecTree.Leaf(3.I64)))
	t2 = RecTree.Node(RecTree.Leaf(1.I64), RecTree.Node(RecTree.Leaf(2.I64), RecTree.Leaf(3.I64)))
	t3 = RecTree.Node(RecTree.Leaf(1.I64), RecTree.Leaf(9.I64))
	same = eq_via_poly(t1, t2)
	matcher = mk_matcher(t1)
	diff = matcher(t3)
	dbg "same=${if same { "T" } else { "F" }}"
	dbg "diff=${if diff { "T" } else { "F" }}"
	same and (diff == Bool.False)
}
