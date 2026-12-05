# expect: clean
# Well-formed two-module program using opaque constructors/methods, recursive nominals, and Try/?.
import Helper

combine : I64 -> Try(I64, [Oops])
combine = |n| {
	a = Helper.safe_inc(n)?
	b = Helper.safe_inc(a)?
	Ok(b)
}

expect Helper.Secret.make(5.I64, "k").score() == 5.I64
expect Helper.Tree.Node(Helper.Tree.Leaf(2.I64), Helper.Tree.Leaf(3.I64)).sum() == 5.I64

main! = |_args| {
	s = Helper.Secret.make(7.I64, "v")
	t = Helper.Tree.Node(Helper.Tree.Leaf(1.I64), Helper.Tree.Leaf(s.score()))
	_ = echo!(Str.inspect((t.sum(), combine(3.I64))))
	Ok({})
}
