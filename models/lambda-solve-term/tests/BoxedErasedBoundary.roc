BoxedErasedBoundary := [].{}

# Explicit `Box` erasure boundary: `Box(I64 -> I64)` legitimately erases the
# callable under `.lss` (design.md "Erased Callable Requirements") and must
# still agree across LSS, Boxy, and interpreter.

apply_boxed : Box(I64 -> I64), I64 -> I64
apply_boxed = |bf, x| (Box.unbox(bf))(x)

expect {
	k = 5.I64
	b1 = Box.box(|x| x + k)
	b2 = Box.box(|x| x - 2.I64)
	v = apply_boxed(b1, apply_boxed(b2, 10.I64))
	dbg "v=${I64.to_str(v)}"
	v == 13.I64
}
