RecordClosureLift := [].{}

# Polymorphic non-recursive and bounded-recursive lifts rebuilding records of closures,
# plus a branching lift that forces multi-member finite lambda sets.

lift_ops : { f : a -> a, g : a -> a } -> { f : a -> a, g : a -> a }
lift_ops = |ops| {
	f: |x| (ops.f)((ops.g)(x)),
	g: |x| (ops.g)((ops.f)(x)),
}

lift_branch = |flag, p1, p2|
	if flag {
		{ f: |x| (p1.f)(x), g: |x| (p2.g)(x) }
	} else {
		{ f: |x| (p2.f)(x), g: |x| (p1.g)(x) }
	}

lift_n : I64, { f : a -> a, g : a -> a } -> { f : a -> a, g : a -> a }
lift_n = |n, ops|
	if n <= 0.I64 {
		ops
	} else {
		lift_n(n - 1.I64, { f: |x| (ops.f)((ops.g)(x)), g: |x| (ops.g)(x) })
	}

expect {
	base = { f: |x| x + 1.I64, g: |x| x + 2.I64 }
	lifted = lift_ops(lift_ops(base))
	v = (lifted.f)(10.I64)
	dbg "r0=${I64.to_str(v)}"
	v == 16.I64
}

expect {
	p1 = { f: |x| x + 3.I64, g: |x| x - 1.I64 }
	p2 = { f: |x| x + 10.I64, g: |x| x + 4.I64 }
	chosen = lift_branch(Bool.True, lift_n(2.I64, p1), p2)
	v = (chosen.f)((chosen.g)(5.I64))
	dbg "r1=${I64.to_str(v)}"
	v == 10.I64
}

expect {
	sops = {
		f: |s| if s == "a" { "b" } else { "c" },
		g: |s| if s == "b" { "a" } else { "b" },
	}
	res = ((lift_n(2.I64, sops)).f)("a")
	dbg "r2=${res}"
	res == "b"
}
