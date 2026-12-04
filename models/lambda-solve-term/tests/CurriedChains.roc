CurriedChains := [].{}

# Curried higher-order function chains with mixed annotated and unannotated helpers
# and closures capturing local values.

cur_comp : (b -> c) -> ((a -> b) -> (a -> c))
cur_comp = |f| |g| |x| f(g(x))

cur_twice = |f| |x| f(f(x))

cur_select = |flag| |f| |g| |x| if flag { f(x) } else { g(x) }

cur_chain = |f| |g| cur_comp(cur_twice(f))(g)

expect {
	bias = 3.I64
	f = |x| x + bias
	g = |x| x - 1.I64
	h = cur_chain(f)(g)
	v = h(10.I64)
	dbg "r0=${I64.to_str(v)}"
	v == 15.I64
}

expect {
	pick_a = cur_select(Bool.True)(|x| x + 5.I64)(|x| x - 5.I64)
	pick_b = cur_select(Bool.False)(|x| x + 5.I64)(|x| x - 5.I64)
	v = cur_comp(pick_a)(pick_b)(20.I64)
	dbg "r1=${I64.to_str(v)}"
	v == 20.I64
}
