# Clean `.boxy` fixture exercising closure factories, capture takes, reuse transfers,
# frame callables, and deferred tail erased calls.

compose : (a -> b), (b -> c), a -> c
compose = |f, g, x| g(f(x))

make_tagger : a, (a, b -> c) -> (b -> c)
make_tagger = |cap, comb| |x| comb(cap, x)

call_twice : (Str -> Str), Str, Str -> { a : Str, b : Str }
call_twice = |f, x, y| { a: f(x), b: f(y) }

expect {
	cap_str = "captured-long-heap-allocated-string-for-closure"
	tagger = make_tagger(cap_str, |c, x| "${c}->${x}")
	both = call_twice(tagger, "first-argument-long-string-0123456789", "second-argument-long-string-9876543210")
	piped = compose(|s| "${s}!", |s| "[${s}]", both.a)
	(piped == "[captured-long-heap-allocated-string-for-closure->first-argument-long-string-0123456789!]") and (both.b == "captured-long-heap-allocated-string-for-closure->second-argument-long-string-9876543210")
}
