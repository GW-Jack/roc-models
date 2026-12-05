Helper :: [].{
	Acc : { a : U8, b : U64, s : Str }

	even_rec : U64, Acc, Str -> Acc
	even_rec = |n, acc, tag| if n == 0 {
		{ ..acc, s: Str.concat(acc.s, tag) }
	} else {
		Helper.odd_rec(n - 1, { a: (acc.a.to_u64() + 1).to_u8_wrap(), b: acc.b + n, s: Str.concat(acc.s, ":E") }, tag)
	}

	odd_rec : U64, Acc, Str -> Acc
	odd_rec = |n, acc, tag| if n == 0 {
		{ ..acc, s: Str.concat(tag, acc.s) }
	} else {
		Helper.even_rec(n - 1, { a: (acc.a.to_u64() + 2).to_u8_wrap(), b: acc.b + n * 2, s: Str.concat(acc.s, "-O") }, tag)
	}

	self_tail : U64, Str -> Str
	self_tail = |n, acc| if n == 0 acc else Helper.self_tail(n - 1, Str.concat(acc, "/step"))

	apply_n : (a -> a), U64, a -> a
	apply_n = |f, n, x| if n == 0 x else Helper.apply_n(f, n - 1, f(x))
}
