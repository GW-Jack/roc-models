Helper :: [].{
	Key := { tag : U8, name : Str }.{
		is_eq : _
		to_hash : _
	}

	mk_adder : Str, I64 -> (I64 -> I64)
	mk_adder = |captured, bias| |x| x + bias + (Str.count_utf8_bytes(captured) % 100).to_i64_wrap()

	mk_wrapper : Str -> (Str -> Str)
	mk_wrapper = |captured| |s| Str.concat(captured, Str.concat(":", s))

	apply_twice : (a -> a), a -> a
	apply_twice = |f, x| f(f(x))
}
