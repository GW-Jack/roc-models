# expect: diag
# Ill-typed single-module program exercising dbg, destructuring, string interpolation,
# Json.to_str on unencodable values, where mismatch, ? on non-Try, dead helper, and expect.

bad_where : a -> Str where [a.no_such_method : a -> I64]
bad_where = |x| x.no_such_method().to_str()

unann_mix = |p| {
	var $acc = p
	for x in [1.I64, 2.I64] {
		$acc = x
		dbg $acc
	}
	Ok(v) = { a: 1.I64 }
	_ = dbg p.missing
	s = "val=${|z| z}"
	j = Json.to_str({ f: |k| k, n: 1.I64 })
	(v, s, j, p?)
}

dead_bad = || {
	(a, b) = 42.I64
	(a, b, undef_name)
}

expect bad_where(1.I64) == "1"

main! = |_args| {
	_ = echo!(Str.inspect((unann_mix(1.I64), bad_where("hi"))))
	Ok({})
}
