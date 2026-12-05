# Regression fixture: to_inspect and is_eq bound to polymorphic callables (#13613)

poly_show : a -> Str where [a.to_str : a -> Str]
poly_show = |x| Str.concat("POLY:", x.to_str())

make_show : Str -> (a -> Str) where [a.to_str : a -> Str]
make_show = |pfx| |x| Str.concat(pfx, x.to_str())

poly_eq : a, a -> Bool where [a.score : a -> I64]
poly_eq = |a, b| a.score() == b.score()

make_eq : I64 -> (a, a -> Bool) where [a.score : a -> I64]
make_eq = |bias| |a, b| (a.score() + bias) == (b.score() + bias)

Alpha := { v : I64, tag : Str }.{
	score : Alpha -> I64
	score = |x| x.v * 3 + x.tag.count_utf8_bytes().to_i64_wrap()

	to_str : Alpha -> Str
	to_str = |x| Str.concat("A(", Str.concat(x.tag, Str.concat(":", Str.concat(x.v.to_str(), ")"))))

	to_inspect = poly_show
	is_eq = poly_eq
}

Beta := { n : I64 }.{
	score : Beta -> I64
	score = |x| x.n * 2

	to_str : Beta -> Str
	to_str = |x| Str.concat("B(", Str.concat(x.n.to_str(), ")"))

	to_inspect = make_show("MK:")
	is_eq = make_eq(1.I64)
}

Wrap(a) := [W(a)].{
	is_eq : _
	to_inspect : Wrap(a) -> Str
	to_inspect = |Wrap.W(x)| Str.concat("W<", Str.concat(Str.inspect(x), ">"))
}

poly_ins : a -> Str
poly_ins = |x| Str.inspect(x)

fmt_bool : Bool -> Str
fmt_bool = |b| if b "True" else "False"

main! = |args| {
	z = args.len().to_i64_wrap() * 0.I64
	a1 = Alpha.{ v: 4.I64 + z, tag: "xy" }
	a2 = Alpha.{ v: 4.I64 + z, tag: "ab" }
	b1 = Beta.{ n: 5.I64 + z }
	b2 = Beta.{ n: 6.I64 + z }
	w = Wrap.W(a1)
	lines = [
		Str.inspect(a1),
		poly_ins(b1),
		Str.inspect(w),
		fmt_bool(a1 == a2),
		fmt_bool(b1 == b2),
	]
	echo!(Str.join_with(lines, "\n"))
	Ok({})
}
