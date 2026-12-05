import Lib

OptRec : { base : I64, extra ?: I64 }

LocalItem := { req : I64, w : I64 ?? 3.I64 }.{
	is_eq : _

	score : LocalItem -> I64
	score = |x| x.req * x.w
}

fmt_bool : Bool -> Str
fmt_bool = |b| if b "True" else "False"

main! = |args| {
	z = args.len().to_i64_wrap() * 0.I64
	c_omitted = Lib.Cfg.{ req: 4.I64 + z }
	c_explicit = Lib.Cfg.{ req: 4.I64 + z, bonus: 11.I64, label: "def" }
	l_omitted = LocalItem.{ req: 5.I64 + z }
	b = Lib.Boxed.Boxed(l_omitted)
	b2 = b.map(|x| LocalItem.{ req: x.req + 1.I64 })
	ops = { run: |x| x.score() }
	f = ops.run
	o1 : OptRec
	o1 = { base: 7.I64 + z }
	o2 : OptRec
	o2 = { base: 7.I64 + z, extra: 2.I64 }
	lines = [
		Lib.apply_score(c_omitted).to_str(),
		fmt_bool(c_omitted == c_explicit),
		fmt_bool(Lib.open_eq(c_omitted, c_explicit)),
		f(b2).to_str(),
		(o1.base + (o1.?extra ?? 10.I64)).to_str(),
		(o2.base + (o2.?extra ?? 10.I64)).to_str(),
		fmt_bool(o1 == o2),
	]
	echo!(Str.join_with(lines, "\n"))
	Ok({})
}
