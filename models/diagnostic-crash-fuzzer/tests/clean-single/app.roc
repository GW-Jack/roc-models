# expect: clean
# Well-formed single-module program exercising records, where clauses, Json.to_str,
# Dict.empty, destructuring, dead helpers, expect, and main!.

Pt : { a : I64, b : Str }

show_any : a -> Str where [a.to_str : a -> Str]
show_any = |x| x.to_str()

unpack_pt : Pt -> Str
unpack_pt = |pt| {
	{ a, ..rest } = pt
	(n, s) = (a + 1.I64, rest.b)
	"${show_any(n)}:${s}"
}

dead_helper : I64 -> I64
dead_helper = |x| x + 10.I64

expect unpack_pt({ a: 2.I64, b: "ok" }) == "3:ok"

main! = |_args| {
	j = Json.to_str({ a: 1.I64, b: "hi" })
	d = Dict.empty()
	_ = echo!("${j} ${unpack_pt({ a: 4.I64, b: "go" })} ${Str.inspect(d)}")
	Ok({})
}
