# Clean `.boxy` smoke fixture: generics, closures, open rows, Box({}), List({}), Try/?

apply : (a -> b), a -> b
apply = |f, x| f(x)

update_name : { name : Str, ..rest }, (Str -> Str) -> { name : Str, ..rest }
update_name = |rec, f| { ..rec, name: f(rec.name) }

first_two : List(a) -> Try({ a : a, b : a }, [ListWasEmpty, OutOfBounds])
first_two = |xs| {
	first = List.first(xs)?
	second = List.get(xs, 1.U64)?
	Ok({ a: first, b: second })
}

expect {
	prefix = "boxy-smoke-long-heap-string-prefix-0123456789"
	updated = update_name({ name: "initial-long-heap-string-name", count: 3.U64, unit: {} }, |s| "${prefix}:${s}")
	pair = first_two([updated.name, "second-long-heap-string-value-9876543210"])
	bz = Box.box({})
	lz = [{}, {}, {}]
	res = apply(|p| match p {
		Ok(r) => "${r.a}|${r.b}"
		Err(_) => "err"
	}, pair)
	(res == "boxy-smoke-long-heap-string-prefix-0123456789:initial-long-heap-string-name|second-long-heap-string-value-9876543210") and (List.len(lz) == 3.U64) and (Box.unbox(bz) == {})
}
