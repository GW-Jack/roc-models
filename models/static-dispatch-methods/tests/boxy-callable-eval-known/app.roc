import Lib

main! = |args| {
	z = args.len().to_i64_wrap() * 0.I64
	a = if z == 0 Lib.Nom.A else Lib.Nom.B
	b = if z == 0 Lib.Nom.B else Lib.Nom.A
	echo!(if a == b "True" else "False")
	Ok({})
}
