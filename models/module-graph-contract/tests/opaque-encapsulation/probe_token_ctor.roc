import Base

main! = |_| {
	t = Base.Token.Hidden(1.I64, "bad")
	echo!(t.score().to_str())
	Ok({})
}
