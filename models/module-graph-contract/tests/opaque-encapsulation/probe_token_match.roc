import Base

main! = |_| {
	t = Base.base_token
	n = match t {
		Hidden(x, _) => x
		Sealed(x) => x
	}
	echo!(n.to_str())
	Ok({})
}
