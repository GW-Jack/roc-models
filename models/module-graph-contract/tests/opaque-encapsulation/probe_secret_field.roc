import Base

main! = |_| {
	s = Base.base_secret
	echo!(s.v.to_str())
	Ok({})
}
