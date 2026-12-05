import Base

main! = |_| {
	{ v, .. } = Base.base_secret
	echo!(v.to_str())
	Ok({})
}
