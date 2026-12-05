import Left

main! = |_| {
	b = Left.left_box
	echo!(b.bias.to_str())
	Ok({})
}
