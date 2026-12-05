import Base

main! = |_| {
	s = Base.Secret.{ m_flag: Bool.True, v: 1.I64, tag: "hack" }
	echo!(s.val().to_str())
	Ok({})
}
