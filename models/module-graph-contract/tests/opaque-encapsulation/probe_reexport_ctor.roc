import Base
import Left

main! = |_| {
	s = Left.ReSecret.{ m_flag: Bool.True, v: 1.I64, tag: "hack" }
	echo!(s.val().to_str())
	Ok({})
}
