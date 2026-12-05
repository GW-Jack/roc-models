import Base
import Right

main! = |_| {
	r = Right.RSeal.{ m_lbl: 3.U8, t: Base.base_token, scale: 2.I64 }
	echo!(r.score().to_str())
	Ok({})
}
