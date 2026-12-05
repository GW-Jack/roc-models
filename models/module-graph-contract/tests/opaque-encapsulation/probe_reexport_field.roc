import Base
import Left
import Mid

main! = |_| {
	s : Mid.MidSecret
	s = Base.base_secret
	echo!(s.v.to_str())
	Ok({})
}
