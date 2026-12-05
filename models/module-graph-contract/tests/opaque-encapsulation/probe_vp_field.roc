import Base
import Left
import Right
import Mid

main! = |_| {
	rb = Right.RBox.{ m: Base.base_meter, weight: 2.I64 }
	vp = Mid.VaultPair.make(Base.Vault.seal(Left.left_box, 1.I64), Base.Vault.seal(rb, 2.I64))
	echo!(vp.lv.score().to_str())
	Ok({})
}
