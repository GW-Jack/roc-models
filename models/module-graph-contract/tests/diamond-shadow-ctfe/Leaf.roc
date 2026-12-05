# Multi-path tail module `Leaf`: imports Base, Left, Right, and Mid
import Base
import Left
import Right
import Mid

Leaf :: [].{
	SealLeaf :: { z_flag : I64, a_flag : U8, bridge : Mid.Bridge, extra : I64 }.{
		is_eq : _

		make : Mid.Bridge, I64 -> SealLeaf
		make = |bridge, extra| SealLeaf.{ z_flag: (-10.I64), a_flag: 188.U8, bridge: bridge, extra: extra }

		score : SealLeaf -> I64
		score = |sl| (I64.rem_by((-6.I64), 17.I64) - (sl.bridge.score() + sl.extra))
	}

	leaf_num : I64
	leaf_num = Right.combine(Mid.mid_num, Left.branch_num + Right.branch_num) + 11.I64

	leaf_seal : SealLeaf
	leaf_seal = SealLeaf.make(Mid.mid_bridge, leaf_num)

	leaf_combine : a, b, I64 -> I64 where [a.score : a -> I64, b.score : b -> I64]
	leaf_combine = |a, b, k| {
		fa = Left.mk_adjuster(k)
		fb = Right.mk_adjuster(k)
		va = Base.map_score(a, fa)
		vb = Base.map_score(b, fb)
		Right.combine(va, vb) + leaf_num
	}

	leaf_row : { k : I64, tag : Str, ..r }, I64 -> { k : I64, tag : Str, ..r }
	leaf_row = |rec, d| {
		r1 = Mid.diamond_row(rec, d)
		{ ..r1, k: r1.k + 11.I64, tag: Str.concat(r1.tag, "~F") }
	}
}
