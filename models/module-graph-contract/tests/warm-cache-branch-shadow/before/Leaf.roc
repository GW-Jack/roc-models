# Multi-path tail module `Leaf`: imports Base, Left, Right, and Mid
import Base
import Left
import Right
import Mid

Leaf :: [].{
	SealLeaf :: { m_flag : I64, bridge : Mid.Bridge, extra : I64 }.{
		is_eq : _

		make : Mid.Bridge, I64 -> SealLeaf
		make = |bridge, extra| SealLeaf.{ m_flag: 24.I64, bridge: bridge, extra: extra }

		score : SealLeaf -> I64
		score = |sl| ((if (sl.bridge.score() > 0.I64) 12.I64 else sl.bridge.score()) + (10.I64 - ((sl.m_flag * 2.I64))))
	}

	leaf_num : I64
	leaf_num = Right.combine(Mid.mid_num, Left.branch_num + Right.branch_num) + (-4.I64)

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
		{ ..r1, k: r1.k + (-4.I64), tag: Str.concat(r1.tag, "~F") }
	}
}
