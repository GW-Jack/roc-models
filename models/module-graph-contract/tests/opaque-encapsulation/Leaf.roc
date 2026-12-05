# Multi-path tail module `Leaf`: imports Base, Left, Right, and Mid
import Base
import Left
import Right
import Mid

Leaf :: [].{
	SealLeaf :: { a_note : Str, m_lbl : Str, bridge : Mid.Bridge, extra : I64 }.{
		is_eq : _

		make : Mid.Bridge, I64 -> SealLeaf
		make = |bridge, extra| SealLeaf.{ a_note: "row_poly_preserved_string_01234567890", m_lbl: "incremental_cache_token_9876543210abc", bridge: bridge, extra: extra }

		score : SealLeaf -> I64
		score = |sl| I64.rem_by(0.I64, 7.I64)
	}

	leaf_num : I64
	leaf_num = Left.combine(Mid.mid_num, Left.branch_num + Right.branch_num) + 5.I64

	leaf_seal : SealLeaf
	leaf_seal = SealLeaf.make(Mid.mid_bridge, leaf_num)

	leaf_combine : a, b, I64 -> I64 where [a.score : a -> I64, b.score : b -> I64]
	leaf_combine = |a, b, k| {
		fa = Left.mk_adjuster(k)
		fb = Right.mk_adjuster(k)
		va = Base.map_score(a, fa)
		vb = Base.map_score(b, fb)
		Left.combine(va, vb) + leaf_num
	}

	leaf_row : { k : I64, tag : Str, ..r }, I64 -> { k : I64, tag : Str, ..r }
	leaf_row = |rec, d| {
		r1 = Mid.diamond_row(rec, d)
		{ ..r1, k: r1.k + 5.I64, tag: Str.concat(r1.tag, "_F") }
	}
}
