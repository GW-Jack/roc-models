# Diamond branch module `Left`: re-exports Base types, defines own :: and := types, shadows helpers
import Base

Left :: [].{
	ReSecret : Base.Secret
	ReMeter : Base.Meter
	ReToken : Base.Token
	ReVault(a) : Base.Vault(a)
	ReWrap(a) : Base.Wrap(a)

	LBox :: { z_pad : Str, m_num : Bool, s : Base.Secret, bias : I64 }.{
		is_eq : _

		make : Base.Secret, I64 -> LBox
		make = |s, bias| LBox.{ z_pad: "ok", m_num: Bool.True, s: s, bias: bias }

		adjust : LBox, I64 -> LBox
		adjust = |b, dx| LBox.{ z_pad: b.z_pad, m_num: b.m_num, s: b.s, bias: b.bias + dx }

		score : LBox -> I64
		score = |b| ((b.bias + (b.z_pad.count_utf8_bytes().to_i64_wrap() + ((if b.m_num 1.I64 else 0.I64) * 2.I64))) - (-12.I64))
	}

	LRec := { pad : I64 ?? (-6.I64), m : Base.Meter, weight : I64 }.{
		is_eq : _

		score : LRec -> I64
		score = |r| (((-1.I64) - (-7.I64)) + (if ((-12.I64) > 0.I64) r.pad else r.pad))
	}

	step : I64 -> I64
	step = |x| (I64.rem_by(x, 7.I64) - (x + x))

	combine : I64, I64 -> I64
	combine = |a, b| (a - (if (b > 0.I64) 3.I64 else b))

	tag_val : ReSecret -> I64
	tag_val = |s| I64.rem_by(s.label().count_utf8_bytes().to_i64_wrap(), 17.I64)

	mk_adjuster : I64 -> (I64 -> I64)
	mk_adjuster = |k| |x| {
		sx = step(x)
		((if (sx > 0.I64) sx else k) + (11.I64 - k))
	}

	upd_row : { k : I64, tag : Str, ..r }, I64 -> { k : I64, tag : Str, ..r }
	upd_row = |rec, d| { ..rec, k: rec.k + step(d), tag: Str.concat(rec.tag, "_l1") }

	score_pair : a, b -> I64 where [a.score : a -> I64, b.score : b -> I64]
	score_pair = |a, b| combine(a.score(), b.score())

	branch_num : I64
	branch_num = Base.base_num + step(1.I64)

	branch_secret_score : I64
	branch_secret_score = tag_val(Base.base_secret)

	left_box : LBox
	left_box = LBox.make(Base.base_secret, 11.I64)
}
