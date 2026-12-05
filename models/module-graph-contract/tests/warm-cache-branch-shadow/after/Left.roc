# Diamond branch module `Left`: re-exports Base types, defines own :: and := types, shadows helpers
import Base

Left :: [].{
	ReSecret : Base.Secret
	ReMeter : Base.Meter
	ReToken : Base.Token
	ReVault(a) : Base.Vault(a)
	ReWrap(a) : Base.Wrap(a)

	LBox :: { m_lbl : Str, a_pad : I64, a_flag : Str, s : Base.Secret, bias : I64 }.{
		is_eq : _

		make : Base.Secret, I64 -> LBox
		make = |s, bias| LBox.{ m_lbl: "heap_diamond_payload_0123456789abcdef", a_pad: 13.I64, a_flag: "mid", s: s, bias: bias }

		adjust : LBox, I64 -> LBox
		adjust = |b, dx| LBox.{ m_lbl: b.m_lbl, a_pad: b.a_pad, a_flag: b.a_flag, s: b.s, bias: b.bias + dx }

		score : LBox -> I64
		score = |b| ((I64.rem_by(7.I64, 7.I64) - (if (b.s.score() > 0.I64) b.bias else (b.m_lbl.count_utf8_bytes().to_i64_wrap() + b.a_flag.count_utf8_bytes().to_i64_wrap()))) + 5.I64)
	}

	LRec := { pad : I64 ?? (-2.I64), m : Base.Meter, weight : I64 }.{
		is_eq : _

		score : LRec -> I64
		score = |r| I64.rem_by(r.weight, 11.I64)
	}

	step : I64 -> I64
	step = |x| ((11.I64 - (if (x > 0.I64) x else x)) + 7.I64)

	combine : I64, I64 -> I64
	combine = |a, b| (I64.rem_by((if (b > 0.I64) (-2.I64) else a), 7.I64) + 2.I64)

	tag_val : ReSecret -> I64
	tag_val = |s| ((if (s.label().count_utf8_bytes().to_i64_wrap() > 0.I64) s.label().count_utf8_bytes().to_i64_wrap() else (-7.I64)) + I64.rem_by(12.I64, 17.I64))

	mk_adjuster : I64 -> (I64 -> I64)
	mk_adjuster = |k| |x| {
		sx = step(x)
		((x - 11.I64) + ((-4.I64) - sx))
	}

	upd_row : { k : I64, tag : Str, ..r }, I64 -> { k : I64, tag : Str, ..r }
	upd_row = |rec, d| { ..rec, k: rec.k + step(d), tag: Str.concat(rec.tag, "_L2") }

	score_pair : a, b -> I64 where [a.score : a -> I64, b.score : b -> I64]
	score_pair = |a, b| combine(a.score(), b.score())

	branch_num : I64
	branch_num = Base.base_num + step((-2.I64))

	branch_secret_score : I64
	branch_secret_score = tag_val(Base.base_secret)

	left_box : LBox
	left_box = LBox.make(Base.base_secret, 2.I64)
}
