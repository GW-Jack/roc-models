# Diamond branch module `Left`: re-exports Base types, defines own :: and := types, shadows helpers
import Base

Left :: [].{
	ReSecret : Base.Secret
	ReMeter : Base.Meter
	ReToken : Base.Token
	ReVault(a) : Base.Vault(a)
	ReWrap(a) : Base.Wrap(a)

	LBox :: { z_lbl : U8, m_num : Str, s : Base.Secret, bias : I64 }.{
		is_eq : _

		make : Base.Secret, I64 -> LBox
		make = |s, bias| LBox.{ z_lbl: 71.U8, m_num: "incremental_cache_token_9876543210abc", s: s, bias: bias }

		adjust : LBox, I64 -> LBox
		adjust = |b, dx| LBox.{ z_lbl: b.z_lbl, m_num: b.m_num, s: b.s, bias: b.bias + dx }

		score : LBox -> I64
		score = |b| I64.rem_by(((b.z_lbl.to_i64() * 2.I64)), 17.I64)
	}

	LRec := { pad : I64 ?? 8.I64, m : Base.Meter, weight : I64 }.{
		is_eq : _

		score : LRec -> I64
		score = |r| ((-10.I64) - r.pad)
	}

	step : I64 -> I64
	step = |x| (if ((x - x) > 0.I64) (if (x > 0.I64) x else (-8.I64)) else (if (x > 0.I64) 9.I64 else 8.I64))

	combine : I64, I64 -> I64
	combine = |a, b| (if ((b + a) > 0.I64) (-10.I64) else (b - b))

	tag_val : ReSecret -> I64
	tag_val = |s| I64.rem_by(s.label().count_utf8_bytes().to_i64_wrap(), 7.I64)

	mk_adjuster : I64 -> (I64 -> I64)
	mk_adjuster = |k| |x| {
		sx = step(x)
		(if (0.I64 > 0.I64) (x - x) else I64.rem_by(k, 5.I64))
	}

	upd_row : { k : I64, tag : Str, ..r }, I64 -> { k : I64, tag : Str, ..r }
	upd_row = |rec, d| { ..rec, k: rec.k + step(d), tag: Str.concat(rec.tag, "_L") }

	score_pair : a, b -> I64 where [a.score : a -> I64, b.score : b -> I64]
	score_pair = |a, b| combine(a.score(), b.score())

	branch_num : I64
	branch_num = Base.base_num + step((-7.I64))

	branch_secret_score : I64
	branch_secret_score = tag_val(Base.base_secret)

	left_box : LBox
	left_box = LBox.make(Base.base_secret, (-1.I64))
}
