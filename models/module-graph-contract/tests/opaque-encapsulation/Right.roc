# Diamond branch module `Right`: re-exports Base types, defines own :: and := types, shadows helpers
import Base

Right :: [].{
	ReSecret : Base.Secret
	ReMeter : Base.Meter
	ReToken : Base.Token
	ReVault(a) : Base.Vault(a)
	ReWrap(a) : Base.Wrap(a)

	RSeal :: { m_lbl : U8, t : Base.Token, scale : I64 }.{
		is_eq : _

		make : Base.Token, I64 -> RSeal
		make = |t, scale| RSeal.{ m_lbl: 3.U8, t: t, scale: scale }

		adjust : RSeal, I64 -> RSeal
		adjust = |b, dx| RSeal.{ m_lbl: b.m_lbl, t: b.t, scale: b.scale + dx }

		score : RSeal -> I64
		score = |b| I64.rem_by((if ((-10.I64) > 0.I64) b.t.score() else (b.m_lbl.to_i64())), 13.I64)
	}

	RBox := { pad : I64 ?? 10.I64, m : Base.Meter, weight : I64 }.{
		is_eq : _

		score : RBox -> I64
		score = |r| (if (I64.rem_by(3.I64, 17.I64) > 0.I64) r.weight else (r.pad + (-6.I64)))
	}

	step : I64 -> I64
	step = |x| I64.rem_by(I64.rem_by(x, 7.I64), 7.I64)

	combine : I64, I64 -> I64
	combine = |a, b| ((if (b > 0.I64) 10.I64 else b) - I64.rem_by(9.I64, 17.I64))

	tag_val : ReSecret -> I64
	tag_val = |s| ((if (s.label().count_utf8_bytes().to_i64_wrap() > 0.I64) s.val() else s.label().count_utf8_bytes().to_i64_wrap()) - I64.rem_by(s.val(), 13.I64))

	mk_adjuster : I64 -> (I64 -> I64)
	mk_adjuster = |k| |x| {
		sx = step(x)
		(if (I64.rem_by(k, 11.I64) > 0.I64) I64.rem_by(k, 13.I64) else (if (x > 0.I64) 7.I64 else sx))
	}

	upd_row : { k : I64, tag : Str, ..r }, I64 -> { k : I64, tag : Str, ..r }
	upd_row = |rec, d| { ..rec, k: rec.k + step(d), tag: Str.concat(rec.tag, "!R") }

	score_pair : a, b -> I64 where [a.score : a -> I64, b.score : b -> I64]
	score_pair = |a, b| combine(a.score(), b.score())

	branch_num : I64
	branch_num = Base.base_num + step((-1.I64))

	branch_secret_score : I64
	branch_secret_score = tag_val(Base.base_secret)

	right_seal : RSeal
	right_seal = RSeal.make(Base.base_token, (-4.I64))
}
