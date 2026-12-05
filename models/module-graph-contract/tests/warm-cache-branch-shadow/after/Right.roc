# Diamond branch module `Right`: re-exports Base types, defines own :: and := types, shadows helpers
import Base

Right :: [].{
	ReSecret : Base.Secret
	ReMeter : Base.Meter
	ReToken : Base.Token
	ReVault(a) : Base.Vault(a)
	ReWrap(a) : Base.Wrap(a)

	RSeal :: { m_pad : Str, a_pad : Str, t : Base.Token, scale : I64 }.{
		is_eq : _

		make : Base.Token, I64 -> RSeal
		make = |t, scale| RSeal.{ m_pad: "tag", a_pad: "roc", t: t, scale: scale }

		adjust : RSeal, I64 -> RSeal
		adjust = |b, dx| RSeal.{ m_pad: b.m_pad, a_pad: b.a_pad, t: b.t, scale: b.scale + dx }

		score : RSeal -> I64
		score = |b| ((b.m_pad.count_utf8_bytes().to_i64_wrap() + (b.a_pad.count_utf8_bytes().to_i64_wrap() * 2.I64)) + I64.rem_by((b.m_pad.count_utf8_bytes().to_i64_wrap() + (b.a_pad.count_utf8_bytes().to_i64_wrap() * 2.I64)), 5.I64))
	}

	RBox := { pad : I64 ?? (-5.I64), m : Base.Meter, weight : I64 }.{
		is_eq : _

		score : RBox -> I64
		score = |r| I64.rem_by((if ((-9.I64) > 0.I64) (-8.I64) else r.m.score()), 5.I64)
	}

	step : I64 -> I64
	step = |x| (I64.rem_by(x, 13.I64) + (x + x))

	combine : I64, I64 -> I64
	combine = |a, b| (if ((a - (-9.I64)) > 0.I64) a else (b - a))

	tag_val : ReSecret -> I64
	tag_val = |s| ((8.I64 + s.label().count_utf8_bytes().to_i64_wrap()) * (-3.I64))

	mk_adjuster : I64 -> (I64 -> I64)
	mk_adjuster = |k| |x| {
		sx = step(x)
		I64.rem_by(k, 13.I64)
	}

	upd_row : { k : I64, tag : Str, ..r }, I64 -> { k : I64, tag : Str, ..r }
	upd_row = |rec, d| { ..rec, k: rec.k + step(d), tag: Str.concat(rec.tag, "!R") }

	score_pair : a, b -> I64 where [a.score : a -> I64, b.score : b -> I64]
	score_pair = |a, b| combine(a.score(), b.score())

	branch_num : I64
	branch_num = Base.base_num + step(1.I64)

	branch_secret_score : I64
	branch_secret_score = tag_val(Base.base_secret)

	right_seal : RSeal
	right_seal = RSeal.make(Base.base_token, (-6.I64))
}
