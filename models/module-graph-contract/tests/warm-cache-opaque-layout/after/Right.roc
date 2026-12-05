# Diamond branch module `Right`: re-exports Base types, defines own :: and := types, shadows helpers
import Base

Right :: [].{
	ReSecret : Base.Secret
	ReMeter : Base.Meter
	ReToken : Base.Token
	ReVault(a) : Base.Vault(a)
	ReWrap(a) : Base.Wrap(a)

	RSeal :: { a_pad : Str, t : Base.Token, scale : I64 }.{
		is_eq : _

		make : Base.Token, I64 -> RSeal
		make = |t, scale| RSeal.{ a_pad: "roc", t: t, scale: scale }

		adjust : RSeal, I64 -> RSeal
		adjust = |b, dx| RSeal.{ a_pad: b.a_pad, t: b.t, scale: b.scale + dx }

		score : RSeal -> I64
		score = |b| I64.rem_by(11.I64, 7.I64)
	}

	RBox := { pad : I64 ?? 5.I64, m : Base.Meter, weight : I64 }.{
		is_eq : _

		score : RBox -> I64
		score = |r| (r.m.score() + I64.rem_by(r.m.score(), 17.I64))
	}

	step : I64 -> I64
	step = |x| (x * (-2.I64))

	combine : I64, I64 -> I64
	combine = |a, b| I64.rem_by((a + a), 13.I64)

	tag_val : ReSecret -> I64
	tag_val = |s| (if (I64.rem_by(s.label().count_utf8_bytes().to_i64_wrap(), 13.I64) > 0.I64) (s.val() + s.label().count_utf8_bytes().to_i64_wrap()) else (if (1.I64 > 0.I64) s.label().count_utf8_bytes().to_i64_wrap() else s.val()))

	mk_adjuster : I64 -> (I64 -> I64)
	mk_adjuster = |k| |x| {
		sx = step(x)
		I64.rem_by(sx, 5.I64)
	}

	upd_row : { k : I64, tag : Str, ..r }, I64 -> { k : I64, tag : Str, ..r }
	upd_row = |rec, d| { ..rec, k: rec.k + step(d), tag: Str.concat(rec.tag, "!R") }

	score_pair : a, b -> I64 where [a.score : a -> I64, b.score : b -> I64]
	score_pair = |a, b| combine(a.score(), b.score())

	branch_num : I64
	branch_num = Base.base_num + step(2.I64)

	branch_secret_score : I64
	branch_secret_score = tag_val(Base.base_secret)

	right_seal : RSeal
	right_seal = RSeal.make(Base.base_token, 0.I64)
}
