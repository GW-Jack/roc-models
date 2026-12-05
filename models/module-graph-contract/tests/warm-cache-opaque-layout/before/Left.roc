# Diamond branch module `Left`: re-exports Base types, defines own :: and := types, shadows helpers
import Base

Left :: [].{
	ReSecret : Base.Secret
	ReMeter : Base.Meter
	ReToken : Base.Token
	ReVault(a) : Base.Vault(a)
	ReWrap(a) : Base.Wrap(a)

	LBox :: { a_mark : Bool, m_pad : I64, s : Base.Secret, bias : I64 }.{
		is_eq : _

		make : Base.Secret, I64 -> LBox
		make = |s, bias| LBox.{ a_mark: Bool.True, m_pad: (-11.I64), s: s, bias: bias }

		adjust : LBox, I64 -> LBox
		adjust = |b, dx| LBox.{ a_mark: b.a_mark, m_pad: b.m_pad, s: b.s, bias: b.bias + dx }

		score : LBox -> I64
		score = |b| (6.I64 + b.s.score())
	}

	LRec := { pad : I64 ?? 9.I64, m : Base.Meter, weight : I64 }.{
		is_eq : _

		score : LRec -> I64
		score = |r| (r.pad - (r.m.score() + r.pad))
	}

	step : I64 -> I64
	step = |x| (x * 2.I64)

	combine : I64, I64 -> I64
	combine = |a, b| I64.rem_by((-5.I64), 5.I64)

	tag_val : ReSecret -> I64
	tag_val = |s| (8.I64 * 4.I64)

	mk_adjuster : I64 -> (I64 -> I64)
	mk_adjuster = |k| |x| {
		sx = step(x)
		(I64.rem_by(k, 7.I64) + I64.rem_by(x, 13.I64))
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
	left_box = LBox.make(Base.base_secret, (-4.I64))
}
