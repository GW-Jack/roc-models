# Diamond join module `Mid`: imports Base, Left, and Right; combines branches & CTFE
import Base
import Left
import Right

Mid :: [].{
	MidSecret : Left.ReSecret
	MidMeter : Right.ReMeter

	Bridge := { left : Left.LBox, right : Right.RSeal, bias : I64 }.{
		is_eq : _

		score : Bridge -> I64
		score = |br| I64.rem_by((br.bias + 2.I64), 11.I64)
	}

	VaultPair :: { z_num : Bool, a_flag : Str, lv : Left.ReVault(Left.LBox), rv : Right.ReVault(Right.RBox) }.{
		is_eq : _

		make : Left.ReVault(Left.LBox), Right.ReVault(Right.RBox) -> VaultPair
		make = |lv, rv| VaultPair.{ z_num: Bool.True, a_flag: "q_r", lv: lv, rv: rv }

		score : VaultPair -> I64
		score = |vp| ((((if vp.z_num 1.I64 else 0.I64) + vp.a_flag.count_utf8_bytes().to_i64_wrap()) + vp.rv.score()) + (vp.rv.score() - ((if vp.z_num 1.I64 else 0.I64) + vp.a_flag.count_utf8_bytes().to_i64_wrap())))
	}

	mid_num : I64
	mid_num = Left.combine(Base.base_num, Left.branch_num) + Right.combine(Right.branch_num, 0.I64)

	mid_bridge : Bridge
	mid_bridge = Bridge.{ left: Left.left_box, right: Right.right_seal, bias: mid_num }

	diamond_eval : MidSecret, Base.Token, MidMeter, I64 -> I64
	diamond_eval = |s, t, m, x| {
		lb = Left.LBox.make(s, Left.step(x))
		rs = Right.RSeal.make(t, Right.step(x))
		rb = Right.RBox.{ m, weight: Right.step(2.I64) }
		vp = VaultPair.make(Base.Vault.seal(lb, Left.tag_val(s)), Base.Vault.seal(rb, Right.tag_val(s)))
		br = Bridge.{ left: lb, right: rs, bias: mid_num }
		inner = Right.combine(Base.eval_score(vp), Base.eval_score(br))
		adj_l = Left.mk_adjuster(Left.tag_val(s))
		adj_r = Right.mk_adjuster(Right.tag_val(s))
		adj_res = adj_l(x) + adj_r(x)
		Left.combine(inner, adj_res)
	}

	apply_branch_closures : I64, I64 -> I64
	apply_branch_closures = |a, b| {
		fl = Left.mk_adjuster(a)
		fr = Right.mk_adjuster(b)
		vl = Base.apply_twice(a + b, fl)
		vr = Base.apply_twice(a - b, fr)
		Left.combine(vl, Right.combine(vr, mid_num))
	}

	diamond_row : { k : I64, tag : Str, ..r }, I64 -> { k : I64, tag : Str, ..r }
	diamond_row = |rec, d| {
		r1 = Left.upd_row(rec, d)
		r2 = Right.upd_row(r1, d)
		{ ..r2, k: r2.k + 0.I64, tag: Str.concat(r2.tag, "#M") }
	}

	fold_diamond : a, List(I64), (I64, I64 -> I64) -> I64 where [a.score : a -> I64]
	fold_diamond = |obj, xs, step| xs.fold(obj.score(), |acc, v| step(acc, v))
}
