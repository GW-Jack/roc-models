# Diamond DAG entry point (seed=888)
import Base
import Left
import Right
import Mid

AppItem := { base : I64, tag : Str }.{
	is_eq : _

	score : AppItem -> I64
	score = |it| it.base * 2.I64 + it.tag.count_utf8_bytes().to_i64_wrap()
}

fmt_bool : Bool -> Str
fmt_bool = |b| if b "T" else "F"

main! = |args| {
	z = args.len().to_i64_wrap() * 0.I64
	s_re : Left.ReSecret
	s_re = Base.base_secret
	_keep_alias = s_re.val() + z
	line_0 = Str.concat("c0:", ((Mid.diamond_eval(Base.base_secret, Base.base_token, Base.base_meter, Mid.mid_num) + Base.eval_score(Mid.mid_bridge))).to_str())
	line_1 = Str.concat("c1:", ((Left.score_pair(Base.Wrap.Box(AppItem.{ base: (1.I64 + z), tag: "zz" }), Base.Vault.seal(Left.LRec.{ m: Base.Meter.{ x: (3.I64 + z), note: "m" }, weight: 2.I64 }, 4.I64)) + Right.score_pair(Left.left_box, Right.right_seal))).to_str())
	line_2 = {
		r0 = { a_tag: Bool.False, k: (6.I64 + z), m_mid: 196.U8, tag: "incremental_cache_token_9876543210abc", z_tail: "hi" }
		r1 = Left.upd_row(r0, 5.I64)
		r2 = Right.upd_row(r1, 4.I64)
		r3 = Mid.diamond_row(r2, 2.I64)
		Str.join_with(["c2:snap=", r0.k.to_str(), "/", r0.tag, "|upd=", r3.k.to_str(), "/", r3.tag, "|ext=", fmt_bool(r3.a_tag), ",", r3.m_mid.to_str(), ",", r3.z_tail], "")
	}
	line_3 = {
		r0 = { a_tag: Bool.False, k: (7.I64 + z), m_num: 31.U8, tag: "row_poly_preserved_string_01234567890", z_aux: "zz" }
		r1 = Left.upd_row(r0, 3.I64)
		r2 = Left.upd_row(r1, (-5.I64))
		Str.join_with(["c3:snap=", r0.k.to_str(), "/", r0.tag, "|upd=", r2.k.to_str(), "/", r2.tag, "|ext=", fmt_bool(r2.a_tag), ",", r2.m_num.to_str(), ",", r2.z_aux], "")
	}
	line_4 = Str.concat("c4:", (Right.branch_num).to_str())
	echo!(Str.join_with([line_0, line_1, line_2, line_3, line_4], "\n"))
	Ok({})
}
