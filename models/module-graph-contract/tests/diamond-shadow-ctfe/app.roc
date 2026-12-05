# Diamond DAG entry point (seed=777)
import Base
import Left
import Right
import Mid
import Leaf

AppItem := { base : I64, tag : Str }.{
	is_eq : _

	score : AppItem -> I64
	score = |it| it.base * 4.I64 + it.tag.count_utf8_bytes().to_i64_wrap()
}

fmt_bool : Bool -> Str
fmt_bool = |b| if b "T" else "F"

main! = |args| {
	z = args.len().to_i64_wrap() * 0.I64
	s_re : Left.ReSecret
	s_re = Base.base_secret
	_keep_alias = s_re.val() + z
	line_0 = Str.concat("c0:", ((Mid.diamond_eval(Base.base_secret, Base.base_token, Base.base_meter, Leaf.leaf_num) + Base.eval_score(Leaf.leaf_seal))).to_str())
	line_1 = Str.concat("c1:", ((Left.score_pair(Base.Wrap.Box(AppItem.{ base: (9.I64 + z), tag: "heap_diamond_payload_0123456789abcdef" }), Base.Vault.seal(Left.LRec.{ m: Base.Meter.{ x: (3.I64 + z), note: "m" }, weight: 2.I64 }, 4.I64)) + Right.score_pair(Left.left_box, Right.right_seal))).to_str())
	line_2 = {
		r0 = { a_pad: "roc", k: (6.I64 + z), m_mid: (-1.I64), tag: "tag", z_aux: "ok" }
		r1 = Left.upd_row(r0, 2.I64)
		r2 = Right.upd_row(r1, 1.I64)
		r3 = Mid.diamond_row(r2, 2.I64)
		r4 = Leaf.leaf_row(r3, 3.I64)
		Str.join_with(["c2:snap=", r0.k.to_str(), "/", r0.tag, "|upd=", r4.k.to_str(), "/", r4.tag, "|ext=", r4.a_pad, ",", r4.m_mid.to_str(), ",", r4.z_aux], "")
	}
	line_3 = {
		r0 = { a_pad: Bool.False, k: (11.I64 + z), m_flg: 3.U8, tag: "incremental_cache_token_9876543210abc", z_aux: 48.U8 }
		r1 = Right.upd_row(r0, 5.I64)
		r2 = Leaf.leaf_row(r1, (-6.I64))
		r3 = Right.upd_row(r2, (-1.I64))
		Str.join_with(["c3:snap=", r0.k.to_str(), "/", r0.tag, "|upd=", r3.k.to_str(), "/", r3.tag, "|ext=", fmt_bool(r3.a_pad), ",", r3.m_flg.to_str(), ",", r3.z_aux.to_str()], "")
	}
	line_4 = Str.concat("c4:", (Base.apply_twice(Mid.diamond_eval(Base.apply_twice(Base.base_secret, |s| s.bump(4.I64)), Base.Token.mk_hidden(((-6.I64) + z), "incremental_cache_token_9876543210abc"), Base.base_meter, Right.step(((-3.I64) + z))), Left.mk_adjuster(Mid.diamond_eval((Base.Vault.seal(Base.base_secret, 4.I64)).unseal(), Base.Token.mk_hidden((4.I64 + z), "cross_module_opaque_str_0123456789xyz"), Base.Meter.{ x: (9.I64 + z), note: "roc" }, Right.tag_val(Base.Secret.make((3.I64 + z), "hi")))))).to_str())
	line_5 = Str.concat("c5:", (Left.score_pair((Base.Vault.seal(Base.base_secret, 7.I64)).unseal(), (Base.Wrap.Box(AppItem.{ base: ((-9.I64) + z), tag: "ok" })).map(|it| AppItem.{ base: it.base + 1.I64, tag: it.tag }))).to_str())
	echo!(Str.join_with([line_0, line_1, line_2, line_3, line_4, line_5], "\n"))
	Ok({})
}
