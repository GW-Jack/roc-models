# Diamond DAG entry point (seed=555)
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
	line_1 = Str.concat("c1:", ((Left.score_pair(Base.Wrap.Box(AppItem.{ base: (6.I64 + z), tag: "cross_module_opaque_str_0123456789xyz" }), Base.Vault.seal(Left.LRec.{ m: Base.Meter.{ x: (3.I64 + z), note: "m" }, weight: 2.I64 }, 4.I64)) + Right.score_pair(Left.left_box, Right.right_seal))).to_str())
	line_2 = {
		r0 = { a_tag: Bool.True, k: ((-2.I64) + z), m_mid: (-4.I64), tag: "hi", z_end: 158.U8 }
		r1 = Left.upd_row(r0, 5.I64)
		r2 = Right.upd_row(r1, 5.I64)
		r3 = Mid.diamond_row(r2, 2.I64)
		r4 = Leaf.leaf_row(r3, 2.I64)
		Str.join_with(["c2:snap=", r0.k.to_str(), "/", r0.tag, "|upd=", r4.k.to_str(), "/", r4.tag, "|ext=", fmt_bool(r4.a_tag), ",", r4.m_mid.to_str(), ",", r4.z_end.to_str()], "")
	}
	line_3 = Str.concat("c3:", (Mid.apply_branch_closures((9.I64 + z), ((-4.I64) + z))).to_str())
	echo!(Str.join_with([line_0, line_1, line_2, line_3], "\n"))
	Ok({})
}
