# Diamond DAG entry point (seed=999)
import Base
import Left
import Right
import Mid
import Leaf

AppItem := { base : I64, tag : Str }.{
	is_eq : _

	score : AppItem -> I64
	score = |it| it.base * 3.I64 + it.tag.count_utf8_bytes().to_i64_wrap()
}

fmt_bool : Bool -> Str
fmt_bool = |b| if b "T" else "F"

main! = |args| {
	z = args.len().to_i64_wrap() * 0.I64
	s_re : Left.ReSecret
	s_re = Base.base_secret
	_keep_alias = s_re.val() + z
	line_0 = Str.concat("c0:", ((Mid.diamond_eval(Base.base_secret, Base.base_token, Base.base_meter, Leaf.leaf_num) + Base.eval_score(Leaf.leaf_seal))).to_str())
	line_1 = Str.concat("c1:", ((Left.score_pair(Base.Wrap.Box(AppItem.{ base: (4.I64 + z), tag: "mid" }), Base.Vault.seal(Left.LRec.{ m: Base.Meter.{ x: (3.I64 + z), note: "m" }, weight: 2.I64 }, 4.I64)) + Right.score_pair(Left.left_box, Right.right_seal))).to_str())
	line_2 = {
		r0 = { a_hdr: (-2.I64), k: ((-3.I64) + z), m_mid: 6.I64, tag: "cross_module_opaque_str_0123456789xyz", z_end: Bool.True }
		r1 = Left.upd_row(r0, 3.I64)
		r2 = Right.upd_row(r1, 5.I64)
		r3 = Mid.diamond_row(r2, 4.I64)
		r4 = Leaf.leaf_row(r3, 2.I64)
		Str.join_with(["c2:snap=", r0.k.to_str(), "/", r0.tag, "|upd=", r4.k.to_str(), "/", r4.tag, "|ext=", r4.a_hdr.to_str(), ",", r4.m_mid.to_str(), ",", fmt_bool(r4.z_end)], "")
	}
	line_3 = Str.concat("c3:", ((Left.mk_adjuster(Leaf.leaf_combine(Base.Wrap.Box(Mid.Bridge.{ left: (Left.left_box).adjust(0.I64), right: (Right.RSeal.make(Base.Token.mk_sealed((3.I64 + z)), (-2.I64))).adjust((-3.I64)), bias: 7.I64 }), Mid.mid_bridge, 1.I64)))(Base.base_num)).to_str())
	line_4 = Str.concat("c4:", fmt_bool(((AppItem.{ base: ((-5.I64) + z), tag: "mid" }) == (AppItem.{ base: ((-5.I64) + z), tag: "mid" }))))
	echo!(Str.join_with([line_0, line_1, line_2, line_3, line_4], "\n"))
	Ok({})
}
