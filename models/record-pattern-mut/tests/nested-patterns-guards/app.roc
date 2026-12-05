# Regression fixture: nested tag/record/tuple/list-rest patterns, `as`, `|` or-patterns, and failing heap-binding guards

Tag0 : [A(U64), B(Str, List(U64)), C]

mk_str : Str -> Str
mk_str = |s| s

probe : (Tag0, { b : U8, flag : Bool, k : U64, lbl : Str }, List(U64)) -> Str
probe = |inp| match inp {
	(A(n) as tv, { flag: Bool.True, k, .. } as rv, [hd, .. as mid, tl] as whole) if (n + k + hd) > 20.U64 => {
		tn = match tv { A(v) => v.to_str(), _ => "x" }
		"M1:${tn}:${rv.lbl}:${mid.len().to_str()}:${tl.to_str()}:${whole.len().to_str()}"
	}
	(A(n), { k: _, lbl: s, ..rest }, _) | (B(s, [n, ..]), { k: _, lbl: _, ..rest }, _) if s.count_utf8_bytes() > 15.U64 =>
		"M2:${s}:${n.to_str()}:${rest.b.to_str()}"
	(B(s, [.. as init, last]), { lbl, .. }, _) =>
		"M3:${s}:${lbl}:${init.len().to_str()}:${last.to_str()}"
	(C, { lbl, .. }, []) | (C, { lbl, .. }, [_]) =>
		"M4:${lbl}"
	_ => "FALL"
}

main! = |args| {
	z = args.len() * 0.U64
	r_long = { b: 9.U8, flag: Bool.True, k: 5.U64 + z, lbl: mk_str("heap_guard_label_0123456789abcdef") }
	r_short = { b: 4.U8, flag: Bool.False, k: 2.U64 + z, lbl: mk_str("tiny") }
	t_a_big : Tag0
	t_a_big = A(15.U64 + z)
	t_a_small : Tag0
	t_a_small = A(2.U64 + z)
	t_b_long : Tag0
	t_b_long = B(mk_str("heap_tag_payload_0123456789abcdef"), [8.U64 + z, 9.U64, 10.U64])
	t_b_short : Tag0
	t_b_short = B(mk_str("s"), [3.U64 + z, 4.U64, 5.U64])
	t_c : Tag0
	t_c = C

	lines = [
		probe((t_a_big, r_long, [2.U64, 3.U64, 4.U64, 5.U64])),
		# Fails M1 guard (2 + 5 + 2 <= 20) after binding heap `rv` & `mid`, falls through to M2
		probe((t_a_small, r_long, [2.U64, 3.U64, 4.U64])),
		# Matches M2 via right side of `|` or-pattern
		probe((t_b_long, r_short, [])),
		# Fails M2 guard (`"s".count_utf8_bytes() <= 15`), falls through to M3 `[.. as init, last]`
		probe((t_b_short, r_short, [])),
		# Matches M4 via `|` or-pattern
		probe((t_c, r_short, [7.U64])),
		# Falls through to wildcard
		probe((t_c, r_short, [7.U64, 8.U64])),
	]
	echo!(Str.join_with(lines, "\n"))
	Ok({})
}
