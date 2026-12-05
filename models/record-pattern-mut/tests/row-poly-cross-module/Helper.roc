# Regression fixture: cross-module row-polymorphic record updates, rest extraction, and HOF closures

Helper :: [].{
	upd_multi : { b : U8, flag : Bool, k : U64, lbl : Str, ..r }, U64, Str -> { b : U8, flag : Bool, k : U64, lbl : Str, ..r }
	upd_multi = |rec, d, suf| { ..rec, b: (rec.b.to_u64() + 3.U64).to_u8_wrap(), flag: !rec.flag, k: rec.k + d, lbl: Str.concat(rec.lbl, suf) }

	drop_k : { k : U64, ..r } -> r
	drop_k = |{ k: _, ..rest }| rest

	apply_twice : a, (a -> a) -> a
	apply_twice = |x, f| f(f(x))

	fold_rec : { k : U64, ..r }, List(U64), ({ k : U64, ..r }, U64 -> { k : U64, ..r }) -> { k : U64, ..r }
	fold_rec = |init, xs, step| {
		var $acc = init
		for x in xs {
			$acc = step($acc, x)
		}
		$acc
	}
}
