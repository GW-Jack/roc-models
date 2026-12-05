# Cross-module fixture library: generic nominals, defaulted fields, where clauses

Lib :: [].{
	Cfg := { req : I64, bonus : I64 ?? 11.I64, label : Str ?? "def" }.{
		is_eq : _

		score : Cfg -> I64
		score = |c| c.req + c.bonus + c.label.count_utf8_bytes().to_i64_wrap()

		to_str : Cfg -> Str
		to_str = |c| Str.concat(c.label, Str.concat(":", (c.req + c.bonus).to_str()))
	}

	Boxed(a) := [Boxed(a)].{
		is_eq : _
		map : _

		score : Boxed(a) -> I64 where [a.score : a -> I64]
		score = |Boxed.Boxed(x)| x.score() * 2.I64 + 1.I64
	}

	apply_score : a -> I64 where [a.score : a -> I64]
	apply_score = |x| x.score()

	open_eq : { req : I64, ..others }, { req : I64, ..others } -> Bool where [others.is_eq : others, others -> Bool]
	open_eq = |a, b| a.req == b.req and a == b
}
