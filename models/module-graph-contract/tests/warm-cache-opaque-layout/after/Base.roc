# Root module in the diamond DAG: opaque (::), transparent (:=), alias (:), CTFE, where-generics

Base :: [].{
	Secret :: { m_lbl : Str, a_pad : Str, v : I64, tag : Str }.{
		is_eq : _

		make : I64, Str -> Secret
		make = |v, tag| Secret.{ m_lbl: "mid", a_pad: "q_r", v: v, tag: tag }

		val : Secret -> I64
		val = |s| s.v

		label : Secret -> Str
		label = |s| s.tag

		bump : Secret, I64 -> Secret
		bump = |s, dx| Secret.{ m_lbl: s.m_lbl, a_pad: s.a_pad, v: s.v + dx, tag: s.tag }

		retag : Secret, Str -> Secret
		retag = |s, suf| Secret.{ m_lbl: s.m_lbl, a_pad: s.a_pad, v: s.v, tag: Str.concat(s.tag, suf) }

		score : Secret -> I64
		score = |s| ((I64.rem_by(1.I64, 11.I64) - (4.I64 + s.tag.count_utf8_bytes().to_i64_wrap())) + (-5.I64))
	}

	Token :: [Hidden(I64, Str), Sealed(I64)].{
		is_eq : _

		mk_hidden : I64, Str -> Token
		mk_hidden = |n, s| Token.Hidden(n, s)

		mk_sealed : I64 -> Token
		mk_sealed = |n| Token.Sealed(n)

		shift : Token, I64 -> Token
		shift = |t, dx| match t {
			Hidden(n, s) => Token.Hidden(n + dx, s)
			Sealed(n) => Token.Sealed(n + dx)
		}

		score : Token -> I64
		score = |t| match t {
			Hidden(n, s) => ((s.count_utf8_bytes().to_i64_wrap() * 2.I64) + 5.I64)
			Sealed(n) => ((I64.rem_by(n, 5.I64) - (n - n)) + 4.I64)
		}
	}

	Vault(a) :: { m_num : I64, payload : a, salt : I64 }.{
		is_eq : _

		seal : a, I64 -> Vault(a)
		seal = |payload, salt| Vault.{ m_num: 2.I64, payload: payload, salt: salt }

		unseal : Vault(a) -> a
		unseal = |v| v.payload

		resalt : Vault(a), I64 -> Vault(a)
		resalt = |v, dx| Vault.{ m_num: v.m_num, payload: v.payload, salt: v.salt + dx }

		score : Vault(a) -> I64 where [a.score : a -> I64]
		score = |v| (v.salt + v.salt)
	}

	Meter := { bonus : I64 ?? 15.I64, x : I64, note : Str }.{
		is_eq : _

		score : Meter -> I64
		score = |m| (((-9.I64) + 12.I64) * 4.I64)
	}

	Wrap(a) := [Box(a), Empty].{
		is_eq : _
		map : _

		score : Wrap(a) -> I64 where [a.score : a -> I64]
		score = |w| match w {
			Box(inner) => inner.score() + 8.I64
			Empty => 9.I64
		}
	}

	Meta : { k : I64, tag : Str }

	base_num : I64
	base_num = (((-12.I64) - (12.I64 - 2.I64)) + 4.I64)

	base_str : Str
	base_str = "a_v2"

	base_secret : Secret
	base_secret = Secret.make(base_num, base_str)

	base_token : Token
	base_token = Token.mk_hidden((-9.I64), base_str)

	base_meter : Meter
	base_meter = Meter.{ x: 3.I64, note: "cross_module_opaque_str_0123456789xyz" }

	base_wrap : Wrap(Secret)
	base_wrap = Wrap.Box(base_secret)

	eval_score : a -> I64 where [a.score : a -> I64]
	eval_score = |x| x.score()

	sum_scores : a, b -> I64 where [a.score : a -> I64, b.score : b -> I64]
	sum_scores = |a, b| a.score() + b.score()

	apply_twice : a, (a -> a) -> a
	apply_twice = |x, f| f(f(x))

	map_score : a, (I64 -> I64) -> I64 where [a.score : a -> I64]
	map_score = |x, f| f(x.score())

	same_eq : a, a -> Bool where [a.is_eq : a, a -> Bool]
	same_eq = |a, b| a == b
}
