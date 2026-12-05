# Root module in the diamond DAG: opaque (::), transparent (:=), alias (:), CTFE, where-generics

Base :: [].{
	Secret :: { m_lbl : I64, v : I64, tag : Str }.{
		is_eq : _

		make : I64, Str -> Secret
		make = |v, tag| Secret.{ m_lbl: 21.I64, v: v, tag: tag }

		val : Secret -> I64
		val = |s| s.v

		label : Secret -> Str
		label = |s| s.tag

		bump : Secret, I64 -> Secret
		bump = |s, dx| Secret.{ m_lbl: s.m_lbl, v: s.v + dx, tag: s.tag }

		retag : Secret, Str -> Secret
		retag = |s, suf| Secret.{ m_lbl: s.m_lbl, v: s.v, tag: Str.concat(s.tag, suf) }

		score : Secret -> I64
		score = |s| ((9.I64 + s.tag.count_utf8_bytes().to_i64_wrap()) * 4.I64)
	}

	Token :: [Hidden(I64, Str), Sealed(I64), A0].{
		is_eq : _

		mk_hidden : I64, Str -> Token
		mk_hidden = |n, s| Token.Hidden(n, s)

		mk_sealed : I64 -> Token
		mk_sealed = |n| Token.Sealed(n)

		shift : Token, I64 -> Token
		shift = |t, dx| match t {
			Hidden(n, s) => Token.Hidden(n + dx, s)
			Sealed(n) => Token.Sealed(n + dx)
			_ => t
		}

		score : Token -> I64
		score = |t| match t {
			Hidden(n, s) => ((n * 4.I64) + n)
			Sealed(n) => (n - (n + n))
			_ => 0.I64
		}
	}

	Vault(a) :: { z_lbl : U8, m_flag : U8, payload : a, salt : I64 }.{
		is_eq : _

		seal : a, I64 -> Vault(a)
		seal = |payload, salt| Vault.{ z_lbl: 140.U8, m_flag: 112.U8, payload: payload, salt: salt }

		unseal : Vault(a) -> a
		unseal = |v| v.payload

		resalt : Vault(a), I64 -> Vault(a)
		resalt = |v, dx| Vault.{ z_lbl: v.z_lbl, m_flag: v.m_flag, payload: v.payload, salt: v.salt + dx }

		score : Vault(a) -> I64 where [a.score : a -> I64]
		score = |v| ((if (v.payload.score() > 0.I64) 3.I64 else 5.I64) - I64.rem_by(v.payload.score(), 7.I64))
	}

	Meter := { bonus : I64 ?? (-5.I64), x : I64, note : Str }.{
		is_eq : _

		score : Meter -> I64
		score = |m| (if ((m.bonus + m.bonus) > 0.I64) (m.x + 8.I64) else (m.bonus + 1.I64))
	}

	Wrap(a) := [Box(a), Empty].{
		is_eq : _
		map : _

		score : Wrap(a) -> I64 where [a.score : a -> I64]
		score = |w| match w {
			Box(inner) => inner.score() + 5.I64
			Empty => 5.I64
		}
	}

	Meta : { k : I64, tag : Str }

	base_num : I64
	base_num = (I64.rem_by(9.I64, 17.I64) * 4.I64)

	base_str : Str
	base_str = "a"

	base_secret : Secret
	base_secret = Secret.make(base_num, base_str)

	base_token : Token
	base_token = Token.mk_sealed((-1.I64))

	base_meter : Meter
	base_meter = Meter.{ x: 8.I64, note: "tag" }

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
