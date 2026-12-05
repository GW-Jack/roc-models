# Root module in the diamond DAG: opaque (::), transparent (:=), alias (:), CTFE, where-generics

Base :: [].{
	Secret :: { a_flag : I64, m_flag : I64, z_num : Str, v : I64, tag : Str }.{
		is_eq : _

		make : I64, Str -> Secret
		make = |v, tag| Secret.{ a_flag: (-9.I64), m_flag: 21.I64, z_num: "zz", v: v, tag: tag }

		val : Secret -> I64
		val = |s| s.v

		label : Secret -> Str
		label = |s| s.tag

		bump : Secret, I64 -> Secret
		bump = |s, dx| Secret.{ a_flag: s.a_flag, m_flag: s.m_flag, z_num: s.z_num, v: s.v + dx, tag: s.tag }

		retag : Secret, Str -> Secret
		retag = |s, suf| Secret.{ a_flag: s.a_flag, m_flag: s.m_flag, z_num: s.z_num, v: s.v, tag: Str.concat(s.tag, suf) }

		score : Secret -> I64
		score = |s| (8.I64 + ((s.a_flag + (s.z_num.count_utf8_bytes().to_i64_wrap() * 2.I64)) - s.v))
	}

	Token :: [Hidden(I64, Str), Sealed(I64), Note(Str), Shadow(I64)].{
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
			Hidden(n, s) => (s.count_utf8_bytes().to_i64_wrap() * (-3.I64))
			Sealed(n) => (n + I64.rem_by((-1.I64), 5.I64))
			_ => 0.I64
		}
	}

	Vault(a) :: { payload : a, salt : I64 }.{
		is_eq : _

		seal : a, I64 -> Vault(a)
		seal = |payload, salt| Vault.{ payload: payload, salt: salt }

		unseal : Vault(a) -> a
		unseal = |v| v.payload

		resalt : Vault(a), I64 -> Vault(a)
		resalt = |v, dx| Vault.{ payload: v.payload, salt: v.salt + dx }

		score : Vault(a) -> I64 where [a.score : a -> I64]
		score = |v| (if ((if (5.I64 > 0.I64) (-6.I64) else v.payload.score()) > 0.I64) v.salt else v.salt)
	}

	Meter := { bonus : I64 ?? 6.I64, x : I64, note : Str }.{
		is_eq : _

		score : Meter -> I64
		score = |m| ((m.x + 6.I64) + 10.I64)
	}

	Wrap(a) := [Box(a), Empty].{
		is_eq : _
		map : _

		score : Wrap(a) -> I64 where [a.score : a -> I64]
		score = |w| match w {
			Box(inner) => inner.score() + (-6.I64)
			Empty => (-1.I64)
		}
	}

	Meta : { k : I64, tag : Str }

	base_num : I64
	base_num = I64.rem_by((if ((-11.I64) > 0.I64) 7.I64 else 12.I64), 13.I64)

	base_str : Str
	base_str = "row_poly_preserved_string_01234567890"

	base_secret : Secret
	base_secret = Secret.make(base_num, base_str)

	base_token : Token
	base_token = Token.mk_hidden(10.I64, base_str)

	base_meter : Meter
	base_meter = Meter.{ x: (-7.I64), note: "heap_diamond_payload_0123456789abcdef" }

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
