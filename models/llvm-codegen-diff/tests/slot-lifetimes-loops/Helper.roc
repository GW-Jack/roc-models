Helper :: [].{
	BigRec := {
		a : U8,
		b : U64,
		c : U128,
		d : Dec,
		s : Str,
		xs : List(U64),
	}

	fmt_big : BigRec -> Str
	fmt_big = |r| "${r.a.to_str()}|${r.b.to_str()}|${r.c.to_str()}|${Dec.to_attos(r.d).to_str()}|${r.s}|${r.xs.len().to_str()}"

	bump_big : BigRec, U64, Str -> BigRec
	bump_big = |r, step, tag| {
		..r,
		a: U8.plus_wrap(r.a, U64.to_u8_wrap(step)),
		b: U64.plus_wrap(r.b, step),
		c: U128.plus_wrap(r.c, U64.to_u128(step)),
		d: r.d + Dec.from_attos(1000000000000000000.I128),
		s: Str.concat(r.s, tag),
		xs: List.append(r.xs, step),
	}

	loop_slots : BigRec, List(Str), U64 -> Str
	loop_slots = |init, items, z| {
		var $i = 0.U64 + z
		var $r1 = init
		var $r2 = init
		var $acc = "START"
		while $i < 6.U64 {
			$i = $i + 1.U64
			if U64.bitwise_and($i, 1.U64) == 1.U64 {
				tmp1 = Helper.bump_big($r1, $i, "_o")
				$r1 = tmp1
				{}
			} else {
				tmp2 = Helper.bump_big($r2, $i * 2.U64, "_e")
				$r2 = tmp2
				{}
			}
			probe = "pre${$i.to_str()}mid${$r1.s}"
			match probe {
				"pre${a}mid${b}" if Str.count_utf8_bytes(b) > 2 => {
					$acc = "${$acc}|${a}:${b}"
					{}
				}
				_ => {
					$acc = "${$acc}|miss"
					{}
				}
			}
			if $i == 4.U64 {
				break
			} else {
				{}
			}
		}
		for s in items {
			match s {
				"pre${x}mid${y}end" => {
					$acc = "${$acc};M(${x}/${y})"
					{}
				}
				_ => {
					$acc = "${$acc};D(${s})"
					{}
				}
			}
			if s == "STOP" {
				return Str.drop_prefix("PFX:EARLY|${$acc}|${Helper.fmt_big($r1)}|${Helper.fmt_big($r2)}", "PFX:")
			} else {
				{}
			}
		}
		Str.drop_prefix("PFX:END|${$acc}|${Helper.fmt_big($r1)}|${Helper.fmt_big($r2)}", "PFX:")
	}
}
