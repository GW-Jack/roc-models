Helper :: [].{
	Step := [Done(Str), Next(Box(U64 -> Step))]
	RecRC : { s : Str, xs : List(U64) }

	run_step : Box(U64 -> Step), U64 -> Str
	run_step = |bf, k|
		match Box.unbox(bf)(k) {
			Done(s) => s
			Next(g) => Helper.run_step(g, if k > 0.U64 k - 1.U64 else 0.U64)
		}

	sum_u64 : List(U64) -> U64
	sum_u64 = |xs| {
		var $acc = 0.U64
		for x in xs {
			$acc = U64.plus_wrap($acc, x)
		}
		$acc
	}

	repack_u64 : U64, U64 -> Box(U64 -> Step)
	repack_u64 = |a, b| {
		_f1 : Box(U64 -> Step)
		_f1 = Box.box(|k| if k == 0.U64 Helper.Step.Done(Str.concat("u1:", U64.to_str(a))) else Helper.Step.Next(Helper.repack_u64(a, U64.plus_wrap(a, 1.U64))))
		f2 : Box(U64 -> Step)
		f2 = Box.box(|k| if k == 0.U64 Helper.Step.Done(Str.concat("u2:", U64.to_str(b))) else Helper.Step.Next(Helper.repack_u64(b, U64.plus_wrap(b, 1.U64))))
		f2
	}

	repack_str : Str, Str -> Box(U64 -> Step)
	repack_str = |a, b| {
		_f1 : Box(U64 -> Step)
		_f1 = Box.box(|k| if k == 0.U64 Helper.Step.Done(Str.concat("s1:", a)) else Helper.Step.Next(Helper.repack_str(a, Str.concat(a, "!"))))
		f2 : Box(U64 -> Step)
		f2 = Box.box(|k| if k == 0.U64 Helper.Step.Done(Str.concat("s2:", b)) else Helper.Step.Next(Helper.repack_str(b, Str.concat(b, "!"))))
		f2
	}

	repack_box_str : Box(Str), Box(Str) -> Box(U64 -> Step)
	repack_box_str = |a, b| {
		_f1 : Box(U64 -> Step)
		_f1 = Box.box(|k| if k == 0.U64 Helper.Step.Done(Str.concat("bs1:", Box.unbox(a))) else Helper.Step.Next(Helper.repack_box_str(a, Box.box(Str.concat(Box.unbox(a), "!")))))
		f2 : Box(U64 -> Step)
		f2 = Box.box(|k| if k == 0.U64 Helper.Step.Done(Str.concat("bs2:", Box.unbox(b))) else Helper.Step.Next(Helper.repack_box_str(b, Box.box(Str.concat(Box.unbox(b), "!")))))
		f2
	}

	# Negative 1: both closures are called!
	neg_call_both : Str, Str, U64 -> Str
	neg_call_both = |a, b, x| {
		f1 : Box(U64 -> Str)
		f1 = Box.box(|k| Str.concat(a, U64.to_str(k)))
		f2 : Box(U64 -> Str)
		f2 = Box.box(|k| Str.concat(b, U64.to_str(k)))
		Str.concat(Box.unbox(f1)(x), Str.concat("+", Box.unbox(f2)(U64.plus_wrap(x, 1.U64))))
	}

	# Negative 2: first closure is captured by the second!
	neg_capture_first : Str, Str -> Box(U64 -> Str)
	neg_capture_first = |a, b| {
		f1 : Box(U64 -> Str)
		f1 = Box.box(|k| Str.concat(a, U64.to_str(k)))
		f2 : Box(U64 -> Str)
		f2 = Box.box(|k| Str.concat(b, Str.concat("<-", Box.unbox(f1)(U64.plus_wrap(k, 1.U64)))))
		f2
	}

	# Negative 3: different capture layouts (U64 vs RecRC)!
	neg_diff_layout : U64, RecRC -> Box(U64 -> Str)
	neg_diff_layout = |a, r| {
		_f1 : Box(U64 -> Str)
		_f1 = Box.box(|k| U64.to_str(U64.plus_wrap(a, k)))
		f2 : Box(U64 -> Str)
		f2 = Box.box(|k| Str.concat(r.s, Str.concat(":", U64.to_str(U64.plus_wrap(Helper.sum_u64(r.xs), k)))))
		f2
	}
}
