# Regression fixture: mutable `$var` loops, mixed structural reassignment, break/return, and closure snapshot captures

mk_str : Str -> Str
mk_str = |s| s

run_while : U64 -> Str
run_while = |z| {
	r0 = { k: 10.U64 + z, lbl: mk_str("heap_init_0123456789abcdef"), nums: [1.U64] }
	var $i = 0.U64 + z
	var $k = r0.k
	var $rec = r0
	empty_fns : List(U64 -> Str)
	empty_fns = []
	var $fns = empty_fns

	while $i < 4.U64 {
		$i = $i + 1.U64
		{ k: $k, lbl: snap_s, .. } = $rec
		$fns = $fns.append(|a| "${snap_s}#${($i + $k + a + $rec.nums.len()).to_str()}")
		$rec = { ..$rec, k: $rec.k + $i, lbl: Str.concat($rec.lbl, "_s"), nums: $rec.nums.append($i) }
		if $i == 3.U64 {
			break
		} else {
			{}
		}
	}

	# Mutate `$i` and `$k` AFTER loop before calling captured closures
	$i = $i + 100.U64
	$k = $k + 50.U64

	empty_out : List(Str)
	empty_out = []
	var $outs = empty_out
	for f in $fns {
		$outs = $outs.append(f(2.U64))
	}
	"${r0.k.to_str()}|${$rec.k.to_str()}|${$rec.nums.len().to_str()}|${Str.join_with($outs, ",")}"
}

run_early_ret : U64 -> Str
run_early_ret = |z| {
	var $sum = 0.U64 + z
	for { k, lbl } in [{ k: 3.U64 + z, lbl: mk_str("a") }, { k: 9.U64, lbl: mk_str("stop") }, { k: 99.U64, lbl: mk_str("never") }] {
		$sum = $sum + k
		if lbl == "stop" {
			return "RET:${$sum.to_str()}:${lbl}"
		} else {
			{}
		}
	}
	"END:${$sum.to_str()}"
}

main! = |args| {
	z = args.len() * 0.U64
	echo!(Str.join_with([run_while(z), run_early_ret(z)], "\n"))
	Ok({})
}
