RecursiveNominalFn := [].{}

# Recursive nominals holding functions plus closures capturing nominal values
# and calling wildcard-argument nominal helpers (`Wrap(_) -> Str`).

Wrap(a) := [Wrap(a)].{
	show : Wrap(a) -> Str where [a.to_str : a -> Str]
	show = |Wrap.Wrap(x)| "W(${x.to_str()})"
}

describe_wrap : Wrap(_) -> Str
describe_wrap = |Wrap.Wrap(_)| "ok"

mk_describer : a -> (Wrap(b) -> Str) where [a.to_str : a -> Str]
mk_describer = |x| {
	w = Wrap.Wrap(x)
	|other| "${describe_wrap(other)}:${Wrap.show(w)}"
}

RecPipe := [Done, Step(I64 -> I64, RecPipe)].{}

run_pipe : RecPipe, I64 -> I64
run_pipe = |pipe, acc|
	match pipe {
		RecPipe.Done => acc
		RecPipe.Step(f, rest) => run_pipe(rest, f(acc))
	}

RecAuto := [Stop(I64), Next(I64 -> RecAuto)].{}

run_auto : RecAuto, I64 -> I64
run_auto = |auto, n|
	match auto {
		RecAuto.Stop(v) => v + n
		RecAuto.Next(f) => run_auto(f(n), n + 1.I64)
	}

expect {
	delta = 4.I64
	pipe = RecPipe.Step(|x| x + delta, RecPipe.Step(|x| x - 1.I64, RecPipe.Done))
	v1 = run_pipe(pipe, 10.I64)
	auto = RecAuto.Next(|a| RecAuto.Next(|b| RecAuto.Stop(a + b)))
	v2 = run_auto(auto, 2.I64)
	desc = mk_describer(7.I64)
	s = desc(Wrap.Wrap("ignored"))
	dbg "v1=${I64.to_str(v1)}"
	dbg "v2=${I64.to_str(v2)}"
	dbg "s=${s}"
	v1 == 13.I64 and v2 == 9.I64 and s == "ok:W(7)"
}
