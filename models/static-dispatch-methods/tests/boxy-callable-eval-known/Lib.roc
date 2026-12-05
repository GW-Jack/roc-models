# Regression fixture pinning Boxy lowering ICE discovered by static-dispatch-methods:
# A nominal method in an imported module bound to a computed polymorphic callable
# (e.g. `is_eq = make_eq(1.I64)`) panics in `src/postcheck/boxy/body.zig:3692`:
#   "Boxy lowering invariant violated: a callable-eval binding whose entry wrapper takes requirements was read without a use site"
# across `roc check`, `run-interp`, `dev`, and `speed-boxy` (while `dev-spec` and `speed` pass).

make_eq : I64 -> (a, a -> Bool) where [a.score : a -> I64]
make_eq = |bias| |a, b| (a.score() + bias) == (b.score() + bias)

Lib :: [].{
	Nom := [A, B].{
		score : Nom -> I64
		score = |v| match v {
			A => 1.I64
			B => 2.I64
		}

		is_eq = make_eq(1.I64)
	}
}
