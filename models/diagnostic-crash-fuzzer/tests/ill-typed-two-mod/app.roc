# expect: diag
# Ill-typed two-module program exercising cross-module opaque access, missing members,
# circular type aliases, and polymorphic constants combined with errors.
import Helper

CycA : CycB
CycB : CycA

bad_cross = || {
	s = Helper.Opaque.Secret(1.I64)
	r = Helper.BoxRec.make(2.I64).hidden
	m = Helper.no_such_member
	(s, r, m, Dict.empty(), [])
}

expect Helper.id_i64("wrong") == 1.I64

main! = |_args| {
	_ = echo!(Str.inspect(bad_cross()))
	Ok({})
}
