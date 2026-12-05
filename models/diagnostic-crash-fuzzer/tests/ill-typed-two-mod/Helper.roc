# Helper module with an opaque type and a valid method.

Helper :: [].{
	Opaque :: [Secret(I64)].{
		make : I64 -> Opaque
		make = |n| Secret(n)
	}

	BoxRec :: { hidden : I64 }.{
		make : I64 -> BoxRec
		make = |n| BoxRec.{ hidden: n }
	}

	id_i64 : I64 -> I64
	id_i64 = |n| n
}
