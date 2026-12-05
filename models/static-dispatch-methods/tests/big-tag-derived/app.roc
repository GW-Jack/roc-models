# Regression fixture: 260-tag union with derived is_eq (#13653)

BigTag := [T0(I64), T1, T2, T3, T4, T5, T6, T7, T8(I64), T9, T10, T11, T12, T13, T14, T15, T16(I64), T17, T18, T19, T20, T21, T22, T23, T24(I64), T25, T26, T27, T28, T29, T30, T31, T32(I64), T33, T34, T35, T36, T37, T38, T39, T40(I64), T41, T42, T43, T44, T45, T46, T47, T48(I64), T49, T50, T51, T52, T53, T54, T55, T56(I64), T57, T58, T59, T60, T61, T62, T63, T64(I64), T65, T66, T67, T68, T69, T70, T71, T72(I64), T73, T74, T75, T76, T77, T78, T79, T80(I64), T81, T82, T83, T84, T85, T86, T87, T88(I64), T89, T90, T91, T92, T93, T94, T95, T96(I64), T97, T98, T99, T100, T101, T102, T103, T104(I64), T105, T106, T107, T108, T109, T110, T111, T112(I64), T113, T114, T115, T116, T117, T118, T119, T120(I64), T121, T122, T123, T124, T125, T126, T127, T128(I64), T129, T130, T131, T132, T133, T134, T135, T136(I64), T137, T138, T139, T140, T141, T142, T143, T144(I64), T145, T146, T147, T148, T149, T150, T151, T152(I64), T153, T154, T155, T156, T157, T158, T159, T160(I64), T161, T162, T163, T164, T165, T166, T167, T168(I64), T169, T170, T171, T172, T173, T174, T175, T176(I64), T177, T178, T179, T180, T181, T182, T183, T184(I64), T185, T186, T187, T188, T189, T190, T191, T192(I64), T193, T194, T195, T196, T197, T198, T199, T200(I64), T201, T202, T203, T204, T205, T206, T207, T208(I64), T209, T210, T211, T212, T213, T214, T215, T216(I64), T217, T218, T219, T220, T221, T222, T223, T224(I64), T225, T226, T227, T228, T229, T230, T231, T232(I64), T233, T234, T235, T236, T237, T238, T239, T240(I64), T241, T242, T243, T244, T245, T246, T247, T248(I64), T249, T250, T251, T252, T253, T254, T255, T256(I64), T257, T258, T259].{
	is_eq : _
}

poly_eq : a, a -> Bool where [a.is_eq : a, a -> Bool]
poly_eq = |x, y| x.is_eq(y)

fmt_bool : Bool -> Str
fmt_bool = |b| if b "True" else "False"

main! = |args| {
	z = args.len().to_i64_wrap() * 0.I64
	a : BigTag
	a = if z == 0 T0(7.I64 + z) else T1
	b : BigTag
	b = if z == 0 T0(7.I64 + z) else T259
	c : BigTag
	c = if z == 0 T256(9.I64 + z) else T258
	d : BigTag
	d = if z == 0 T256(9.I64 + z) else T257
	lines = [
		fmt_bool(a == b),
		fmt_bool(a == c),
		fmt_bool(poly_eq(c, d)),
		Str.inspect(a),
		Str.inspect(c),
	]
	echo!(Str.join_with(lines, "\n"))
	Ok({})
}
