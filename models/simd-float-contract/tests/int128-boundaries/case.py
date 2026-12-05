ref.Prog(
    static_int128s=[
        ref.StaticInt128("si0", False, ref.U128_MAX),
        ref.StaticInt128("si1", True, ref.I128_MIN),
    ],
    int128_cases=[
        ref.Int128Case(
            steps=[
                ref.Int128Step("n0", False, "static", ("si0",)),
                ref.Int128Step("n1", False, "const", (1 << 64,)),
                ref.Int128Step("n2", False, "plus_wrap", ("n0", "n1")),
                ref.Int128Step("n3", False, "shl_wrap", ("n1", 63, True)),
                ref.Int128Step("n4", False, "shr_wrap", ("n3", 128, False)),
                ref.Int128Step("n5", True, "static", ("si1",)),
                ref.Int128Step("n6", True, "const", (-7,)),
                ref.Int128Step("n7", True, "const", (3,)),
                ref.Int128Step("n8", True, "div_floor_by", ("n6", "n7")),
                ref.Int128Step("n9", True, "mod_by", ("n6", "n7")),
                ref.Int128Step("n10", True, "shr_zf_wrap", ("n5", 127, True)),
                ref.Int128Step("n11", False, "abs_diff", ("n5", "n7")),
            ],
            watch_vars=["n0", "n2", "n3", "n4", "n5", "n8", "n9", "n10", "n11"],
            static_refs=["si0", "si1"],
            try_checks=[
                ("plus_try", "n0", "n1", None),
                ("div_try", "n5", "n6", None),
                ("div_ceil_try", "n6", "n7", None),
                ("pow_try", "n6", "", -1),
                ("pow_try", "n1", "", 2),
                ("is_multiple_of", "n5", "n7", None),
            ],
            cmp_pairs=[("n0", "n1"), ("n5", "n6")],
            conv_checks=[
                ("n0", "to_f32"),
                ("n0", "to_f64"),
                ("n5", "to_f32"),
                ("n5", "to_f64"),
                ("n5", "to_u128_try"),
                ("n2", "to_u64_wrap"),
            ],
            str_checks=[
                (False, "340282366920938463463374607431768211455"),
                (False, "340282366920938463463374607431768211456"),
                (True, "-170141183460469231731687303715884105728"),
            ],
            le_bytes_checks=[
                (False, list(range(1, 20)), 1),
                (True, list(range(1, 20)), 4),
            ],
        )
    ],
)
