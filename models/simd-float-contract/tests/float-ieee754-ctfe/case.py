ref.Prog(
    static_floats=[
        ref.StaticFloat("sf0", 32, 0xFFFFFFFF),  # non-canonical negative NaN
        ref.StaticFloat("sf1", 64, 0x47EFFFFFE0000001),  # F32.highest + 1 F64 ULP
    ],
    float_cases=[
        ref.FloatCase(
            steps=[
                ref.FloatStep("f0", 32, "from_bits", (0x80000000,)),  # -0.0
                ref.FloatStep("f1", 32, "from_bits", (0x00000001,)),  # smallest +subnormal
                ref.FloatStep("f2", 32, "from_bits", (0x3EFFFFFF,)),  # 0.5 - 1ulp
                ref.FloatStep("f3", 32, "plus", ("f0", "f0")),        # -0.0 + -0.0 == -0.0
                ref.FloatStep("f4", 32, "div_by", ("f1", "f0")),      # subnormal / -0.0 == -Inf
                ref.FloatStep("f5", 32, "sqrt_or", ("f0",)),          # sqrt(-0.0) == -0.0
                ref.FloatStep("f6", 32, "from_bits", (0x7F800001,)),  # signaling NaN -> canon NaN
                ref.FloatStep("f7", 64, "from_bits", (0x47EFFFFFE0000001,)),  # F32.highest + 1 ULP
                ref.FloatStep("f8", 32, "to_f32_wrap", ("f7",)),
                ref.FloatStep("f9", 32, "to_f32_try_or", ("f7",)),
                ref.FloatStep("f10", 64, "to_f64", ("f2",)),
                ref.FloatStep("f11", 64, "rem_by", ("f10", "f7")),
            ],
            watch_vars=["f0", "f3", "f4", "f5", "f6", "f8", "f9", "f11"],
            static_refs=[],
            cmp_pairs=[("f0", "f3"), ("f6", "f6"), ("f1", "f2")],
            approx_checks=[("f1", "f0", 0x3A83126F, 0x3727C5AC), ("f6", "f6", 0x3F800000, 0x3F800000)],
            conv_checks=[
                ("f2", "round", "I32"),
                ("f4", "wrap", "I64"),
                ("f4", "try", "U64"),
                ("f7", "f64_to_f32_try", "F32"),
                ("f6", "wrap", "U128"),
            ],
            str_checks=[(32, "-0.0"), (32, "1e400"), (64, "nan"), (64, "-inf")],
            str_roundtrip_vars=["f0", "f1", "f4", "f6"],
            ctfe_check=True,
        )
    ],
)
