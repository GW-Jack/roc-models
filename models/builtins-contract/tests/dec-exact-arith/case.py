# Clean Dec exact rational arithmetic, saturated mul (78da49a62f), from_str (#13614),
# rounding, and comparison fixture.
ref.Prog(
    dec_cases=[
        # Basic exact rational division & multiplication
        ref.DecCase(
            ref.DecExpr(
                "binop", "plus",
                (
                    ref.DecExpr("binop", "div_by", (
                        ref.DecExpr("lit", "lit", (10 * ref.DEC_SCALE,)),
                        ref.DecExpr("lit", "lit", (3 * ref.DEC_SCALE,)),
                    )),
                    ref.DecExpr("binop", "times", (
                        ref.DecExpr("lit", "lit", (-7 * ref.DEC_SCALE - ref.DEC_SCALE // 2,)),
                        ref.DecExpr("lit", "lit", (2 * ref.DEC_SCALE,)),
                    )),
                ),
            )
        ),
        # Saturated multiplication at Dec.lowest * -1.0 == Dec.highest (78da49a62f)
        ref.DecCase(
            ref.DecExpr(
                "binop", "times_saturated",
                (
                    ref.DecExpr("lit", "lit", (ref.DEC_MIN,)),
                    ref.DecExpr("lit", "lit", (-ref.DEC_SCALE,)),
                ),
            )
        ),
        # Saturated multiplication negative overflow clamping to Dec.lowest
        ref.DecCase(
            ref.DecExpr(
                "binop", "times_saturated",
                (
                    ref.DecExpr("lit", "lit", (ref.DEC_MAX,)),
                    ref.DecExpr("lit", "lit", (-2 * ref.DEC_SCALE,)),
                ),
            )
        ),
        # div_trunc_by negative & positive
        ref.DecCase(
            ref.DecExpr(
                "binop", "div_trunc_by",
                (
                    ref.DecExpr("lit", "lit", (-(7 * ref.DEC_SCALE + ref.DEC_SCALE // 2),)),
                    ref.DecExpr("lit", "lit", (2 * ref.DEC_SCALE,)),
                ),
            )
        ),
        # Exact div_floor_by where quotient has finite <= 18 decimal digits (not affected by #13689)
        ref.DecCase(
            ref.DecExpr(
                "binop", "div_floor_by",
                (
                    ref.DecExpr("lit", "lit", (-(7 * ref.DEC_SCALE + ref.DEC_SCALE // 2),)),
                    ref.DecExpr("lit", "lit", (2 * ref.DEC_SCALE,)),
                ),
            )
        ),
        # rem_by carries dividend sign
        ref.DecCase(
            ref.DecExpr(
                "binop", "rem_by",
                (
                    ref.DecExpr("lit", "lit", (-(7 * ref.DEC_SCALE + ref.DEC_SCALE // 2),)),
                    ref.DecExpr("lit", "lit", (2 * ref.DEC_SCALE,)),
                ),
            )
        ),
        # Dec.from_str hex rejection (#13614)
        ref.DecCase(ref.DecExpr("from_str", "from_str", ("0x10",), ty="TryDec")),
        ref.DecCase(ref.DecExpr("from_str", "from_str", ("0Xff",), ty="TryDec")),
        # Dec.from_str exact boundary Dec.lowest and overflow Dec.highest + 1 atto
        ref.DecCase(
            ref.DecExpr("from_str", "from_str", ("-170141183460469231731.687303715884105728",), ty="TryDec")
        ),
        ref.DecCase(
            ref.DecExpr("from_str", "from_str", ("170141183460469231731.687303715884105728",), ty="TryDec")
        ),
        # Dec.from_str non-exact > 18 decimal places vs trailing zeros
        ref.DecCase(ref.DecExpr("from_str", "from_str", ("0.0000000000000000001",), ty="TryDec")),
        ref.DecCase(ref.DecExpr("from_str", "from_str", ("0.00000000000000000100",), ty="TryDec")),
        # to_str -> from_str roundtrip on Dec.lowest
        ref.DecCase(
            ref.DecExpr("str_rt", "str_rt", (ref.DecExpr("lit", "lit", (ref.DEC_MIN,)),), ty="TryDec")
        ),
        # plus_try overflow detection
        ref.DecCase(
            ref.DecExpr(
                "try_binop", "plus_try",
                (
                    ref.DecExpr("lit", "lit", (ref.DEC_MAX,)),
                    ref.DecExpr("lit", "lit", (1,)),
                ),
                ty="TryDec",
            )
        ),
        # round half away from zero
        ref.DecCase(
            ref.DecExpr("unop", "round", (ref.DecExpr("lit", "lit", (-2 * ref.DEC_SCALE - ref.DEC_SCALE // 2,)),))
        ),
    ],
)
