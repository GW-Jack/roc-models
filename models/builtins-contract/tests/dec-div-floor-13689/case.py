# Open issue roc-lang/roc#13689: Dec.div_floor_by truncates the quotient to 18 decimal places
# via Dec.div_by before taking floor, losing tiny negative remainders past the 18th place.
ref.Prog(
    dec_cases=[
        # Exact: floor(-1e-18 / 2) = floor(-0.5e-18) = -1.0; Roc computes floor(0.0) = 0.0
        ref.DecCase(
            ref.DecExpr(
                "binop", "div_floor_by",
                (
                    ref.DecExpr("lit", "lit", (-1,)),
                    ref.DecExpr("lit", "lit", (2 * ref.DEC_SCALE,)),
                ),
            )
        ),
        # Exact: floor(-2.000000000000000001 / 2) = floor(-1.0000000000000000005) = -2.0; Roc computes -1.0
        ref.DecCase(
            ref.DecExpr(
                "binop", "div_floor_by",
                (
                    ref.DecExpr("lit", "lit", (-(2 * ref.DEC_SCALE + 1),)),
                    ref.DecExpr("lit", "lit", (2 * ref.DEC_SCALE,)),
                ),
            )
        ),
    ],
)
