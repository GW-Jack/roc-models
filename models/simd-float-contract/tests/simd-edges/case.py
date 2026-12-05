ref.Prog(
    static_simds=[
        ref.StaticSimd("sv0", "U8x16", ref.simd_pack("U8x16", [0, 1, 15, 16, 17, 127, 128, 255, 254, 200, 100, 50, 42, 7, 3, 2])),
        ref.StaticSimd("sv1", "I16x8", ref.simd_pack("I16x8", [-32768, -32767, -1, 0, 1, 16384, 32766, 32767])),
    ],
    simd_cases=[
        ref.SimdCase(
            steps=[
                ref.SimdStep("v0", "U8x16", "static", ("sv0",)),
                ref.SimdStep("v1", "U8x16", "splat", (200,)),
                ref.SimdStep("v2", "U8x16", "plus_saturated", ("v0", "v1")),
                ref.SimdStep("v3", "U8x16", "table_lookup", ("v0", "v0")),
                ref.SimdStep("v4", "U8x16", "concat_shift_bytes", ("v0", "v2", 7, True)),
                ref.SimdStep("v5", "U64x2", "sums_of_abs_diffs", ("v0", "v4")),
                ref.SimdStep("v6", "U64x2", "carryless_times_lo", ("v5", "v5")),
                ref.SimdStep("v7", "I8x16", "bitcast", ("v0",)),
                ref.SimdStep("v8", "I16x8", "dot_pairs_saturated", ("v0", "v7")),
                ref.SimdStep("v9", "I16x8", "static", ("sv1",)),
                ref.SimdStep("v10", "I16x8", "times_fixed_q15_saturated", ("v9", "v9")),
                ref.SimdStep("v11", "I16x8", "shift_right_rounded_by", ("v9", 1, True)),
                ref.SimdStep("v12", "I32x4", "dot_pairs", ("v9", "v8")),
                ref.SimdStep("v13", "U8x16", "narrow_sat", ("v10", "v11")),
            ],
            watch_vars=["v0", "v3", "v6", "v8", "v10", "v11", "v12", "v13"],
            static_refs=["sv0", "sv1"],
            lane_probes=[("v6", 0), ("v10", 0), ("v11", 7)],
            eq_pairs=[("v0", "v0"), ("v0", "v3")],
            mem_checks=[
                ("load_store", "v13", list(range(20)), 3, 2, 5),
                ("from_list_err", "U32x4", [1, 2, 3]),
                ("iter_list", list(range(37))),
            ],
        )
    ],
)
