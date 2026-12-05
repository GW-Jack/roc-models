# Colliding custom nominal key (CollKey: to_hash = id % 3) under heavy Robin Hood
# growth, backward-shift removal, and overlapping reinsert churn with live shared snapshots.
ref.Prog(
    dict_cases=[
        ref.DictCase(
            k_ty="CollKey",
            v_ty="List(U64)",
            steps=[
                ref.DictStep(
                    "d0",
                    "from_list",
                    (
                        [
                            ((0, "a"), (1,)),
                            ((3, "b"), (2, 3)),
                            ((6, "heap_alpha_0123456789_abcdef"), (4,)),
                            ((9, "d"), (5, 6)),
                            ((1, "e"), (7,)),
                        ],
                    ),
                ),
                ref.DictStep(
                    "d1",
                    "churn",
                    (
                        "d0",
                        [
                            ((12, "f"), (8,)),
                            ((15, "g"), (9, 10)),
                            ((18, "heap_bravo_9876543210_fedcba"), (11,)),
                            ((4, "h"), (12,)),
                            ((7, "i"), (13,)),
                            ((10, "j"), (14,)),
                            ((2, "k"), (15,)),
                            ((5, "l"), (16,)),
                        ],
                        [(3, "b"), (6, "heap_alpha_0123456789_abcdef"), (12, "f"), (99, "missing"), (0, "a")],
                        [((3, "b"), (99, 100)), ((21, "m"), (17,)), ((0, "a"), (18,))],
                        [(15, "g"), (1, "e")],
                    ),
                ),
                ref.DictStep("d2", "keep_if", ("d1", "k_mod2")),
                ref.DictStep("d3", "drop_if", ("d1", "k_mod2")),
                ref.DictStep("d4", "insert_all", ("d2", "d3")),
                ref.DictStep("d5", "remove_all", ("d4", "d2")),
                ref.DictStep("d6", "release_excess_capacity", ("d5",)),
                ref.DictStep("d7", "reserve", ("d6", 20)),
            ],
            watch_vars=["d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7"],
            probe_keys=[
                (0, "a"),
                (3, "b"),
                (6, "heap_alpha_0123456789_abcdef"),
                (12, "f"),
                (15, "g"),
                (18, "heap_bravo_9876543210_fedcba"),
                (21, "m"),
                (99, "missing"),
            ],
            eq_pairs=[("d1", "d4"), ("d3", "d5"), ("d5", "d6"), ("d6", "d7")],
            fold_vars=["d0", "d1", "d4", "d5"],
            kv_proj_vars=["d0", "d1"],
        )
    ],
)
