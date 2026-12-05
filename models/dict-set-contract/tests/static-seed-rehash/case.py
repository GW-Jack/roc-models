# Static seed-0 compile-time Dict/Set constants branched into mutating ops,
# reseeding/growth, clear, update, remove, while keeping the static constants alive.
ref.Prog(
    static_dicts=[
        ref.StaticDict(
            "sd0",
            "Str",
            "List(U64)",
            [
                ("k0", (1, 2)),
                ("k1", (3,)),
                ("k2", ()),
                ("heap_alpha_0123456789_abcdef", (4, 5, 6)),
                ("k4", (7,)),
                ("k5", (8, 9)),
                ("k6", (10,)),
                ("k7", (11, 12)),
            ],
        )
    ],
    static_sets=[
        ref.StaticSet(
            "ss0",
            "DerKey",
            [
                (0, "a"),
                (1, "heap_alpha_0123456789_abcdef"),
                (2, ""),
                (3, "café"),
            ],
        )
    ],
    dict_cases=[
        ref.DictCase(
            k_ty="Str",
            v_ty="List(U64)",
            steps=[
                ref.DictStep("d0", "static", ("sd0",)),
                ref.DictStep("d1", "insert", ("d0", "new_heap_key_0123456789_xyz", (99,))),
                ref.DictStep("d2", "remove", ("d0", "k1")),
                ref.DictStep("d3", "remove", ("d0", "missing_key")),
                ref.DictStep("d4", "update", ("d1", "k0", "upsert", "append_7", (0,))),
                ref.DictStep("d5", "update", ("d1", "absent", "only_remove", "rev", (0,))),
                ref.DictStep("d6", "clear", ("d1",)),
                ref.DictStep("d7", "insert", ("d6", "after_clear", (42,))),
                ref.DictStep("d8", "map", ("d2", "rev")),
            ],
            watch_vars=["d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7", "d8"],
            probe_keys=["k0", "k1", "k7", "missing_key", "new_heap_key_0123456789_xyz", "after_clear", "heap_alpha_0123456789_abcdef"],
            static_refs=["sd0"],
            eq_pairs=[("d0", "sd0"), ("d0", "d3"), ("d1", "d5"), ("d1", "d6")],
            fold_vars=["sd0", "d1", "d4", "d8"],
            kv_proj_vars=["sd0", "d4"],
        )
    ],
    set_cases=[
        ref.SetCase(
            k_ty="DerKey",
            steps=[
                ref.SetStep("s0", "static", ("ss0",)),
                ref.SetStep("s1", "insert", ("s0", (1, "heap_alpha_0123456789_abcdef"))),
                ref.SetStep("s2", "insert", ("s0", (4, "heap_bravo_9876543210_fedcba"))),
                ref.SetStep("s3", "remove", ("s2", (0, "a"))),
                ref.SetStep("s4", "remove", ("s2", (99, "absent"))),
                ref.SetStep("s5", "clear", ("s2",)),
                ref.SetStep("s6", "union", ("s3", "s0")),
                ref.SetStep("s7", "intersection", ("s2", "s3")),
                ref.SetStep("s8", "difference", ("s2", "s0")),
            ],
            watch_vars=["s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8"],
            probe_keys=[(0, "a"), (1, "heap_alpha_0123456789_abcdef"), (4, "heap_bravo_9876543210_fedcba"), (99, "absent")],
            static_refs=["ss0"],
            eq_pairs=[("s0", "ss0"), ("s0", "s1"), ("s2", "s4"), ("s2", "s6")],
            fold_vars=["ss0", "s3", "s8"],
        )
    ],
)
