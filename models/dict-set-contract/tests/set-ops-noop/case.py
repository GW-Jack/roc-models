# Set operations, no-op early returns, self-combining ops, nested List(U64) elements,
# and tuple/record Dict keys across all backends.
ref.Prog(
    dict_cases=[
        ref.DictCase(
            k_ty="TupleKey",
            v_ty="U64",
            steps=[
                ref.DictStep("d0", "with_capacity", (0,)),
                ref.DictStep("d1", "insert", ("d0", (1, "a"), 10)),
                ref.DictStep("d2", "insert", ("d1", (2, "heap_alpha_0123456789_abcdef"), 20)),
                ref.DictStep("d3", "remove", ("d2", (1, "a"))),
                ref.DictStep("d4", "remove", ("d3", (2, "heap_alpha_0123456789_abcdef"))),
                ref.DictStep("d5", "insert_all", ("d2", "d0")),
                ref.DictStep("d6", "keep_shared", ("d2", "d1")),
            ],
            watch_vars=["d0", "d1", "d2", "d3", "d4", "d5", "d6"],
            probe_keys=[(1, "a"), (2, "heap_alpha_0123456789_abcdef"), (3, "miss")],
            eq_pairs=[("d0", "d4"), ("d2", "d5"), ("d1", "d6")],
            fold_vars=["d2", "d4"],
            kv_proj_vars=["d2"],
        ),
        ref.DictCase(
            k_ty="RecKey",
            v_ty="Str",
            steps=[
                ref.DictStep("d0", "single", ((1, "a"), "hello")),
                ref.DictStep("d1", "insert", ("d0", (2, "b"), "heap_bravo_9876543210_fedcba")),
                ref.DictStep("d2", "map", ("d1", "grow_heap")),
                ref.DictStep("d3", "remove_all", ("d2", "d2")),
            ],
            watch_vars=["d0", "d1", "d2", "d3"],
            probe_keys=[(1, "a"), (2, "b"), (3, "c")],
            eq_pairs=[("d0", "d1"), ("d3", "d3")],
            fold_vars=["d1", "d2"],
            kv_proj_vars=["d2"],
        ),
    ],
    set_cases=[
        ref.SetCase(
            k_ty="List(U64)",
            steps=[
                ref.SetStep("s0", "from_list", ([(1, 2), (), (3, 4, 5), (1, 2)],)),
                ref.SetStep("s1", "insert", ("s0", (1, 2))),
                ref.SetStep("s2", "remove", ("s0", (9,))),
                ref.SetStep("s3", "union", ("s0", "s0")),
                ref.SetStep("s4", "intersection", ("s0", "s0")),
                ref.SetStep("s5", "difference", ("s0", "s0")),
                ref.SetStep("s6", "map", ("s0", "collapse")),
                ref.SetStep("s7", "keep_if", ("s0", "k_mod2")),
                ref.SetStep("s8", "drop_if", ("s0", "k_mod2")),
                ref.SetStep("s9", "union", ("s7", "s8")),
            ],
            watch_vars=["s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9"],
            probe_keys=[(1, 2), (), (3, 4, 5), (9,), (0,), (2,)],
            eq_pairs=[("s0", "s1"), ("s0", "s2"), ("s0", "s3"), ("s0", "s4"), ("s0", "s9")],
            fold_vars=["s0", "s5", "s6"],
        )
    ],
)
