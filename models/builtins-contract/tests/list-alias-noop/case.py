# Regression guard for #13532 (result_unique no-op early returns) and #13607 (capacity drops)
# on shared, immortal, and pre-reserved List(U64) values.
ref.Prog(
    immortals=[
        ("imm_0", "List(U64)", [42]),
        ("imm_1", "List(U64)", [10, 20, 30]),
    ],
    alias_cases=[
        # Immortal singleton through rev, swap(0,0), reserve(0), concat([]), release_excess -> mutate
        ref.AliasCase(
            ty="List(U64)",
            ownership="immortal",
            init_val=[42],
            immortal_name="imm_0",
            pre_reserve=0,
            steps=[
                ref.AliasStep("v1", "list_rev", ("v0",)),
                ref.AliasStep("v2", "list_swap", ("v1", 0, 0)),
                ref.AliasStep("v3", "list_reserve", ("v2", 0)),
                ref.AliasStep("v4", "list_concat", ("v3", [])),
                ref.AliasStep("v5", "list_release_excess", ("v4",)),
            ],
            probe_steps=[
                ref.AliasStep("p0", "list_set", ("v5", 0, 99999)),
                ref.AliasStep("p1", "list_append", ("p0", 88888)),
            ],
            watch_vars=["v0", "v2", "p1"],
        ),
        # Immortal multi-element through drop_at(oob), sublist(0, len), take_first(len), drop_last(0) -> mutate
        ref.AliasCase(
            ty="List(U64)",
            ownership="immortal",
            init_val=[10, 20, 30],
            immortal_name="imm_1",
            pre_reserve=0,
            steps=[
                ref.AliasStep("v1", "list_drop_at", ("v0", 99)),
                ref.AliasStep("v2", "list_sublist", ("v1", 0, 3)),
                ref.AliasStep("v3", "list_take_first", ("v2", 3)),
                ref.AliasStep("v4", "list_drop_last", ("v3", 0)),
            ],
            probe_steps=[
                ref.AliasStep("p0", "list_replace", ("v4", 1, 77777)),
                ref.AliasStep("p1", "list_rev", ("p0",)),
            ],
            watch_vars=["v0", "v1", "p1"],
        ),
        # Shared pre-reserved list: reserve, swap(1,1), concat([]), clear, then mutate
        ref.AliasCase(
            ty="List(U64)",
            ownership="pre_reserved",
            init_val=[1, 2, 3, 4],
            immortal_name=None,
            pre_reserve=16,
            steps=[
                ref.AliasStep("v1", "list_swap", ("v0", 1, 1)),
                ref.AliasStep("v2", "list_reserve", ("v1", 0)),
                ref.AliasStep("v3", "list_concat", ("v2", [])),
                ref.AliasStep("v4", "list_append_range_within", ("v3", 1, 0)),
                ref.AliasStep("v5", "list_copy_range_within", ("v4", 0, 1, 0)),
            ],
            probe_steps=[
                ref.AliasStep("p0", "list_set", ("v5", 0, 55555)),
                ref.AliasStep("p1", "list_append", ("p0", 66666)),
                ref.AliasStep("p2", "list_clear", ("v1",)),
            ],
            watch_vars=["v0", "v3", "p1", "p2"],
        ),
    ],
)
