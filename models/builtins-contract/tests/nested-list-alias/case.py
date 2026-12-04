# Nested List(List(U64)) and List(Str) aliasing and in-place reuse probes.
ref.Prog(
    immortals=[
        ("imm_0", "List(List(U64))", [[1, 2], [3, 4, 5]]),
    ],
    alias_cases=[
        ref.AliasCase(
            ty="List(List(U64))",
            ownership="immortal",
            init_val=[[1, 2], [3, 4, 5]],
            immortal_name="imm_0",
            pre_reserve=0,
            steps=[
                ref.AliasStep("v1", "list_concat", ("v0", ("var", "v0"))),
                ref.AliasStep("v2", "list_map", ("v1", "append9")),
                ref.AliasStep("v3", "list_update", ("v2", 0, "rev")),
                ref.AliasStep("v4", "list_copy_range_within", ("v3", 1, 0, 2)),
            ],
            probe_steps=[
                ref.AliasStep("p0", "list_set", ("v4", 0, [999, 888])),
                ref.AliasStep("p1", "list_rev", ("p0",)),
            ],
            watch_vars=["v0", "v1", "p1"],
        ),
        ref.AliasCase(
            ty="List(Str)",
            ownership="self_aliased",
            init_val=[
                "shared_heap_element_0123456789ABCDEF",
                "shared_heap_element_0123456789ABCDEF",
            ],
            immortal_name=None,
            pre_reserve=0,
            steps=[
                ref.AliasStep("v1", "list_swap", ("v0", 0, 0)),
                ref.AliasStep("v2", "list_map", ("v1", "upper")),
                ref.AliasStep("v3", "list_append_sublist", ("v2", ("var", "v0"), 0, 2)),
                ref.AliasStep("v4", "list_keep_if", ("v3", "long")),
            ],
            probe_steps=[
                ref.AliasStep("p0", "list_set", ("v4", 0, "OVERWRITTEN_ELEMENT_0123456789")),
                ref.AliasStep("p1", "list_append", ("p0", "TAIL_PROBE")),
            ],
            watch_vars=["v0", "v2", "p1"],
        ),
    ],
)
