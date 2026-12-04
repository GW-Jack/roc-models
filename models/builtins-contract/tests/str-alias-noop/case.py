# Regression guard for Str result_unique / aliasing safety across SSO, heap (>23B),
# and immortal strings under no-op and mutating operations.
ref.Prog(
    immortals=[
        ("imm_0", "Str", "immortal_heap_string_over_twenty_three_bytes_0123456789"),
        ("imm_1", "Str", "small_sso"),
    ],
    alias_cases=[
        ref.AliasCase(
            ty="Str",
            ownership="immortal",
            init_val="immortal_heap_string_over_twenty_three_bytes_0123456789",
            immortal_name="imm_0",
            pre_reserve=0,
            steps=[
                ref.AliasStep("v1", "str_concat", ("v0", "")),
                ref.AliasStep("v2", "str_trim", ("v1",)),
                ref.AliasStep("v3", "str_drop_prefix", ("v2", "no_match")),
                ref.AliasStep("v4", "str_drop_suffix", ("v3", "no_match")),
                ref.AliasStep("v5", "str_repeat", ("v4", 1)),
                ref.AliasStep("v6", "str_lower", ("v5",)),
                ref.AliasStep("v7", "str_reserve", ("v6", 0)),
                ref.AliasStep("v8", "str_release_excess", ("v7",)),
            ],
            probe_steps=[
                ref.AliasStep("p0", "str_upper", ("v8",)),
                ref.AliasStep("p1", "str_concat", ("p0", "_MUTATED_HEAP_PROBE_0123456789")),
            ],
            watch_vars=["v0", "v5", "p1"],
        ),
        ref.AliasCase(
            ty="Str",
            ownership="shared",
            init_val="  \u00a0RuntimeHeapString_café_0123456789ABCDEF\u3000\n",
            immortal_name=None,
            pre_reserve=0,
            steps=[
                ref.AliasStep("v1", "str_trim", ("v0",)),
                ref.AliasStep("v2", "str_lower", ("v1",)),
                ref.AliasStep("v3", "str_concat", ("v2", "")),
                ref.AliasStep("v4", "str_replace_each", ("v3", "", "IGNORED")),
                ref.AliasStep("v5", "str_reserve", ("v4", 32)),
            ],
            probe_steps=[
                ref.AliasStep("p0", "str_upper", ("v5",)),
                ref.AliasStep("p1", "str_concat", ("p0", "_AFTER_PROBE")),
            ],
            watch_vars=["v0", "v1", "p1"],
        ),
        ref.AliasCase(
            ty="Str",
            ownership="immortal",
            init_val="small_sso",
            immortal_name="imm_1",
            pre_reserve=0,
            steps=[
                ref.AliasStep("v1", "str_concat", ("v0", ("var", "v0"))),
                ref.AliasStep("v2", "str_drop_prefix", ("v1", "small_")),
                ref.AliasStep("v3", "str_drop_suffix", ("v2", "_sso")),
            ],
            probe_steps=[
                ref.AliasStep("p0", "str_concat", ("v3", "_LONG_HEAP_PROMOTION_0123456789")),
                ref.AliasStep("p1", "str_upper", ("p0",)),
            ],
            watch_vars=["v0", "v1", "p1"],
        ),
    ],
)
