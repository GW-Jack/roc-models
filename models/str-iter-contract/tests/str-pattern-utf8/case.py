ref.Prog(
    static_strs=[
        ref.StaticStr("sc0", "a1b2b"),
        ref.StaticStr("sc1", "pre:café:🚀:end_heap_0123456789abcdef"),
    ],
    str_cases=[
        ref.StrCase(
            steps=[
                ref.StrStep("s0", "static", ("sc0",)),
                ref.StrStep("s1", "static", ("sc1",)),
                # Non-backtracking exact string pattern: "a${x}b" must NOT match "a1b2b"!
                ref.StrStep("s2", "pattern_match", (
                    "s0",
                    [
                        ref.StrPatArm("interp", "a", ["b"], [True], "exact", "exact_ab"),
                        ref.StrPatArm("interp", "a", ["b", ""], [True, True], "tail", "tail_ab"),
                    ],
                    "miss",
                )),
                # Multi-step UTF-8 delimiter + discard capture on a heap string
                ref.StrStep("s3", "pattern_match", (
                    "s1",
                    [
                        ref.StrPatArm("exact", "nope", [], [], "exact", "e0"),
                        ref.StrPatArm("interp", "pre:", [":🚀:", ""], [False, True], "tail", "utf8_disc"),
                    ],
                    "miss",
                )),
                ref.StrStep("s4", "replace_first", ("s1", ":", "==")),
                ref.StrStep("s5", "replace_last", ("s1", ":", "==")),
                ref.StrStep("s6", "replace_each", ("s1", ":", "|")),
                ref.StrStep("s7", "replace_each", ("s1", "", "NOOP")),
                ref.StrStep("s8", "drop_prefix_caseless", ("s1", "PRE:café", "miss_dpc")),
                ref.StrStep("s9", "drop_prefix_caseless", ("s1", "PRE:CAFÉ", "miss_dpc")),
                ref.StrStep("s10", "drop_last_bytes", ("s1", 0, "fb")),
                ref.StrStep("s11", "utf8_roundtrip", ("s3",)),
            ],
            watch_vars=["s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11"],
            static_refs=["sc0", "sc1"],
            pred_probes=[
                ("caseless_eq", "s0", "A1B2B"),
                ("contains", "s1", "🚀"),
            ],
            eq_pairs=[("s1", "s7"), ("s1", "s10"), ("s3", "s11")],
        ),
    ],
)
