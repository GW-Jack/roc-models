ref.Prog(
    static_strs=[
        ref.StaticStr("sc0", ""),
        ref.StaticStr("sc23", "0123456789abcdef0123456"),  # 23 bytes (max SSO)
        ref.StaticStr("sc24", "0123456789abcdef01234567"),  # 24 bytes (min heap)
        ref.StaticStr("sc48", " \tαβγδεζηθικλμνξοπρστυφχψω\r\n"),  # multi-byte + whitespace
    ],
    str_cases=[
        ref.StrCase(
            steps=[
                ref.StrStep("s0", "static", ("sc23",)),
                ref.StrStep("s1", "static", ("sc24",)),
                ref.StrStep("s2", "static", ("sc48",)),
                ref.StrStep("s3", "concat_lit", ("s0", "X")),  # 23 -> 24 SSO to heap transition
                ref.StrStep("s4", "trim", ("s2",)),  # seamless slice of static multi-byte str
                ref.StrStep("s5", "unique_chain", ("s1", [
                    ("reserve", (24,)),
                    ("concat_lit", ("  café🚀  ",)),
                    ("trim_end", ()),
                    ("ascii_upper", ()),
                    ("release_excess_capacity", ()),
                ])),
                ref.StrStep("s6", "split_join", ("s5", "0123", "::")),
                ref.StrStep("s7", "split_first", ("s6", "::", True, "fallback")),
                ref.StrStep("s8", "split_last", ("s6", "::", False, "fallback")),
                ref.StrStep("s9", "drop_first_bytes", ("s4", 1, "bad_cut")),  # mid-UTF8 cut -> BadUtf8
                ref.StrStep("s10", "drop_first_bytes", ("s4", 2, "bad_cut")),  # valid 2B cut
                ref.StrStep("s11", "interpolate", (["[", "|", "|", "]"], ["s0", "s3", "s10"])),
                ref.StrStep("s12", "from_utf8_lossy", ([82, 0xFF, 0x80, 111, 0xED, 0xA0, 0x80, 99, 0xC3],)),
                ref.StrStep("s13", "from_utf8", ([0xE0, 0x80, 0xAF], "overlong_fb")),
                ref.StrStep("s14", "from_utf8", (list("café🚀".encode("utf-8")), "valid_fb")),
            ],
            watch_vars=["s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "s12", "s13", "s14"],
            static_refs=["sc23", "sc24", "sc48"],
            pred_probes=[
                ("starts_with", "s3", "012345"),
                ("ends_with", "s3", "456X"),
                ("contains", "s5", "CAFé🚀"),
                ("caseless_eq", "s5", "0123456789abcdef01234567  café🚀"),
            ],
            eq_pairs=[("s0", "sc23"), ("s1", "sc24"), ("s2", "sc48"), ("s0", "s3")],
        ),
    ],
)
