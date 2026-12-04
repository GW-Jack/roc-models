"""Clean smoke fixture exercising mixed alignments, ZSTs, containers, tuples, Try,
generic nominals instantiated at multiple types, and hosted functions."""

import gen

PROG = gen.Prog(
    platform_name="glue-smoke",
    nominals=(
        gen.NominalDecl(
            "MixedRec",
            (),
            gen.RecordT(
                (
                    ("b", gen.Prim("U8")),
                    ("n", gen.Prim("U64")),
                    ("s", gen.Prim("Str")),
                    ("z", gen.Prim("Unit")),
                    ("u16v", gen.Prim("U16")),
                    ("big", gen.Prim("U128")),
                )
            ),
        ),
        gen.NominalDecl(
            "Wrap",
            ("a",),
            gen.RecordT((("flag", gen.Prim("Bool")), ("val", gen.VarT("a")))),
        ),
        gen.NominalDecl(
            "Event",
            (),
            gen.TagUnionT(
                (
                    gen.TagVariant("Idle", ()),
                    gen.TagVariant("Tick", (gen.Prim("U64"),)),
                    gen.TagVariant("Message", (gen.Prim("Str"), gen.Prim("U8"))),
                )
            ),
        ),
        gen.NominalDecl(
            "MultiSingle",
            (),
            gen.TagUnionT((gen.TagVariant("Pair", (gen.Prim("U64"), gen.ListT(gen.Prim("U8")))),)),
        ),
        gen.NominalDecl(
            "Tree",
            (),
            gen.TagUnionT(
                (
                    gen.TagVariant("Leaf", (gen.Prim("U64"),)),
                    gen.TagVariant("Branch", (gen.BoxT(gen.NomApp("Tree")), gen.BoxT(gen.NomApp("Tree")))),
                )
            ),
        ),
    ),
    provides=(
        gen.ProvidesEntry("get_mixed", "roc_get_mixed", (), gen.NomApp("MixedRec")),
        gen.ProvidesEntry("get_wrap_u64", "roc_get_wrap_u64", (), gen.NomApp("Wrap", (gen.Prim("U64"),))),
        gen.ProvidesEntry("get_wrap_str", "roc_get_wrap_str", (), gen.NomApp("Wrap", (gen.Prim("Str"),))),
        gen.ProvidesEntry("get_event", "roc_get_event", (gen.Prim("U32"),), gen.NomApp("Event")),
        gen.ProvidesEntry("get_multi", "roc_get_multi", (), gen.NomApp("MultiSingle")),
        gen.ProvidesEntry("get_tree", "roc_get_tree", (), gen.NomApp("Tree")),
        gen.ProvidesEntry(
            "get_tup",
            "roc_get_tup",
            (gen.TupleT((gen.Prim("U8"), gen.Prim("U64"), gen.Prim("Unit"))),),
            gen.TryT(gen.ListT(gen.Prim("Dec")), gen.Prim("Str")),
        ),
    ),
    hosted=(
        gen.HostedEntry("echo_event!", "roc_host_echo_event", (gen.NomApp("Event"),), gen.NomApp("MixedRec")),
    ),
)
