"""Recursive tag union with a nominal record payload (#13581).
`roc glue` and `--specialize=yes` keep `Branch`'s record payload by value (size 24),
while `--specialize=no` (Boxy) boxes it (size 16)."""

import gen

PROG = gen.Prog(
    platform_name="glue-rec-record-payload",
    nominals=(
        gen.NominalDecl(
            "Rec",
            (),
            gen.RecordT((("next", gen.NomApp("Node")), ("x", gen.Prim("U64")))),
        ),
        gen.NominalDecl(
            "Node",
            (),
            gen.TagUnionT(
                (
                    gen.TagVariant("Leaf", ()),
                    gen.TagVariant("Branch", (gen.NomApp("Rec"),)),
                )
            ),
        ),
    ),
    provides=(
        gen.ProvidesEntry("make_node", "roc_make_node", (), gen.NomApp("Node")),
        gen.ProvidesEntry("make_rec", "roc_make_rec", (), gen.NomApp("Rec")),
    ),
)
