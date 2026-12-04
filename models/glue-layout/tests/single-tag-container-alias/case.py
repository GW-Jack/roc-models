"""1-tag unions wrapping `List(Item)` and `Box(Item)` (#13569).
ZigGlue emits `pub const TypesWrapList = TypesItem;` and `pub const TypesWrapBox = TypesItem;`,
collapsing the container wrapper alias to its element type."""

import gen

PROG = gen.Prog(
    platform_name="glue-single-tag-container-alias",
    nominals=(
        gen.NominalDecl(
            "Item",
            (),
            gen.RecordT((("x", gen.Prim("U64")), ("s", gen.Prim("Str")))),
        ),
        gen.NominalDecl(
            "WrapList",
            (),
            gen.TagUnionT((gen.TagVariant("Items", (gen.ListT(gen.NomApp("Item")),)),)),
        ),
        gen.NominalDecl(
            "WrapBox",
            (),
            gen.TagUnionT((gen.TagVariant("Ptr", (gen.BoxT(gen.NomApp("Item")),)),)),
        ),
    ),
    provides=(
        gen.ProvidesEntry("get_list", "roc_get_list", (), gen.NomApp("WrapList")),
        gen.ProvidesEntry("get_box", "roc_get_box", (), gen.NomApp("WrapBox")),
    ),
)
