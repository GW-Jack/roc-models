"""Large tag unions (>256 tags, crossing the 1-byte to 2-byte discriminant boundary)."""

import gen

_PURE_260 = tuple(gen.TagVariant(f"K{i:03d}", ()) for i in range(260))
_MIXED_260 = (
    gen.TagVariant("P000", (gen.Prim("U64"),)),
    gen.TagVariant("P001", (gen.Prim("Str"),)),
    *tuple(gen.TagVariant(f"P{i:03d}", ()) for i in range(2, 260)),
)

PROG = gen.Prog(
    platform_name="glue-large-tag-union",
    nominals=(
        gen.NominalDecl("PureBig", (), gen.TagUnionT(_PURE_260)),
        gen.NominalDecl("MixedBig", (), gen.TagUnionT(_MIXED_260)),
    ),
    provides=(
        gen.ProvidesEntry("get_pure_big", "roc_get_pure_big", (), gen.NomApp("PureBig")),
        gen.ProvidesEntry("get_mixed_big", "roc_get_mixed_big", (), gen.NomApp("MixedBig")),
    ),
)
