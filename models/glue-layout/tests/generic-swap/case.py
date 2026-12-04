"""Generic nominals with parameter swapping (non-recursive and mutually recursive).
Tests termination (T1) and simultaneous substitution without capture (S1, A1, A2)."""

import gen

PROG = gen.Prog(
    platform_name="glue-generic-swap",
    nominals=(
        gen.NominalDecl(
            "Pair",
            ("a", "b"),
            gen.RecordT((("first", gen.VarT("a")), ("second", gen.VarT("b")))),
        ),
        gen.NominalDecl(
            "Swapped",
            ("a", "b"),
            gen.NomApp("Pair", (gen.VarT("b"), gen.VarT("a"))),
        ),
        gen.NominalDecl(
            "MutA",
            ("x", "y"),
            gen.TagUnionT(
                (
                    gen.TagVariant("DoneA", (gen.VarT("x"),)),
                    gen.TagVariant("StepA", (gen.NomApp("MutB", (gen.VarT("y"), gen.VarT("x"))),)),
                )
            ),
        ),
        gen.NominalDecl(
            "MutB",
            ("p", "q"),
            gen.TagUnionT(
                (
                    gen.TagVariant("DoneB", (gen.VarT("p"),)),
                    gen.TagVariant("StepB", (gen.NomApp("MutA", (gen.VarT("q"), gen.VarT("p"))),)),
                )
            ),
        ),
    ),
    provides=(
        gen.ProvidesEntry(
            "get_swapped",
            "roc_get_swapped",
            (),
            gen.NomApp("Swapped", (gen.Prim("U64"), gen.Prim("Str"))),
        ),
        gen.ProvidesEntry(
            "get_mut_a",
            "roc_get_mut_a",
            (),
            gen.NomApp("MutA", (gen.Prim("U64"), gen.Prim("Str"))),
        ),
        gen.ProvidesEntry(
            "get_mut_b",
            "roc_get_mut_b",
            (),
            gen.NomApp("MutB", (gen.Prim("U8"), gen.Prim("U128"))),
        ),
    ),
)
