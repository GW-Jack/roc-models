# Rules

Each rule is a judgment the `glue-layout` model checks on every generated platform (or external platform `.roc` file), mapped to `design.md`, `src/glue/README.md`, and the compiler code that enforces or implements it. Paths are relative to the `roc` repository root; `design.md` sections are named rather than cited by line number.

## T1 (`TERM`): `roc glue` terminates cleanly without crashing

Running `roc glue` on any valid checked platform must terminate within the per-run timeout (default 30s), exit with status 0, and never panic or hit a compiler invariant, across `InspectGlue.roc`, `ZigGlue.roc`, `CGlue.roc`, and (when `rustc` is available on `PATH`) `RustGlue.roc`.

- `design.md` "Every Rejection Is Explicit Recovery" and `AGENTS.md` (compiler invariants are debug assertions).
- `src/glue/glue.zig`: `rocGlueInner`, `TypeTable.substituteFormal`, `TypeTable.bindNominalFormals`, `TypeTable.getOrInsert`, `TypeTable.attachAbiLayouts`.
- Motivated by `roc-lang/roc#13538` (infinite loop in `substituteFormal` / non-simultaneous formal binding on mutually recursive generic nominals).

## W1 (`ZIG-COMPILE`): generated Zig glue is well-formed and passes dual-width comptime ABI assertions

`ZigGlue.roc`'s emitted `roc_platform_abi.zig` must pass `zig ast-check` and compile cleanly under `zig build-obj -fno-emit-bin` with a harness calling `std.testing.refAllDecls(abi)` on BOTH native 64-bit (`@sizeOf(usize) == 8`) and `wasm32-freestanding` 32-bit (`@sizeOf(usize) == 4`). `refAllDecls` forces Zig semantic analysis of every emitted type, alias, method, release helper, and `comptime` `@sizeOf`/`@alignOf`/`@offsetOf` check.

- `src/glue/README.md` "Pointer-Width Contract" and "One Namespace Per Generated File".
- `src/glue/src/ZigGlue.roc`, `src/glue/platform/TypeNamePlan.roc`.

## W2 (`C-COMPILE`): generated C glue is well-formed and passes dual-width `_Static_assert` checks

`CGlue.roc`'s emitted `roc_platform_abi.h` must compile cleanly as C under `zig cc -c` on BOTH native 64-bit and `wasm32-freestanding` 32-bit, verifying all forward declarations, struct/union definitions, typedefs, and `_Static_assert` size, alignment, and offset assertions.

- `src/glue/README.md` "Pointer-Width Contract" and "C representation of records and tag unions".
- `src/glue/src/CGlue.roc`, `src/glue/platform/TypeNamePlan.roc`.

## W3 (`RUST-COMPILE`): generated Rust glue is well-formed and passes compile-time ABI assertions

When `rustc` is available on `PATH` (otherwise skipped with a note), `RustGlue.roc`'s emitted `roc_platform_abi.rs` (and any other generated `.rs` files) must compile cleanly under `rustc --crate-type lib --edition 2021 --emit=metadata` on the native target, and additionally on `wasm32-unknown-unknown` (`--cfg no_roc_std_helpers -C target-feature=+simd128`) when the `wasm32-unknown-unknown` target library is installed in `rustc`'s sysroot. Compilation type-checks all generated structs, unions, enums, type aliases, extern signatures, ownership helpers, and evaluates every emitted `const _: () = assert!(...)` size, alignment, and `core::mem::offset_of!` layout assertion.

- `src/glue/README.md` "Pointer-Width Contract" and "One Namespace Per Generated File".
- `src/glue/src/RustGlue.roc`, `src/glue/platform/TypeNamePlan.roc`.

## S1 (`SHAPE-FAITHFUL`): `roc glue`'s `TypeTable` is structurally faithful and dual-width layout-consistent

Checked against `glue_dump.sexp` emitted by `InspectGlue.roc`:

1. **Dual-width `AbiLayout` self-consistency** (runs on all platforms, including external `.roc` files):
   - Alignments are powers of two; sizes are multiples of alignment at both 32-bit and 64-bit widths.
   - Primitive and container types match Roc's fixed ABI metrics (`Str`/`List`: 12/4 on 32-bit, 24/8 on 64-bit, refcounted; `Box`: 4/4 on 32-bit, 8/8 on 64-bit, refcounted unless `box_of_zst`; `Unit`: 0/1; scalars and 128-bit vectors by exact width).
   - Records match `StructMeasure` (`src/layout/shape.zig`) field offsets, sizes, and alignments at both widths; structural records (no padding spacers) obey `field_order.zig` (descending `SortKey`, tie-break ascending `original_index`).
   - Tag unions sort tags alphabetically with discriminants `0..N-1`, use `discriminant_size` 0 (`N<=1`), 1 (`2<=N<=256`), 2 (`257<=N<=65536`), or 4 (`N>65536`), and match `TagUnionMeasure` (`src/layout/shape.zig`) for size, alignment, and `discriminant_offset` at both widths (`roc-lang/roc#13653`).
   - Every `shape_id` references an earlier or equal row whose repr kind, sizes, alignments, and `rc` agree.
2. **Coinductive source-type faithfulness** (runs on model-generated `Prog`s):
   - Every `provides` and `hosted` signature in `glue_dump.sexp` is coinductively bisimilar to the source Roc type AST after **simultaneous** generic parameter substitution (`gen.subst_type`), permitting auto-boxing only on recursive nominal slots.
   - Catches parameter capture or mis-substitution in `TypeTable.bindNominalFormals` (`roc-lang/roc#13538`) and dropped/altered fields, tags, or wrappers.

Where it is stated:

- `design.md` "Layout Selection"; `src/glue/README.md` "Pointer-Width Contract" and "Type Names".
- `src/layout/shape.zig` (`SortKey`, `StructMeasure`, `TagUnionMeasure`, `discriminantSize`), `src/layout/field_order.zig`, `src/layout/store.zig` (`layoutContainsRefcounted`, `sizeAt`), `src/glue/glue.zig` (`TypeTable`).

## S2 (`ALIAS-FAITHFUL`): generated Zig, C, and Rust signatures and aliases preserve container wrappers

Checked against `roc_platform_abi.zig`, `roc_platform_abi.h`, `roc_platform_abi.rs`, and `glue_dump.sexp`:

- Every `provides` procedure appears in `roc_platform_abi.zig` with an `extern fn` return type matching its ABI representation (`void` for ZST, `RocList*` for `List`, pointer/`RocBox` for `Box`, after unwrapping 1-tag single-payload unions).
- A 1-tag union whose sole payload is `List(T)` or `Box(T)` (where `T` is a named record or tag union) must NOT emit a top-level alias (`pub const <UnionName> = <T>;` in Zig, `typedef <T> <UnionName>;` in C, or `pub type <UnionName> = <T>;` in Rust) that collapses the container wrapper directly to its element type `T`.

Where it is stated:

- `src/glue/README.md` "Type Names" and "Tag union active-payload handling, discriminant layout, single-variant unwrapping".
- `src/glue/platform/TypeNamePlan.roc` (`collect_aliases_for_type_id`), `src/glue/src/ZigGlue.roc`, `src/glue/src/CGlue.roc`, `src/glue/src/RustGlue.roc`.
- Motivated by `roc-lang/roc#13569`.

## A1 (`ABI-LSS`): `roc glue` agrees with `--specialize=yes` (LSS) committed LIR layouts

A companion `Probe.roc` module declares the exact same nominal types and seals every platform boundary type in a local nominal `ClosedProbe<i> := <T>`, compiling under `roc test --no-cache --opt=dev --specialize=yes` with `ROC_OBSERVE=lir.final` (decoded strictly via `../../transport/structural.py`).

For every boundary type, `roc glue`'s `TypeTable` + `AbiLayout` must be coinductively bisimilar to the LIR `LayoutEntry` graph: identical 64-bit size and alignment (computed from the LIR graph via `shape.zig` equations), identical `contains_refcounted`, identical layout kind (`scalar`, `zst`, `box`, `box_of_zst`, `list`, `list_of_zst`, `struct_`, `tag_union`), identical committed record field order (`original_index`), identical discriminant size and variant count, and identical auto-boxing decisions on recursive slots.

- `design.md` "Layout Selection"; `src/glue/glue.zig` (`attachAbiLayouts`, `lowerArtifactRoots`); `src/lir/observe.zig`.

## A2 (`ABI-BOXY`): `roc glue` agrees with `--specialize=no` (Boxy) committed LIR layouts

The exact same bisimulation and 64-bit layout agreement check as `A1`, run against `roc test --no-cache --opt=dev --specialize=no` with `ROC_OBSERVE=lir.final`.

Because `--opt=dev` defaults to `--specialize=no` while `roc glue` lowers ABI layouts under `.lss` (`src/glue/glue.zig`), any layout divergence between Boxy and LSS produces silent host/Roc ABI corruption at runtime.

- `design.md` "Layout Selection" and "Dynamic Values In LIR".
- `src/postcheck/boxy/lower.zig`, `src/glue/glue.zig` (`rocGlueInner`).
- Motivated by `roc-lang/roc#13581` (Boxy boxes a nominal record payload inside a recursive tag union, while `roc glue` and `--specialize=yes` lay it out by value).
