# Glue-layout model

A formal differential model for **`roc glue` vs compiler ABI and layout agreement**. Given a randomly composed Roc platform (covering plain, generic, recursive, and mutually recursive nominals, mixed-alignment records, ZST fields and payloads, 1-tag / multi-tag / large >256-tag unions, `List`, `Box`, `Str`, `Try`, and tuples), it decides three judgments: (1) `roc glue` terminates without crashing and emits Zig, C, and Rust bindings that compile and pass all compile-time (`comptime`, `_Static_assert`, `const _: () = assert!(...)`) layout assertions (`T1`, `W1`, `W2`, `W3`); (2) `roc glue`'s `TypeTable`, dual-width `AbiLayout`, and generated aliases faithfully match the source Roc types under simultaneous generic substitution without collapsing container wrappers (`S1`, `S2`); and (3) `roc glue`'s committed ABI layouts are bisimilar and size/alignment/offset-identical to the LIR layouts produced by the compiler under both `--specialize=yes` (LSS, `A1`) and `--specialize=no` (Boxy, `A2`). It acts as both a compositional generator of typed Roc platforms and a white-box differential oracle over `InspectGlue.roc` and `ROC_OBSERVE`.

## Requirements

- Python 3.10 or later, standard library only.
- `zig` on `PATH` (for `zig ast-check`, `zig build-obj` on native 64-bit and `wasm32-freestanding` 32-bit, and `zig cc`).
- Optional: `rustc` on `PATH` for `W3` (`RustGlue.roc` compile & `const _: () = assert!(...)` checks; skipped with a note if `rustc` is not installed). If `wasm32-unknown-unknown` is installed in `rustc`'s sysroot, `W3` also checks 32-bit Rust assertions.
- A Debug `roc` binary (`zig build roc` in a `roc` checkout) or one built with `-Ddev-diagnostics` supporting `ROC_OBSERVE` (used via `../../transport/hooks.py` and `../../transport/structural.py` for rules `A1` and `A2`).
- `ROC_REPO` pointing to a `roc` checkout (or `ROC_ZIG_GLUE` / `ROC_C_GLUE` / `ROC_RUST_GLUE` set) so `ZigGlue.roc`, `CGlue.roc`, and `RustGlue.roc` can be run alongside `InspectGlue.roc`.

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check tests/smoke
./run.sh check path/to/platform/main.roc
```

```bash
./run.sh fuzz 10 --seed 0
```

```bash
./run.sh gen 0
```

`ROC` selects the compiler and `ROC_REPO` selects the checkout providing `ZigGlue.roc`, `CGlue.roc`, and `RustGlue.roc` (both resolved via `../../transport/env.sh`). Output goes to `out/`.

## How it works

1. `gen.py` randomly composes small typed Roc constructs (scalars, `Unit`, `List`, `Box`, tuples, records, 1-tag / multi-tag / >256-tag unions, `Try`, and plain, generic, recursive, or mutually recursive nominals) into a platform (`Types.roc`, optional `Host.roc`, `main.roc`) and a companion `Probe.roc` test module whose local `ClosedProbe<i>` wrappers seal every boundary type identically to a platform boundary.
2. `driver.py` runs `roc glue` with a strict timeout (`T1`) using four glue specs:
   - `InspectGlue.roc` (embedded `platform glue`): dumps the complete `GlueInput` (`provides`, `hosted`, `TypeTable` reprs, dual-width `AbiLayout`, `HostRcPlan`, `shape_id`) as an S-expression (`glue_dump.sexp`, no JSON).
   - `ZigGlue.roc`: verified with `zig ast-check` and `zig build-obj -fno-emit-bin` via `std.testing.refAllDecls(abi)` on native 64-bit and `wasm32-freestanding` 32-bit (`W1`).
   - `CGlue.roc`: verified with `zig cc -c` on native 64-bit and `wasm32-freestanding` 32-bit (`W2`).
   - `RustGlue.roc` (when `rustc` is on `PATH`): verified with `rustc --crate-type lib --edition 2021 --emit=metadata` on the native target (and `wasm32-unknown-unknown` when installed), evaluating all generated `const _: () = assert!(...)` size, alignment, and `offset_of!` assertions (`W3`).
3. `checker.py` parses `glue_dump.sexp` with `../../transport/structural.py` and checks dual-width `AbiLayout` self-consistency against `src/layout/shape.zig` and `src/layout/field_order.zig`, coinductive structural faithfulness against the source `Prog` under simultaneous substitution (`S1`), and Zig/C/Rust signature and container-alias faithfulness (`S2`).
4. `driver.py` runs `Probe.roc` through `../../transport/hooks.py` (`observe_structural`, `points="lir.final"`, `--opt=dev`) under both `--specialize=yes` (`A1`) and `--specialize=no` (`A2`), decodes both streams with `structural.load_stream`, computes exact 64-bit sizes/alignments from the LIR layout graph, and coinductively compares every boundary type against `glue_dump.sexp`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | entry point (`selftest`, `check`, `fuzz`, `gen`), sources `../../transport/env.sh` |
| `InspectGlue.roc` | minimal `platform glue` spec dumping `GlueInput` to `glue_dump.sexp` |
| `gen.py` | compositional typed-construct generator, simultaneous substitution, platform and `Probe.roc` emitters |
| `checker.py` | S-expr dump parser, layout oracle, `W1`/`W2`/`W3`/`S1`/`S2`/`A1`/`A2` checkers |
| `driver.py` | CLI driver, fixture runner with `known.txt` support, oracle unit tests, fuzzer |
| `RULES.md` | formal statement of `T1`, `W1`, `W2`, `W3`, `S1`, `S2`, `A1`, `A2` mapped to compiler code |
| `tests/*/case.py` | smoke and regression fixtures (with optional `known.txt` for open upstream bugs) |

## Rules and format

- `RULES.md`: the eight rules (`T1`, `W1`, `W2`, `W3`, `S1`, `S2`, `A1`, `A2`), each mapped to `design.md`, `src/glue/README.md`, and compiler sources.
- `InspectGlue.roc` emits a small self-contained S-expression `(glue-dump 1 ...)` parsed with `../../transport/structural.py`; `A1`/`A2` consume the self-describing `ROC_OBSERVE` `lir.final` schema stream directly.

## Limits

- `W3` (`RustGlue.roc`) is skipped with a note if `rustc` is not on `PATH`; 32-bit `W3` checks require `wasm32-unknown-unknown` to be installed in `rustc`'s sysroot (`rustup target add wasm32-unknown-unknown`).
- Does not link and execute a full native or wasm32 host binary against compiled Roc object files; `A1` and `A2` verify layout and ABI agreement white-box against `lir.final` rather than running host-to-Roc runtime value round-trips.
- Does not generate erased-callable (`Box(a -> b)`), declared-order `_` padding records, opaque (`::`) host-unreleasable types (`RocUnknown`), or 128-bit SIMD vectors yet (though `S1` checks fixed ABI metrics for SIMD vectors and padding fields when checking external platforms).
- `A1`/`A2` compare 64-bit layouts directly against the host-native `lir.final` observation; 32-bit layouts are checked by `S1` (against `shape.zig` equations) and by `W1`/`W2`/`W3` (`wasm32` Zig, C, and Rust compile assertions).
- Passing an external `.roc` platform file to `./run.sh check` runs `T1`, `W1`, `W2`, `W3`, `S1` (AbiLayout self-consistency), and `S2`, without `A1`/`A2` (which require a generated `Probe.roc`).

## Bugs found / tracked

Each open upstream bug reproduced by this model has a pinned fixture under `tests/`:

- [#13581](https://github.com/roc-lang/roc/issues/13581) (`tests/recursive-record-payload`, also triggered in `fuzz` seeds 0 and 6): `--specialize=no` (Boxy) boxes a nominal record payload inside a recursive tag union (`Branch(Rec)`), whereas `roc glue` and `--specialize=yes` (LSS) lay it out by value — caught by `A2`.
- [#13569](https://github.com/roc-lang/roc/issues/13569) (`tests/single-tag-container-alias`): `TypeNamePlan.collect_aliases_for_type_id` unwraps both `SinglePayload` and `RocList`/`RocBox` with the same alias base, emitting `pub const TypesWrapList = TypesItem;` and `pub const TypesWrapBox = TypesItem;` that collapse the container wrapper to its element type — caught by `S2`.
- [#13538](https://github.com/roc-lang/roc/issues/13538) (`tests/generic-swap`): covered by `T1` (strict timeout) and `S1` (true simultaneous substitution oracle).
- [#13653](https://github.com/roc-lang/roc/issues/13653) (`tests/large-tag-union`): covered by `W1`, `W2`, `S1`, `A1`, `A2` across the 256 -> 257 tag (`u8` -> `u16` discriminant) boundary.
