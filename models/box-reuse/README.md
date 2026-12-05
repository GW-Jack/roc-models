# `box-reuse`

White-box + black-box formal model of `src/lir/box_reuse.zig` (in-place `Box` allocation reuse via `box_prepare_update` / `ptr_cast` / `ptr_load` / `ptr_store`, join-routed box hoisting `rewriteJoinedBoxAt` / `rewriteJoinBoxAt`, and erased-callable pack reuse `rewritePackedErasedAt`).

## What it checks

See [RULES.md](RULES.md) for the exact specification of **B1–B5**:

- **B1 (`audit.py`)**: Decodes `ROC_OBSERVE=lir.checkpoint,lir.final` via `../../transport/structural.py` on `speed-boxy` and `speed`, comparing pre-`box_reuse` vs `after_box_reuse` and `lir.final` to check `B1-BOX-READS` (including `#13516`), `B1-BOX-LAYOUT`, `B1-PACK-PRECOND`, and `B1-FINAL-PTR`.
- **B2 (`driver.py`)**: Compiles every program with `ROC_VERIFY_ARC=1` across 9 native + wasm32 configs (`dev`, `dev-spec`, `speed-boxy`, `speed`, `size-boxy`, `size`, `wasm-dev`, `wasm-speed-boxy`, `wasm-speed`) and verifies trap-free execution.
- **B3 (`ref_eval.py`)**: Compares every config's output byte-for-byte against an exact pure-Python reference evaluator over a compositional typed AST covering all 15 payload shapes (`U64`, `I128`, `Dec`, `F64`, `U8x16`, `Str` SSO/heap/slice, `Box({})`, non-RC structs/tags, RC aggregates, nested `Box(Str)` / `Box(Box(U64))`, recursive `Node`), unique vs shared (`rc >= 2`) boxes, overwrites, polymorphic `Box(a)`, loops, and positive/negative erased-callable repacking.
- **B4 (`platform/host.zig` + `run_wasm.mjs`)**: Compiles a self-contained freestanding wasm32 host on demand into `out/host_cache/host.wasm` and verifies exact `wasm_alloc_count == wasm_dealloc_count` in Node on every wasm32 config.
- **B5**: Tracks exact observed `box_prepare_update` and `erased_pack_reuse` counts and verifies both fire during `selftest`.

## Usage

```bash
# Run self-contained selftest (fixtures + 2-seed fuzz + B5 rewrite check)
ROC=/path/to/roc ./run.sh selftest

# Fuzz 20 compositional random programs starting at seed 1
ROC=/path/to/roc ./run.sh fuzz 20 --seed 1

# Also include #13516 aliased-box join shapes while fuzzing
ROC=/path/to/roc ./run.sh fuzz 20 --seed 1 --include-known-alias

# Run without wasm32 (native-only) or on specific configs
ROC=/path/to/roc ./run.sh fuzz 20 --seed 1 --no-wasm
ROC=/path/to/roc ./run.sh check tests/01_direct_and_shared --configs speed-boxy,speed,wasm-speed

# Print generated Helper.roc, app.roc, and ref_eval output for a seed
./run.sh gen 1 --target native

# Regenerate and automatically reduce a failing seed into out/fuzz/<seed>/min/
ROC=/path/to/roc ./run.sh reduce 7
```

Passing fuzz seed directories, binaries, and `.obs` streams are cleaned up automatically unless `--keep` is passed.

## Layout

- `ref_eval.py` — Typed AST and pure-Python reference evaluator.
- `gen.py` — Compositional typed random generator, dual-target native/wasm32 emitter, and AST reducer.
- `audit.py` — White-box `ROC_OBSERVE` auditor (`B1`, `B5`).
- `driver.py` — Multi-config runner, wasm32 host builder, property judge, and automatic reducer.
- `run.sh` — CLI entry point sourcing `../../transport/env.sh`.
- `platform/` & `run_wasm.mjs` — Self-contained wasm32 freestanding host and Node runner.
- `tests/` — Dual-target selftest fixtures.
