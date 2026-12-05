# Rules

Each rule is checked by `box-reuse` on every 2-module Roc program (`Helper.roc` + `app.roc`, sharing the exact same `compute : U64 -> Str` logic across native and wasm32), mapped to `design.md` and `src/lir/box_reuse.zig` in the `roc` repository.

Every program is compiled with `ROC_VERIFY_ARC=1` across nine configurations by default:

- Native configs:
  - `dev`: `roc build --opt=dev --specialize=no --no-cache`
  - `dev-spec`: `roc build --opt=dev --specialize=yes --no-cache`
  - `speed-boxy`: `roc build --opt=speed --specialize=no --no-cache` (+ `ROC_OBSERVE=lir.checkpoint,lir.final`)
  - `speed`: `roc build --opt=speed --specialize=yes --no-cache` (+ `ROC_OBSERVE=lir.checkpoint,lir.final`)
  - `size-boxy`: `roc build --opt=size --specialize=no --no-cache`
  - `size`: `roc build --opt=size --specialize=yes --no-cache`
- WebAssembly 32-bit configs (linked against the self-contained `platform/host.zig` compiled to `<OUT>/host_cache/host.wasm`):
  - `wasm-dev`: `roc build --target=wasm32 --opt=dev --specialize=no --no-cache`
  - `wasm-speed-boxy`: `roc build --target=wasm32 --opt=speed --specialize=no --no-cache`
  - `wasm-speed`: `roc build --target=wasm32 --opt=speed --specialize=yes --no-cache`

## B1: White-box `ROC_OBSERVE` soundness auditing (`audit.py`)

On `speed-boxy` and `speed`, `ROC_OBSERVE=lir.checkpoint,lir.final` streams are strictly decoded via `../../transport/structural.py`. For every pipeline execution containing an `after_box_reuse` checkpoint, `audit.py` pairs `after_box_reuse` with its immediately preceding checkpoint (`after_range`, `after_loop_append`, or `after_scalarize_prune`) and checks four invariants:

### B1-BOX-READS
Whenever `box_reuse` rewrites `box_unbox(boxed)` to `result_box = box_prepare_update(boxed)`:
- `boxed != result_box`,
- `reads(boxed) == 1` on the pre-`box_reuse` reachable CFG,
- `reads(result_box) == 1` on the pre-`box_reuse` reachable CFG.

Because `box_prepare_update` consumes `boxed` and hoists the definition of `result_box` to the unbox site, any extra consumer of `boxed` or `result_box` is unsound. This rule directly detects `roc-lang/roc#13516` (`rewriteJoinedBoxAt` / `rewriteJoinBoxAt` omitting the read-count check) at the LIR level.

- `src/lir/box_reuse.zig` (`rewriteDirectBoxAt`, `rewriteJoinedBoxAt`, `rewriteJoinBoxAt`).
- `design.md` "Destination-Passing Results and Allocation Reuse", "Ownership".

### B1-BOX-LAYOUT
For every `box_prepare_update` rewrite:
- `layout(boxed) == layout(result_box) == proc.ret_layout`,
- `layout(boxed).tag == .box`,
- `!payloadNeedsOwnedUnbox(payload_layout)` (refcounted `list`, `struct_`, `tag_union`, `closure`, and `erased_callable` payloads must not be rewritten),
- the pre-rewrite `box_unbox` target and `box_box` operand layouts both equal `payload_layout`.

- `src/lir/box_reuse.zig` (`prepareLayouts`, `payloadNeedsOwnedUnbox`).

### B1-PACK-PRECOND
For every `assign_packed_erased_fn` whose `reuse` field is set from `none` to `old_target` by `box_reuse.rewritePackedErasedAt`:
- `old_target != new_target` and `new_capture != old_target`,
- `reads(old_target) == 0` on pre-`box_reuse` LIR,
- every local along the return alias chain from `new_target` to `ret` has `reads == 1`,
- `layout(old_target) == layout(new_target) == proc.ret_layout` with tag `.erased_callable`,
- old and new capture payloads have identical `(size, align)`.

Additionally, every `assign_packed_erased_fn` with `reuse != none` (including lowerer-emitted reuse from `solved_lir_lower` and `boxy/body.zig`) must satisfy `reuse != target`, `capture != reuse`, and `.erased_callable` layout tags on both `target` and `reuse`.

- `src/lir/box_reuse.zig` (`rewritePackedErasedAt`, `samePackedErasedPayloadShape`).
- `src/postcheck/solved_lir_lower.zig`, `src/postcheck/boxy/body.zig`.

### B1-FINAL-PTR
In every `lir.final` snapshot (post-ARC):
- every `result = box_prepare_update(boxed)` is paired along forward CFG paths with `ptr = ptr_cast(result)`, `ptr_load(ptr)`, and `ptr_store(ptr, payload)` before `ret`,
- no returning path exits without writing the box payload via `ptr_store` (never returns an uninitialized box slot),
- `boxed` is never `decref`'d or `free`'d after `box_prepare_update(boxed)` without a balancing `incref`.

- `src/lir/arc.zig`, `src/lir/arc_certify.zig`.

## B2: Clean `ROC_VERIFY_ARC=1` build and trap-free execution

Every build runs with `ROC_VERIFY_ARC=1` and must exit 0 without compiler panic, ARC certification failure, linker error, native crash, WebAssembly trap, or `roc_panic` / `roc_crashed`.

## B3: Exact pure-Python reference parity (`ref_eval.py`)

Every configuration's UTF-8 output must match `ref_eval.eval_program(prog, seed_val=0)` (or `expected.txt` for static fixtures) byte-for-byte. This proves:
- shared boxes (`rc >= 2`) are never mutated in place,
- unique boxes (`rc == 1`) preserve exact semantics across direct, overwrite, join-routed, polymorphic, loop, and recursive `Node` updates,
- all 15 payload shapes (`U64`, `I128`, `Dec`, `F64`, `U8x16`, `Str` SSO/heap/slice, `Zst`, `PairNR`, `TagNR`, `List(Str)`, `RecRC`, `TagRC`, `Box(Str)`, `Box(U64)`, recursive `Node`) and all erased-callable repack shapes produce exact results.

## B4: Exact wasm32 ARC memory balance (`allocs == deallocs`)

On every wasm32 configuration (`wasm-dev`, `wasm-speed-boxy`, `wasm-speed`), executing `wasm_main()` in Node (`run_wasm.mjs`), reading the returned `Str`, and calling `wasm_free_result()` must report `wasm_alloc_count() == wasm_dealloc_count()` with zero refcount underflows.

## B5: Non-vacuous rewrite activity accounting

`audit.py` records exact counts of observed `box_prepare_update` rewrites (direct and joined) and `erased_pack_reuse` instances (`after_box_reuse` and `lir.final`). `selftest` asserts both `box_prepare_update > 0` and `erased_pack_reuse > 0` so coverage cannot silently regress to zero.
