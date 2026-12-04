# FBIP uniqueness model: observation format

This model consumes unified structural observation streams emitted by the compiler via
`ROC_OBSERVE="lir.final@<path.obs>"` (`src/base/structural_observe.zig` and
`src/lir/observe.zig`) and strictly decoded by `../../transport/structural.py`. No text
dump parsing or JSON is used.

## Observation point

- Point: `lir.final` (`ProgramSnapshot` emitted in `src/lir/checked_pipeline.zig` after
  ARC insertion, uniqueness stamping, immortal-local elision, and frame-callable solving).
- Transport:
  - `--specialize=yes` invocations run through `../../transport/hooks.py`
    (`hooks.observe_structural(..., points="lir.final", specialize=True)`).
  - `--specialize=no` invocations run through `../../transport/hooks.sh`
    (`roc_observe_structural ... lir.final ... --specialize=no`) so `--specialize=no` is
    always passed explicitly even at `--opt=speed` (where `roc`'s default is
    `--specialize=yes`).

## Decoded fields consumed by `analyze.py`

### `ProgramSnapshot`
- `label`: snapshot stage label (`"final"`).
- `procedures`: list of `ProcSnapshot` (`id`, `debug_name`, `spec`, `stmts`).
- `locals`: list of `LocalEntry` (`id`, `local.layout_idx`).
- `layouts`: list of `LayoutEntry` (`id`, `tag`, `contains_refcounted`, `detail`).
- `static_data`: list of `StaticDataEntry`.
- `root_procs`, `exported_procs`: procedure IDs used as symbolic simulation roots.

### `LirProcSpec` RC and uniqueness metadata
- `args`, `body`, `ret_layout`
- `rc_borrowed_params` (`u64` bitmask: bit `i` set iff parameter `i` is borrowed)
- `rc_ret_borrowed` (`bool`), `rc_ret_unique` (`bool`), `rc_ret_unique_fields` (`u64` bitmask)
- `rc_ret_conditions`, `rc_outcomes` (present in stream; available for extended checks)

### `CFStmt` fields consumed
- `assign_ref`: `target`, `op.{kind, source, index}`, `extra.take_kind` (`"none"` or `"take"`), `next`.
- `assign_low_level`: `target`, `op`, `args`, `rc_effect.{may_allocate, may_runtime_uniqueness_check_args, consume_args, result_aliases_consumed_args, retain_args, result_borrows_args, result_shares_args, result_unique}`, `extra.unique_args`, `next`.
- `assign_call`: `target`, `proc`, `args`, `next`.
- `assign_literal`, `assign_list`, `assign_struct`, `assign_tag`, `store_struct`, `store_tag`, `set_local`, `init_uninitialized`.
- `incref` (`value`, `count`, `next`), `decref`, `decref_if_initialized`, `free`.
- `dyn` (`copy`, `record`, `tag`, `field_addr`, `tag_payload_addr`, `tag_discriminant`, `table_entry`, `frame_alloc`, etc.) for `.boxy` dynamic values under `--specialize=no`.
- Control flow: `join`, `jump`, `switch_stmt`, `switch_initialized_payload`, `str_match`, `str_match_set`, `ret`, `crash`, `expect_err`, `runtime_error`, `comptime_exhaustiveness_failed`.

## What the observation drops or does not distinguish

- `lir.final` records post-ARC LIR per compilation unit; bodies of `external` linked
  procedures are absent, so calls to them are summarized using their published
  `rc_borrowed_params`, `rc_ret_unique`, and `rc_ret_unique_fields`.
- Under `--specialize=no`, polymorphic `.boxy` procedures operate on `dynamic`-layout
  locals whose concrete element layout is supplied via runtime descriptor tables rather
  than static `LayoutEntry` structs; `analyze.py` models these conservatively with
  `DynVal` cells and lazily materializes projected fields/payloads.
- Path exploration is bounded (`MAX_CALL_DEPTH`, `MAX_JOIN_VISITS`, `MAX_PATHS_PER_ROOT`)
  for deterministic termination on loops and large branch trees.
- Runtime allocation counts are not measured directly by the binary; the model decides
  uniqueness preservation strictly from the white-box `lir.final` ownership schedule and
  ARC metadata.
