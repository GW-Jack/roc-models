# The `ROC_OBSERVE` `lir.final` format

`boxy-arc` reads structured S-expression observation streams emitted by `src/lir/observe.zig` at observation point `"lir.final"` (in `src/lir/checked_pipeline.zig`, right after `comptime_value_guards`), decoded and strictly schema-validated by `../../transport/structural.py`.

## Wire format

A `.obs` stream contains deduplicated schema records followed by observation records:

```lisp
(roc-schema 1 (hash "<sha256>") (type "ProgramSnapshot" ...) ... (root (ref "ProgramSnapshot")))
(roc-obs 1 (point "lir.final") (meta (run N) (stage M)) (schema "<sha256>") (data ...))
```

Standalone frames `(roc-observe 1 (point "lir.final") ...)` are also supported by `structural.py`. Every node in `(data ...)` is type-checked against its reflected Zig schema before `checker.py` inspects it.

## `ProgramSnapshot` structure

Each `lir.final` record decodes to a `ProgramSnapshot` dict:

| Field | Contents |
|---|---|
| `label` | `"final"` |
| `procedures` | List of `ProcSnapshot`: `{id, debug_name, spec: LirProcSpec, stmts: [{id, stmt: CFStmt}]}` |
| `locals` | Complete local table: `{id, local: {layout_idx, dyn: ?DynLocal, product: ?ProductShape}}` |
| `layouts` | Complete layout table: `{id, tag, contains_refcounted, detail: LayoutDetail}` |
| `static_data` | Static data slot table: `{slot, layout_idx, kind: StaticDataKind}` |
| `root_procs` | Explicit list of entry/root `LirProcSpecId`s |
| `exported_procs` | Exported procedure IDs |
| `root_metadata` | Metadata for compile-time/test roots |

All out-of-line LIR storage indirections (`StmtRowId(T)` extras, `LocalSpan`, `U32Span`, `U64Span`, `CFSwitchBranchSpan`, `StrMatchStepSpan`, `StrMatchArmSpan`, `JoinPointSpan`, `StrLiteral`, `TailCallLink`) are resolved inline by `observe.zig:LirContext`.

## How `lir.final` closes `models/arc`'s text-dump gaps

Compared with `models/arc/FORMAT.md` (which reads `ROC_LIR_DUMP` text):

| `models/arc` gap | Status in `lir.final` (`boxy-arc`) |
|---|---|
| G1 (per-statement `RcEffect`) | **Closed**: every `assign_low_level` includes its exact resolved `rc_effect` row inline. |
| G2 (layout fields & `contains_refcounted`) | **Closed**: `layouts` exports every `LayoutEntry` with exact `contains_refcounted` and full `LayoutDetail` (`struct_` fields, `tag_union` variants + discriminant size, `box`, `list`, `box_of_zst`, `list_of_zst`, `dynamic`, `erased_callable`), plus `Local.product` (`ProductShape`) for dynamic products. |
| G3 (`unique` parameter seeds) | Still omitted from `LirProcSpec` (variant seeds are transient solver state); `HeapMachine` verifies runtime uniqueness on executed roots. |
| G4 (`cond & mask` in `decref_if_initialized` / `switch_initialized_payload`) | **Closed**: `JoinExtra` exports `maybe_uninitialized_params`, `maybe_uninitialized_conditions`, and `maybe_uninitialized_condition_masks`; `DecrefIfInitializedData` and `switch_initialized_payload` carry exact `cond` and `cond_mask`. |
| G5 (DAG sharing `<<already printed>>`) | **Closed**: `stmts` is an explicit `CFStmtId -> CFStmt` graph preserving shared tails without truncation. |
| G6 (string/float contents) | String literal bytes are preserved in `str_literal` and `StrMatchData`; floats are exact IEEE-754 bit patterns (`FloatBits`). |
| G7 (`.boxy` dynamic ops & erased callables) | **Closed**: all 22 `DynOp` variants, `DynLocal`, `ProductShape`, `ErasedCallData`, `PackedErasedFnData`, `RefExtra` (`take_kind`, `residual_shell_absent_fields`, `payload_boxable`, `releases_recursion_box`), `store_struct`, `store_tag`, `str_match`, `str_match_set`, and `LirProcSpec` (`erased_reuse_arg`, `erased_capture_arg`, `dyn_result`, `rc_outcomes`, `nonescaping_fn_params`, `tail_carry`) are exported verbatim. |
| G8 (program boundaries) | **Closed**: each lowered `Program.Result` is a distinct `(roc-obs ...)` record with explicit `root_procs`. |

## Post-ARC passes visible in `lir.final`

In `src/lir/checked_pipeline.zig`, `lir.final` is emitted **after** four passes that run after `arc_certify`:

1. **`frame_callables`** (`.boxy` only): marks non-escaping closures with `PackedErasedFnData.frame = true` or `DynOp.closure.frame = Some(frame_callable_local)`, drops RC ops on the callable itself, and inserts explicit `decref` of the capture on death edges. `checker.py` verifies all `frame_callables` invariants (`B-FrameFn-*`, `B-Dyn-FrameCallable`).
2. **`tail_drive`**: stamps `PendingDrive` on calls that may leave deferred erased calls pending.
3. **`immortal_locals`**: deletes no-op `incref`/`decref` on locals written solely by `static_data`, `bytes_literal`, `DynOp.table_entry`, and (at `--opt=speed`) `str_literal`. `checker.py` models those values as immortal (`REFCOUNT_STATIC_DATA = 0`).
4. **`comptime_value_guards`**: inserts `switch` guards whose failure arm is a `crash` with `CrashExtra.failed_value != None` (without releasing live locals). `checker.py` identifies these explicitly via `extra.failed_value` rather than reporting false-positive leaks.

## What remains opaque

- Runtime `.boxy` descriptor/plan/table payloads (`TypeDesc`, `UpdatePlan`, `AdaptPlan`, `TypeTable` words) are stored as `StaticDataKind.opaque_` bytes in `static_data`; `ProcCertifier` checks all ownership/storage contracts without needing raw descriptor bytes, while `HeapMachine` tracks dynamic values symbolically.
