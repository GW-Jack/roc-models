# `boxy-arc` model: rules

Every finding emitted by `checker.py` carries a rule identifier in brackets (`[B-...]`). Design sections refer to `design.md` in the `roc` repository; compiler sites name the function or type in `src/lir/`, `src/base/`, or `src/boxy_runtime/`.

There are two independent judgments over every `lir.final` `ProgramSnapshot`:

1. **Abstract Ownership & Structural Certifier (`checker.py:ProcCertifier`)**: checks every non-static-initializer procedure (including polymorphic `.boxy` workers and `erased_record` lambdas) across all control-flow paths.
2. **Symbolic Refcounted Heap Machine (`checker.py:HeapMachine`)**: executes parameterless root procedures on a symbolic refcounted heap across concrete and `.boxy` dynamic ops.

## ABI & Structural Metadata (`B-ABI-*`)

| Rule | What it checks | `design.md` | Compiler site |
|---|---|---|---|
| `B-ABI-ReusePos` | Non-null `erased_reuse_arg` must name the procedure's final argument. | Destination-Passing Results and Allocation Reuse | `arc_certify.zig` `certifyProcAbiMetadata` |
| `B-ABI-ReuseLayout` | `erased_reuse_arg` must have `erased_callable` layout. | Destination-Passing Results and Allocation Reuse | `arc_certify.zig` `certifyProcAbiMetadata` |
| `B-ABI-ErasedRecord` | Non-external `erased_record` proc must carry `erased_capture_arg` at `args[-2]`, `erased_reuse_arg` at `args[-1]`, at most 1 explicit arg, and no `erased_call_args` plan. | Function Values / `.boxy` workers | `arc_certify.zig` `certifyProcAbiMetadata`; `LIR.zig` `ProcAbi.erased_record` |
| `B-ABI-ErasedCallable` | `erased_callable` proc must have at least 2 args, `erased_reuse_arg`, and `erased_call_args`. | Function Values | `arc_certify.zig` `certifyProcAbiMetadata` |
| `B-ABI-CaptureLayout` | `erased_capture_arg` (and `erased_callable` capture arg `args[-2]`) must have `opaque_ptr` layout. | Function Values | `arc_certify.zig` `certifyProcAbiMetadata` |
| `B-ABI-RocPlan` | Ordinary `roc` ABI proc must not carry `erased_call_args`. | Function Values | `arc_certify.zig` `certifyProcAbiMetadata` |
| `B-Local-Missing` | Every local referenced by a proc or statement must exist in the snapshot's local table. | Statement-only LIR | `LirStore.zig` |

## Dynamic Descriptor, Storage & Frame-Call Discipline (`B-Dyn-*`)

| Rule | What it checks | `design.md` | Compiler site |
|---|---|---|---|
| `B-Dyn-Meta` | A local has `dyn` metadata iff its layout tag is `dynamic`. | Dynamic Values In LIR | `LIR.zig` `Local.dyn` |
| `B-Dyn-Desc` | Every `DynLocal.desc` must name a declared `opaque_ptr` local. | Type Descriptors | `LIR.zig` `DynLocal` |
| `B-Dyn-Result` | `LirProcSpec.dyn_result` requires a `dynamic` `ret_layout` and `storage == "result"`. | Dynamic Values In LIR | `LIR.zig` `LirProcSpec.dyn_result` |
| `B-Dyn-Storage` | `param` dynamic locals must be in `proc.args`; `result` dynamic locals must equal `proc.dyn_result`. | Dynamic Values In LIR | `LIR.zig` `DynStorage` |
| `B-Dyn-Target` | `dyn.frame_alloc` must have `target == None`; every other `DynOp` must have `target != None`. | Dynamic Values In LIR | `arc_certify.zig` `applyDyn` |
| `B-Dyn-FrameAlloc` | At most one `dyn.frame_alloc` may execute on any path. | Dynamic Values In LIR | `LIR.zig` `DynOp.frame_alloc` |
| `B-Dyn-DescOrder` | Every `frame` and `frame_callable` dynamic local's `desc` must be defined before `dyn.frame_alloc`. | Dynamic Values In LIR | `LIR.zig` `DynStorage.frame` |
| `B-Dyn-FrameOrder` | No `frame` or `frame_callable` dynamic local may be read or written before `dyn.frame_alloc`. | Dynamic Values In LIR | `LIR.zig` `DynOp.frame_alloc` |
| `B-Dyn-ViewDef` | A `view` dynamic local may only be defined by view-producing ops (`view`, `field_addr`, `list_item_addr`, `box_payload_addr`, `tag_payload_addr`). | Dynamic Values In LIR | `LIR.zig` `DynStorage.view` |
| `B-Dyn-FrameCallable` | `frame_callable` dynamic locals are written only as `DynOp.closure.frame`, with a `frame` dynamic `capture` sharing the same `desc`. | Frame Callables | `frame_callables.zig` `verifyFrames` |
| `B-Dyn-SelfCopy` | `dyn.copy` must not copy a local into itself (`target != src`). | Dynamic Values In LIR | `arc_certify.zig` `applyDyn` |
| `B-Dyn-RcHelper` | `incref`/`decref` on a `dynamic` local must name a `dynamic` RC helper layout, and vice versa. | Ownership under Dynamic Values In LIR | `arc_certify.zig` `checkDynamicRcHelper` |
| `B-Dyn-Free` | `free` must never target a `dynamic` local. | Ownership under Dynamic Values In LIR | `arc_certify.zig` `runSegment` (`.free`) |
| `B-Dyn-FrameCall` | Non-ordinary `CallExtra.frame_call` (`forward`, `transfer`, `relocate`) must match caller/callee `tail_carry` ABI and only forward `param` dynamic locals. | Tail Return Continuations | `arc_certify.zig` `checkFrameCall` |

## Field Takes, Recursion Boxes & Residual Shells (`B-Take-*`, `B-Shell-*`)

| Rule | What it checks | `design.md` | Compiler site |
|---|---|---|---|
| `B-Take-BoxStamp` | On `assign_ref.field` / `tag_payload_struct`, `RefExtra.releases_recursion_box` must equal `(boxable and take_kind == "take")` (using `ProductShape.boxable` or `RefExtra.payload_boxable`). | Recursive values; Field Takes From Dying Aggregates | `arc_certify.zig` `requireBoxReleaseStamp` |
| `B-Take-BoxView` | A take with `releases_recursion_box == True` must not bind a `view` dynamic target (the box does not outlive the take). | Recursive values | `arc_certify.zig` `requireBoxReleaseStamp` |
| `B-Take-ReadAfterTake` | Reading an RC field/slot through a container (or view chain) after every held unit of the container gave that slot away via `take` is forbidden unless listed in `residual_shell_absent_fields`. | Field Takes From Dying Aggregates | `arc_certify.zig` `requireFieldUntaken` |
| `B-Shell-Meta` | `residual_shell_absent_fields` is valid only on `local` / `field` `assign_ref` of RC `struct_` or `tag_union` layouts, without duplicates, naming only required RC slots. | Field Takes From Dying Aggregates | `arc_certify.zig` `validateResidualShellFields` |
| `B-Shell-Missing` | Aliasing a dead struct representation must list every required RC slot in `residual_shell_absent_fields`. | Field Takes From Dying Aggregates | `arc_certify.zig` `validateResidualShellFields` |
| `B-Shell-DiscOnly` | A tag-union view whose `residual_shell_absent_fields` covers slot 0 is discriminant-only and rejects any payload read. | Field Takes From Dying Aggregates | `arc_certify.zig` `bindPayloadReadWithShell` |
| `B-Shell-TakeFull` | A full residual shell read must have `take_kind == "none"`. | Field Takes From Dying Aggregates | `arc_certify.zig` `bindPayloadReadWithShell` |

## Erased-Callable Ownership & Frame Callables (`B-Erased-*`, `B-FrameFn-*`)

| Rule | What it checks | `design.md` | Compiler site |
|---|---|---|---|
| `B-Erased-ReuseSource` | Every `assign_call_erased` / `dyn.call_erased` `reuse_source` must match the unique transparent pointer-preserving owner root of `closure`. | Destination-Passing Results and Allocation Reuse | `erased_owner.zig`, `erased_owner_edge.zig`, `arc_certify.zig` `certifyErasedCallOwnerUses` |
| `B-Erased-CapTake` | `erased_capture_take` requires an erased worker ABI, exact `(erased_capture_arg, erased_reuse_arg)` args, RC target, and must be the sole read of `erased_capture_arg` in the proc. | Destination-Passing Results and Allocation Reuse | `arc_certify.zig` `applyLowLevel`, `collectProcLocals` |
| `B-FrameFn-Reuse` | A frame packing (`assign_packed_erased_fn.frame == True` or `dyn.closure.frame != None`) must not carry a `reuse` allocation. | Frame Callables | `frame_callables.zig` `verifyFrames` |
| `B-FrameFn-Rc` | A frame callable (and its aliases) must never be `incref`'d, `decref`'d, or `free`'d. | Frame Callables | `frame_callables.zig` `verifyFrames` |
| `B-FrameFn-Call` | A frame callable must never be invoked via a `deferred` call or transferred via `reuse_closure`. | Frame Callables | `frame_callables.zig` `verifyFrames` |
| `B-FrameFn-Escape` | A frame callable must never escape via `ret`, aggregate/closure construction, `set_local`, low-level ops, erased call args, frame-replacing calls, or direct callee params without `nonescaping_fn_params` set. | Frame Callables | `frame_callables.zig` `verifyFrames` |

## Abstract Ownership, Liveness, Conditionals, Outcomes & Joins (`B-Own-*`, `B-Cond-*`, `B-Outcome-*`, `B-Join-*`)

| Rule | What it checks | `design.md` | Compiler site |
|---|---|---|---|
| `B-Own-Unbound` | Every read of an RC local must find it bound on the path. | Debug Borrow Certifier (a) | `arc_certify.zig` `requireLive` |
| `B-Own-UseAfterDead` | Every RC use (except closed-list `representationArgs` and inline aggregate discriminant/scalar reads) must find its value live (positive unspent balance, immortal, live holder, or all lenders live). | Debug Borrow Certifier (a) | `arc_certify.zig` `requireLive`, `valueIsLive` |
| `B-Own-DoubleFree` | `decref`/`free` on an unbound or zero-balance non-borrowed value is rejected. | Debug Borrow Certifier (b) | `arc_certify.zig` `applyRelease` |
| `B-Own-ReleaseBorrowed` | `decref`/`free` on a borrowed value (without an owned unit or claimable container unit) is rejected. | Debug Borrow Certifier (b) | `arc_certify.zig` `applyRelease` |
| `B-Own-ReleaseDismantled` | Whole release of a partially dismantled container with no intact surplus unit is rejected. | Field Takes From Dying Aggregates | `arc_certify.zig` `applyRelease` |
| `B-Own-ReleaseNonRc` / `B-Own-IncrefNonRc` | RC statements must target refcounted locals. | RC Planning and Materialization | `arc_certify.zig` `runSegment` |
| `B-Own-FreeImmortal` | `free` must never target static/immortal data. | Compile-Time Evaluation And Static Storage | `immortal_locals.zig` |
| `B-Own-ConsumeUnowned` / `B-Own-ConsumeDismantled` / `B-Own-MoveDismantled` | Consuming positions (owned call args, `reuse_closure`, `consume_args`, `ret`, `crash`, aggregate moves) require an owned or claimable intact unit. | Debug Borrow Certifier (e) | `arc_certify.zig` `consumeUnit`, `consumeIntoHolder` |
| `B-Own-Leak` / `B-Own-LeakDismantled` / `B-Own-OverConsumed` | At every non-guard terminal (`ret`, `crash`, `expect_err`, `runtime_error`, `comptime_exhaustiveness_failed`), every non-immortal value must have settled balance 0 (or exact complete dismantle claims). | Debug Borrow Certifier (c) | `arc_certify.zig` `checkLeaks` |
| `B-Own-DeadLender` | `box_unbox` and `erased_capture_load` must not survive into final LIR. | Constraints Per Statement Form | `arc_certify.zig` `applyLowLevel`; `LowLevel.zig` `deadLenderArg` |
| `B-Own-MaskBounds` | Every arg bitmask in a statement's `LowLevel.RcEffect` must stay within `len(args)`. | Constraints Per Statement Form | `arc_certify.zig` `applyLowLevel` |
| `B-Own-UniqueMask` | Every bit in `LowLevelExtra.unique_args` must be set in `RcEffect.may_runtime_uniqueness_check_args`. | Uniqueness Inference | `arc_certify.zig` `certifyUniqueArgs` |
| `B-Cond-DoubleRelease` / `B-Cond-UseAfterRelease` / `B-Cond-Mismatch` | Conditional ownership via `decref_if_initialized` and `switch_initialized_payload` enforces matching `(cond, cond_mask)` and forbids double release or read after conditional release. | RC Planning and Materialization | `arc_certify.zig` `runSegment` |
| `B-Outcome-Restitute` | Procedures publishing `rc_outcomes` must hold owned units for restituted parameters on the corresponding return discriminants; callers replay restitution receipts on the refining switch arm. | Outcome-Conditioned Argument Restitution | `arc_certify.zig` `applyOutcomeRestitution`, `restoreCallOutcome` |
| `B-Join-Undef` / `B-Join-Redef` / `B-Join-Leak` / `B-Join-Growth` | Jumps must target defined joins with balanced dropped values and bounded per-iteration balances (Dickson growth check). | Debug Borrow Certifier (d) | `arc_certify.zig` `processJump`, `absorbJoinSummary` |

## Symbolic Heap Machine (`B-Heap-*`)

| Rule | What it checks | `design.md` | Compiler site |
|---|---|---|---|
| `B-Heap-UseAfterFree` | Reading or retaining a freed heap cell (`rc == -1`). | Releasing The Last Reference | runtime RC ops |
| `B-Heap-DoubleFree` | Releasing a freed heap cell (`rc == -1`). | Releasing The Last Reference | runtime RC ops |
| `B-Heap-Leak` | Live heap cell (`rc > 0`) unreachable from a root procedure's return value. | Releasing The Last Reference | runtime RC ops |
| `B-Heap-SharedMutation` | `unique_args`-stamped or unchecked in-place op (`list_set_in_place_unsafe`, `list_map_write_unsafe`) on a cell with `rc != 1`. | Uniqueness Inference; In-Place List Transforms | `LowLevel.zig` `RcEffect` |
| `B-Heap-StaleReuse` | Touching an old cell address (`rc == -2`) after an in-place reuse moved the allocation. | In-Place Mutation Interaction | `LowLevel.zig` `result_aliases_consumed_args` |
| `B-Heap-ReadAbsentField` | Reading a struct/dynamic-record field marked absent in `residual_shell_absent_fields`. | Field Takes From Dying Aggregates | `LIR.zig` `RefExtra.residual_shell_absent_fields` |

## Fixtures (`tests/`)

### Clean `.roc` fixtures (compiled at `--specialize=no`, both `--opt=dev` and `--opt=speed`)

| File | Exercises |
|---|---|
| `tests/smoke_boxy.roc` | Polymorphic `apply`, open-record `update_name` (`dyn.record_update`), `Try`/`?` chain (`first_two`), `Box({})` (`box_of_zst`), `List({})` (`list_of_zst`), closures |
| `tests/recursive_take.roc` | Recursive nominal `Tree`, nested destructuring, `map_pair` field takes with `releases_recursion_box`, tag payload takes, residual shells |
| `tests/closures_reuse.roc` | Closure factory (`make_tagger`), capture takes, shared vs reuse-transferring erased calls, `compose` deferred tail erased calls |
| `tests/multi_mod/Lib.roc` + `main.roc` | Cross-module `.boxy` emission units, `Box(Str)` + `Box({})` through generic `poly_map_box`, cross-module recursive nominal and open-record update |

### Schema-valid `.obs` fixtures (`tests/obs/`)

| File | Expected | Pins |
|---|---|---|
| `clean_boxy.obs` | clean | Baseline `.boxy` stream (`pair`, `apply`, `boxy.lambda`, `dyn.frame_alloc`, `dyn.record`, `dyn.call_erased`) |
| `neg_leak.obs` | `B-Own-Leak`, `B-Heap-Leak` | Dropped `decref` of heap string |
| `neg_double_free.obs` | `B-Own-DoubleFree`, `B-Heap-DoubleFree` | Duplicate `decref` of heap string |
| `neg_use_after_decref.obs` | `B-Own-UseAfterDead`, `B-Heap-UseAfterFree` | `decref` hoisted before `str_is_eq` read |
| `neg_erased_reuse_source.obs` | `B-Erased-ReuseSource` | `dyn.call_erased.reuse_source` pointing to wrong local |
| `neg_dyn_free.obs` | `B-Dyn-Free` | `free` targeting a `dynamic` local |
| `neg_frame_alloc_order.obs` | `B-Dyn-DescOrder` | `dyn.frame_alloc` placed before descriptor `table_entry` |
| `neg_abi_reuse_pos.obs` | `B-ABI-ReusePos` | `erased_reuse_arg` not naming the final argument |
| `neg_box_stamp.obs` | `B-Take-BoxStamp` | Boxable field take missing `releases_recursion_box=true` |
| `neg_box_take_view.obs` | `B-Take-BoxView` | Recursion-box releasing take targeting a `view` dynamic local |
| `neg_read_after_take.obs` | `B-Take-ReadAfterTake`, `B-Heap-UseAfterFree` | Reading a field slot after a prior `take` consumed it |

Plus 12 in-memory synthetic tests in `driver.py:run_synthetic_negative_tests` pinning `B-Own-ReleaseBorrowed`, `B-Dyn-RcHelper`, `B-Dyn-SelfCopy`, `B-FrameFn-Rc`, `B-FrameFn-Escape`, `B-Own-DeadLender`, `B-Own-MaskBounds`, `B-Own-UniqueMask`, `B-Shell-Missing`, `B-Cond-DoubleRelease`, `B-Join-Growth`, `B-Heap-SharedMutation`, `B-Heap-StaleReuse`, and `B-Heap-ReadAbsentField`.
