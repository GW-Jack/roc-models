# FBIP uniqueness model: rules

Every rule below is evaluated by `analyze.py` over `lir.final` records emitted by
`ROC_OBSERVE="lir.final@..."` and strictly decoded by `../../transport/structural.py`.
Design sections refer to `design.md` in the `roc` checkout; compiler sites name the
functions or data structures enforcing the invariant.

There are two complementary analyses in `analyze.py`:

1. **Interprocedural symbolic refcount / ownership-unit simulator** (`Analyzer._run_sim`):
   executes from every root, exported, and unreached user procedure in `lir.final`,
   tracking per-cell refcount multiplicity, static vs fresh birth provenance, field takes
   (`take_kind`), and live semantic holders across call boundaries (`U-UNSOUND-UNIQUE-STAMP`,
   `U-SHARED-MUT`, `U-UNPROVEN-UNIQUE-SPEED`).
2. **Path-sensitive structural dismantle, unpack-RC, and borrow-call auditor**
   (`Analyzer._audit_proc_structure`, `Analyzer._audit_borrow_calls`,
   `Analyzer._audit_static_unique_stamps`): walks every procedure's control-flow graph to
   check dying aggregates, `Ok(record)` / `match` unpacks, and borrowed-parameter call
   sites (`U-NO-DISMANTLE`, `U-REDUNDANT-RC-UNPACK`, `U-BORROW-BLOCKS-MUT`,
   `U-SPURIOUS-INCREF`).

## Rules

| Rule | Severity | What it checks | design.md | Compiler site |
|---|---|---|---|---|
| `U-UNSOUND-UNIQUE-STAMP` | error (soundness) | At an `assign_low_level` where bit `i` of `extra.unique_args` is `1`, argument `i` must be a non-static cell with live multiplicity `count == 1`. Stamping `unique_args` on a static literal/datum (`static == True`) or shared cell (`count > 1`) would mutate shared or static memory in place without a runtime check. | Uniqueness Inference; Debug Borrow Certifier check (g) | `arc_solve.zig` `computeProcUniqueness`; `arc_certify.zig` `certifyUniqueArgs` |
| `U-SHARED-MUT` | error (lost runtime FBIP) | At a mutating op (`rc_effect.may_runtime_uniqueness_check_args` bit `i`, or `list_map_prepare_reuse`, `list_owned_unique`, `list_set_in_place_unsafe`, `list_map_write_unsafe`), if argument `i` is a non-static cell with live multiplicity `count > 1`, checks whether any other live holder has a future semantic use of that cell (propagating field-level precision through pure `ref.local`/`set_local` aliases). If no other holder semantically reads the cell again (dead-holder `incref`), or in `--linear` mode, the mutation is forced onto the runtime copy path despite linear ownership. | In-Place Mutation Interaction; Field Takes From Dying Aggregates | `arc.zig` emission; `arc_dismantle.zig`; `LowLevel.zig` `may_runtime_uniqueness_check_args` |
| `U-NO-DISMANTLE` | error (missed field take) | An owned aggregate (`struct_`, owned param, call result, or join param) is projected via `assign_ref` (`field`) with `take_kind == none`, a projected refcounted field is `incref`'d, that slot is never semantically read again through the aggregate, and the aggregate itself is `decref`'d on the same path with no escaping whole use. Distinguishes `after-mutate` (forces runtime copy) from `before-mutate` (wastes atomic RC traffic and destroys static `unique_args`). | Field Takes From Dying Aggregates | `arc_dismantle.zig`; `LIR.zig` `RefExtra.take_kind` |
| `U-REDUNDANT-RC-UNPACK` | error (redundant unpack RC) | A dying owned tag union (such as `Try(State, err)` / `Ok(record)` or a nominal tag union) is unpacked via `tag_payload_struct` or `tag_payload` with `take_kind == none`, its payload or payload field is `incref`'d without a subsequent read of that slot, and the tag union itself is `decref`'d on that branch. | Field Takes From Dying Aggregates (tag union payload views) | `arc_dismantle.zig` |
| `U-BORROW-BLOCKS-MUT` | error (ABI / variant selection) | A direct call passes a dying owned argument (no future semantic use in caller) to a callee parameter marked borrowed in `spec.rc_borrowed_params`, where the callee body `incref`s that parameter (or a projection of it) to feed a mutating op or mutating callee — blocking in-place reuse because ARC did not select/emit an owned mode-specialized variant. | Field Takes From Dying Aggregates (parameter-benefit mask & mandatory owned variants) | `arc_dismantle.zig` parameter-benefit mask; `arc.zig` variant admission |
| `U-SPURIOUS-INCREF` | warn (`error` with `--strict-rc`) | A non-projected local is `incref`'d and later `decref`'d on the same path without ever escaping or being consumed by an owned call, aggregate constructor, return, or mutating op. | RC Planning and Materialization; Borrow Inference | `arc_solve.zig`; `arc.zig` |
| `U-UNPROVEN-UNIQUE-SPEED` | info (reported with `--strict-speed-proofs`) | At `--opt=speed`, a uniqueness-checked op receives a non-static, provably born-unique cell with `count == 1`, yet `extra.unique_args` bit `i` is `0`. Always tracked in `STATS` (`unproven_speed=...`). | Uniqueness Inference (`TargetConfig.prove_uniqueness`) | `arc_solve.zig`; `LIR.zig` `LowLevelExtra.unique_args` |

## Scope attribution (`user` vs `builtin`)

Each finding carries a `scope`:
- Procedures whose `debug_name` begins with `Builtin.`, `dict_`, `hasher_`, `list_`, `str_`, `set_`, `num_`, or `boxy.inline_literal` are classified as `builtin`; all other procedures (including anonymous `expect` roots and `boxy.template`) are `user`.
- For `U-SHARED-MUT`, if **any** offending `incref` site in the cell's `cause_sites` occurred in a `user` procedure, the finding's scope is `user` even when the mutating low-level op executes inside `Builtin.List.append` or `Builtin.Dict.insert`.
- By default `analyze.py` reports `user`-scoped findings; pass `--include-builtins` to include findings attributed solely to stdlib/builtin helpers.

## Fixtures (`tests/`)

| Fixture | Kind | Expected | Pins |
|---|---|---|---|
| `tests/selftest.py` | offline synthetic `.obs` suite | 8/8 pass | Clean dismantle + `unique_args`, legitimate semantic sharing (0 FP), and synthetic negative tests for every `U-*` rule plus `gen.py` determinism |
| `tests/clean_linear.roc` | live 4-mode Roc fixture | clean in all 4 modes | Multi-field linear state (`List(U64)`, `List(Str)`, `U64`), nominal `Wrap`, higher-order `apply_state`, `List.append`, `List.set` |
| `tests/legit_shared.roc` | live 4-mode Roc fixture | clean in all 4 modes | Intentional semantic sharing (`keep_both` returning `(xs, List.append(xs, v))`) produces `mut_shared_sem=1`, 0 false positives |
| `tests/dismantle_across_join.roc` | live 4-mode Roc regression fixture | clean in `no/dev`, `no/speed`, `yes/speed`; catches `U-NO-DISMANTLE` + `U-SHARED-MUT` in `yes/dev` | Real compiler FBIP violation where LSS `--opt=dev` fails to dismantle an owned struct parameter across a `join` (`match List.set(...)`) |
