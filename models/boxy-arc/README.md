# `boxy-arc` model

A white-box ARC and ownership-soundness formal model covering **`.boxy` LIR** (`--specialize=no`, Roc's default lowering strategy, which `models/arc` skips as `UNSUPPORTED` under gap G7). It consumes `ROC_OBSERVE="lir.final@..."` S-expression streams via `../../transport/structural.py` and checks every lowered procedure—concrete and dynamic—using two independent judgments: an abstract ownership / liveness / refcount / `.boxy`-storage verifier (`checker.py:ProcCertifier`) and a symbolic refcounted heap machine (`checker.py:HeapMachine`) over root procedures. It includes a compositional typed Roc generator (`gen.py`) for fuzzing `.boxy` constructs end-to-end.

## Requirements

- Python 3.10 or later (standard library only; zero external dependencies).
- A Debug `roc` binary (`zig build roc` in a `roc` checkout) or one built with `-Ddev-diagnostics`. The model uses `../../transport/env.sh`, `../../transport/hooks.sh`, `../../transport/roc_env.py`, `../../transport/hooks.py`, and `../../transport/structural.py` to enable `ROC_OBSERVE="lir.final@..."`, `ROC_VERIFY_ARC=1`, and `ROC_VERIFY_BOXY_OBJECT_REUSE=1`.

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check path/to/program.roc
```

```bash
./run.sh check-obs path/to/final.obs
```

```bash
./run.sh fuzz 20 --seed 1
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). Output goes to `out/`.

## How it works

1. `driver.py` compiles each `.roc` input (or generated single-module / multi-module `Lib.roc` + `main.roc` program) with `--specialize=no --no-cache`, `ROC_VERIFY_ARC=1`, `ROC_VERIFY_BOXY_OBJECT_REUSE=1`, and `ROC_OBSERVE="lir.final@<obs>"` (under `--opt=dev` and/or `--opt=speed`).
2. `transport/structural.py` parses and strictly schema-validates the `.obs` stream into decoded `ProgramSnapshot` records containing full `CFStmt`, `DynOp`, `ErasedCallData`, `PackedErasedFnData`, `RefExtra`, per-statement `LowLevel.RcEffect`, `LayoutEntry`, `Local` (`dyn`, `product`), `StaticDataEntry`, and `LirProcSpec` metadata.
3. `checker.py` runs two independent verifiers on every `lir.final` record:
   - **Abstract Ownership & Structural Certifier (`ProcCertifier`)**: verifies erased-callable ABI contracts, dynamic descriptor/storage/`frame_alloc` discipline, `frame_callables` non-escape and RC-elision invariants, transparent erased-callable `reuse_source` provenance, `RefExtra` recursion-box take stamps and `residual_shell_absent_fields`, per-statement `RcEffect` masks, conditional initialization, outcome restitution, and path-sensitive ownership/liveness/refcount balance to fixpoint across joins and switches.
   - **Symbolic Refcounted Heap Machine (`HeapMachine`)**: executes parameterless root procedures end-to-end across concrete and `.boxy` dynamic ops (`dyn.*`, `assign_call_erased`, `assign_packed_erased_fn`, `store_struct`, `store_tag`, `erased_capture_take`, in-place reuse checks) checking for `USE-AFTER-FREE`, `DOUBLE-FREE`, `LEAK`, `SHARED-MUTATION`, `STALE-REUSE`, and `READ-ABSENT-FIELD`.
4. What a disagreement means:
   - A compiler crash / `ARC:` panic / `ROC_VERIFY_BOXY_OBJECT_REUSE` failure or failed self-checking `expect` is a compiler bug.
   - A `checker.py` finding on a compiler-accepted `lir.final` stream is either an ARC / `.boxy` / post-ARC pass (`frame_callables`, `tail_drive`, `immortal_locals`) bug or a model bug in `checker.py`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | executable entry point sourcing `../../transport/env.sh` and `../../transport/hooks.sh` |
| `checker.py` | independent abstract ownership / `.boxy` structural certifier and symbolic heap machine |
| `gen.py` | compositional typed Roc generator targeting `.boxy` generics, closures, rows, recursive nominals, ZSTs, `Try`/`?`, and multi-module splits |
| `driver.py` | CLI driver (`selftest`, `check`, `check-obs`, `fuzz`, `gen`) and synthetic negative rule tests |
| `tests/*.roc`, `tests/multi_mod/` | clean `.boxy` Roc fixtures (single-module and cross-module `Lib.roc`) |
| `tests/obs/` | schema-valid clean and mutated negative `.obs` fixtures pinning individual rules |
| `RULES.md` | complete rule table mapped to `design.md` and compiler sites |
| `FORMAT.md` | `lir.final` structural observation schema and post-ARC subtleties |

## Rules and format

- [RULES.md](RULES.md): the rules the model checks, each mapped to `design.md` and to the compiler code that enforces it, plus fixture coverage.
- [FORMAT.md](FORMAT.md): the `ROC_OBSERVE` `lir.final` format decoded by `transport/structural.py`, what it preserves beyond `models/arc`'s text dump, and what post-ARC passes change before observation.

## Limits

- **Post-certifier observation point**: `lir.final` is captured after `frame_callables`, `tail_drive`, `immortal_locals`, and `comptime_value_guards`. `checker.py` models `immortal_locals` (static literals and `table_entry` words are immortal, matching `REFCOUNT_STATIC_DATA = 0`) and `frame_callables` explicitly, and ignores `comptime_value_guards` crash arms marked with `CrashExtra.failed_value`.
- **Atomicity / host visibility**: `RcAtomicity` (`single_thread` vs `atomic`) and host-visibility confinement (`certifyRcAtomicity`) are not independently re-derived.
- **Born-uniqueness interprocedural seeds**: `ProcCertifier` validates `unique_args` against `may_runtime_uniqueness_check_args`, and `HeapMachine` enforces runtime uniqueness (`B-Heap-SharedMutation`) on every stamped op executed from a root, but `ProcCertifier` does not re-run `arc_solve.computeProcUniqueness` across arbitrary non-root parameter seeds.
- **Opaque runtime update/adapt plans**: in `HeapMachine`, `dyn.record_update` and `dyn.adapt` do not decode raw runtime `UpdatePlan`/`AdaptPlan` byte layouts (those live in `static_data` opaque bytes); `record_update` matches replaced fields structurally, while `ProcCertifier` checks the exact ownership contract (`base` consumed, replacement values moved into result).
- **Bounded exploration**: `ProcCertifier` caps per-procedure walk steps (`200_000`) and distinct states per join (`256`), and `HeapMachine` caps steps per path (`20_000`) and forked paths per root (`12`).
- **`gen.py` scope**: produces `expect`-based modules (single-module and `Lib.roc` cross-module); it does not generate platform/hosted effectful apps.

## Bugs found

No compiler bugs were surfaced in the initial 20-seed `.boxy` sweep (`seeds 1..20`, single- and multi-module, `--opt=dev` and `--opt=speed`); all 20 seeds and all 4 clean fixtures passed both compiler verification (`ROC_VERIFY_ARC=1`, `ROC_VERIFY_BOXY_OBJECT_REUSE=1`) and `boxy-arc`'s independent certifier and symbolic heap machine.
