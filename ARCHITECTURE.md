# Architecture: Attaching `roc-models` to `roc-lang/roc`

This repository lives outside [`roc-lang/roc`](https://github.com/roc-lang/roc) so formal models, Lean proofs, Maude rewrite systems, Z3 validators, and random program generators can evolve rapidly without adding toolchains, CI weight, or format-maintenance burden to the compiler repository.

## Design goal: a non-leaky boundary

An attachment boundary between an out-of-tree verification repo and a fast-moving compiler fails if it leaks in any of three directions:

1. **Leaking consumer formats into the compiler.** Hardcoding per-model text formats inside `roc` forces compiler PRs whenever a model needs one more field and duplicates serialization code across stages.
2. **Leaking compiler storage internals into models.** Dumping raw arena offsets, `ExtraData` slabs, or worker-schedule ordering couples models to incidental compiler data layouts rather than IR semantics.
3. **Leaking the compiler-under-test into the verification oracle (circular TCB).** Compiling and running extraction adapters *through* the compiler under test (checker, lowering, ARC, dev backend) puts the subject inside the abstraction function $\alpha : \text{CompilerIR} \to \text{ModelIR}$.

## Separation inside `roc-models`: `transport/` vs `models/`

Every model is split cleanly across two layers:

```
roc-lang/roc binary
       │
       ▼   (process invocation + observation stream)
transport/
  env.sh / roc_env.py     Resolves ROC, ROC_REPO, FX_PLATFORM
  hooks.sh / hooks.py     All compiler observation hooks in one place
       │
       ▼   (raw observation artifact)
models/<name>/
  Parse / reader module   Abstraction function α into model-owned AST
  Core model + proofs     Lean 4 / Python / Z3 / Maude judgment (zero compiler coupling)
  Generator + tests/      Random typed-construct generators and regression fixtures
```

* **9 of the 14 models** are purely black-box CLI models and only touch `transport/env.sh` / `transport/roc_env.py` (plus optional verification toggles such as `ROC_VERIFY_BOXY_OBJECT_REUSE`).
* **5 models** (`arc`, `lir-passes`, `range-prove`, `rows-evidence`, `lifted-semantics`) consume white-box IR observations through `transport/hooks.sh` and `transport/hooks.py`.

## Current transport vs target transport

### Phase 1 (current): existing `dev_diagnostics` hooks

Today, `transport/hooks.*` wraps the compiler's existing Debug / `-Ddev-diagnostics` hooks:

| Transport helper | Current upstream hook | Consumed by |
|---|---|---|
| `observe_lir_final` | `ROC_LIR_DUMP=` + `ROC_VERIFY_ARC=1` | `arc` |
| `observe_lir_passes` | `ROC_LIR_PASS_DUMP=<file>` | `lir-passes` |
| `observe_lifted_ir` | `ROC_LIFTED_IR_EXPORT=<dir>` (+ optional `ROC_LAMBDA_SET_EXPORT=<dir>`) | `rows-evidence`, `lifted-semantics` |
| `observe_range_prove` | `ROC_RANGE_PROVE_DUMP=1` | `range-prove` |

### Phase 2 (target): self-describing structural observation stream

Rather than mirroring volatile internal IRs in Roc plugin platforms (as in [roc#13623](https://github.com/roc-lang/roc/pull/13623)), the target upstream interface for compiler-internal observation is a **single generic structural serializer + schema emitter** in Zig:

* **Observation points** attach to the compiler's existing `Observers` plumbing (gated on Debug / dev-diagnostics builds, zero cost in release builds), so observations run on real `roc build`, `roc test`, `wasm32`, CTFE, and Boxy unit compilations—not a separate host-only batch driver.
* **One bespoke self-describing line-oriented / S-expr text format** (no JSON) carries a header with compiler identity, schema hash, and structural type definitions for every emitted point.
* **Comptime reflection over normalized relational views** handles typed index enums, spans/slices, out-of-line `StmtRowId(T)` dereferencing, and interned strings automatically, so adding a field or variant to `LIR.CFStmt` or `Lifted.Expr` requires zero edits to the observation machinery and surfaces immediately in `roc-models` as an explicit schema diff.
* **Transient pass events** (`range.round`, `lir.pass_pair`, `lambda_sets.value_call`, `arc.inserted`) are small plain Zig structs emitted through the exact same serializer.

When Phase 2 lands upstream, migrating `roc-models` requires changing only `transport/hooks.*` and each white-box model's single parser module—leaving all model semantics, theorems, generators, and test suites untouched.
