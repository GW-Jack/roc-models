# roc-models

Executable formal models and differential oracles for the [Roc](https://github.com/roc-lang/roc) compiler.

Each model states one judgment about one stage of compilation—for example, "this match is exhaustive", "every refcount operation in this LIR is balanced", or "every `range_prove` check removal is sound"—and checks a `roc` compiler binary against that judgment on real compilations or randomly composed typed programs.

Compiler invocation and observation hooks are isolated in [`transport/`](transport/) so models stay decoupled from how the compiler emits IR observations. See [`ARCHITECTURE.md`](ARCHITECTURE.md) for the attachment strategy and the planned transition to a self-describing structural observation stream.

## Quick start

Point `ROC` at a Debug (or `-Ddev-diagnostics`) build of `roc`, or place this repository next to a `roc` checkout (`../roc/zig-out/bin/roc` is detected automatically):

```bash
export ROC=/path/to/roc/zig-out/bin/roc
export ROC_REPO=/path/to/roc   # optional: used by corpus runs, range-prove FX_PLATFORM, and arc optable regen
```

Run a single model's self-test:

```bash
./models/exhaustive/run.sh selftest
```

Or run every model's self-test:

```bash
./run-all.sh selftest
./run-all.sh selftest arc exhaustive infer
```

Every model also supports `check` and `fuzz` from its own directory:

```bash
./models/arc/run.sh check path/to/program.roc
./models/infer/run.sh fuzz 200
```

All run output goes into each model's gitignored `out/` directory.

## The models

### Black-box CLI models (no IR hooks required)

| Model | Stage it checks | How | Toolchain | Extra toggles |
|---|---|---|---|---|
| [backend-diff](models/backend-diff/) | Backends on multi-module programs | Generator, differential across interpreter, dev, speed, and wasm32 against a reference evaluator | Python, Node | none |
| [boxy-ctfe](models/boxy-ctfe/) | Boxy compile-time evaluation | Generator, compile-time vs runtime values across paths | Python | `ROC_VERIFY_BOXY_OBJECT_REUSE` |
| [builtins-contract](models/builtins-contract/) | Runtime `List`/`Str` `result_unique` aliasing & exact `Dec` rational arithmetic | Compositional generator, differential against exact Python reference across 5 backend configs | Python | none |
| [cache-incremental](models/cache-incremental/) | Build cache reuse decisions | Generator of edit sequences, warm vs clean builds | Python | `ROC_VERIFY_BOXY_OBJECT_REUSE` |
| [codec-roundtrip](models/codec-roundtrip/) | Derived JSON codecs, equality, and hashing | Generator, round-trip and reference encoder across backends | Python, Node | none |
| [diagnostic-crash-fuzzer](models/diagnostic-crash-fuzzer/) | Compiler crash/panic freedom on malformed, partially-annotated, and edge-case ill-typed code (`dbg`, destructuring `Ok(x) = ...`, interpolation, `Json`, `where`, cross-module) | Compositional 1- and 2-module generator across `check`, `test`, `build --opt=dev`, and `build --opt=speed` with AST delta reduction | Python | none |
| [dict-set-contract](models/dict-set-contract/) | `Dict`/`Set` value semantics, DAG aliasing, rehash/tombstone churn, and custom/colliding keys | Compositional DAG generator, differential against Python `dict`/`set` across 5 configs | Python | none |
| [error-recovery](models/error-recovery/) | Error-recovery boundary (ill-typed programs must report errors, never crash) | Generator of ill-typed programs across `check`, `test`, and `build` | Python | none |
| [exhaustive](models/exhaustive/) | Match exhaustiveness and redundancy in the checker | Generator, differential against `roc check` | Python | none |
| [fmt-parse-roundtrip](models/fmt-parse-roundtrip/) | `roc fmt` safety, parse preservation, byte-for-byte idempotence, and semantic preservation | Compositional generator + `--mut-syntax` whitespace/comment stressor across `fmt`, `check`, `run`, `test` | Python | none |
| [infer](models/infer/) | Type inference and the type printer | Generator, differential against `roc check` and `roc repl` | Python | none |
| [llvm-codegen-diff](models/llvm-codegen-diff/) | LLVM backend (`--opt=speed`/`--opt=size`, Monotype + Boxy, Native + Wasm32) vs Dev backend & interpreter (`SlotLifetimes`, `ValuePlan`, wide ABIs, `musttail`, nested tags, ZSTs) | Compositional 2-module generator, differential across 9 configs with `ROC_VERIFY_ARC=1` and wasm32 `allocs == deallocs` | Python, Zig, Node | `ROC_VERIFY_ARC` |
| [match-compile](models/match-compile/) | Compiled `match` arm choice and bindings at runtime | Generator, differential across all paths against a reference | Python, Node | none |
| [module-graph-contract](models/module-graph-contract/) | Multi-module diamond DAGs, opaque `::` vs transparent `:=` encapsulation, cross-module CTFE/generics, and warm-cache incremental rebuild parity | Compositional 5–6 module DAG generator + edit mutator + negative encapsulation probes across 5 configs and warm/clean cache builds | Python | none |
| [record-pattern-mut](models/record-pattern-mut/) | Cross-module row-polymorphic record updates, nested pattern matching with rest/or/as/guards, and `$var` loop/closure captures | Compositional 2-module generator, differential against Python reference across 5 configs | Python | none |
| [simd-float-contract](models/simd-float-contract/) | 128-bit SIMD vectors (`U8x16`..`I64x2`), bit-exact IEEE-754 `F32`/`F64`, 128-bit `U128`/`I128`, and 16-byte ABI/Boxy alignment | Compositional generator, exact mathematical Python oracle across 5 configs | Python | none |
| [specconstr](models/specconstr/) | SpecConstr termination and growth | Maude rewrite model + generator | Maude, Python | none |
| [static-dispatch-methods](models/static-dispatch-methods/) | Static method dispatch, `where` clauses, defaulted fields, generic & cross-module nominals | Compositional multi-module generator, differential against Python reference across 5 configs | Python | none |
| [str-iter-contract](models/str-iter-contract/) | `Str` (small-vs-heap 23/24-byte boundary, UTF-8, seamless slices, patterns) and `Iter` combinator pipelines | Compositional DAG generator, exact Python reference across 5 configs | Python | none |
| [wasm-dev-diff](models/wasm-dev-diff/) | WebAssembly 32-bit backend, linker, ABI, and ARC memory-balance parity against native | Compositional 2-module generator, differential across 4 wasm32 + 2 native configs with `allocs == deallocs` check in Node | Python, Zig, Node | none |

### White-box IR observation models (via [`transport/`](transport/))

| Model | Stage it checks | How | Toolchain | Current compiler hook |
|---|---|---|---|---|
| [arc](models/arc/) | ARC insertion, reuse, dismantle, and the debug ARC certifier | Lean 4 heap machine + certifier oracle on LIR dumps or `ROC_OBSERVE`, generator | Lean 4, Python | `ROC_LIR_DUMP` / `ROC_OBSERVE=lir.final`, `ROC_VERIFY_ARC` |
| [box-reuse](models/box-reuse/) | `box_reuse` LIR pass (`box_prepare_update`, join-box hoisting, erased-callable pack reuse) & cross-backend parity | Pre/post `ROC_OBSERVE=lir.checkpoint,lir.final` soundness auditor + 9-config native/wasm32 differential with `allocs == deallocs` | Python, Zig, Node | `ROC_OBSERVE=lir.checkpoint,lir.final`, `ROC_VERIFY_ARC` |
| [boxy-arc](models/boxy-arc/) | `.boxy` LIR ownership, `dyn.*` storage discipline, erased-callable reuse, and ARC soundness | Independent abstract certifier + symbolic heap machine over `ROC_OBSERVE=lir.final`, generator | Python | `ROC_OBSERVE=lir.final`, `ROC_VERIFY_ARC`, `ROC_VERIFY_BOXY_OBJECT_REUSE` |
| [fbip-uniqueness](models/fbip-uniqueness/) | FBIP / uniqueness preservation and aggregate dismantling across linear update pipelines | Symbolic refcount/ownership simulator + dismantle auditor over `ROC_OBSERVE=lir.final`, generator | Python | `ROC_OBSERVE=lir.final` |
| [glue-layout](models/glue-layout/) | `roc glue` termination, structural/alias faithfulness, and dual-width ABI/layout agreement | `InspectGlue.roc` + `ZigGlue`/`CGlue` compile checks + coinductive LIR bisimulation, generator | Python, Zig | `ROC_OBSERVE=lir.final` |
| [lambda-solve-term](models/lambda-solve-term/) | `lambda_solve` / Monotype convergence, cross-strategy equivalence, and lambda-set budgets | Compositional higher-order generator across 5 configs + `ROC_OBSERVE=lambda_sets.solved` audit | Python | `ROC_OBSERVE=lambda_sets.solved` |
| [lifted-semantics](models/lifted-semantics/) | SpecConstr and lambda-set specialization | Reference interpreter on Lifted IR v3 or `ROC_OBSERVE` + lambda-set checks, generator | Python | `ROC_LIFTED_IR_EXPORT` + `ROC_LAMBDA_SET_EXPORT` / `ROC_OBSERVE=lifted.*,lambda_sets.*` |
| [lir-passes](models/lir-passes/) | LIR-to-LIR passes (semantic preservation) | Reference LIR interpreter on per-pass dumps or `ROC_OBSERVE`, generator | Python | `ROC_LIR_PASS_DUMP` / `ROC_OBSERVE=lir.checkpoint,lir.pass` |
| [range-prove](models/range-prove/) | `range_prove` check removals | Re-proves every removed check with Z3 | Python, Z3 | `ROC_RANGE_PROVE_DUMP` / `ROC_OBSERVE=range.round` |
| [rows-evidence](models/rows-evidence/) | Rows, dispatch evidence, and Lifted IR typing | Lean 4 independent type checker on Lifted IR exports, generator | Lean 4, Python | `ROC_LIFTED_IR_EXPORT` (v2 and v3) |
| [trmc-tailcall](models/trmc-tailcall/) | TRMC holes, self/mutual tail calls, `while`/`for` loops, and constant-stack recursion | Compositional generator + trampolined Python reference across 5 configs + `ROC_OBSERVE=lir.final` audit | Python | `ROC_OBSERVE=lir.final` |

### Standalone Z3 verification suites (no `roc` binary required for `selftest`)

| Model | Stage it checks | How | Toolchain | Extra input |
|---|---|---|---|---|
| [beat-c-opt-z3](models/beat-c-opt-z3/) | Scoped static arenas, runtime storage rules, counted-loop auto-vectorization, and 2–3 level perfect-nest loop interchange | Non-vacuous Z3 `unsat` proofs paired with `sat` mutation / `breaks` counterexample checks (bitvector, Array memory, IEEE-754 `RNE`) | Python, Z3 | none |
| [lir-tv-z3](models/lir-tv-z3/) | Statement-only LIR (`CFStmt`) pass refinement under Roc's 3-region uniqueness memory model | Alive2-style Z3 `QF_ABV` translation validator (`verify_lir.py`) + executable K Framework semantics (`roc-lir.k`) | Python, Z3 | optional `(pass-pair ...)` snapshot |
| [native-machir-z3](models/native-machir-z3/) | `--opt=native` ISA encoder generator (`gen_isa.py`), ISLE lowering (`aarch64`, `x86_64`, `riscv64`, `arm32`), `MachOpt`, `AArch64Peephole`, and CEGIS superopt ([PR #13684](https://github.com/roc-lang/roc/pull/13684)) | Z3 fixed-32-bit encoding bijection verifier & `encode.zig`/`meta.zig` checker + VeriISLE Z3 verifier on `lower.isle` + 350 Z3 `unsat` MachOpt/peephole proofs + CEGIS superoptimizer | Python, Z3 | optional `--check-isa-root` / `--isa-root "$ROC_REPO/src/backend/native/isa"` |
| [wasm-ir-z3](models/wasm-ir-z3/) | `--opt=native` `WasmIR`, `WasmOpt`, `WasmControlFlow`, `WasmFastPaths`, and WasmCert-aligned `WasmCodeGen` ([PR #13684](https://github.com/roc-lang/roc/pull/13684)) | 31 WasmIR/WasmOpt Z3 `unsat` proofs + 5 WasmCert-aligned `WasmCodeGen` Z3 proofs | Python, Z3 | none |

## Repository layout

| Path | Purpose |
|---|---|
| `transport/` | All compiler discovery (`env.sh`, `roc_env.py`) and white-box observation hooks (`hooks.sh`, `hooks.py`) |
| `models/<name>/` | Self-contained model: `README.md`, `RULES.md`, optional `FORMAT.md`, `run.sh`, model code, generators, and `tests/` |
| `models/TEMPLATE.md` | Starter template for new models |
| `run-all.sh` | Runs `selftest` across all or selected models |
| `tested-roc-rev` | `roc-lang/roc` commit SHA last verified against these models |
| `ARCHITECTURE.md` | Attachment strategy and `transport/` vs `models/` design |

## Adding a model

Copy [`models/TEMPLATE.md`](models/TEMPLATE.md) to `models/<name>/README.md`, source `../../transport/env.sh` (and `../../transport/hooks.sh` if observing compiler IR) from `run.sh`, and keep all generated run output under `out/`. Generators should compose small typed language constructs at random rather than maintaining handwritten scenario catalogs.
