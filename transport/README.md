# Transport layer

All coupling between `roc-models` and the `roc` compiler binary lives in this directory. Models under [`../models/`](../models/) should never hardcode repository-root paths or compiler observation environment variables directly.

## Files

| File | Purpose |
|---|---|
| `env.sh` | Shell helpers: resolves `ROC_MODELS_ROOT`, `ROC`, `ROC_REPO`, `FX_PLATFORM`, and provides `require_roc`, `require_roc_repo`, `require_fx_platform` |
| `hooks.sh` | Shell wrappers for white-box compiler observations (`roc_observe_lir_final`, `roc_observe_lir_passes`, `roc_observe_lifted_ir`, `roc_observe_structural`) |
| `roc_env.py` | Python equivalent of `env.sh` |
| `hooks.py` | Python wrappers for white-box observations (`observe_lifted_ir`, `observe_structural`, `observe_range_prove`, `boxy_verify_env`, `boxy_trace_env`) |
| `structural.py` | Generic S-expr decoder and strict schema validator for `ROC_OBSERVE` structural observation streams (`(roc-schema 1 ...)` / `(roc-obs 1 ...)` and standalone `(roc-observe 1 ...)`) |
| `test_structural.py` | Unit tests for `structural.py` plus `--live-parity` comparing `lifted-semantics` over `ROC_OBSERVE` vs legacy `ROC_LIFTED_IR_EXPORT` + `ROC_LAMBDA_SET_EXPORT` |

## Resolution order

* `ROC`: `$ROC` → `$ROC_REPO/zig-out/bin/roc` → `../roc/zig-out/bin/roc` → `roc` on `PATH`
* `ROC_REPO`: `$ROC_REPO` → parent of `zig-out/bin/roc` if `$ROC` points inside a checkout → sibling `../roc` directory
* `FX_PLATFORM`: `$FX_PLATFORM` → `$ROC_REPO/test/fx/platform/main.roc`

## Structural observation transport (`ROC_OBSERVE`)

By default `hooks.sh` and `hooks.py` invoke the compiler's legacy `base.dev_diagnostics` dump hooks (`ROC_LIR_DUMP`, `ROC_LIR_PASS_DUMP`, `ROC_LIFTED_IR_EXPORT`, `ROC_LAMBDA_SET_EXPORT`, `ROC_RANGE_PROVE_DUMP`).

Against a `roc` build supporting `ROC_OBSERVE` (see `roc-lang/roc#13701`), set `ROC_TRANSPORT=structural` to capture and decode self-describing structural observations across all four white-box model families (`lifted-semantics`, `lir-passes`, `arc`, and `range-prove`):

```sh
# Validate any live .obs stream strictly against its emitted schemas:
python3 transport/structural.py path/to/capture.obs

# Run white-box models over ROC_OBSERVE:
ROC=/path/to/roc ROC_TRANSPORT=structural ./models/lifted-semantics/run.sh selftest
ROC=/path/to/roc ROC_TRANSPORT=structural ./models/lir-passes/run.sh selftest
ROC=/path/to/roc ROC_TRANSPORT=structural ./models/arc/run.sh selftest
ROC=/path/to/roc FX_PLATFORM=/path/to/roc/test/fx/platform/main.roc ROC_TRANSPORT=structural ./models/range-prove/run.sh selftest

# Verify exact verdict parity between legacy exports and ROC_OBSERVE:
ROC=/path/to/roc FX_PLATFORM=/path/to/roc/test/fx/platform/main.roc python3 transport/test_structural.py --live-parity
```
