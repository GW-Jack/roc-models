# Transport layer

All coupling between `roc-models` and the `roc` compiler binary lives in this directory. Models under [`../models/`](../models/) should never hardcode repository-root paths or compiler observation environment variables directly.

## Files

| File | Purpose |
|---|---|
| `env.sh` | Shell helpers: resolves `ROC_MODELS_ROOT`, `ROC`, `ROC_REPO`, `FX_PLATFORM`, and provides `require_roc`, `require_roc_repo`, `require_fx_platform` |
| `hooks.sh` | Shell wrappers for white-box compiler observations (`roc_observe_lir_final`, `roc_observe_lir_passes`, `roc_observe_lifted_ir`) |
| `roc_env.py` | Python equivalent of `env.sh` |
| `hooks.py` | Python wrappers for white-box observations (`observe_lifted_ir`, `observe_range_prove`, `boxy_verify_env`, `boxy_trace_env`) |

## Resolution order

* `ROC`: `$ROC` → `$ROC_REPO/zig-out/bin/roc` → `../roc/zig-out/bin/roc` → `roc` on `PATH`
* `ROC_REPO`: `$ROC_REPO` → parent of `zig-out/bin/roc` if `$ROC` points inside a checkout → sibling `../roc` directory
* `FX_PLATFORM`: `$FX_PLATFORM` → `$ROC_REPO/test/fx/platform/main.roc`

## Future transition

Today `hooks.sh` and `hooks.py` invoke the compiler's `base.dev_diagnostics` dump hooks (`ROC_LIR_DUMP`, `ROC_LIR_PASS_DUMP`, `ROC_LIFTED_IR_EXPORT`, `ROC_LAMBDA_SET_EXPORT`, `ROC_RANGE_PROVE_DUMP`). When the compiler adopts a unified self-describing structural observation stream, only this directory and each white-box model's parser need to change.
