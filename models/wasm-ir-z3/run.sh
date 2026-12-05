#!/usr/bin/env bash
# Formal Z3 verification for Roc's WasmIR / WasmOpt / WasmControlFlow & WasmCodeGen (roc-lang/roc#13684).
#
# Usage:
#   ./run.sh selftest      Run both WasmIR/WasmOpt and WasmCert-aligned codegen Z3 proof suites
#   ./run.sh ir            Run WasmIR / WasmOpt / WasmControlFlow / WasmFastPaths Z3 proofs
#   ./run.sh codegen       Run WasmCert-aligned WasmCodeGen Z3 proofs
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"

cmd="${1:-selftest}"
shift || true

case "$cmd" in
selftest)
	echo "=== 1/2: WasmIR / WasmOpt / WasmControlFlow Z3 proofs ==="
	python3 "$HERE/verify_wasm_ir.py"
	echo "=== 2/2: WasmCert-aligned WasmCodeGen Z3 proofs ==="
	python3 "$HERE/verify_wasm_codegen.py"
	echo "selftest passed"
	;;
ir)
	python3 "$HERE/verify_wasm_ir.py" "$@"
	;;
codegen)
	python3 "$HERE/verify_wasm_codegen.py" "$@"
	;;
*)
	sed -n '2,7p' "$0" >&2
	exit 2
	;;
esac
