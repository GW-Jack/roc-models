#!/usr/bin/env bash
# Run a subcommand (default: selftest) across all models, or across named models.
#
# Usage:
#   ./run-all.sh selftest [MODEL...]
#   ./run-all.sh list
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
# shellcheck source=transport/env.sh
source "$HERE/transport/env.sh"

ALL_MODELS=(
	arc
	backend-diff
	beat-c-opt-z3
	box-reuse
	boxy-arc
	boxy-ctfe
	builtins-contract
	cache-incremental
	codec-roundtrip
	diagnostic-crash-fuzzer
	dict-set-contract
	error-recovery
	exhaustive
	fbip-uniqueness
	fmt-parse-roundtrip
	glue-layout
	infer
	lambda-solve-term
	lifted-semantics
	lir-passes
	lir-tv-z3
	llvm-codegen-diff
	match-compile
	module-graph-contract
	native-machir-z3
	range-prove
	record-pattern-mut
	rows-evidence
	simd-float-contract
	specconstr
	static-dispatch-methods
	str-iter-contract
	trmc-tailcall
	wasm-dev-diff
	wasm-ir-z3
)

cmd="${1:-}"
if [ -z "$cmd" ]; then
	sed -n '2,6p' "$0"
	exit 2
fi
shift

case "$cmd" in
list)
	printf '%s\n' "${ALL_MODELS[@]}"
	exit 0
	;;
selftest)
	models=("$@")
	if [ "${#models[@]}" -eq 0 ]; then
		echo "=== selftest: transport/structural ==="
		python3 "$HERE/transport/test_structural.py"
		models=("${ALL_MODELS[@]}")
	fi
	passed=()
	failed=()
	for m in "${models[@]}"; do
		if [ ! -x "$HERE/models/$m/run.sh" ]; then
			echo "unknown model: $m" >&2
			exit 2
		fi
		echo "=== selftest: $m ==="
		if "$HERE/models/$m/run.sh" selftest; then
			passed+=("$m")
		else
			failed+=("$m")
		fi
	done
	echo
	echo "Summary: ${#passed[@]} passed, ${#failed[@]} failed"
	[ "${#passed[@]}" -eq 0 ] || echo "  passed: ${passed[*]}"
	[ "${#failed[@]}" -eq 0 ] || echo "  failed: ${failed[*]}"
	[ "${#failed[@]}" -eq 0 ]
	;;
*)
	echo "unknown command: $cmd" >&2
	sed -n '2,6p' "$0"
	exit 2
	;;
esac
