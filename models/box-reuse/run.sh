#!/usr/bin/env bash
# Entry point for the box-reuse formal model. See README.md.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../../transport/env.sh
source "$here/../../transport/env.sh"
NODE="${NODE:-node}"
ZIG="${ZIG:-zig}"
OUT="$here/out"
export NODE ZIG OUT

usage() {
	cat <<USAGE
usage: ./run.sh <command>

  selftest [--configs a,b] [--no-wasm]
                            build host.wasm on demand, check generator + ref_eval,
                            run fixtures in tests/, run a 2-seed fuzz sanity check,
                            and verify box_prepare_update > 0 and erased_pack_reuse > 0
  check <dir>... [--configs a,b] [--no-wasm]
                            run each fixture directory across native and wasm32 configs,
                            checking B1-B5
  fuzz [N] [--seed S] [--configs a,b] [--no-wasm] [--no-reduce]
           [--include-known-alias] [--keep]
                            generate N programs (default 20), verify B1-B5 across all
                            configs, clean passing temp files (unless --keep), and reduce
                            any failing program into out/fuzz/<seed>/min/
  gen <seed> [--target native|wasm] [--include-known-alias]
                            print generated Helper.roc, app.roc, and ref_eval output
  reduce <seed> [--configs a,b] [--no-wasm] [--include-known-alias]
                            regenerate <seed> and reduce its failure

Configs: dev dev-spec speed-boxy speed size-boxy size wasm-dev wasm-speed-boxy wasm-speed.
ROC selects the compiler (now: $ROC). ZIG compiles host.zig. NODE runs wasm32 output.
USAGE
}

need_tools() {
	require_roc
	local skip_wasm=0
	for arg in "$@"; do
		if [[ "$arg" == "--no-wasm" ]]; then
			skip_wasm=1
		fi
	done
	if [[ "$skip_wasm" -eq 0 ]]; then
		command -v "$ZIG" >/dev/null || { echo "zig not found; set ZIG or pass --no-wasm" >&2; exit 2; }
		command -v "$NODE" >/dev/null || { echo "node not found; set NODE or pass --no-wasm" >&2; exit 2; }
	fi
}

cmd="${1:-}"
[[ $# -gt 0 ]] && shift
case "$cmd" in
	selftest)
		need_tools "$@"
		mkdir -p "$OUT"
		python3 -I "$here/driver.py" selftest "$@"
		echo "selftest passed"
		;;
	check | fuzz | reduce)
		need_tools "$@"
		mkdir -p "$OUT"
		python3 -I "$here/driver.py" "$cmd" "$@"
		;;
	gen)
		python3 -I "$here/driver.py" gen "$@"
		;;
	*)
		usage
		[[ -z "$cmd" ]] && exit 0
		exit 2
		;;
esac
