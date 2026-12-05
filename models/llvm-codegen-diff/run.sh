#!/usr/bin/env bash
# Entry point for the llvm-codegen-diff formal model. See README.md.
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

  selftest [--configs a,b]
                            build host.wasm on demand, check generator + ref_eval,
                            run fixtures in tests/, and run a 2-seed fuzz sanity check
  check <dir>... [--configs a,b]
                            run each fixture directory (Helper.roc + app.roc, optional expected.txt)
                            across all configs, checking L1-L4
  fuzz [N] [--seed S] [--configs a,b] [--no-reduce] [--keep]
                            generate N programs (default 20), verify L1-L4 across ref_eval and all
                            configs, and reduce any failing program into out/fuzz/<seed>/min/
  gen <seed> [--target native|wasm]
                            print generated Helper.roc, app.roc, and ref_eval expected output for <seed>
  reduce <seed> [--configs a,b]
                            regenerate <seed> and reduce its failure into out/fuzz/<seed>/min/

Configs (default: all 9):
  run-interp dev dev-spec speed speed-boxy size size-boxy wasm-speed wasm-size-boxy
ROC selects the compiler (now: $ROC). ZIG compiles host.zig. NODE runs wasm32 output.
USAGE
}

need_tools() {
	require_roc
	command -v "$ZIG" >/dev/null || { echo "zig not found; set ZIG" >&2; exit 2; }
	command -v "$NODE" >/dev/null || { echo "node not found; set NODE" >&2; exit 2; }
}

cmd="${1:-}"
[[ $# -gt 0 ]] && shift
case "$cmd" in
	selftest)
		need_tools
		mkdir -p "$OUT"
		if compgen -G "$here/tests/*/" >/dev/null; then
			python3 -I "$here/driver.py" selftest "$here"/tests/*/ "$@"
		else
			python3 -I "$here/driver.py" selftest "$@"
		fi
		echo "selftest passed"
		;;
	check | fuzz | reduce)
		need_tools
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
