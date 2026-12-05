#!/usr/bin/env bash
# Entry point for the glue-layout formal model. See README.md.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../../transport/env.sh
source "$here/../../transport/env.sh"
OUT="${OUT:-$here/out}"
export OUT

usage() {
	cat <<USAGE
usage: ./run.sh <command>

  selftest [--timeout T] [--skip-c] [--skip-rust] [--skip-observe]
                            oracle unit tests, generator smoke check, and all fixtures in tests/*/
  check <path>... [--timeout T] [--skip-c] [--skip-rust] [--skip-observe]
                            check fixture directories (with case.py) or external platform main.roc files
  fuzz [N] [--seed S] [--timeout T] [--keep] [--skip-c] [--skip-rust] [--skip-observe]
                            generate N randomly composed platforms (default 10) and check all rules
  gen <seed>                print the generated platform and companion Probe.roc for <seed>

ROC selects the compiler (now: $ROC). ROC_REPO locates ZigGlue.roc, CGlue.roc, and RustGlue.roc (now: ${ROC_REPO:-<unset>}).
Output goes to $OUT.
USAGE
}

need_tools() {
	require_roc
	command -v python3 >/dev/null || { echo "python3 not found" >&2; exit 2; }
	command -v zig >/dev/null || { echo "zig not found on PATH (needed for W1/W2 compile checks)" >&2; exit 2; }
}

cmd="${1:-}"
[[ $# -gt 0 ]] && shift
case "$cmd" in
	selftest)
		need_tools
		mkdir -p "$OUT"
		python3 "$here/driver.py" selftest "$@"
		echo "selftest passed"
		;;
	check)
		[[ $# -gt 0 ]] || { usage; exit 2; }
		need_tools
		mkdir -p "$OUT"
		python3 "$here/driver.py" check "$@"
		;;
	fuzz)
		need_tools
		mkdir -p "$OUT"
		python3 "$here/driver.py" fuzz "$@"
		;;
	gen)
		[[ $# -gt 0 ]] || { usage; exit 2; }
		python3 "$here/driver.py" gen "$@"
		;;
	*)
		usage
		[[ -z "$cmd" ]] && exit 0
		exit 2
		;;
esac
