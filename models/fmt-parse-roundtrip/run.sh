#!/usr/bin/env bash
# Entry point for the fmt-parse-roundtrip model. See README.md.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../../transport/env.sh
source "$here/../../transport/env.sh"
OUT="${OUT:-$here/out}"
export OUT

usage() {
	cat <<USAGE
usage: ./run.sh <command>

  selftest                       unit checks, malformed-syntax F1 checks, and a small fuzz batch
  fuzz [N] [--seed S] [--mut-syntax] [--keep] [--no-eval] [-j J]
                                 generate N programs (default 25) and check F1-F5 on temporary copies
  check <file.roc>... [--no-eval]
                                 check F1-F5 on each .roc file without mutating the source file
  gen <seed> [--mut-syntax]      print the generated .roc program for <seed>

ROC selects the compiler (now: $ROC). Output goes to out/.
USAGE
}

cmd="${1:-}"
[[ $# -gt 0 ]] && shift
case "$cmd" in
	selftest | fuzz | check)
		require_roc
		mkdir -p "$OUT"
		exec python3 -I "$here/driver.py" "$cmd" "$@"
		;;
	gen)
		exec python3 -I "$here/driver.py" gen "$@"
		;;
	-h | --help | help | "")
		usage
		exit 0
		;;
	*)
		usage >&2
		exit 2
		;;
esac
