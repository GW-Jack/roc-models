#!/usr/bin/env bash
# Entry point for the lambda-solve-term formal model. See README.md.
#
#   ./run.sh selftest              unit checks + all fixtures in tests/
#   ./run.sh check FILE.roc...     check each file against T1, S1, S2 (.expected), and W1
#   ./run.sh fuzz [N] [--seed S]   generate N typed programs, compare all strategies + Python ref
#   ./run.sh gen SEED              print generated program SEED and its reference outputs
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../../transport/env.sh
source "$HERE/../../transport/env.sh"
# shellcheck source=../../transport/hooks.sh
source "$HERE/../../transport/hooks.sh"

PY="${PYTHON:-python3}"
OUT="${OUT:-$HERE/out}"
export OUT

usage() {
	sed -n '2,7p' "$0"
}

cmd="${1:-}"
[[ $# -gt 0 ]] && shift

case "$cmd" in
selftest)
	require_roc
	mkdir -p "$OUT"
	"$PY" "$HERE/driver.py" selftest "$@"
	;;
check)
	[[ $# -gt 0 ]] || { usage >&2; exit 2; }
	require_roc
	"$PY" "$HERE/driver.py" check "$@"
	;;
fuzz)
	require_roc
	mkdir -p "$OUT"
	"$PY" "$HERE/driver.py" fuzz "$@"
	;;
gen)
	[[ $# -gt 0 ]] || { usage >&2; exit 2; }
	"$PY" "$HERE/driver.py" gen "$@"
	;;
*)
	usage >&2
	[[ -z "$cmd" ]] && exit 0
	exit 2
	;;
esac
