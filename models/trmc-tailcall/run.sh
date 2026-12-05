#!/usr/bin/env bash
# Entry point for the trmc-tailcall formal model. See README.md.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../../transport/env.sh
source "$here/../../transport/env.sh"

OUT="$here/out"
export OUT

usage() {
	cat <<USAGE
usage: ./run.sh <command>

  selftest [--configs a,b]
                            generator/ref determinism, 6 negative lir.final rule checks,
                            deep-stack (n=50000) stress test, and 3-seed 5-config fuzz
  fuzz [N] [--seed S] [--deep-n D] [--configs a,b] [--keep] [--no-reduce] [--no-obs]
                            generate N compositional programs (default 15), verify across
                            5 configs + lir.final white-box invariants, and reduce failures
  check FILE.roc... [--configs a,b] [--no-obs]
                            run each Roc file across all configs and verify lir.final invariants
  gen SEED [--deep-n D]     print generated app.roc and exact expected output lines for SEED
  reduce SEED [--deep-n D] [--configs a,b]
                            regenerate SEED and reduce its disagreement

Configs: run-interp dev dev-spec speed speed-boxy (default: all).
ROC selects the compiler (now: $ROC). Output goes to out/.
USAGE
}

cmd="${1:-}"
[[ $# -gt 0 ]] && shift

case "$cmd" in
	selftest)
		require_roc
		mkdir -p "$OUT"
		python3 -I "$here/driver.py" selftest "$@"
		echo "selftest passed"
		;;
	fuzz | check | reduce)
		require_roc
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
