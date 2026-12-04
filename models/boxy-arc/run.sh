#!/usr/bin/env bash
# Entry point for the boxy-arc formal model. See README.md.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../../transport/env.sh
source "$here/../../transport/env.sh"
# shellcheck source=../../transport/hooks.sh
source "$here/../../transport/hooks.sh"

OUT="$here/out"
export OUT

usage() {
	cat <<USAGE
usage: ./run.sh <command>

  selftest                           generator determinism, clean & negative .obs fixtures,
                                     synthetic rule checks, clean .roc fixtures, and 3-seed fuzz
  check [--opt dev|speed|both] FILE.roc...
                                     compile each Roc file at --specialize=no with ROC_VERIFY_ARC=1,
                                     ROC_VERIFY_BOXY_OBJECT_REUSE=1, and ROC_OBSERVE=lir.final,
                                     then run the independent boxy-arc verifier
  check-obs FILE.obs...              verify captured lir.final .obs files directly
  fuzz [N] [--seed S] [--opt dev|speed|both] [--keep]
                                     generate and verify N compositional .boxy programs (default 10)
  gen SEED                           print the generated Roc program for SEED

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
	check | fuzz)
		require_roc
		mkdir -p "$OUT"
		python3 -I "$here/driver.py" "$cmd" "$@"
		;;
	check-obs | gen)
		python3 -I "$here/driver.py" "$cmd" "$@"
		;;
	*)
		usage
		[[ -z "$cmd" ]] && exit 0
		exit 2
		;;
esac
