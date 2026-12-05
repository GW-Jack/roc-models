#!/usr/bin/env bash
# Entry point for the module-graph-contract formal model. See README.md.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../../transport/env.sh
source "$here/../../transport/env.sh"
OUT="${OUT:-$here/out}"
export OUT

usage() {
	cat <<USAGE
usage: ./run.sh <command>

  selftest [--configs a,b] [--m2-configs a,b]
                            reference-model unit checks, fixtures in tests/ (M1+M2+M3),
                            and a 3-seed compositional fuzz smoke batch
  check <target>... [--configs a,b] [--m2-configs a,b]
                            check each fixture directory (M1 multi-module, M2 before/after,
                            or M3 must_reject) or standalone .roc file
  fuzz [N] [--seed S] [--cases K] [--configs a,b] [--m2-configs a,b] [--keep] [--no-reduce] [--no-m2] [--no-m3]
                            generate N diamond multi-module DAGs (default 10) of K cases (default 8),
                            verify M1 (5-config clean parity), M2 (warm-vs-clean incremental rebuild),
                            and M3 (opaque encapsulation rejection), auto-reducing failures
  gen <seed> [--cases K] [--mutate]
                            print generated multi-module Roc sources and expected output lines
  reduce <seed> [--cases K] [--configs a,b] [--m2-configs a,b]
                            regenerate <seed> and reduce its failure into out/fuzz/<seed>/min

M1 configs: run-interp dev dev-spec speed speed-boxy (default: all).
M2 configs: dev speed (default: dev,speed).
ROC selects the compiler (now: $ROC). Output goes to out/.
USAGE
}

cmd="${1:-}"
[[ $# -gt 0 ]] && shift
case "$cmd" in
	selftest)
		require_roc
		mkdir -p "$OUT"
		shopt -s nullglob
		fixtures=("$here"/tests/*/)
		shopt -u nullglob
		python3 -I "$here/driver.py" selftest "${fixtures[@]}" "$@"
		echo "selftest passed"
		;;
	check | fuzz | reduce)
		require_roc
		mkdir -p "$OUT"
		python3 -I "$here/driver.py" "$cmd" "$@"
		;;
	gen)
		[[ $# -gt 0 ]] || { usage >&2; exit 2; }
		python3 -I "$here/driver.py" gen "$@"
		;;
	*)
		usage >&2
		[[ -z "$cmd" ]] && exit 0
		exit 2
		;;
esac
