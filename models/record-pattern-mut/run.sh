#!/usr/bin/env bash
# Entry point for the record-pattern-mut formal model. See README.md.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../../transport/env.sh
source "$here/../../transport/env.sh"
OUT="${OUT:-$here/out}"
export OUT

usage() {
	cat <<USAGE
usage: ./run.sh <command>

  selftest [--configs a,b]
                            reference-model unit checks, fixtures in tests/, and a small fuzz batch
  check <target>... [--configs a,b]
                            run each fixture directory (case.py or app.roc+Helper.roc) or .roc file on every
                            config; configs listed in known.txt must disagree, every other must agree
  fuzz [N] [--seed S] [--cases K] [--configs a,b] [--keep] [--no-reduce]
                            generate N 2-module programs (default 10) of K cases (default 8), check
                            roc check + all 5 configs against ref_eval.py, and reduce disagreements
  gen <seed> [--cases K]
                            print generated Helper.roc, app.roc, and expected output lines for <seed>
  reduce <seed> [--cases K] [--configs a,b]
                            regenerate <seed> and reduce its disagreement into out/fuzz/<seed>/min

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
