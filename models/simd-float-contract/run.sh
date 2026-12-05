#!/usr/bin/env bash
# Entry point for the simd-float-contract model. See README.md.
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
                            reference-model unit checks, fixtures in tests/, and a small fuzz batch
  check <target>... [--configs a,b]
                            run each fixture directory (case.py or app.roc) or .roc file on every config;
                            configs listed in known.txt must disagree, every other must agree
  fuzz [N] [--seed S] [--suite all|simd|float|int128|abi] [--cases K] [--configs a,b] [--keep] [--no-reduce]
                            generate N programs (default 10) of K cases (default 6), check every config
                            against ref_eval.py, and reduce each new disagreement
  gen <seed> [--suite all|simd|float|int128|abi] [--cases K]
                            print generated app.roc and expected output lines for <seed>
  reduce <seed> [--suite all|simd|float|int128|abi] [--cases K] [--configs a,b]
                            regenerate <seed> and reduce its disagreement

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
		if compgen -G "$here/tests/*/" >/dev/null; then
			python3 -I "$here/driver.py" selftest "$here"/tests/*/ "$@"
		else
			python3 -I "$here/driver.py" selftest "$@"
		fi
		echo "selftest passed"
		;;
	check | fuzz | reduce)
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
