#!/usr/bin/env bash
# Entry point for the diagnostic-crash-fuzzer model. See README.md.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../../transport/env.sh
source "$here/../../transport/env.sh"
OUT="${OUT:-$here/out}"
export OUT

usage() {
	cat <<USAGE
usage: ./run.sh <command>

  selftest [--commands C,...] [--timeout T]
                            verify generator determinism & coverage, classifier checks, and tests/ fixtures
  fuzz [N] [--seed S] [-j J] [--commands C,...] [--timeout T] [--no-reduce] [--keep] [--budget B]
                            generate N programs (default 40, starting at seed 1), run all compiler modes,
                            and delta-reduce any crash into out/fuzz/<seed>/min/
  gen <seed>                print the generated program for <seed> (no compiler required)
  check <path>... [--commands C,...] [--timeout T]
                            run all compiler modes on each .roc file or fixture directory
  reduce <seed> [--commands C,...] [--timeout T] [--budget B]
                            regenerate <seed> and delta-reduce its crash into out/fuzz/<seed>/min/

Default commands: check, test, build-dev, build-speed
Extra commands:   build-speed-boxy, build-dev-spec, test-speed (or 'all')
ROC selects the compiler (now: $ROC). Output goes to out/.
USAGE
}

cmd="${1:-}"
if [ -z "$cmd" ]; then
	usage
	exit 0
fi
shift

case "$cmd" in
	-h | --help | help)
		usage
		exit 0
		;;
	gen)
		[ $# -ge 1 ] || { usage >&2; exit 2; }
		exec python3 -I "$here/driver.py" gen "$@"
		;;
	selftest | check | fuzz | reduce)
		require_roc
		mkdir -p "$OUT"
		exec python3 -I "$here/driver.py" "$cmd" "$@"
		;;
	*)
		usage >&2
		exit 2
		;;
esac
