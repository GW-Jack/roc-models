#!/usr/bin/env bash
# Entry point for the fbip-uniqueness model. Run `./run.sh` for usage.
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
# shellcheck source=../../transport/env.sh
source "$HERE/../../transport/env.sh"
# shellcheck source=../../transport/hooks.sh
source "$HERE/../../transport/hooks.sh"
PY=(python3 -I)

usage() {
	cat <<'EOF'
usage: ./run.sh <command>

  selftest                          offline rule unit tests + live fixture checks across all 4 modes
  check [OPTIONS] FILE.roc...       compile each program across --specialize={no,yes} x --opt={dev,speed}
                                    with ROC_OBSERVE=lir.final and check FBIP / uniqueness preservation
  fuzz [N] [--seed S] [OPTIONS]     generate N compositional linear pipeline programs (default 10,
                                    seeds S.., default 1) and check all 4 compilation modes

ROC selects the compiler (resolved via ../../transport/env.sh). It must be a Debug or
-Ddev-diagnostics build supporting ROC_OBSERVE. Output goes to out/.
EOF
}

case "${1:-}" in
selftest)
	require_roc
	shift
	"${PY[@]}" "$HERE/driver.py" selftest "$@"
	;;
check)
	require_roc
	shift
	[ $# -gt 0 ] || { usage; exit 2; }
	"${PY[@]}" "$HERE/driver.py" check "$@"
	;;
fuzz)
	require_roc
	shift
	"${PY[@]}" "$HERE/driver.py" fuzz "$@"
	;;
*)
	usage
	[ $# -eq 0 ]
	;;
esac
