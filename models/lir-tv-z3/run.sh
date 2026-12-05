#!/usr/bin/env bash
# Alive2-style Z3 translation validator for Roc statement-only LIR (CFStmt) + K-framework semantics.
#
# Usage:
#   ./run.sh selftest              Run built-in Z3 soundness and counterexample self-tests
#   ./run.sh check SNAPSHOT_FILE   Validate a (pass-pair ...) S-expression snapshot file
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"

cmd="${1:-selftest}"
shift || true

case "$cmd" in
selftest)
	python3 "$HERE/verify_lir.py" --self-test
	echo "selftest passed"
	;;
check)
	python3 "$HERE/verify_lir.py" "$@"
	;;
*)
	sed -n '2,6p' "$0" >&2
	exit 2
	;;
esac
