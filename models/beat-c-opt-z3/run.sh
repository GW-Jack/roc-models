#!/usr/bin/env bash
# Non-vacuous Z3 formal verification suites for Beat-C LIR optimizations:
# scoped arenas, runtime storage rules, counted-loop auto-vectorization, and perfect-nest loop interchange.
#
# Usage:
#   ./run.sh selftest      Run all 4 Z3 suites (arena, storage, vectorize, interchange)
#   ./run.sh arena         Run scoped_arena + escape_arena Z3 proofs & mutation self-checks
#   ./run.sh storage       Run runtime storage-rule holds/breaks Z3 checks
#   ./run.sh vectorize     Run counted-loop auto-vectorization Z3 lemma suite
#   ./run.sh interchange   Run 2-3 level perfect-nest loop interchange Z3 proofs
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"

cmd="${1:-selftest}"
shift || true

case "$cmd" in
selftest)
	echo "=== 1/4: Scoped arena & escape analysis Z3 proofs ==="
	python3 "$HERE/verify_arena.py"
	echo "=== 2/4: Runtime storage rules (holds/breaks) Z3 proofs ==="
	python3 "$HERE/verify_storage_rules.py"
	echo "=== 3/4: Counted-loop auto-vectorization Z3 lemmas ==="
	python3 "$HERE/verify_vectorize.py"
	echo "=== 4/4: Perfect-nest loop interchange Z3 proofs ==="
	python3 "$HERE/verify_interchange.py"
	echo "selftest passed"
	;;
arena)
	python3 "$HERE/verify_arena.py" "$@"
	;;
storage)
	python3 "$HERE/verify_storage_rules.py" "$@"
	;;
vectorize)
	python3 "$HERE/verify_vectorize.py" "$@"
	;;
interchange)
	python3 "$HERE/verify_interchange.py" "$@"
	;;
*)
	sed -n '2,10p' "$0" >&2
	exit 2
	;;
esac
