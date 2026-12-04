#!/usr/bin/env bash
# Entry point for the infer model. See README.md.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../../transport/env.sh
source "$here/../../transport/env.sh"
OUT="$here/out"
export OUT

usage() {
    cat <<'USAGE'
usage: ./run.sh <command>

  selftest                       parser round trip, then the fixtures in tests/ against the compiler
  check <file.roc>...            run the model and the compiler on fragment programs and compare
  fuzz [N] [--seed S] [-j J]     generate N modules (default 100) and their variants and compare

ROC selects the compiler (default: zig-out/bin/roc at the repository root). Output goes to out/.
USAGE
}

if [ $# -eq 0 ]; then
    usage
    exit 0
fi

case "$1" in
    selftest | check | fuzz) ;;
    -h | --help | help) usage; exit 0 ;;
    *) usage >&2; exit 2 ;;
esac

require_roc

mkdir -p "$OUT"
exec python3 "$here/main.py" "$@"
