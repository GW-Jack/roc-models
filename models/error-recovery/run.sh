#!/usr/bin/env bash
# Entry point for the error-recovery model. See README.md.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=../../transport/env.sh
source "$here/../../transport/env.sh"
OUT="${OUT:-$here/out}"
export OUT

usage() {
    cat <<'USAGE'
usage: ./run.sh <command>

  selftest                       render 300 generated programs and their mutants, then run the fixtures in tests/
  check <file.roc>...            run check, test and build in every mode on each file and judge the results
  fuzz [N] [--seed S] [-j J]     generate N programs (default 100), mutate each, and judge every mutant
       [--variants V] [--size F] [--no-reduce] [--no-run] [--commands C,...]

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
