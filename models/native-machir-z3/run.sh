#!/usr/bin/env bash
# Formal Z3 verification for Roc's --opt=native MachIR/MachOpt, ISA encoding & ISLE lowering (roc-lang/roc#13684).
#
# Usage:
#   ./run.sh selftest              Run ISA bijection + ISLE lowering + MachOpt/peephole proofs + CEGIS superopt
#   ./run.sh isa [ARGS...]         Run gen_isa.py (default: --verify-only; supports --check-isa-root DIR, --out-dir DIR)
#   ./run.sh isle [--isa-root DIR] Prove all lower.isle rules across ISAs with Z3 (--verify-only)
#   ./run.sh peepholes             Run the full MachOpt & AArch64 peephole Z3 proof suite
#   ./run.sh superopt              Run the Z3 CEGIS superoptimizer
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"

cmd="${1:-selftest}"
shift || true

case "$cmd" in
selftest)
	echo "=== 1/4: ISA bit-field bijection Z3 proofs (gen_isa.py --verify-only) ==="
	python3 "$HERE/gen_isa.py" --verify-only
	echo "=== 2/4: VeriISLE lowering proofs (lower.isle across aarch64, x86_64, riscv64, arm32) ==="
	python3 "$HERE/isle_verify_gen.py" --verify-only --isa-root "$HERE/isa"
	echo "=== 3/4: MachOpt & AArch64 peephole Z3 proofs ==="
	python3 "$HERE/verify_peepholes.py"
	echo "=== 4/4: CEGIS Z3 superoptimizer ==="
	python3 "$HERE/cegis_superopt.py"
	echo "selftest passed"
	;;
isa)
	if [ "$#" -eq 0 ]; then
		python3 "$HERE/gen_isa.py" --verify-only
	else
		python3 "$HERE/gen_isa.py" "$@"
	fi
	;;
isle)
	python3 "$HERE/isle_verify_gen.py" --verify-only "$@"
	;;
peepholes)
	python3 "$HERE/verify_peepholes.py" "$@"
	;;
superopt)
	python3 "$HERE/cegis_superopt.py" "$@"
	;;
*)
	sed -n '2,9p' "$0" >&2
	exit 2
	;;
esac
