# Shared environment resolution for roc-models shell scripts.
# Source this file from models/<name>/run.sh:
#   source "$(cd "$(dirname "$0")/../.." && pwd)/transport/env.sh"

ROC_MODELS_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export ROC_MODELS_ROOT

# Normalize relative ROC paths against the caller's working directory.
if [ -n "${ROC:-}" ]; then
	case "$ROC" in
	/*) ;;
	*/*) ROC="$PWD/$ROC" ;;
	*)
		if command -v "$ROC" >/dev/null 2>&1; then
			ROC="$(command -v "$ROC")"
		fi
		;;
	esac
fi

# Resolve ROC_REPO (optional: used by corpus runs, FX_PLATFORM, and arc optable regen).
if [ -z "${ROC_REPO:-}" ]; then
	if [ -n "${ROC:-}" ] && [[ "$ROC" == */zig-out/bin/roc ]]; then
		_candidate="${ROC%/zig-out/bin/roc}"
		[ -d "$_candidate/src" ] && ROC_REPO="$_candidate"
	fi
	if [ -z "${ROC_REPO:-}" ] && [ -d "$ROC_MODELS_ROOT/../roc/src" ]; then
		ROC_REPO="$(cd "$ROC_MODELS_ROOT/../roc" && pwd)"
	fi
fi

# Resolve ROC binary.
if [ -z "${ROC:-}" ]; then
	if [ -n "${ROC_REPO:-}" ] && [ -x "$ROC_REPO/zig-out/bin/roc" ]; then
		ROC="$ROC_REPO/zig-out/bin/roc"
	elif command -v roc >/dev/null 2>&1; then
		ROC="$(command -v roc)"
	else
		ROC="${ROC_REPO:-$ROC_MODELS_ROOT/../roc}/zig-out/bin/roc"
	fi
fi

# Resolve FX_PLATFORM for models that compile apps against test/fx/platform.
if [ -z "${FX_PLATFORM:-}" ] && [ -n "${ROC_REPO:-}" ]; then
	FX_PLATFORM="$ROC_REPO/test/fx/platform/main.roc"
fi

# Make transport/*.py importable by model Python scripts.
case ":${PYTHONPATH:-}:" in
*":$ROC_MODELS_ROOT/transport:"*) ;;
*) PYTHONPATH="$ROC_MODELS_ROOT/transport${PYTHONPATH:+:$PYTHONPATH}" ;;
esac

export ROC ROC_REPO FX_PLATFORM PYTHONPATH

require_roc() {
	if [ ! -x "$ROC" ]; then
		echo "roc not found at $ROC (set ROC=/path/to/roc, or ROC_REPO=/path/to/roc and run 'zig build roc')" >&2
		exit 2
	fi
}

require_roc_repo() {
	if [ -z "${ROC_REPO:-}" ] || [ ! -d "$ROC_REPO/src" ]; then
		echo "roc source checkout not found (set ROC_REPO=/path/to/roc)" >&2
		exit 2
	fi
}

require_fx_platform() {
	if [ -z "${FX_PLATFORM:-}" ] || [ ! -f "$FX_PLATFORM" ]; then
		echo "FX platform not found at ${FX_PLATFORM:-<unset>} (set FX_PLATFORM or ROC_REPO=/path/to/roc)" >&2
		exit 2
	fi
}

# Ensure a model's wasm32 host.wasm exists, copying it from WASM_HOST or ROC_REPO if needed.
ensure_wasm_host() {
	local dest="$1"
	if [ -f "$dest" ]; then
		return 0
	fi
	local src="${WASM_HOST:-}"
	if [ -z "$src" ] && [ -n "${ROC_REPO:-}" ] && [ -f "$ROC_REPO/test/wasm/platform/targets/wasm32/host.wasm" ]; then
		src="$ROC_REPO/test/wasm/platform/targets/wasm32/host.wasm"
	fi
	if [ -n "$src" ] && [ -f "$src" ]; then
		mkdir -p "$(dirname "$dest")"
		cp "$src" "$dest"
		return 0
	fi
	echo "$dest is missing (set WASM_HOST or ROC_REPO=/path/to/roc with test/wasm/platform/targets/wasm32/host.wasm built)" >&2
	exit 2
}
