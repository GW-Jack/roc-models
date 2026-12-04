"""Shared compiler and repository path resolution for roc-models Python drivers."""

import os
import shutil
from pathlib import Path

MODELS_ROOT = Path(__file__).resolve().parent.parent


def resolve_roc_repo(roc: str | None = None) -> Path | None:
    """Locate the roc source checkout if available (optional for most models)."""
    env_repo = os.environ.get("ROC_REPO")
    if env_repo:
        return Path(env_repo).resolve()

    roc_path = roc or os.environ.get("ROC")
    if roc_path:
        p = Path(roc_path).resolve()
        # Infer checkout root from .../zig-out/bin/roc
        if p.name == "roc" and p.parent.name == "bin" and p.parent.parent.name == "zig-out":
            cand = p.parent.parent.parent
            if (cand / "src").is_dir():
                return cand

    sibling = (MODELS_ROOT.parent / "roc").resolve()
    if (sibling / "src").is_dir():
        return sibling
    return None


def resolve_roc() -> str:
    """Resolve the path to the `roc` compiler binary."""
    env_roc = os.environ.get("ROC")
    if env_roc:
        if os.sep in env_roc:
            return os.path.abspath(env_roc)
        found = shutil.which(env_roc)
        return found if found else env_roc

    repo = resolve_roc_repo()
    if repo is not None:
        cand = repo / "zig-out" / "bin" / "roc"
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)

    found = shutil.which("roc")
    if found:
        return found

    fallback = (repo or (MODELS_ROOT.parent / "roc")) / "zig-out" / "bin" / "roc"
    return str(fallback)


def resolve_fx_platform(roc: str | None = None) -> str | None:
    """Resolve `test/fx/platform/main.roc` for models that build FX apps."""
    env_fx = os.environ.get("FX_PLATFORM")
    if env_fx:
        return os.path.abspath(env_fx)
    repo = resolve_roc_repo(roc)
    if repo is not None:
        cand = repo / "test" / "fx" / "platform" / "main.roc"
        if cand.is_file():
            return str(cand)
    return None
