"""White-box compiler observation hooks (Python transport).

All dev_diagnostics environment variables and observation invocations live here
so models depend only on named observation points rather than compiler dump
mechanics.
"""

import os
import shutil
import subprocess
from typing import Mapping


def observe_lifted_ir(
    roc: str,
    src_path: str,
    work_dir: str,
    *,
    opt: str = "speed",
    lambda_sets: bool = True,
    timeout: int = 300,
) -> tuple[str, str]:
    """Compile `src_path` with Lifted IR (and optionally lambda-set) exports enabled.

    Returns `(status, combined_output)` where status is one of:
    `"ok"`, `"timeout"`, `"compiler-crash"`, or `"exit <rc>"`.
    """
    if os.path.isdir(work_dir):
        shutil.rmtree(work_dir)
    os.makedirs(work_dir)

    env = dict(os.environ)
    env["ROC_LIFTED_IR_EXPORT"] = work_dir
    if lambda_sets:
        env["ROC_LAMBDA_SET_EXPORT"] = work_dir

    with open(src_path, encoding="utf-8", errors="replace") as f:
        head = f.read(4000)
    is_app = "app [" in head or head.lstrip().startswith("app")
    if is_app:
        cmd = [
            roc,
            "build",
            "--no-cache",
            "--opt=" + opt,
            "--specialize=yes",
            "--output",
            os.path.join(work_dir, "app.bin"),
            src_path,
        ]
    else:
        cmd = [roc, "test", "--no-cache", "--opt=" + opt, "--specialize=yes", src_path]

    try:
        p = subprocess.run(
            cmd,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            cwd=os.path.dirname(os.path.abspath(src_path)),
        )
    except subprocess.TimeoutExpired:
        return "timeout", ""

    text = p.stdout + p.stderr
    with open(os.path.join(work_dir, "compile.log"), "w", encoding="utf-8") as f:
        f.write(" ".join(cmd) + "\n" + text)
    if p.returncode < 0 or "panic" in text or "invariant violated" in text:
        return "compiler-crash", text
    return ("ok" if p.returncode == 0 else f"exit {p.returncode}"), text


def observe_range_prove(
    roc: str,
    src_path: str,
    exe_path: str,
    *,
    timeout: int = 900,
) -> tuple[int | str, str, str]:
    """Build `src_path` at --opt=speed with range-prove observation enabled.

    Returns `(returncode_or_timeout, stdout, stderr)`.
    """
    env = dict(os.environ)
    env["ROC_RANGE_PROVE_DUMP"] = "1"
    cmd = [roc, "build", "--opt=speed", "--no-cache", f"--output={exe_path}", src_path]
    try:
        p = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            env=env,
            timeout=timeout,
            stdin=subprocess.DEVNULL,
        )
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return "timeout", "", ""


def boxy_verify_env(base_env: Mapping[str, str] | None = None, *, enabled: bool = True) -> dict[str, str]:
    """Return an environment with Boxy object-reuse verification toggled."""
    env = dict(os.environ if base_env is None else base_env)
    if enabled:
        env["ROC_VERIFY_BOXY_OBJECT_REUSE"] = "1"
    else:
        env.pop("ROC_VERIFY_BOXY_OBJECT_REUSE", None)
    return env


def boxy_trace_env(base_env: Mapping[str, str] | None = None) -> dict[str, str]:
    """Return an environment enabling Boxy work and hoist-root tracing."""
    env = dict(os.environ if base_env is None else base_env)
    env["ROC_TRACE_BOXY_WORK"] = "1"
    env["ROC_HOIST_ROOT_STATS"] = "1"
    return env
