"""Differential oracle driver for the `llvm-codegen-diff` formal model.

Called by `run.sh`; see README.md and RULES.md.

Checks four properties on every 2-module Roc program (Helper.roc + app.roc):
  L1: Clean compilation (`roc check --no-cache` + all selected configs) with
      `ROC_VERIFY_ARC=1` — no LLVM ISel SIGSEGV, bitcode error, ARC/codegen
      panic, invariant failure, or linker error.
  L2: Trap-free / crash-free execution across all selected configs (native exit
      code 0 with no signal/panic; wasm32 Node runner ok with no trap/panic).
  L3: Exact byte-for-byte output agreement across `ref_eval.py` (or fixture
      `expected.txt`) and all selected configs.
  L4: Exact memory balance `wasm_alloc_count == wasm_dealloc_count` on every
      wasm32 LLVM config (`wasm-speed`, `wasm-size-boxy`).

Commands:
  driver.py selftest [DIR...] [--configs a,b,...]
  driver.py check DIR... [--configs a,b,...]
  driver.py fuzz [N] [--seed S] [--cases K] [--configs a,b,...] [--no-reduce] [--keep]
  driver.py gen SEED [--target native|wasm] [--cases K]
  driver.py reduce SEED [--cases K] [--configs a,b,...]

Environment:
  ROC       compiler binary (resolved via ../../transport/roc_env.py or ROC)
  OUT       output directory (default: ./out)
  ZIG       zig binary for host.zig (default: zig)
  NODE      node binary for run_wasm.mjs (default: node)
  JOBS      parallel configs per program (default: 4)
  TIMEOUT   per-invocation timeout in seconds (default: 180)
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import os
import pickle
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

HERE = os.path.dirname(os.path.abspath(__file__))
TRANSPORT = os.path.abspath(os.path.join(HERE, "..", "..", "transport"))
if TRANSPORT not in sys.path:
    sys.path.insert(0, TRANSPORT)
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import roc_env  # noqa: E402
import ref_eval as ref  # noqa: E402
import gen  # noqa: E402

# Config name -> (kind, target, opt, specialize)
CONFIGS: dict[str, tuple[str, str, str, str]] = {
    "run-interp": ("run", "native", "interpreter", "no"),
    "dev": ("build", "native", "dev", "no"),
    "dev-spec": ("build", "native", "dev", "yes"),
    "speed": ("build", "native", "speed", "yes"),
    "speed-boxy": ("build", "native", "speed", "no"),
    "size": ("build", "native", "size", "yes"),
    "size-boxy": ("build", "native", "size", "no"),
    "wasm-speed": ("build", "wasm", "speed", "yes"),
    "wasm-size-boxy": ("build", "wasm", "size", "no"),
}
DEFAULT_CONFIGS = list(CONFIGS.keys())
TIMEOUT = int(os.environ.get("TIMEOUT", "180"))
JOBS = int(os.environ.get("JOBS", "4"))

SPECIFIC_PANIC_RE = re.compile(
    r"(thread\s+\S+\s+panic:|invariant violated|reached unreachable|segmentation fault|bus error|LLVM ERROR|Assertion `|invalid bitcode)",
    re.IGNORECASE,
)
PANIC_RE = re.compile(
    r"(thread\s+\S+\s+panic:|panic:|invariant violated|reached unreachable|internal compiler error|segmentation fault|bus error|LLVM ERROR)",
    re.IGNORECASE,
)


def roc_bin() -> str:
    return roc_env.resolve_roc()


def zig_bin() -> str:
    return os.environ.get("ZIG", "zig")


def node_bin() -> str:
    return os.environ.get("NODE", "node")


def out_dir() -> str:
    return os.environ.get("OUT", os.path.join(HERE, "out"))


def roc_proc_env() -> dict[str, str]:
    env = dict(os.environ)
    env["ROC_VERIFY_ARC"] = "1"
    return env


def tail_lines(s: str, n: int = 12) -> str:
    lines = [ln for ln in s.strip().splitlines() if ln.strip() and not ln.lstrip().startswith("at ")]
    return "\n".join(lines[-n:])


def panic_line(s: str) -> str | None:
    for ln in s.splitlines():
        if SPECIFIC_PANIC_RE.search(ln):
            return ln.strip()[:240]
    for ln in s.splitlines():
        if PANIC_RE.search(ln):
            return ln.strip()[:240]
    return None


def norm_detail(s: str) -> str:
    s = re.sub(r"\bthread\s+\d+\s+", "", s)
    s = re.sub(r"0x[0-9a-fA-F]+", "0xADDR", s)
    return s[:160]


# ---------------------------------------------------------------------------
# On-demand wasm32 host.wasm compilation (cached under <OUT>/host_cache/)
# ---------------------------------------------------------------------------

def ensure_host_wasm() -> str:
    """Compile platform/host.zig -> <OUT>/host_cache/host.wasm if missing or stale."""
    host_src = os.path.join(HERE, "platform", "host.zig")
    cache_dir = os.path.join(out_dir(), "host_cache")
    os.makedirs(cache_dir, exist_ok=True)
    host_wasm = os.path.join(cache_dir, "host.wasm")

    need_build = not os.path.isfile(host_wasm)
    if not need_build:
        try:
            need_build = os.path.getmtime(host_src) > os.path.getmtime(host_wasm)
        except OSError:
            need_build = True

    if not need_build:
        return host_wasm

    tmp_out = os.path.join(cache_dir, f"host.{os.getpid()}.wasm")
    cmd = [
        zig_bin(),
        "build-obj",
        "-target", "wasm32-freestanding",
        "-OReleaseSmall",
        "-fPIC",
        "-ffunction-sections",
        "-fdata-sections",
        "-fcompiler-rt",
        f"-femit-bin={tmp_out}",
        host_src,
    ]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=TIMEOUT)
    if p.returncode != 0 or not os.path.isfile(tmp_out):
        if os.path.exists(tmp_out):
            os.remove(tmp_out)
        raise RuntimeError(
            f"failed to compile platform/host.zig with {zig_bin()} (rc={p.returncode}):\n"
            f"{tail_lines(p.stdout + p.stderr, 20)}"
        )
    os.replace(tmp_out, host_wasm)
    return host_wasm


def stage_wasm_platform(dest_dir: str, host_wasm: str) -> None:
    pf_dir = os.path.join(dest_dir, "platform")
    tgt_dir = os.path.join(pf_dir, "targets", "wasm32")
    os.makedirs(tgt_dir, exist_ok=True)
    shutil.copy2(os.path.join(HERE, "platform", "main.roc"), os.path.join(pf_dir, "main.roc"))
    shutil.copy2(os.path.join(HERE, "platform", "Runtime.roc"), os.path.join(pf_dir, "Runtime.roc"))
    dest_host = os.path.join(tgt_dir, "host.wasm")
    if os.path.exists(dest_host):
        os.remove(dest_host)
    try:
        os.link(host_wasm, dest_host)
    except OSError:
        shutil.copy2(host_wasm, dest_host)


def needed_targets(configs: list[str]) -> tuple[str, ...]:
    tset = {CONFIGS[c][1] for c in configs}
    order = []
    if "native" in tset:
        order.append("native")
    if "wasm" in tset:
        order.append("wasm")
    return tuple(order)


def stage_program(prog: ref.Program, base_dir: str, host_wasm: str | None,
                  targets: tuple[str, ...]) -> tuple[dict[str, str], str]:
    em = gen.Emitter(prog)
    expected = ref.eval_program(prog, 0)
    dirs: dict[str, str] = {}
    for tgt in targets:
        d = os.path.abspath(os.path.join(base_dir, tgt))
        if os.path.isdir(d):
            shutil.rmtree(d)
        os.makedirs(d)
        for fname, src in em.files(tgt).items():
            with open(os.path.join(d, fname), "w", encoding="utf-8") as f:
                f.write(src)
        if tgt == "wasm":
            assert host_wasm is not None
            stage_wasm_platform(d, host_wasm)
        dirs[tgt] = d
    return dirs, expected


# ---------------------------------------------------------------------------
# Single-config execution
# ---------------------------------------------------------------------------

@dataclass
class RunResult:
    config: str
    target: str
    status: str  # "ok" | "L1:compile" | "L2:trap"
    output: str = ""
    allocs: int = -1
    deallocs: int = -1
    detail: str = ""


def run_roc_check(native_dir: str, strict_warnings: bool = True) -> tuple[bool, str]:
    cmd = [roc_bin(), "check", "--no-cache", "app.roc"]
    try:
        p = subprocess.run(
            cmd,
            cwd=native_dir,
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
            stdin=subprocess.DEVNULL,
            env=roc_proc_env(),
        )
    except subprocess.TimeoutExpired:
        return False, "roc check timeout"
    combined = (p.stdout + p.stderr).strip()
    pl = panic_line(combined)
    if pl:
        return False, f"panic: {pl}"
    if p.returncode < 0 or p.returncode >= 128:
        return False, f"signal rc={p.returncode} {tail_lines(combined)}"
    if p.returncode != 0:
        if strict_warnings:
            return False, f"rc={p.returncode} {tail_lines(combined)}"
        if p.returncode != 2:
            return False, f"rc={p.returncode} {tail_lines(combined)}"
    if strict_warnings and "warning" in combined.lower():
        return False, f"warnings found: {tail_lines(combined)}"
    return True, ""


def _strip_native_sentinel(raw: str) -> str:
    out = raw[:-1] if raw.endswith("\n") else raw
    if out.endswith("\x1eEND"):
        out = out[:-4]
    return out


def run_one_config(work_dir: str, config_name: str) -> RunResult:
    kind, target, opt, spec = CONFIGS[config_name]
    env = roc_proc_env()

    if kind == "run":
        cmd = [roc_bin(), f"--opt={opt}", f"--specialize={spec}", "--no-cache", "app.roc"]
        try:
            rp = subprocess.run(
                cmd,
                cwd=work_dir,
                capture_output=True,
                text=True,
                timeout=TIMEOUT,
                stdin=subprocess.DEVNULL,
                env=env,
            )
        except subprocess.TimeoutExpired:
            return RunResult(config_name, target, "L2:trap", detail="interpreter timeout")
        both = rp.stdout + rp.stderr
        pl = panic_line(rp.stderr) or panic_line(both)
        if pl:
            return RunResult(config_name, target, "L1:compile", detail=pl)
        if rp.returncode < 0 or rp.returncode >= 128:
            return RunResult(config_name, target, "L2:trap", detail=f"rc={rp.returncode} {tail_lines(both)}")
        if rp.returncode not in (0, 2):
            return RunResult(config_name, target, "L1:compile", detail=f"rc={rp.returncode} {tail_lines(both)}")
        return RunResult(config_name, target, "ok", output=_strip_native_sentinel(rp.stdout))

    ext = ".wasm" if target == "wasm" else ""
    bin_path = os.path.join(work_dir, f"out-{config_name}{ext}")
    if os.path.exists(bin_path):
        os.remove(bin_path)

    build_cmd = [roc_bin(), "build"]
    if target == "wasm":
        build_cmd.append("--target=wasm32")
    build_cmd.extend([
        f"--opt={opt}",
        f"--specialize={spec}",
        "--no-cache",
        f"--output={bin_path}",
        "app.roc",
    ])

    try:
        bp = subprocess.run(
            build_cmd,
            cwd=work_dir,
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
            stdin=subprocess.DEVNULL,
            env=env,
        )
    except subprocess.TimeoutExpired:
        if os.path.exists(bin_path):
            os.remove(bin_path)
        return RunResult(config_name, target, "L1:compile", detail="build timeout")

    both = bp.stdout + bp.stderr
    pl = panic_line(both)
    if pl:
        if os.path.exists(bin_path):
            os.remove(bin_path)
        return RunResult(config_name, target, "L1:compile", detail=pl)
    if bp.returncode < 0 or bp.returncode >= 128:
        if os.path.exists(bin_path):
            os.remove(bin_path)
        return RunResult(config_name, target, "L1:compile", detail=f"build signal rc={bp.returncode} {tail_lines(both)}")
    if bp.returncode != 0 or not os.path.isfile(bin_path):
        if os.path.exists(bin_path):
            os.remove(bin_path)
        return RunResult(config_name, target, "L1:compile", detail=f"rc={bp.returncode} {tail_lines(both)}")

    try:
        if target == "wasm":
            rp = subprocess.run(
                [node_bin(), os.path.join(HERE, "run_wasm.mjs"), bin_path],
                cwd=work_dir,
                capture_output=True,
                text=True,
                timeout=TIMEOUT,
                stdin=subprocess.DEVNULL,
            )
            raw = rp.stdout.strip()
            try:
                data = json.loads(raw) if raw else None
            except json.JSONDecodeError:
                data = None
            if rp.returncode != 0 or not isinstance(data, dict) or not data.get("ok"):
                if isinstance(data, dict) and data.get("error"):
                    err_kind = data.get("kind", "wasm_trap")
                    return RunResult(config_name, target, "L2:trap", detail=f"{err_kind}: {data['error']}")
                return RunResult(
                    config_name,
                    target,
                    "L2:trap",
                    detail=f"rc={rp.returncode} {tail_lines(rp.stderr + rp.stdout)}",
                )
            return RunResult(
                config_name,
                target,
                "ok",
                output=str(data["result"]),
                allocs=int(data["allocs"]),
                deallocs=int(data["deallocs"]),
            )
        else:
            rp = subprocess.run(
                [bin_path],
                cwd=work_dir,
                capture_output=True,
                text=True,
                timeout=TIMEOUT,
                stdin=subprocess.DEVNULL,
            )
            qboth = rp.stdout + rp.stderr
            qpl = panic_line(rp.stderr)
            if qpl:
                return RunResult(config_name, target, "L2:trap", detail=qpl)
            if rp.returncode != 0:
                return RunResult(
                    config_name,
                    target,
                    "L2:trap",
                    detail=f"native crash rc={rp.returncode} {tail_lines(qboth)}",
                )
            return RunResult(config_name, target, "ok", output=_strip_native_sentinel(rp.stdout))
    except subprocess.TimeoutExpired:
        return RunResult(config_name, target, "L2:trap", detail="execution timeout")
    finally:
        if os.path.exists(bin_path):
            try:
                os.remove(bin_path)
            except OSError:
                pass


# ---------------------------------------------------------------------------
# Property judgment (L1, L2, L3, L4)
# ---------------------------------------------------------------------------

@dataclass
class Judgment:
    passed: bool
    results: dict[str, RunResult]
    violations: list[tuple[str, str, str]]  # [(config, prop, detail)]
    ref_output: str | None


def diff_summary(want: str, got: str) -> str:
    wlines = want.splitlines()
    glines = got.splitlines()
    for i in range(max(len(wlines), len(glines))):
        wl = wlines[i] if i < len(wlines) else "<EOF>"
        gl = glines[i] if i < len(glines) else "<EOF>"
        if wl != gl:
            return f"line {i + 1}: expected {wl[:120]!r}, got {gl[:120]!r}"
    return f"byte mismatch: expected len={len(want)} {want[:100]!r}, got len={len(got)} {got[:100]!r}"


def judge_dirs(
    dirs: dict[str, str],
    configs: list[str],
    expected: str | None = None,
    check_roc_check: bool = True,
    strict_warnings: bool = True,
) -> Judgment:
    violations: list[tuple[str, str, str]] = []
    if check_roc_check and "native" in dirs:
        ok_chk, msg_chk = run_roc_check(dirs["native"], strict_warnings=strict_warnings)
        if not ok_chk:
            violations.append(("roc-check", "L1:check", msg_chk))

    with ThreadPoolExecutor(max_workers=min(JOBS, max(1, len(configs)))) as pool:
        futs = {c: pool.submit(run_one_config, dirs[CONFIGS[c][1]], c) for c in configs}
        results = {c: futs[c].result() for c in configs}

    for c in configs:
        r = results[c]
        if r.status != "ok":
            violations.append((c, r.status, r.detail))

    ref_output: str | None = expected
    if ref_output is None:
        for c in configs:
            if results[c].status == "ok":
                ref_output = results[c].output
                break

    if ref_output is not None:
        for c in configs:
            r = results[c]
            if r.status != "ok":
                continue
            if r.output != ref_output:
                violations.append((c, "L3:output-diff", diff_summary(ref_output, r.output)))

    for c in configs:
        if CONFIGS[c][1] != "wasm":
            continue
        r = results[c]
        if r.status != "ok":
            continue
        if r.allocs < 0 or r.deallocs < 0:
            violations.append((c, "L4:arc-imbalance", f"missing alloc counters (allocs={r.allocs}, deallocs={r.deallocs})"))
        elif r.allocs != r.deallocs:
            delta = r.allocs - r.deallocs
            violations.append((c, "L4:arc-imbalance", f"allocs={r.allocs} deallocs={r.deallocs} (delta={delta:+d})"))

    return Judgment(
        passed=(len(violations) == 0),
        results=results,
        violations=violations,
        ref_output=ref_output,
    )


def format_judgment(j: Judgment) -> str:
    lines: list[str] = []
    for c, r in j.results.items():
        if r.status == "ok":
            if r.target == "wasm":
                lines.append(f"  {c:16s} OK  allocs={r.allocs} deallocs={r.deallocs} len={len(r.output)}")
            else:
                lines.append(f"  {c:16s} OK  len={len(r.output)}")
        else:
            lines.append(f"  {c:16s} {r.status}  {r.detail}")
    if j.violations:
        lines.append("  Violations:")
        for c, prop, det in j.violations:
            lines.append(f"    - [{prop}] {c}: {det}")
    return "\n".join(lines)


def failure_signature(j: Judgment) -> set[tuple[str, str]]:
    """Coarse signature {(config, property)} preserved during reduction."""
    return {(c, prop) for c, prop, _ in j.violations}


# ---------------------------------------------------------------------------
# Fixture staging for `check DIR`
# ---------------------------------------------------------------------------

NATIVE_MAIN_RE = re.compile(
    r"\nmain!\s*(?::[^\n]+)?\n?main!\s*=\s*\|[^|]*\|\s*\{.*?\}\s*$",
    re.DOTALL,
)
NATIVE_MAIN_SIMPLE_RE = re.compile(
    r"\nmain!\s*=\s*\|[^|]*\|\s*\{.*?\}\s*$",
    re.DOTALL,
)


def native_app_to_wasm(src: str) -> str:
    body = NATIVE_MAIN_SIMPLE_RE.sub("", src)
    if body == src:
        body = NATIVE_MAIN_RE.sub("", src)
    header = 'app [main!] { pf: platform "./platform/main.roc" }\n\n'
    footer = "\n\nmain! : U64 => Str\nmain! = |seed| compute(seed)\n"
    return header + body.strip() + footer


def stage_fixture_dir(src_dir: str, work_base: str, host_wasm: str | None,
                      targets: tuple[str, ...]) -> tuple[dict[str, str], str | None]:
    src_dir = os.path.abspath(src_dir)
    expected_path = os.path.join(src_dir, "expected.txt")
    expected: str | None = None
    if os.path.isfile(expected_path):
        with open(expected_path, encoding="utf-8") as f:
            raw = f.read()
            expected = raw[:-1] if raw.endswith("\n") else raw

    roc_files = [
        fn for fn in os.listdir(src_dir)
        if fn.endswith(".roc") and os.path.isfile(os.path.join(src_dir, fn))
    ]
    if "app.roc" not in roc_files:
        raise RuntimeError(f"fixture {src_dir} is missing app.roc")

    dirs: dict[str, str] = {}
    for tgt in targets:
        d = os.path.abspath(os.path.join(work_base, tgt))
        if os.path.isdir(d):
            shutil.rmtree(d)
        os.makedirs(d)
        for fn in roc_files:
            if tgt == "wasm" and fn == "app.roc":
                custom_wasm = os.path.join(src_dir, "wasm", "app.roc")
                if os.path.isfile(custom_wasm):
                    shutil.copy2(custom_wasm, os.path.join(d, "app.roc"))
                else:
                    with open(os.path.join(src_dir, "app.roc"), encoding="utf-8") as f:
                        src = f.read()
                    with open(os.path.join(d, "app.roc"), "w", encoding="utf-8") as f:
                        f.write(native_app_to_wasm(src))
            else:
                shutil.copy2(os.path.join(src_dir, fn), os.path.join(d, fn))
        if tgt == "wasm":
            assert host_wasm is not None
            stage_wasm_platform(d, host_wasm)
        dirs[tgt] = d
    return dirs, expected


# ---------------------------------------------------------------------------
# Automatic case & Helper-function reducer
# ---------------------------------------------------------------------------

def _collect_called_helpers(node: Any, out: set[str]) -> None:
    if isinstance(node, ref.Call):
        if node.module == "Helper":
            out.add(node.fn_name)
        for a in node.args:
            _collect_called_helpers(a, out)
        return
    if isinstance(node, (tuple, list)):
        for x in node:
            _collect_called_helpers(x, out)
        return
    if hasattr(node, "__dataclass_fields__"):
        for fname in node.__dataclass_fields__:
            _collect_called_helpers(getattr(node, fname), out)


def prune_unused_helpers(prog: ref.Program) -> ref.Program:
    fn_map = {f.name: f for f in prog.helper_funcs}
    used: set[str] = set()
    for c in prog.cases:
        _collect_called_helpers(c.body, used)
    queue = list(used)
    while queue:
        fn_name = queue.pop()
        if fn_name not in fn_map:
            continue
        sub: set[str] = set()
        _collect_called_helpers(fn_map[fn_name].body, sub)
        for s in sub:
            if s not in used:
                used.add(s)
                queue.append(s)
    kept = tuple(f for f in prog.helper_funcs if f.name in used)
    return ref.Program(prog.seed, prog.types, kept, prog.cases)


def reduce_program(
    prog: ref.Program,
    initial_sig: set[tuple[str, str]],
    configs: list[str],
    host_wasm: str | None,
    save_dir: str,
) -> tuple[ref.Program, Judgment]:
    targets = needed_targets(configs)
    # Only re-run failing configs (plus one healthy oracle if L3 diff) during reduction for speed
    fail_cfgs = sorted({c for c, _ in initial_sig if c in CONFIGS})
    test_cfgs = fail_cfgs if fail_cfgs else list(configs)
    test_targets = needed_targets(test_cfgs)

    best = prog

    def still_fails(cand: ref.Program) -> Judgment | None:
        try:
            _ = ref.eval_program(cand, 0)
        except Exception:
            return None
        with tempfile.TemporaryDirectory(prefix="llvm-red-") as td:
            dirs, exp = stage_program(cand, td, host_wasm, test_targets)
            j = judge_dirs(dirs, test_cfgs, expected=exp, check_roc_check=False, strict_warnings=False)
            sig = failure_signature(j)
            if initial_sig.intersection(sig):
                return j
            return None

    # Phase 1: Greedy single-case isolation, then pairwise drop
    if len(best.cases) > 1:
        isolated = False
        for i in range(len(best.cases)):
            cand = prune_unused_helpers(ref.Program(best.seed, best.types, best.helper_funcs, (best.cases[i],)))
            if still_fails(cand) is not None:
                best = cand
                isolated = True
                break
        if not isolated:
            idx = 0
            while idx < len(best.cases) and len(best.cases) > 1:
                rem = best.cases[:idx] + best.cases[idx + 1:]
                cand = prune_unused_helpers(ref.Program(best.seed, best.types, best.helper_funcs, rem))
                if still_fails(cand) is not None:
                    best = cand
                else:
                    idx += 1

    # Phase 2: Prune unused Helper functions
    pruned = prune_unused_helpers(best)
    if len(pruned.helper_funcs) < len(best.helper_funcs) and still_fails(pruned) is not None:
        best = pruned

    # Final verification across ALL selected configs & save to save_dir
    if os.path.isdir(save_dir):
        shutil.rmtree(save_dir)
    os.makedirs(save_dir)

    em = gen.Emitter(best)
    for fn, src in em.files("native").items():
        with open(os.path.join(save_dir, fn), "w", encoding="utf-8") as f:
            f.write(src)
    os.makedirs(os.path.join(save_dir, "wasm"), exist_ok=True)
    for fn, src in em.files("wasm").items():
        with open(os.path.join(save_dir, "wasm", fn), "w", encoding="utf-8") as f:
            f.write(src)

    with tempfile.TemporaryDirectory(prefix="llvm-min-verify-") as td:
        dirs, exp = stage_program(best, td, host_wasm, targets)
        final_j = judge_dirs(dirs, configs, expected=exp, check_roc_check=True, strict_warnings=False)

    with open(os.path.join(save_dir, "expected.txt"), "w", encoding="utf-8") as f:
        f.write(exp + "\n")
    with open(os.path.join(save_dir, "verdicts.txt"), "w", encoding="utf-8") as f:
        f.write(format_judgment(final_j) + "\n")
    with open(os.path.join(save_dir, "prog.pickle"), "wb") as f:
        pickle.dump(best, f)
    return best, final_j


# ---------------------------------------------------------------------------
# CLI subcommands
# ---------------------------------------------------------------------------

def parse_configs(raw: str | None) -> list[str]:
    if not raw:
        return list(DEFAULT_CONFIGS)
    cfgs = [c.strip() for c in raw.split(",") if c.strip()]
    for c in cfgs:
        if c not in CONFIGS:
            raise SystemExit(f"unknown config {c!r}; valid: {', '.join(DEFAULT_CONFIGS)}")
    return cfgs


def save_full_failure(prog: ref.Program, exp: str, j: Judgment, dest_dir: str) -> None:
    os.makedirs(dest_dir, exist_ok=True)
    em = gen.Emitter(prog)
    for fn, src in em.files("native").items():
        with open(os.path.join(dest_dir, fn), "w", encoding="utf-8") as f:
            f.write(src)
    os.makedirs(os.path.join(dest_dir, "wasm"), exist_ok=True)
    for fn, src in em.files("wasm").items():
        with open(os.path.join(dest_dir, "wasm", fn), "w", encoding="utf-8") as f:
            f.write(src)
    with open(os.path.join(dest_dir, "expected.txt"), "w", encoding="utf-8") as f:
        f.write(exp + "\n")
    with open(os.path.join(dest_dir, "verdicts.txt"), "w", encoding="utf-8") as f:
        f.write(format_judgment(j) + "\n")
    with open(os.path.join(dest_dir, "prog.pickle"), "wb") as f:
        pickle.dump(prog, f)


def cmd_gen(args: argparse.Namespace) -> int:
    prog = gen.generate_program(args.seed, num_cases=args.cases)
    em = gen.Emitter(prog)
    files = em.files(args.target)
    exp = ref.eval_program(prog, 0)
    print("=== Helper.roc ===")
    print(files["Helper.roc"])
    print(f"=== app.roc ({args.target}) ===")
    print(files["app.roc"])
    print("=== expected (ref_eval.py) ===")
    print(exp)
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs)
    targets = needed_targets(configs)
    host_wasm = ensure_host_wasm() if "wasm" in targets else None

    failed = 0
    for d in args.dirs:
        name = os.path.basename(os.path.normpath(d))
        with tempfile.TemporaryDirectory(prefix=f"llvm-chk-{name}-") as td:
            dirs, exp = stage_fixture_dir(d, td, host_wasm, targets)
            j = judge_dirs(dirs, configs, expected=exp, check_roc_check=True, strict_warnings=True)
        status = "PASS" if j.passed else "FAIL"
        print(f"[{status}] fixture {name}")
        print(format_judgment(j))
        if not j.passed:
            failed += 1
    return 1 if failed else 0


def cmd_fuzz(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs)
    targets = needed_targets(configs)
    host_wasm = ensure_host_wasm() if "wasm" in targets else None

    n = args.count
    start_seed = args.seed
    passed = 0
    failed = 0
    failures_summary: list[tuple[int, list[tuple[str, str, str]]]] = []

    for offset in range(n):
        seed = start_seed + offset
        prog = gen.generate_program(seed, num_cases=args.cases)
        work_base = os.path.join(out_dir(), "fuzz", f"seed-{seed}")
        if args.keep:
            os.makedirs(work_base, exist_ok=True)
            dirs, exp = stage_program(prog, work_base, host_wasm, targets)
            j = judge_dirs(dirs, configs, expected=exp, check_roc_check=True, strict_warnings=True)
        else:
            with tempfile.TemporaryDirectory(prefix=f"llvm-fuzz-{seed}-") as td:
                dirs, exp = stage_program(prog, td, host_wasm, targets)
                j = judge_dirs(dirs, configs, expected=exp, check_roc_check=True, strict_warnings=True)

        if j.passed:
            passed += 1
            wasm_info = " ".join(
                f"{c}({j.results[c].allocs}/{j.results[c].deallocs})"
                for c in configs if CONFIGS[c][1] == "wasm"
            )
            print(f"[PASS] seed {seed} ({len(configs)} configs OK{(' ' + wasm_info) if wasm_info else ''})")
        else:
            failed += 1
            failures_summary.append((seed, j.violations))
            print(f"[FAIL] seed {seed}")
            print(format_judgment(j))
            save_full_failure(prog, exp, j, work_base)
            if not args.no_reduce:
                min_dir = os.path.join(work_base, "min")
                min_prog, min_j = reduce_program(prog, failure_signature(j), configs, host_wasm, min_dir)
                print(
                    f"  reduced -> {min_dir} "
                    f"({len(min_prog.cases)} case(s), {len(min_prog.helper_funcs)} helper(s), "
                    f"violations={len(min_j.violations)})"
                )

    print(f"\nfuzz summary: {passed}/{n} passed, {failed}/{n} failed (seeds {start_seed}..{start_seed + n - 1})")
    if failures_summary:
        print("Failure breakdown:")
        for seed, viols in failures_summary:
            for c, prop, det in viols:
                print(f"  seed {seed}: [{prop}] {c}: {det[:180]}")
    return 1 if failed else 0


def cmd_reduce(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs)
    targets = needed_targets(configs)
    host_wasm = ensure_host_wasm() if "wasm" in targets else None

    prog = gen.generate_program(args.seed, num_cases=args.cases)
    with tempfile.TemporaryDirectory(prefix=f"llvm-red-init-{args.seed}-") as td:
        dirs, exp = stage_program(prog, td, host_wasm, targets)
        j = judge_dirs(dirs, configs, expected=exp, check_roc_check=True, strict_warnings=True)
    if j.passed:
        print(f"seed {args.seed} passed all configs; nothing to reduce")
        return 0
    work_base = os.path.join(out_dir(), "fuzz", f"seed-{args.seed}")
    save_full_failure(prog, exp, j, work_base)
    min_dir = os.path.join(work_base, "min")
    min_prog, min_j = reduce_program(prog, failure_signature(j), configs, host_wasm, min_dir)
    print(f"reduced seed {args.seed} -> {min_dir} ({len(min_prog.cases)} case(s), {len(min_prog.helper_funcs)} helper(s))")
    print(format_judgment(min_j))
    return 0


def cmd_selftest(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs)
    targets = needed_targets(configs)
    host_wasm = ensure_host_wasm() if "wasm" in targets else None

    # 1. Pure-Python generator & ref_eval determinism & exactness sanity check
    p1 = gen.generate_program(101, num_cases=5)
    p2 = gen.generate_program(101, num_cases=5)
    e1 = ref.eval_program(p1, 0)
    e2 = ref.eval_program(p2, 0)
    if e1 != e2 or not e1:
        print("[FAIL] generator/ref_eval determinism check failed")
        return 1
    # Verify non-backtracking string pattern semantics directly in ref_eval
    assert ref.match_str_pat("pre1mid2end3end", ref.StrPat(("pre", "mid", "end"), ("a", "b"))) is None
    assert ref.match_str_pat("pre1mid2mid3end", ref.StrPat(("pre", "mid", "end"), ("a", "b"))) == {"a": "1", "b": "2mid3"}
    assert ref.match_str_pat("preXXmidYYmidZZ", ref.StrPat(("pre", "mid", ""), ("a", "b"))) == {"a": "XX", "b": "YYmidZZ"}
    assert ref.f32_binop("f_add", 0x80000000, 0x80000000) == 0x80000000  # -0.0 + -0.0 = -0.0
    assert ref.f32_binop("f_add", 0x80000000, 0x00000000) == 0x00000000  # -0.0 + +0.0 = +0.0
    print("[PASS] ref_eval + generator determinism & unit checks")

    failed = 0
    # 2. Static fixtures under tests/
    for d in args.dirs:
        name = os.path.basename(os.path.normpath(d))
        with tempfile.TemporaryDirectory(prefix=f"llvm-st-{name}-") as td:
            dirs, exp = stage_fixture_dir(d, td, host_wasm, targets)
            j = judge_dirs(dirs, configs, expected=exp, check_roc_check=True, strict_warnings=True)
        status = "PASS" if j.passed else "FAIL"
        print(f"[{status}] fixture {name}")
        print(format_judgment(j))
        if not j.passed:
            failed += 1

    # 3. 2-seed fuzz sanity check (cleaned up immediately on pass)
    for seed in (101, 102):
        prog = gen.generate_program(seed, num_cases=5)
        with tempfile.TemporaryDirectory(prefix=f"llvm-st-seed-{seed}-") as td:
            dirs, exp = stage_program(prog, td, host_wasm, targets)
            j = judge_dirs(dirs, configs, expected=exp, check_roc_check=True, strict_warnings=True)
        status = "PASS" if j.passed else "FAIL"
        print(f"[{status}] sanity seed {seed}")
        print(format_judgment(j))
        if not j.passed:
            failed += 1
            save_full_failure(prog, exp, j, os.path.join(out_dir(), "selftest", f"seed-{seed}"))

    return 1 if failed else 0


def main() -> int:
    ap = argparse.ArgumentParser(prog="driver.py")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_st = sub.add_parser("selftest")
    p_st.add_argument("dirs", nargs="*")
    p_st.add_argument("--configs", default=None)

    p_chk = sub.add_parser("check")
    p_chk.add_argument("dirs", nargs="+")
    p_chk.add_argument("--configs", default=None)

    p_fz = sub.add_parser("fuzz")
    p_fz.add_argument("count", nargs="?", type=int, default=20)
    p_fz.add_argument("--seed", type=int, default=1)
    p_fz.add_argument("--cases", type=int, default=5)
    p_fz.add_argument("--configs", default=None)
    p_fz.add_argument("--no-reduce", action="store_true")
    p_fz.add_argument("--keep", action="store_true")

    p_gn = sub.add_parser("gen")
    p_gn.add_argument("seed", type=int)
    p_gn.add_argument("--target", choices=("native", "wasm"), default="native")
    p_gn.add_argument("--cases", type=int, default=5)

    p_rd = sub.add_parser("reduce")
    p_rd.add_argument("seed", type=int)
    p_rd.add_argument("--cases", type=int, default=5)
    p_rd.add_argument("--configs", default=None)

    args = ap.parse_args()
    if args.cmd == "selftest":
        return cmd_selftest(args)
    if args.cmd == "check":
        return cmd_check(args)
    if args.cmd == "fuzz":
        return cmd_fuzz(args)
    if args.cmd == "gen":
        return cmd_gen(args)
    if args.cmd == "reduce":
        return cmd_reduce(args)
    return 2


if __name__ == "__main__":
    sys.exit(main())
