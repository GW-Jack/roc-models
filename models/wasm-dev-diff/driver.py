"""Driver for the wasm-dev-diff formal model. Called by run.sh; see README.md.

Checks four properties on every 2-module Roc program (Helper.roc + app.roc):
  W1: Build succeeds across wasm-dev, wasm-dev-spec, wasm-speed, wasm-size-boxy
      (plus native-dev and native-speed reference builds) without compiler panic
      or linker error.
  W2: Executing each .wasm in Node (run_wasm.mjs) succeeds without WebAssembly
      trap, OOB memory access, unreachable, or roc_panic.
  W3: Every wasm config's returned Str matches the native reference byte-for-byte.
  W4: Memory balance on every wasm config: wasm_alloc_count == wasm_dealloc_count.

Commands:
  driver.py selftest [DIR...] [--configs a,b,...]
  driver.py fuzz [N] [--seed S] [--configs a,b,...] [--no-reduce] [--keep]
  driver.py gen SEED [--target native|wasm] [--collapse]
  driver.py check DIR... [--configs a,b,...]
  driver.py reduce SEED [--configs a,b,...]

Environment: ROC (compiler), OUT (output dir), ZIG (default `zig`),
             NODE (default `node`), JOBS (default 4).
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from typing import Any

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen  # noqa: E402

# Config name -> (target, opt, specialize)
CONFIGS: dict[str, tuple[str, str, str]] = {
    "native-dev": ("native", "dev", "no"),
    "native-speed": ("native", "speed", "yes"),
    "wasm-dev": ("wasm", "dev", "no"),
    "wasm-dev-spec": ("wasm", "dev", "yes"),
    "wasm-speed": ("wasm", "speed", "yes"),
    "wasm-size-boxy": ("wasm", "size", "no"),
}
DEFAULT_CONFIGS = list(CONFIGS.keys())
TIMEOUT = 120
JOBS = int(os.environ.get("JOBS", "4"))


def roc_bin() -> str:
    return os.environ["ROC"]


def zig_bin() -> str:
    return os.environ.get("ZIG", "zig")


def node_bin() -> str:
    return os.environ.get("NODE", "node")


def out_dir() -> str:
    return os.environ.get("OUT", os.path.join(HERE, "out"))


def tail_lines(s: str, n: int = 8) -> str:
    lines = [ln for ln in s.strip().splitlines() if ln.strip() and not ln.lstrip().startswith("at ")]
    return "\n".join(lines[-n:])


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
    """Populate dest_dir/platform/ with copied .roc sources and linked host.wasm."""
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


def stage_program(prog: gen.Program, base_dir: str, host_wasm: str,
                  targets: tuple[str, ...] = ("native", "wasm"),
                  collapse: bool = False) -> dict[str, str]:
    em = gen.Emitter(prog, collapse=collapse)
    dirs: dict[str, str] = {}
    for tgt in targets:
        d = os.path.abspath(os.path.join(base_dir, tgt))
        if os.path.isdir(d):
            shutil.rmtree(d)
        os.makedirs(d)
        for fname, src in em.files(tgt).items():
            with open(os.path.join(d, fname), "w") as f:
                f.write(src)
        if tgt == "wasm":
            stage_wasm_platform(d, host_wasm)
        dirs[tgt] = d
    return dirs


# ---------------------------------------------------------------------------
# Single-config execution
# ---------------------------------------------------------------------------

@dataclass
class RunResult:
    config: str
    target: str
    status: str  # "ok" | "W1:build" | "W2:trap"
    output: str = ""
    allocs: int = -1
    deallocs: int = -1
    detail: str = ""


def run_roc_check(native_dir: str, strict_warnings: bool = True) -> tuple[bool, str]:
    cmd = [roc_bin(), "check", "--no-cache", "app.roc"]
    try:
        p = subprocess.run(cmd, cwd=native_dir, capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return False, "roc check timeout"
    combined = (p.stdout + p.stderr).strip()
    if p.returncode != 0:
        if strict_warnings:
            return False, f"rc={p.returncode} {tail_lines(combined)}"
        # rc=2 in roc check means warnings only, 0 errors
        if p.returncode != 2:
            return False, f"rc={p.returncode} {tail_lines(combined)}"
    if strict_warnings and "warning" in combined.lower():
        return False, f"warnings found: {tail_lines(combined)}"
    return True, ""


def run_one_config(work_dir: str, config_name: str) -> RunResult:
    target, opt, spec = CONFIGS[config_name]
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
        )
    except subprocess.TimeoutExpired:
        return RunResult(config_name, target, "W1:build", detail="build timeout")

    if bp.returncode != 0 or not os.path.isfile(bin_path):
        return RunResult(
            config_name,
            target,
            "W1:build",
            detail=f"rc={bp.returncode} {tail_lines(bp.stdout + bp.stderr)}",
        )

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
            os.remove(bin_path)
            raw = rp.stdout.strip()
            try:
                data = json.loads(raw) if raw else None
            except json.JSONDecodeError:
                data = None
            if rp.returncode != 0 or not isinstance(data, dict) or not data.get("ok"):
                if isinstance(data, dict) and data.get("error"):
                    err_kind = data.get("kind", "wasm_trap")
                    return RunResult(config_name, target, "W2:trap", detail=f"{err_kind}: {data['error']}")
                return RunResult(
                    config_name,
                    target,
                    "W2:trap",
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
            os.remove(bin_path)
            if rp.returncode != 0:
                return RunResult(
                    config_name,
                    target,
                    "W2:trap",
                    detail=f"native crash rc={rp.returncode} {tail_lines(rp.stderr + rp.stdout)}",
                )
            # Native `echo!(...)` suppresses adding a trailing newline if the input
            # already ends with `\n`, so generated programs append a `\x1eEND` sentinel
            # before echoing; static fixtures without the sentinel strip one `\n`.
            out = rp.stdout[:-1] if rp.stdout.endswith("\n") else rp.stdout
            if out.endswith("\x1eEND"):
                out = out[:-4]
            return RunResult(config_name, target, "ok", output=out)
    except subprocess.TimeoutExpired:
        if os.path.exists(bin_path):
            os.remove(bin_path)
        return RunResult(config_name, target, "W2:trap", detail="execution timeout")


# ---------------------------------------------------------------------------
# Property judgment (W1, W2, W3, W4)
# ---------------------------------------------------------------------------

@dataclass
class Judgment:
    passed: bool
    results: dict[str, RunResult]
    violations: list[tuple[str, str, str]]  # [(config, prop, detail)]
    ref_output: str | None


def judge_dirs(
    dirs: dict[str, str],
    configs: list[str],
    expected: str | None = None,
) -> Judgment:
    with ThreadPoolExecutor(max_workers=min(JOBS, max(1, len(configs)))) as pool:
        futs = {c: pool.submit(run_one_config, dirs[CONFIGS[c][0]], c) for c in configs}
        results = {c: futs[c].result() for c in configs}

    violations: list[tuple[str, str, str]] = []

    # W1 / W2 failures
    for c in configs:
        r = results[c]
        if r.status != "ok":
            violations.append((c, r.status, r.detail))

    # Determine reference output for W3
    native_ok = [results[c] for c in configs if CONFIGS[c][0] == "native" and results[c].status == "ok"]
    ref_output: str | None = expected
    if ref_output is None and native_ok:
        ref_output = native_ok[0].output
    elif ref_output is None:
        wasm_ok = [results[c] for c in configs if CONFIGS[c][0] == "wasm" and results[c].status == "ok"]
        if wasm_ok:
            ref_output = wasm_ok[0].output

    # Check native-dev vs native-speed agreement (or against expected)
    if ref_output is not None:
        for r in native_ok:
            if r.output != ref_output:
                violations.append((
                    r.config,
                    "W3:output-diff",
                    diff_summary(ref_output, r.output),
                ))

    # W3 & W4 on every wasm config
    for c in configs:
        if CONFIGS[c][0] != "wasm":
            continue
        r = results[c]
        if r.status != "ok":
            continue
        if ref_output is not None and r.output != ref_output:
            violations.append((c, "W3:output-diff", diff_summary(ref_output, r.output)))
        if r.allocs < 0 or r.deallocs < 0:
            violations.append((c, "W4:arc-imbalance", f"missing alloc counters (allocs={r.allocs}, deallocs={r.deallocs})"))
        elif r.allocs != r.deallocs:
            delta = r.allocs - r.deallocs
            violations.append((
                c,
                "W4:arc-imbalance",
                f"allocs={r.allocs} deallocs={r.deallocs} (delta={delta:+d})",
            ))

    return Judgment(
        passed=(len(violations) == 0),
        results=results,
        violations=violations,
        ref_output=ref_output,
    )


def diff_summary(want: str, got: str) -> str:
    wlines = want.splitlines()
    glines = got.splitlines()
    for i in range(max(len(wlines), len(glines))):
        wl = wlines[i] if i < len(wlines) else "<EOF>"
        gl = glines[i] if i < len(glines) else "<EOF>"
        if wl != gl:
            return f"line {i + 1}: expected {wl[:120]!r}, got {gl[:120]!r}"
    return f"byte mismatch: expected {want[:120]!r}, got {got[:120]!r}"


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
    """Convert a headerless native app.roc defining `compute : U64 -> Str` into a wasm platform app."""
    body = NATIVE_MAIN_SIMPLE_RE.sub("", src)
    if body == src:
        body = NATIVE_MAIN_RE.sub("", src)
    header = 'app [main!] { pf: platform "./platform/main.roc" }\n\n'
    footer = "\n\nmain! : U64 => Str\nmain! = |seed| compute(seed)\n"
    return header + body.strip() + footer


def stage_fixture_dir(src_dir: str, work_base: str, host_wasm: str,
                      targets: tuple[str, ...]) -> tuple[dict[str, str], str | None]:
    src_dir = os.path.abspath(src_dir)
    expected_path = os.path.join(src_dir, "expected.txt")
    expected: str | None = None
    if os.path.isfile(expected_path):
        with open(expected_path) as f:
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
                    with open(os.path.join(src_dir, "app.roc")) as f:
                        src = f.read()
                    with open(os.path.join(d, "app.roc"), "w") as f:
                        f.write(native_app_to_wasm(src))
            else:
                shutil.copy2(os.path.join(src_dir, fn), os.path.join(d, fn))
        if tgt == "wasm":
            stage_wasm_platform(d, host_wasm)
        dirs[tgt] = d
    return dirs, expected


# ---------------------------------------------------------------------------
# AST Reducer for failing generated programs
# ---------------------------------------------------------------------------

def prune_unused_defs(prog: gen.Program) -> gen.Program:
    """Keep only defs transitively reachable from prog.outputs (preserving mutual groups)."""
    p = gen.clone_program(prog)
    by = p.by_name()
    need: set[str] = set()
    queue: list[str] = []
    for _, e in p.outputs:
        for fn in gen.called_fns(e):
            if fn not in need:
                need.add(fn)
                queue.append(fn)
    while queue:
        cur = queue.pop()
        d = by.get(cur)
        if d is None:
            continue
        for member in d.group:
            if member not in need:
                need.add(member)
                queue.append(member)
        if d.body is not None:
            for fn in gen.called_fns(d.body):
                if fn not in need:
                    need.add(fn)
                    queue.append(fn)
    p.helper_defs = [d for d in p.helper_defs if d.name in need]
    p.app_defs = [d for d in p.app_defs if d.name in need]
    return p


def simple_lit_for(ty: str, wide_fields: list[tuple[str, str]]) -> Any | None:
    if ty == gen.U8:
        return ("lit", gen.U8, 0)
    if ty == gen.U64:
        return ("lit", gen.U64, 0)
    if ty == gen.I64:
        return ("lit", gen.I64, 0)
    if ty == gen.U128:
        return ("lit", gen.U128, 0)
    if ty == gen.I128:
        return ("lit", gen.I128, 0)
    if ty == gen.DEC:
        return ("lit", gen.DEC, "0.0")
    if ty == gen.BOOL:
        return ("lit", gen.BOOL, False)
    if ty == gen.STR:
        return ("lit", gen.STR, "")
    if ty == gen.BZST:
        return ("bzst_new",)
    if ty == gen.CHAIN:
        return ("chain_nil",)
    if ty == gen.TREE:
        return ("tree_leaf", ("lit", gen.U8, 0), ("lit", gen.U128, 0))
    if ty == gen.LU64:
        return ("list", gen.U64, [])
    if ty == gen.LSTR:
        return ("list", gen.STR, [])
    if ty == gen.LLU8:
        return ("list", "List(U8)", [])
    if ty == gen.DSTR:
        return ("dict_empty", gen.DSTR)
    if ty == gen.DITEM:
        return ("dict_empty", gen.DITEM)
    return None


def replace_at_path(e: Any, path: tuple[Any, ...], repl: Any) -> Any:
    if not path:
        return repl
    step = path[0]
    lst = list(e)
    if isinstance(step, tuple):
        sub = list(lst[step[0]])
        sub[step[1]] = replace_at_path(sub[step[1]], path[1:], repl)
        lst[step[0]] = sub
    else:
        lst[step] = replace_at_path(lst[step], path[1:], repl)
    return tuple(lst)


def expr_size(e: Any) -> int:
    return sum(1 for _ in gen.walk_expr(e))


def fail_signature(j: Judgment) -> frozenset[tuple[str, str]]:
    return frozenset((c, prop) for c, prop, _ in j.violations)


def reduce_program(
    prog: gen.Program,
    initial_sig: frozenset[tuple[str, str]],
    configs: list[str],
    host_wasm: str,
    save_dir: str,
) -> tuple[gen.Program, Judgment, bool]:
    """Shrink a failing Program while preserving at least one original violation."""
    targets = tuple(sorted({CONFIGS[c][0] for c in configs}))
    best = prune_unused_defs(prog)
    best_j: Judgment | None = None

    with tempfile.TemporaryDirectory(prefix="wasm_reduce_") as tmp:
        def test(cand: gen.Program, collapse: bool = False) -> Judgment | None:
            dirs = stage_program(cand, tmp, host_wasm, targets=targets, collapse=collapse)
            if "native" in dirs:
                ok_chk, _ = run_roc_check(dirs["native"], strict_warnings=False)
                if not ok_chk:
                    return None
            j = judge_dirs(dirs, configs)
            sig = fail_signature(j)
            if sig & initial_sig:
                return j
            return None

        # Phase 1: Isolate single failing output (or minimal subset)
        if len(best.outputs) > 1:
            found_single = False
            for idx in range(len(best.outputs)):
                cand = gen.clone_program(best)
                cand.outputs = [cand.outputs[idx]]
                cand = prune_unused_defs(cand)
                j = test(cand)
                if j is not None:
                    best = cand
                    best_j = j
                    found_single = True
                    break
            if not found_single:
                # Greedy drop outputs
                i = 0
                while i < len(best.outputs) and len(best.outputs) > 1:
                    cand = gen.clone_program(best)
                    cand.outputs.pop(i)
                    cand = prune_unused_defs(cand)
                    j = test(cand)
                    if j is not None:
                        best = cand
                        best_j = j
                    else:
                        i += 1

        # Phase 2: Try turning off return_slice
        if best.return_slice:
            cand = gen.clone_program(best)
            cand.return_slice = False
            j = test(cand)
            if j is not None:
                best = cand
                best_j = j

        # Phase 3: Shrink expressions inside outputs (replace large subtrees with literals / branches)
        for out_idx in range(len(best.outputs)):
            changed = True
            budget = 40
            while changed and budget > 0:
                changed = False
                ty, root = best.outputs[out_idx]
                candidates: list[Any] = []
                # Try direct sub-expressions for if/let/match
                if root[0] == "let":
                    candidates.append(root[4])
                elif root[0] == "if":
                    candidates.extend([root[2], root[3]])
                elif root[0] == "match_chain":
                    candidates.extend([root[2], root[6]])
                elif root[0] == "match_tree":
                    candidates.extend([root[4], root[8]])
                elif root[0] == "match_note":
                    candidates.extend([root[3], root[6]])
                elif root[0] == "match_list_rest":
                    candidates.extend([root[6], root[9], root[10]])
                elif root[0] == "match_str_pat":
                    candidates.extend([root[6], root[8]])

                # Also try shrinking list literals & integer counters along top-level children
                for step, ch in gen.iter_expr_children(root):
                    if isinstance(ch, tuple) and ch[0] == "lit" and ch[1] == gen.U64 and ch[2] > 1:
                        candidates.append(replace_at_path(root, (step,), ("lit", gen.U64, ch[2] // 2)))
                    elif isinstance(ch, tuple) and ch[0] == "list" and len(ch[2]) > 1:
                        candidates.append(replace_at_path(root, (step,), ("list", ch[1], ch[2][:1])))
                    elif isinstance(ch, tuple) and expr_size(ch) > 2:
                        # Try replacing child if it's a known simple-type constructor
                        if ch[0] in ("str_concat", "str_drop_pfx", "str_drop_sfx", "str_trim"):
                            candidates.append(replace_at_path(root, (step,), ("lit", gen.STR, "x")))
                        elif ch[0] in ("list_append", "list_concat", "list_drop_last", "list_drop_first", "list_rev"):
                            candidates.append(replace_at_path(root, (step,), ch[1]))

                for cand_expr in candidates:
                    budget -= 1
                    if budget <= 0:
                        break
                    cand = gen.clone_program(best)
                    cand.outputs[out_idx] = (ty, cand_expr)
                    cand = prune_unused_defs(cand)
                    j = test(cand)
                    if j is not None:
                        best = cand
                        best_j = j
                        changed = True
                        break

        # Phase 4: Check whether collapsing Helper.roc into app.roc preserves the failure
        collapsed_j = test(best, collapse=True)
        cross_module_only = (collapsed_j is None)

        if best_j is None:
            dirs = stage_program(best, tmp, host_wasm, targets=targets, collapse=False)
            best_j = judge_dirs(dirs, configs)

    # Save minimized repro
    if os.path.isdir(save_dir):
        shutil.rmtree(save_dir)
    os.makedirs(save_dir)
    em = gen.Emitter(best, collapse=False)
    for fname, src in em.files("native").items():
        with open(os.path.join(save_dir, fname), "w") as f:
            f.write(src)
    os.makedirs(os.path.join(save_dir, "wasm"), exist_ok=True)
    with open(os.path.join(save_dir, "wasm", "app.roc"), "w") as f:
        f.write(em.files("wasm")["app.roc"])
    with open(os.path.join(save_dir, "report.txt"), "w") as f:
        f.write(f"seed: {prog.seed}\n")
        f.write(f"cross-module-only: {'yes' if cross_module_only else 'no'}\n")
        f.write(f"outputs: {len(best.outputs)}\n")
        f.write(f"helper_defs: {[d.name for d in best.helper_defs]}\n")
        f.write(f"app_defs: {[d.name for d in best.app_defs]}\n\n")
        f.write(format_judgment(best_j) + "\n")

    return best, best_j, cross_module_only


# ---------------------------------------------------------------------------
# Commands
# ---------------------------------------------------------------------------

def parse_configs(raw: str | None) -> list[str]:
    if not raw:
        return list(DEFAULT_CONFIGS)
    out = [c.strip() for c in raw.split(",") if c.strip()]
    for c in out:
        if c not in CONFIGS:
            raise SystemExit(f"unknown config: {c} (choices: {', '.join(CONFIGS)})")
    return out


def cmd_gen(args: argparse.Namespace) -> int:
    prog = gen.generate(args.seed)
    em = gen.Emitter(prog, collapse=args.collapse)
    files = em.files(args.target)
    for fname, src in files.items():
        print(f"=== {fname} ({args.target}) ===")
        print(src)
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs)
    targets = tuple(sorted({CONFIGS[c][0] for c in configs}))
    host_wasm = ensure_host_wasm()
    any_fail = False

    for dpath in args.dirs:
        name = os.path.basename(os.path.normpath(dpath))
        work = os.path.join(out_dir(), "check", name)
        dirs, expected = stage_fixture_dir(dpath, work, host_wasm, targets)

        known_path = os.path.join(dpath, "known.txt")
        known_bad: set[str] = set()
        if os.path.isfile(known_path):
            with open(known_path) as f:
                known_bad = {ln.strip() for ln in f if ln.strip() and not ln.strip().startswith("#")}

        if "native" in dirs:
            ok_chk, chk_msg = run_roc_check(dirs["native"], strict_warnings=False)
            if not ok_chk:
                print(f"FAIL {name}: roc check failed: {chk_msg}")
                any_fail = True
                continue

        j = judge_dirs(dirs, configs, expected=expected)
        viol_configs = {c for c, _, _ in j.violations}
        unexpected = viol_configs - known_bad
        fixed_known = known_bad - viol_configs
        if unexpected or fixed_known:
            print(f"FAIL {name}:")
            print(format_judgment(j))
            if fixed_known:
                print(f"  NOTE: configs listed in known.txt now pass: {sorted(fixed_known)}")
            any_fail = True
        else:
            wasm_info = " ".join(
                f"{c}={j.results[c].allocs}/{j.results[c].deallocs}"
                for c in configs
                if CONFIGS[c][0] == "wasm" and j.results[c].status == "ok"
            )
            print(f"PASS {name} ({wasm_info})")

    return 1 if any_fail else 0


def cmd_fuzz(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs)
    targets = tuple(sorted({CONFIGS[c][0] for c in configs}))
    host_wasm = ensure_host_wasm()
    fuzz_root = os.path.join(out_dir(), "fuzz")
    os.makedirs(fuzz_root, exist_ok=True)

    passed = 0
    failed = 0
    gen_errors = 0

    for i in range(args.count):
        seed = args.seed + i
        prog = gen.generate(seed)
        seed_dir = os.path.join(fuzz_root, str(seed))
        dirs = stage_program(prog, seed_dir, host_wasm, targets=targets)

        if "native" in dirs:
            ok_chk, chk_msg = run_roc_check(dirs["native"], strict_warnings=True)
            if not ok_chk:
                print(f"GEN-ERR seed {seed}: roc check failed: {chk_msg}")
                gen_errors += 1
                continue

        j = judge_dirs(dirs, configs)
        if j.passed:
            passed += 1
            wasm_info = " ".join(
                f"{c}={j.results[c].allocs}/{j.results[c].deallocs}"
                for c in configs
                if CONFIGS[c][0] == "wasm"
            )
            print(f"PASS seed {seed} ({wasm_info})")
            if not args.keep:
                shutil.rmtree(seed_dir, ignore_errors=True)
        else:
            failed += 1
            print(f"FAIL seed {seed}:")
            print(format_judgment(j))
            if not args.no_reduce:
                min_dir = os.path.join(seed_dir, "min")
                _, mj, xmod = reduce_program(prog, fail_signature(j), configs, host_wasm, min_dir)
                print(f"  reduced -> {min_dir} (cross-module-only={'yes' if xmod else 'no'})")
                print(format_judgment(mj))

    print(f"\nFuzz summary: {passed} passed, {failed} failed, {gen_errors} generator errors (seeds {args.seed}..{args.seed + args.count - 1})")
    return 1 if (failed > 0 or gen_errors > 0) else 0


def cmd_reduce(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs)
    targets = tuple(sorted({CONFIGS[c][0] for c in configs}))
    host_wasm = ensure_host_wasm()
    prog = gen.generate(args.seed)
    seed_dir = os.path.join(out_dir(), "fuzz", str(args.seed))
    dirs = stage_program(prog, seed_dir, host_wasm, targets=targets)
    j = judge_dirs(dirs, configs)
    if j.passed:
        print(f"seed {args.seed} passes all selected configs; nothing to reduce")
        return 0
    min_dir = os.path.join(seed_dir, "min")
    _, mj, xmod = reduce_program(prog, fail_signature(j), configs, host_wasm, min_dir)
    print(f"reduced seed {args.seed} -> {min_dir} (cross-module-only={'yes' if xmod else 'no'})")
    print(format_judgment(mj))
    return 0


def cmd_selftest(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs)
    targets = tuple(sorted({CONFIGS[c][0] for c in configs}))
    print("1. Compiling self-contained wasm32 host...")
    host_wasm = ensure_host_wasm()
    print(f"   host.wasm ready: {host_wasm}")

    print("2. Checking generator zero-warning validity (3 seeds)...")
    with tempfile.TemporaryDirectory(prefix="wasm_genchk_") as tmp:
        for s in (101, 102, 103):
            prog = gen.generate(s)
            dirs = stage_program(prog, os.path.join(tmp, str(s)), host_wasm, targets=("native",))
            ok_chk, msg = run_roc_check(dirs["native"], strict_warnings=True)
            if not ok_chk:
                print(f"FAIL generator check on seed {s}: {msg}")
                return 1
    print("   generator check OK")

    if args.dirs:
        print(f"3. Running {len(args.dirs)} selftest fixtures across {len(configs)} configs...")
        check_ns = argparse.Namespace(dirs=args.dirs, configs=args.configs)
        rc = cmd_check(check_ns)
        if rc != 0:
            return rc

    print("4. Running 2-seed fuzz sanity batch...")
    fuzz_ns = argparse.Namespace(count=2, seed=101, configs=args.configs, no_reduce=True, keep=False)
    rc = cmd_fuzz(fuzz_ns)
    if rc != 0:
        return rc

    return 0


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
    p_fz.add_argument("count", nargs="?", type=int, default=15)
    p_fz.add_argument("--seed", type=int, default=1)
    p_fz.add_argument("--configs", default=None)
    p_fz.add_argument("--no-reduce", action="store_true")
    p_fz.add_argument("--keep", action="store_true")

    p_gn = sub.add_parser("gen")
    p_gn.add_argument("seed", type=int)
    p_gn.add_argument("--target", choices=["native", "wasm"], default="native")
    p_gn.add_argument("--collapse", action="store_true")

    p_rd = sub.add_parser("reduce")
    p_rd.add_argument("seed", type=int)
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
    raise SystemExit(main())
