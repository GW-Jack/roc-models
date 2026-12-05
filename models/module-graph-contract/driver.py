"""Differential oracle driver for the `module-graph-contract` formal model.

Called by `run.sh`; see README.md and RULES.md.

  driver.py selftest [DIR...] [--configs a,b] [--m2-configs a,b]
  driver.py check TARGET... [--configs a,b] [--m2-configs a,b]
  driver.py fuzz [N] [--seed S] [--cases K] [--configs a,b] [--m2-configs a,b] [--keep] [--no-reduce] [--no-m2] [--no-m3]
  driver.py gen SEED [--cases K] [--mutate]
  driver.py reduce SEED [--cases K] [--configs a,b] [--m2-configs a,b]

Judgments:
  M1: Clean multi-module diamond semantics match `ref_eval.py` across `roc check` and all 5 configs
      (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`) with zero panics/errors/mismatches.
  M2: Warm-cache incremental rebuild after mutating 1-2 modules (`Base`, `Left`, `Right`, `Mid`,
      `Leaf`, `app`) produces the exact same output as a clean `--no-cache` build and `ref_eval.py`
      across both `dev` and `speed` (plus `roc check`).
  M3: Encapsulation check verifies `roc check --no-cache` rejects every unauthorized access to
      opaque `::` type internals from outside the defining module without ever panicking.

Environment:
  ROC       compiler binary (resolved via ../../transport/roc_env.py)
  OUT       output directory (default: ./out)
  JOBS      parallelism (default: 3)
  TIMEOUT   per-invocation timeout in seconds (default: 180)
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
import os
import pickle
import random
import re
import shutil
import subprocess
import sys
import time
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


# name -> (kind, opt, specialize)
CONFIGS: dict[str, tuple[str, str, str]] = {
    "run-interp": ("run", "interpreter", "no"),
    "dev": ("build", "dev", "no"),
    "dev-spec": ("build", "dev", "yes"),
    "speed": ("build", "speed", "yes"),
    "speed-boxy": ("build", "speed", "no"),
}
DEFAULT_CONFIGS = list(CONFIGS)
DEFAULT_M2_CONFIGS = ["dev", "speed"]
TIMEOUT = int(os.environ.get("TIMEOUT", "180"))
JOBS = int(os.environ.get("JOBS", "3"))

SPECIFIC_PANIC_RE = re.compile(
    r"(thread\s+\S+\s+panic:|invariant violated|reached unreachable|segmentation fault|bus error)",
    re.IGNORECASE,
)
PANIC_RE = re.compile(
    r"(thread\s+\S+\s+panic:|panic:|invariant violated|reached unreachable|internal compiler error|segmentation fault|bus error)",
    re.IGNORECASE,
)


def roc() -> str:
    return roc_env.resolve_roc()


def out_dir() -> str:
    return os.environ.get("OUT", os.path.join(HERE, "out"))


def tail(s: str, n: int = 18) -> str:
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


def write_files(base: str, files: dict[str, str], mtime: float | None = None) -> None:
    if os.path.isdir(base):
        shutil.rmtree(base)
    os.makedirs(base)
    for name, text in files.items():
        path = os.path.join(base, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(text)
        if mtime is not None:
            os.utime(path, (mtime, mtime))


def update_changed_files(base: str, files: dict[str, str], changed: tuple[str, ...]) -> None:
    """Overwrite only `changed` files in `base`, leaving untouched files' mtimes intact."""
    now = time.time()
    for name in changed:
        path = os.path.join(base, name)
        if name in files:
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(files[name])
            os.utime(path, (now, now))
        elif os.path.exists(path):
            os.remove(path)


def env_for_cache(cache_dir: str | None) -> dict[str, str]:
    env = dict(os.environ)
    if cache_dir is not None:
        env["ROC_CACHE_DIR"] = cache_dir
        env["XDG_CACHE_HOME"] = os.path.join(cache_dir, "xdg")
    return env


# ---------------------------------------------------------------------------
# Compiler execution helpers
# ---------------------------------------------------------------------------

def roc_check(
    work_dir: str,
    app_name: str = "app.roc",
    *,
    cache_dir: str | None = None,
) -> tuple[str, str]:
    """Run `roc check`. Returns ('ok', out) | ('error', msg) | ('panic', msg)."""
    cmd = [roc(), "check"]
    if cache_dir is None:
        cmd.append("--no-cache")
    cmd.append(app_name)
    try:
        p = subprocess.run(
            cmd,
            cwd=work_dir,
            env=env_for_cache(cache_dir),
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
            stdin=subprocess.DEVNULL,
        )
    except subprocess.TimeoutExpired:
        return ("panic", "timeout during roc check")
    both = p.stdout + p.stderr
    pl = panic_line(both)
    if pl:
        return ("panic", pl)
    if p.returncode < 0 or p.returncode >= 128:
        return ("panic", f"rc={p.returncode} {tail(both, 12)}")
    m = re.search(r"(\d+) errors? and", both)
    if (m and int(m.group(1)) > 0) or p.returncode not in (0, 2):
        return ("error", tail(both, 25))
    return ("ok", both)


def run_config(
    work_dir: str,
    name: str,
    app_name: str = "app.roc",
    *,
    cache_dir: str | None = None,
    bin_tag: str = "",
) -> tuple[str, str]:
    """Run one execution config.

    When `cache_dir is None`, passes `--no-cache` (clean build).
    When `cache_dir` is a directory path, omits `--no-cache` and sets `ROC_CACHE_DIR`/`XDG_CACHE_HOME`.
    Returns ('ok', stdout) | ('compile', msg) | ('panic', msg) | ('crash', msg).
    """
    kind, opt, spec = CONFIGS[name]
    flags = [f"--opt={opt}", f"--specialize={spec}"]
    if cache_dir is None:
        flags.append("--no-cache")
    env = env_for_cache(cache_dir)

    try:
        if kind == "run":
            p = subprocess.run(
                [roc()] + flags + [app_name],
                cwd=work_dir,
                env=env,
                capture_output=True,
                text=True,
                timeout=TIMEOUT,
                stdin=subprocess.DEVNULL,
            )
            both = p.stdout + p.stderr
            pl = panic_line(p.stderr) or panic_line(both)
            if pl:
                return ("panic", pl)
            if p.returncode < 0 or p.returncode >= 128:
                return ("crash", f"rc={p.returncode} {tail(both)}")
            if p.returncode not in (0, 2):
                return ("compile", f"rc={p.returncode} {tail(both, 25)}")
            return ("ok", p.stdout)

        suffix = f"-{bin_tag}" if bin_tag else ""
        out_bin = os.path.join(work_dir, f".bin-{name}{suffix}")
        if os.path.exists(out_bin):
            os.remove(out_bin)
        cmd = [roc(), "build"] + flags + [f"--output={out_bin}", app_name]
        p = subprocess.run(
            cmd,
            cwd=work_dir,
            env=env,
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
            stdin=subprocess.DEVNULL,
        )
        both = p.stdout + p.stderr
        pl = panic_line(both)
        if pl:
            return ("panic", pl)
        if p.returncode < 0 or p.returncode >= 128:
            return ("crash", f"build rc={p.returncode} {tail(both)}")
        if not os.path.exists(out_bin):
            return ("compile", f"rc={p.returncode} {tail(both, 25)}")
        q = subprocess.run(
            [out_bin],
            cwd=work_dir,
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
            stdin=subprocess.DEVNULL,
        )
        try:
            os.remove(out_bin)
        except OSError:
            pass
        qboth = q.stdout + q.stderr
        qpl = panic_line(q.stderr)
        if qpl:
            return ("crash", qpl)
        if q.returncode != 0:
            return ("crash", f"rc={q.returncode} {tail(qboth)}")
        return ("ok", q.stdout)
    except subprocess.TimeoutExpired:
        return ("panic", f"timeout in {name}")


def split_lines(stdout: str) -> list[str]:
    if stdout == "":
        return []
    return stdout.splitlines()


def diff_lines(got: list[str], exp: list[str]) -> str | None:
    if got == exp:
        return None
    for i, (g, e) in enumerate(zip(got, exp)):
        if g != e:
            return f"line {i + 1}: got {g!r}, expected {e!r}"
    return f"line count mismatch: got {len(got)}, expected {len(exp)}"


# ---------------------------------------------------------------------------
# M1, M2, M3 judgments
# ---------------------------------------------------------------------------

def check_m1(
    work_dir: str,
    expected: list[str] | None,
    configs: list[str],
    app_name: str = "app.roc",
) -> tuple[bool, dict[str, Any]]:
    """M1: Clean multi-module semantics across `roc check` and all requested configs."""
    chk_status, chk_msg = roc_check(work_dir, app_name=app_name, cache_dir=None)
    if chk_status != "ok":
        return False, {"stage": "M1", "config": "roc-check", "status": chk_status, "detail": chk_msg}

    results: dict[str, tuple[str, str]] = {}
    with ThreadPoolExecutor(max_workers=max(1, JOBS)) as pool:
        futs = {c: pool.submit(run_config, work_dir, c, app_name) for c in configs}
        for c, fut in futs.items():
            results[c] = fut.result()

    failures: list[dict[str, str]] = []
    ok_outputs: dict[str, list[str]] = {}
    for c in configs:
        st, out = results[c]
        if st != "ok":
            failures.append({"config": c, "status": st, "detail": out})
            continue
        lines = split_lines(out)
        ok_outputs[c] = lines
        if expected is not None:
            d = diff_lines(lines, expected)
            if d is not None:
                failures.append({"config": c, "status": "mismatch", "detail": d})

    if expected is None and len(ok_outputs) >= 2:
        names = list(ok_outputs)
        ref_name = names[0]
        for other in names[1:]:
            d = diff_lines(ok_outputs[other], ok_outputs[ref_name])
            if d is not None:
                failures.append({"config": other, "status": "disagree", "detail": f"vs {ref_name}: {d}"})

    if failures:
        return False, {"stage": "M1", "failures": failures, "results": results}
    return True, {"stage": "M1", "results": results}


def check_m2_pair(
    base_dir: str,
    before_files: dict[str, str],
    after_files: dict[str, str],
    changed_files: tuple[str, ...],
    after_expected: list[str] | None,
    m2_configs: list[str],
) -> tuple[bool, dict[str, Any]]:
    """M2: Warm-cache incremental rebuild vs clean `--no-cache` build after module edit(s)."""
    ws_warm = os.path.join(base_dir, "m2_ws_warm")
    ws_clean = os.path.join(base_dir, "m2_ws_clean")
    cache_warm = os.path.join(base_dir, "m2_cache_warm")
    shutil.rmtree(cache_warm, ignore_errors=True)
    os.makedirs(cache_warm)

    # Set initial mtime slightly in the past so mutated files always have strictly newer mtime
    t_before = time.time() - 10.0
    write_files(ws_warm, before_files, mtime=t_before)

    # Phase 1: warm the cache with `before_files`
    chk_st, chk_msg = roc_check(ws_warm, cache_dir=cache_warm)
    if chk_st != "ok":
        return False, {"stage": "M2", "phase": "warm-before", "config": "roc-check", "status": chk_st, "detail": chk_msg}
    for c in m2_configs:
        st, out = run_config(ws_warm, c, cache_dir=cache_warm, bin_tag="warm0")
        if st != "ok":
            return False, {"stage": "M2", "phase": "warm-before", "config": c, "status": st, "detail": out}

    # Phase 2: apply incremental edit to ONLY changed files in ws_warm, write clean copy in ws_clean
    update_changed_files(ws_warm, after_files, changed_files)
    write_files(ws_clean, after_files)

    # Warm vs clean `roc check`
    w_chk_st, w_chk_msg = roc_check(ws_warm, cache_dir=cache_warm)
    c_chk_st, c_chk_msg = roc_check(ws_clean, cache_dir=None)
    if w_chk_st != "ok" or c_chk_st != "ok":
        return False, {
            "stage": "M2",
            "phase": "after-check",
            "config": "roc-check",
            "warm": (w_chk_st, w_chk_msg),
            "clean": (c_chk_st, c_chk_msg),
            "changed_files": changed_files,
        }

    failures: list[dict[str, Any]] = []
    for c in m2_configs:
        w_st, w_out = run_config(ws_warm, c, cache_dir=cache_warm, bin_tag="warm1")
        c_st, c_out = run_config(ws_clean, c, cache_dir=None, bin_tag="clean1")

        if w_st != "ok" or c_st != "ok":
            failures.append({
                "config": c,
                "status": "warm-clean-error",
                "detail": f"warm=({w_st}: {w_out[:200]}) clean=({c_st}: {c_out[:200]})",
                "warm": (w_st, w_out),
                "clean": (c_st, c_out),
            })
            continue

        w_lines = split_lines(w_out)
        c_lines = split_lines(c_out)
        wc_diff = diff_lines(w_lines, c_lines)
        if wc_diff is not None:
            failures.append({
                "config": c,
                "status": "warm-clean-mismatch",
                "detail": f"warm vs clean {wc_diff}",
                "warm_lines": w_lines,
                "clean_lines": c_lines,
            })
            continue

        if after_expected is not None:
            ref_diff = diff_lines(w_lines, after_expected)
            if ref_diff is not None:
                failures.append({
                    "config": c,
                    "status": "after-ref-mismatch",
                    "detail": f"warm/clean vs ref {ref_diff}",
                    "warm_lines": w_lines,
                    "expected": after_expected,
                })

    if failures:
        return False, {"stage": "M2", "failures": failures, "changed_files": changed_files}
    return True, {"stage": "M2", "changed_files": changed_files}


def check_m3(work_dir: str, probes: list[tuple[str, str]]) -> tuple[bool, dict[str, Any]]:
    """M3: Encapsulation check — `roc check --no-cache` must reject every probe without panicking."""
    for fname, src in probes:
        with open(os.path.join(work_dir, fname), "w", encoding="utf-8") as fh:
            fh.write(src)

    def _run_probe(fname: str) -> tuple[str, str, str]:
        st, msg = roc_check(work_dir, app_name=fname, cache_dir=None)
        return fname, st, msg

    failures: list[dict[str, str]] = []
    with ThreadPoolExecutor(max_workers=max(1, JOBS)) as pool:
        for fname, st, msg in pool.map(lambda p: _run_probe(p[0]), probes):
            if st == "panic":
                failures.append({"probe": fname, "status": "panic", "detail": msg})
            elif st == "ok":
                failures.append({"probe": fname, "status": "encapsulation-breach", "detail": "roc check accepted opaque internal access!"})
            # st == "error" is the required outcome!

    # Clean up probe files so they don't pollute the workspace
    for fname, _ in probes:
        p = os.path.join(work_dir, fname)
        if os.path.exists(p):
            os.remove(p)

    if failures:
        return False, {"stage": "M3", "failures": failures}
    return True, {"stage": "M3", "probes_checked": len(probes)}


# ---------------------------------------------------------------------------
# Automatic reducers (saving minimal repros to out/fuzz/<seed>/min/)
# ---------------------------------------------------------------------------

def _save_m1_repro(dest: str, prog: ref.DagProgram, info: dict[str, Any]) -> None:
    files = gen.emit_modules(prog)
    write_files(dest, files)
    exp = ref.expected_lines(prog)
    with open(os.path.join(dest, "expected.txt"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(exp) + "\n")
    with open(os.path.join(dest, "prog.pickle"), "wb") as fh:
        pickle.dump(prog, fh)
    with open(os.path.join(dest, "repro.txt"), "w", encoding="utf-8") as fh:
        fh.write(f"stage=M1 seed={prog.seed} cases={len(prog.cases)} has_leaf={prog.leaf is not None}\n")
        fh.write(repr(info) + "\n")


def reduce_m1(
    seed_dir: str,
    prog: ref.DagProgram,
    failing_configs: list[str],
) -> tuple[ref.DagProgram, dict[str, Any]]:
    """Shrink a failing M1 DagProgram by isolating failing case(s) and pruning Leaf if unused."""
    scratch = os.path.join(seed_dir, "_red_m1")
    cur = prog
    _, last_info = check_m1_prog(scratch, cur, failing_configs)

    # 1. Try dropping to a single failing case (binary / linear shrink)
    if len(cur.cases) > 1:
        for i in range(len(cur.cases)):
            cand = replace(cur, cases=(cur.cases[i],))
            ok, info = check_m1_prog(scratch, cand, failing_configs)
            if not ok:
                cur = cand
                last_info = info
                break
        else:
            # Delta-debug subsets if multiple cases are needed
            cases = list(cur.cases)
            idx = 0
            while idx < len(cases) and len(cases) > 1:
                trial = cases[:idx] + cases[idx + 1:]
                cand = replace(cur, cases=tuple(trial))
                ok, info = check_m1_prog(scratch, cand, failing_configs)
                if not ok:
                    cases = trial
                    cur = cand
                    last_info = info
                else:
                    idx += 1

    # 2. Try dropping Leaf module if cases don't reference Leaf
    if cur.leaf is not None:
        cand = replace(cur, leaf=None)
        try:
            ref.expected_lines(cand)
            ok, info = check_m1_prog(scratch, cand, failing_configs)
            if not ok:
                cur = cand
                last_info = info
        except Exception:
            pass

    shutil.rmtree(scratch, ignore_errors=True)
    min_dir = os.path.join(seed_dir, "min")
    _save_m1_repro(min_dir, cur, last_info)
    return cur, last_info


def check_m1_prog(work_dir: str, prog: ref.DagProgram, configs: list[str]) -> tuple[bool, dict[str, Any]]:
    files = gen.emit_modules(prog)
    write_files(work_dir, files)
    exp = ref.expected_lines(prog)
    return check_m1(work_dir, exp, configs)


def reduce_m2(
    seed_dir: str,
    before_prog: ref.DagProgram,
    after_prog: ref.DagProgram,
    edits: list[gen.EditInfo],
    failing_configs: list[str],
) -> dict[str, Any]:
    """Shrink an M2 warm-vs-clean failure to minimal cases and single edit when possible."""
    scratch = os.path.join(seed_dir, "_red_m2")
    cur_before = before_prog
    cur_after = after_prog
    changed = tuple(sorted({f for ed in edits for f in ed.changed_files}))

    # Try reducing app cases while preserving failure
    if len(cur_before.cases) == len(cur_after.cases) and len(cur_before.cases) > 1:
        for i in range(len(cur_before.cases)):
            cb = replace(cur_before, cases=(cur_before.cases[i],))
            ca = replace(cur_after, cases=(cur_after.cases[i],))
            ok, info = check_m2_pair(
                scratch,
                gen.emit_modules(cb),
                gen.emit_modules(ca),
                changed,
                ref.expected_lines(ca),
                failing_configs,
            )
            if not ok:
                cur_before, cur_after = cb, ca
                break

    bf = gen.emit_modules(cur_before)
    af = gen.emit_modules(cur_after)
    ok, final_info = check_m2_pair(scratch, bf, af, changed, ref.expected_lines(cur_after), failing_configs)
    shutil.rmtree(scratch, ignore_errors=True)

    min_dir = os.path.join(seed_dir, "min")
    shutil.rmtree(min_dir, ignore_errors=True)
    os.makedirs(min_dir)
    write_files(os.path.join(min_dir, "before"), bf)
    write_files(os.path.join(min_dir, "after"), af)
    with open(os.path.join(min_dir, "after_expected.txt"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(ref.expected_lines(cur_after)) + "\n")
    with open(os.path.join(min_dir, "changed.txt"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(changed) + "\n")
    with open(os.path.join(min_dir, "repro.txt"), "w", encoding="utf-8") as fh:
        fh.write(f"stage=M2 seed={before_prog.seed} configs={','.join(failing_configs)} ok={ok}\n")
        for ed in edits:
            fh.write(f"edit: {ed.kind} files={ed.changed_files} desc={ed.description}\n")
        fh.write(repr(final_info) + "\n")
    return final_info


def save_m3_repro(
    seed_dir: str,
    prog: ref.DagProgram,
    probes: list[tuple[str, str]],
    info: dict[str, Any],
) -> None:
    min_dir = os.path.join(seed_dir, "min")
    files = gen.emit_modules(prog)
    write_files(min_dir, files)
    failing_names = {f["probe"] for f in info.get("failures", [])}
    for fname, src in probes:
        if fname in failing_names:
            with open(os.path.join(min_dir, fname), "w", encoding="utf-8") as fh:
                fh.write(src)
    with open(os.path.join(min_dir, "repro.txt"), "w", encoding="utf-8") as fh:
        fh.write(f"stage=M3 seed={prog.seed}\n")
        fh.write(repr(info) + "\n")


# ---------------------------------------------------------------------------
# Fixture runner (`check`)
# ---------------------------------------------------------------------------

def _read_roc_tree(d: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for name in sorted(os.listdir(d)):
        if name.endswith(".roc"):
            with open(os.path.join(d, name), encoding="utf-8") as fh:
                out[name] = fh.read()
    return out


def check_target(target: str, configs: list[str], m2_configs: list[str]) -> bool:
    tpath = os.path.abspath(target)
    label = os.path.basename(tpath.rstrip("/")) or tpath
    work = os.path.join(out_dir(), "check", label)
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)

    if os.path.isfile(tpath):
        # Single .roc file
        shutil.copy2(tpath, os.path.join(work, os.path.basename(tpath)))
        ok, info = check_m1(work, None, configs, app_name=os.path.basename(tpath))
        if ok:
            print(f"[ok]   {label} (M1 single-file)")
            return True
        print(f"[FAIL] {label}: {info}")
        return False

    # Case A: M2 incremental fixture (`before/` and `after/`)
    if os.path.isdir(os.path.join(tpath, "before")) and os.path.isdir(os.path.join(tpath, "after")):
        before_files = _read_roc_tree(os.path.join(tpath, "before"))
        after_files = _read_roc_tree(os.path.join(tpath, "after"))
        changed_path = os.path.join(tpath, "changed.txt")
        if os.path.isfile(changed_path):
            with open(changed_path, encoding="utf-8") as fh:
                changed = tuple(ln.strip() for ln in fh if ln.strip())
        else:
            changed = tuple(sorted(k for k in set(before_files) | set(after_files) if before_files.get(k) != after_files.get(k)))

        before_exp_p = os.path.join(tpath, "before_expected.txt")
        after_exp_p = os.path.join(tpath, "after_expected.txt")
        before_exp = [ln for ln in open(before_exp_p, encoding="utf-8").read().splitlines()] if os.path.isfile(before_exp_p) else None
        after_exp = [ln for ln in open(after_exp_p, encoding="utf-8").read().splitlines()] if os.path.isfile(after_exp_p) else None

        # Also check M1 on `before` if `before_expected.txt` exists
        if before_exp is not None:
            bwork = os.path.join(work, "m1_before")
            write_files(bwork, before_files)
            ok1, info1 = check_m1(bwork, before_exp, configs)
            if not ok1:
                print(f"[FAIL] {label} (M1 before): {info1}")
                return False

        ok2, info2 = check_m2_pair(work, before_files, after_files, changed, after_exp, m2_configs)
        if ok2:
            print(f"[ok]   {label} (M2 warm-vs-clean, changed={','.join(changed)})")
            return True
        print(f"[FAIL] {label} (M2): {info2}")
        return False

    # Case B: M3 encapsulation fixture (`must_reject.txt`)
    if os.path.isfile(os.path.join(tpath, "must_reject.txt")):
        with open(os.path.join(tpath, "must_reject.txt"), encoding="utf-8") as fh:
            probe_names = [ln.strip() for ln in fh if ln.strip() and not ln.strip().startswith("#")]
        all_files = _read_roc_tree(tpath)
        lib_files = {k: v for k, v in all_files.items() if k not in probe_names}
        probes = [(name, all_files[name]) for name in probe_names]
        write_files(work, lib_files)
        # Verify valid `app.roc` if present alongside probes
        if "app.roc" in lib_files:
            exp_p = os.path.join(tpath, "expected.txt")
            exp = open(exp_p, encoding="utf-8").read().splitlines() if os.path.isfile(exp_p) else None
            ok1, info1 = check_m1(work, exp, configs)
            if not ok1:
                print(f"[FAIL] {label} (M1 valid app): {info1}")
                return False
        ok3, info3 = check_m3(work, probes)
        if ok3:
            print(f"[ok]   {label} (M3 encapsulation: {len(probes)} probes cleanly rejected)")
            return True
        print(f"[FAIL] {label} (M3): {info3}")
        return False

    # Case C: M1 multi-module fixture (`app.roc` + optional `expected.txt`)
    files = _read_roc_tree(tpath)
    write_files(work, files)
    exp_p = os.path.join(tpath, "expected.txt")
    exp = open(exp_p, encoding="utf-8").read().splitlines() if os.path.isfile(exp_p) else None
    ok1, info1 = check_m1(work, exp, configs)
    if ok1:
        print(f"[ok]   {label} (M1 clean {len(files)}-module DAG, {len(configs)} configs)")
        return True
    print(f"[FAIL] {label} (M1): {info1}")
    return False


# ---------------------------------------------------------------------------
# Fuzz & reduce entry points
# ---------------------------------------------------------------------------

def run_one_seed(
    seed: int,
    cases: int,
    configs: list[str],
    m2_configs: list[str],
    *,
    do_m2: bool = True,
    do_m3: bool = True,
    do_reduce: bool = True,
    keep: bool = False,
) -> tuple[bool, str]:
    """Run M1, M2, and M3 on one generated seed. Returns (ok, summary_line)."""
    prog = gen.gen_program(seed, cases=cases)
    seed_dir = os.path.join(out_dir(), "fuzz", str(seed))
    shutil.rmtree(seed_dir, ignore_errors=True)
    os.makedirs(seed_dir)

    files = gen.emit_modules(prog)
    m1_dir = os.path.join(seed_dir, "m1")
    write_files(m1_dir, files)
    exp = ref.expected_lines(prog)

    # --- M1: Clean 5-config differential check against ref_eval ---
    ok1, info1 = check_m1(m1_dir, exp, configs)
    if not ok1:
        fail_cfgs = [f["config"] for f in info1.get("failures", [])] or [info1.get("config", "roc-check")]
        if do_reduce:
            red_cfgs = [c for c in fail_cfgs if c in CONFIGS] or configs
            reduce_m1(seed_dir, prog, red_cfgs)
        detail = _short_failure(info1)
        return False, f"seed {seed}: FAIL [M1] {detail} (saved {os.path.join(seed_dir, 'min') if do_reduce else seed_dir})"

    # --- M2: Warm-cache incremental rebuild after 1-2 module semantic edits ---
    m2_desc = "skipped"
    if do_m2:
        edit_rng = random.Random(seed * 10007 + 17)
        num_edits = 1 if (seed % 3 != 0) else 2
        mut_prog, edits = gen.mutate_program(prog, edit_rng, num_edits=num_edits)
        mut_files = gen.emit_modules(mut_prog)
        changed = tuple(sorted({f for ed in edits for f in ed.changed_files}))
        mut_exp = ref.expected_lines(mut_prog)
        ok2, info2 = check_m2_pair(seed_dir, files, mut_files, changed, mut_exp, m2_configs)
        if not ok2:
            fail_cfgs = [f["config"] for f in info2.get("failures", []) if f.get("config") in CONFIGS] or m2_configs
            if do_reduce:
                reduce_m2(seed_dir, prog, mut_prog, edits, fail_cfgs)
            detail = _short_failure(info2)
            return False, f"seed {seed}: FAIL [M2] edits={[e.kind for e in edits]} {detail} (saved {os.path.join(seed_dir, 'min') if do_reduce else seed_dir})"
        m2_desc = "+".join(e.kind for e in edits)

    # --- M3: Encapsulation negative checks on opaque `::` types ---
    m3_count = 0
    if do_m3:
        probes = gen.emit_encapsulation_probes(prog)
        ok3, info3 = check_m3(m1_dir, probes)
        if not ok3:
            save_m3_repro(seed_dir, prog, probes, info3)
            detail = _short_failure(info3)
            return False, f"seed {seed}: FAIL [M3] {detail} (saved {os.path.join(seed_dir, 'min')})"
        m3_count = len(probes)

    if not keep:
        shutil.rmtree(seed_dir, ignore_errors=True)
    n_mods = len(files)
    return True, f"seed {seed}: ok ({n_mods} mods, M1={len(configs)}cfgs, M2={m2_desc}, M3={m3_count}probes)"


def _short_failure(info: dict[str, Any]) -> str:
    if "failures" in info and info["failures"]:
        f0 = info["failures"][0]
        who = f0.get("config") or f0.get("probe") or "?"
        st = f0.get("status", "?")
        det = str(f0.get("detail", "")).replace("\n", " | ")[:200]
        return f"{who} {st}: {det}"
    return str(info).replace("\n", " | ")[:220]


def cmd_selftest(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs, DEFAULT_CONFIGS)
    m2_configs = parse_configs(args.m2_configs, DEFAULT_M2_CONFIGS)

    print("1) Reference evaluator & compositional generator unit checks...")
    ref.self_test()
    for s in (1, 2, 3, 4, 5):
        p = gen.gen_program(s, cases=6)
        exp1 = ref.expected_lines(p)
        assert len(exp1) == 6
        mp, eds = gen.mutate_program(p, random.Random(s * 97 + 1), num_edits=1)
        exp2 = ref.expected_lines(mp)
        assert len(exp2) == 6
        assert len(eds) == 1
        probes = gen.emit_encapsulation_probes(p)
        assert len(probes) >= 11
    print("   unit checks ok")

    print("2) Fixture checks...")
    ok_all = True
    for t in args.fixtures:
        if not check_target(t, configs, m2_configs):
            ok_all = False

    print("3) 3-seed compositional M1+M2+M3 fuzz smoke...")
    for s in (101, 102, 103):
        ok, msg = run_one_seed(s, cases=6, configs=configs, m2_configs=m2_configs, keep=False)
        print("  ", msg)
        if not ok:
            ok_all = False

    return 0 if ok_all else 1


def cmd_check(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs, DEFAULT_CONFIGS)
    m2_configs = parse_configs(args.m2_configs, DEFAULT_M2_CONFIGS)
    ok_all = True
    for t in args.targets:
        if not check_target(t, configs, m2_configs):
            ok_all = False
    return 0 if ok_all else 1


def cmd_fuzz(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs, DEFAULT_CONFIGS)
    m2_configs = parse_configs(args.m2_configs, DEFAULT_M2_CONFIGS)
    n_ok = 0
    n_fail = 0
    for i in range(args.count):
        seed = args.seed + i
        ok, msg = run_one_seed(
            seed,
            cases=args.cases,
            configs=configs,
            m2_configs=m2_configs,
            do_m2=not args.no_m2,
            do_m3=not args.no_m3,
            do_reduce=not args.no_reduce,
            keep=args.keep,
        )
        print(msg, flush=True)
        if ok:
            n_ok += 1
        else:
            n_fail += 1
    print(f"fuzz summary: {n_ok}/{args.count} ok, {n_fail} failed")
    return 0 if n_fail == 0 else 1


def cmd_gen(args: argparse.Namespace) -> int:
    prog = gen.gen_program(args.seed, cases=args.cases)
    files = gen.emit_modules(prog)
    for name, src in files.items():
        print(f"=== {name} ===")
        print(src)
    print("=== expected.txt ===")
    for ln in ref.expected_lines(prog):
        print(ln)
    if args.mutate:
        mut_prog, edits = gen.mutate_program(prog, random.Random(args.seed * 10007 + 17), num_edits=1)
        print("=== M2 mutation ===")
        for ed in edits:
            print(f"{ed.kind}: files={ed.changed_files} desc={ed.description}")
        print("=== mutated expected.txt ===")
        for ln in ref.expected_lines(mut_prog):
            print(ln)
    return 0


def cmd_reduce(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs, DEFAULT_CONFIGS)
    m2_configs = parse_configs(args.m2_configs, DEFAULT_M2_CONFIGS)
    ok, msg = run_one_seed(
        args.seed,
        cases=args.cases,
        configs=configs,
        m2_configs=m2_configs,
        do_m2=True,
        do_m3=True,
        do_reduce=True,
        keep=True,
    )
    print(msg)
    return 0 if ok else 1


def parse_configs(raw: str | None, default: list[str]) -> list[str]:
    if not raw:
        return list(default)
    out = [c.strip() for c in raw.split(",") if c.strip()]
    for c in out:
        if c not in CONFIGS:
            raise SystemExit(f"unknown config {c!r}; valid: {', '.join(CONFIGS)}")
    return out


def main() -> int:
    ap = argparse.ArgumentParser(prog="driver.py")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_st = sub.add_parser("selftest")
    p_st.add_argument("fixtures", nargs="*")
    p_st.add_argument("--configs", default=None)
    p_st.add_argument("--m2-configs", default=None)

    p_ck = sub.add_parser("check")
    p_ck.add_argument("targets", nargs="+")
    p_ck.add_argument("--configs", default=None)
    p_ck.add_argument("--m2-configs", default=None)

    p_fz = sub.add_parser("fuzz")
    p_fz.add_argument("count", nargs="?", type=int, default=10)
    p_fz.add_argument("--seed", type=int, default=1)
    p_fz.add_argument("--cases", type=int, default=8)
    p_fz.add_argument("--configs", default=None)
    p_fz.add_argument("--m2-configs", default=None)
    p_fz.add_argument("--keep", action="store_true")
    p_fz.add_argument("--no-reduce", action="store_true")
    p_fz.add_argument("--no-m2", action="store_true")
    p_fz.add_argument("--no-m3", action="store_true")

    p_gn = sub.add_parser("gen")
    p_gn.add_argument("seed", type=int)
    p_gn.add_argument("--cases", type=int, default=8)
    p_gn.add_argument("--mutate", action="store_true")

    p_rd = sub.add_parser("reduce")
    p_rd.add_argument("seed", type=int)
    p_rd.add_argument("--cases", type=int, default=8)
    p_rd.add_argument("--configs", default=None)
    p_rd.add_argument("--m2-configs", default=None)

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
