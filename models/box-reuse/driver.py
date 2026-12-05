"""Driver for the `box-reuse` formal model. Called by run.sh; see README.md.

Checks five properties on every 2-module Roc program (`Helper.roc` + `app.roc`):
  B1: White-box `ROC_OBSERVE=lir.checkpoint,lir.final` soundness auditing
      (`B1-BOX-READS`, `B1-BOX-LAYOUT`, `B1-PACK-PRECOND`, `B1-FINAL-PTR`) on
      `speed-boxy` and `speed`.
  B2: Build with `ROC_VERIFY_ARC=1` and execution succeed across all configs
      without compiler panic, ARC verifier error, native crash, or wasm trap.
  B3: Byte-for-byte semantic parity against `ref_eval.py` (or `expected.txt`)
      across all native and wasm32 configs.
  B4: Exact wasm32 ARC memory balance (`wasm_alloc_count == wasm_dealloc_count`)
      on every wasm32 config.
  B5: Observed rewrite accounting (`box_prepare_update` and `erased_pack_reuse`).

Commands:
  driver.py selftest [DIR...] [--configs a,b] [--no-wasm]
  driver.py fuzz [N] [--seed S] [--configs a,b] [--no-wasm] [--no-reduce]
                 [--include-known-alias] [--keep]
  driver.py gen SEED [--target native|wasm] [--include-known-alias]
  driver.py check DIR... [--configs a,b] [--no-wasm]
  driver.py reduce SEED [--configs a,b] [--no-wasm] [--include-known-alias]

Environment: ROC (compiler), OUT (output dir), ZIG (default `zig`),
             NODE (default `node`), JOBS (default 4).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import json
import os
import shutil
import subprocess
import sys
import tempfile
from typing import Any

HERE = os.path.dirname(os.path.abspath(__file__))
TRANSPORT_DIR = os.path.abspath(os.path.join(HERE, "..", "..", "transport"))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
if TRANSPORT_DIR not in sys.path:
    sys.path.insert(0, TRANSPORT_DIR)

import audit  # noqa: E402
import gen  # noqa: E402
import ref_eval  # noqa: E402


# Config name -> (target, opt, specialize)
CONFIGS: dict[str, tuple[str, str, str]] = {
    "dev": ("native", "dev", "no"),
    "dev-spec": ("native", "dev", "yes"),
    "speed-boxy": ("native", "speed", "no"),
    "speed": ("native", "speed", "yes"),
    "size-boxy": ("native", "size", "no"),
    "size": ("native", "size", "yes"),
    "wasm-dev": ("wasm", "dev", "no"),
    "wasm-speed-boxy": ("wasm", "speed", "no"),
    "wasm-speed": ("wasm", "speed", "yes"),
}
DEFAULT_CONFIGS = list(CONFIGS.keys())
AUDIT_CONFIGS = frozenset({"speed-boxy", "speed"})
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


def diff_summary(expected: str, actual: str) -> str:
    exp_lines = expected.splitlines()
    act_lines = actual.splitlines()
    for i, (e, a) in enumerate(zip(exp_lines, act_lines)):
        if e != a:
            return f"line {i + 1}: expected {e!r}, got {a!r}"
    if len(exp_lines) != len(act_lines):
        return f"line count mismatch: expected {len(exp_lines)}, got {len(act_lines)}"
    return f"expected {expected[:120]!r}, got {actual[:120]!r}"


def parse_configs(spec: str | None, no_wasm: bool) -> list[str]:
    if spec:
        selected = [c.strip() for c in spec.split(",") if c.strip()]
        for c in selected:
            if c not in CONFIGS:
                raise ValueError(f"unknown config {c!r}; valid: {', '.join(DEFAULT_CONFIGS)}")
    else:
        selected = list(DEFAULT_CONFIGS)
    if no_wasm:
        selected = [c for c in selected if CONFIGS[c][0] != "wasm"]
    if not selected:
        raise ValueError("no configs selected")
    return selected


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


def stage_program(
    prog: ref_eval.Program,
    base_dir: str,
    host_wasm: str | None,
    targets: tuple[str, ...],
) -> dict[str, str]:
    em = gen.Emitter(prog)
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
    return dirs


def stage_fixture_dir(
    fixture_dir: str,
    base_dir: str,
    host_wasm: str | None,
    configs: list[str],
) -> tuple[dict[str, str], list[str], str | None, str | None]:
    """Stage a fixture directory from `tests/` into `base_dir`.

    Supports:
      - Dual-target fixtures (`app_native.roc` + `app_wasm.roc`, optional `Helper.roc`)
      - Single-target native fixtures (`app.roc`, optional `Helper.roc`)
    Returns `(dirs, active_configs, expected_output, expected_fail_rule)`.
    """
    fdir = os.path.abspath(fixture_dir)
    has_dual = os.path.isfile(os.path.join(fdir, "app_native.roc")) and os.path.isfile(
        os.path.join(fdir, "app_wasm.roc")
    )
    active = list(configs)
    if not has_dual:
        active = [c for c in active if CONFIGS[c][0] == "native"]

    targets = sorted({CONFIGS[c][0] for c in active})
    dirs: dict[str, str] = {}
    for tgt in targets:
        d = os.path.abspath(os.path.join(base_dir, tgt))
        if os.path.isdir(d):
            shutil.rmtree(d)
        os.makedirs(d)
        for name in os.listdir(fdir):
            if not name.endswith(".roc"):
                continue
            if name in ("app_native.roc", "app_wasm.roc"):
                continue
            shutil.copy2(os.path.join(fdir, name), os.path.join(d, name))
        if has_dual:
            src_app = os.path.join(fdir, "app_wasm.roc" if tgt == "wasm" else "app_native.roc")
            shutil.copy2(src_app, os.path.join(d, "app.roc"))
        if tgt == "wasm":
            assert host_wasm is not None
            stage_wasm_platform(d, host_wasm)
        dirs[tgt] = d

    expected_path = os.path.join(fdir, "expected.txt")
    expected: str | None = None
    if os.path.isfile(expected_path):
        with open(expected_path, encoding="utf-8") as f:
            expected = f.read().rstrip("\n")

    expect_fail_path = os.path.join(fdir, "expect_fail.txt")
    expect_fail: str | None = None
    if os.path.isfile(expect_fail_path):
        with open(expect_fail_path, encoding="utf-8") as f:
            expect_fail = f.read().strip()

    return dirs, active, expected, expect_fail


# ---------------------------------------------------------------------------
# Single-config execution + white-box audit
# ---------------------------------------------------------------------------

@dataclass
class RunResult:
    config: str
    target: str
    status: str  # "ok" | "B2:build" | "B2:trap" | "B1:observe"
    output: str = ""
    allocs: int = -1
    deallocs: int = -1
    detail: str = ""
    audit_findings: list[audit.Finding] = field(default_factory=list)
    audit_stats: audit.AuditStats | None = None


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
        if p.returncode != 2:
            return False, f"rc={p.returncode} {tail_lines(combined)}"
    if strict_warnings and "warning" in combined.lower():
        return False, f"warnings found: {tail_lines(combined)}"
    return True, ""


def run_one_config(work_dir: str, config_name: str, *, keep_obs: bool = False) -> RunResult:
    target, opt, spec = CONFIGS[config_name]
    ext = ".wasm" if target == "wasm" else ""
    bin_path = os.path.join(work_dir, f"out-{config_name}{ext}")
    obs_path = os.path.join(work_dir, f"obs-{config_name}.obs")
    do_audit = config_name in AUDIT_CONFIGS

    for p in (bin_path, obs_path):
        if os.path.exists(p):
            os.remove(p)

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

    env = dict(os.environ)
    env["ROC_VERIFY_ARC"] = "1"
    if do_audit:
        env["ROC_OBSERVE"] = f"lir.checkpoint,lir.final@{obs_path}"
    else:
        env.pop("ROC_OBSERVE", None)

    try:
        bp = subprocess.run(
            build_cmd,
            cwd=work_dir,
            env=env,
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
            stdin=subprocess.DEVNULL,
        )
    except subprocess.TimeoutExpired:
        if os.path.exists(obs_path) and not keep_obs:
            os.remove(obs_path)
        return RunResult(config_name, target, "B2:build", detail="build timeout")

    if bp.returncode != 0 or not os.path.isfile(bin_path):
        if os.path.exists(obs_path) and not keep_obs:
            os.remove(obs_path)
        return RunResult(
            config_name,
            target,
            "B2:build",
            detail=f"rc={bp.returncode} {tail_lines(bp.stdout + bp.stderr)}",
        )

    audit_findings: list[audit.Finding] = []
    audit_stats: audit.AuditStats | None = None
    if do_audit:
        if not os.path.isfile(obs_path) or os.path.getsize(obs_path) == 0:
            if os.path.exists(bin_path):
                os.remove(bin_path)
            return RunResult(
                config_name,
                target,
                "B1:observe",
                detail="ROC_OBSERVE produced no stream (requires Debug or -Ddev-diagnostics roc)",
            )
        try:
            audit_findings, audit_stats = audit.audit_obs_file(obs_path)
        except Exception as exc:  # noqa: BLE001
            if os.path.exists(bin_path):
                os.remove(bin_path)
            if os.path.exists(obs_path) and not keep_obs:
                os.remove(obs_path)
            return RunResult(config_name, target, "B1:observe", detail=f"audit decode error: {exc}")
        finally:
            if os.path.exists(obs_path) and not keep_obs:
                os.remove(obs_path)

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
            if os.path.exists(bin_path):
                os.remove(bin_path)
            raw = rp.stdout.strip()
            try:
                data = json.loads(raw) if raw else None
            except json.JSONDecodeError:
                data = None
            if rp.returncode != 0 or not isinstance(data, dict) or not data.get("ok"):
                if isinstance(data, dict) and data.get("error"):
                    err_kind = data.get("kind", "wasm_trap")
                    return RunResult(
                        config_name, target, "B2:trap",
                        detail=f"{err_kind}: {data['error']}",
                        audit_findings=audit_findings,
                        audit_stats=audit_stats,
                    )
                return RunResult(
                    config_name, target, "B2:trap",
                    detail=f"rc={rp.returncode} {tail_lines(rp.stderr + rp.stdout)}",
                    audit_findings=audit_findings,
                    audit_stats=audit_stats,
                )
            return RunResult(
                config_name,
                target,
                "ok",
                output=str(data["result"]),
                allocs=int(data["allocs"]),
                deallocs=int(data["deallocs"]),
                audit_findings=audit_findings,
                audit_stats=audit_stats,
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
            if os.path.exists(bin_path):
                os.remove(bin_path)
            if rp.returncode != 0:
                return RunResult(
                    config_name, target, "B2:trap",
                    detail=f"native crash rc={rp.returncode} {tail_lines(rp.stderr + rp.stdout)}",
                    audit_findings=audit_findings,
                    audit_stats=audit_stats,
                )
            out = rp.stdout[:-1] if rp.stdout.endswith("\n") else rp.stdout
            if out.endswith("\x1eEND"):
                out = out[:-4]
            return RunResult(
                config_name,
                target,
                "ok",
                output=out,
                audit_findings=audit_findings,
                audit_stats=audit_stats,
            )
    except subprocess.TimeoutExpired:
        if os.path.exists(bin_path):
            os.remove(bin_path)
        return RunResult(
            config_name, target, "B2:trap", detail="execution timeout",
            audit_findings=audit_findings, audit_stats=audit_stats,
        )


# ---------------------------------------------------------------------------
# Property judgment (B1 - B5)
# ---------------------------------------------------------------------------

@dataclass
class Judgment:
    passed: bool
    results: dict[str, RunResult]
    violations: list[tuple[str, str, str]]  # [(config, rule, detail)]
    ref_output: str | None
    stats: audit.AuditStats


def judge_dirs(
    dirs: dict[str, str],
    configs: list[str],
    expected: str | None = None,
    *,
    keep_obs: bool = False,
) -> Judgment:
    with ThreadPoolExecutor(max_workers=min(JOBS, max(1, len(configs)))) as pool:
        futs = {
            c: pool.submit(run_one_config, dirs[CONFIGS[c][0]], c, keep_obs=keep_obs)
            for c in configs
        }
        results = {c: futs[c].result() for c in configs}

    violations: list[tuple[str, str, str]] = []
    agg_stats = audit.AuditStats()

    for c in configs:
        r = results[c]
        if r.audit_stats is not None:
            agg_stats.merge(r.audit_stats)
        for f in r.audit_findings:
            if f.severity == "error":
                tag = f" [{f.known_issue}]" if f.known_issue else ""
                violations.append((c, f"{f.rule}{tag}", f"proc={f.proc_name}(p{f.proc_id}) s{f.stmt_id}: {f.detail}"))
        if r.status != "ok":
            violations.append((c, r.status, r.detail))

    ref_output: str | None = expected
    if ref_output is None:
        native_ok = [results[c] for c in configs if CONFIGS[c][0] == "native" and results[c].status == "ok"]
        if native_ok:
            ref_output = native_ok[0].output
        else:
            wasm_ok = [results[c] for c in configs if CONFIGS[c][0] == "wasm" and results[c].status == "ok"]
            if wasm_ok:
                ref_output = wasm_ok[0].output

    for c in configs:
        r = results[c]
        if r.status != "ok":
            continue
        if ref_output is not None and r.output != ref_output:
            violations.append((c, "B3:output-diff", diff_summary(ref_output, r.output)))
        if CONFIGS[c][0] == "wasm":
            if r.allocs < 0 or r.deallocs < 0:
                violations.append((c, "B4:arc-imbalance", f"missing alloc counters ({r.allocs}/{r.deallocs})"))
            elif r.allocs != r.deallocs:
                violations.append((c, "B4:arc-imbalance", f"allocs={r.allocs} != deallocs={r.deallocs}"))

    return Judgment(
        passed=(len(violations) == 0),
        results=results,
        violations=violations,
        ref_output=ref_output,
        stats=agg_stats,
    )


def evaluate_program(
    prog: ref_eval.Program,
    work_dir: str,
    host_wasm: str | None,
    configs: list[str],
    *,
    strict_check: bool = True,
    keep_obs: bool = False,
) -> tuple[Judgment, str]:
    targets = tuple(sorted({CONFIGS[c][0] for c in configs}))
    dirs = stage_program(prog, work_dir, host_wasm, targets)
    expected = ref_eval.eval_program(prog, seed_val=0)
    if strict_check and "native" in dirs:
        ok, err = run_roc_check(dirs["native"], strict_warnings=True)
        if not ok:
            return Judgment(
                passed=False,
                results={},
                violations=[("check", "B2:roc-check", err)],
                ref_output=expected,
                stats=audit.AuditStats(),
            ), expected
    return judge_dirs(dirs, configs, expected=expected, keep_obs=keep_obs), expected


# ---------------------------------------------------------------------------
# Automatic AST Reducer
# ---------------------------------------------------------------------------

def reduce_program(
    prog: ref_eval.Program,
    failing_configs: list[str],
    host_wasm: str | None,
    min_dir: str,
) -> tuple[ref_eval.Program, Judgment]:
    """Greedily shrink `prog` while preserving failure on `failing_configs`."""
    cur = gen.clone_program(prog)
    with tempfile.TemporaryDirectory(prefix="box-reuse-red-") as tmp:
        cur_j, _ = evaluate_program(cur, os.path.join(tmp, "cur"), host_wasm, failing_configs, strict_check=False)
        if cur_j.passed:
            return cur, cur_j

        orig_rules = {rule for _, rule, _ in cur_j.violations}
        improved = True
        rounds = 0
        while improved and rounds < 40:
            improved = False
            rounds += 1
            for cand in gen.reduce_candidates(cur):
                cand_dir = os.path.join(tmp, "cand")
                if os.path.exists(cand_dir):
                    shutil.rmtree(cand_dir)
                j, _ = evaluate_program(cand, cand_dir, host_wasm, failing_configs, strict_check=False)
                cand_rules = {rule for _, rule, _ in j.violations}
                if not j.passed and (cand_rules & orig_rules):
                    cur = cand
                    cur_j = j
                    improved = True
                    break

    if os.path.isdir(min_dir):
        shutil.rmtree(min_dir)
    os.makedirs(min_dir, exist_ok=True)
    em = gen.Emitter(cur)
    for fname, src in em.files("native").items():
        with open(os.path.join(min_dir, fname), "w", encoding="utf-8") as f:
            f.write(src)
    with open(os.path.join(min_dir, "app_wasm.roc"), "w", encoding="utf-8") as f:
        f.write(em.files("wasm")["app.roc"])
    with open(os.path.join(min_dir, "expected.txt"), "w", encoding="utf-8") as f:
        f.write(ref_eval.eval_program(cur, seed_val=0) + "\n")
    with open(os.path.join(min_dir, "violations.txt"), "w", encoding="utf-8") as f:
        for cfg, rule, detail in cur_j.violations:
            f.write(f"[{cfg}] {rule}: {detail}\n")
    return cur, cur_j


# ---------------------------------------------------------------------------
# CLI commands
# ---------------------------------------------------------------------------

def _need_wasm(configs: list[str]) -> bool:
    return any(CONFIGS[c][0] == "wasm" for c in configs)


def cmd_gen(args: argparse.Namespace) -> int:
    prog = gen.generate(args.seed, include_known_alias=args.include_known_alias)
    em = gen.Emitter(prog)
    files = em.files(args.target)
    print(f"-- Helper.roc (seed={args.seed}, target={args.target}) --")
    print(files["Helper.roc"])
    print(f"-- app.roc (seed={args.seed}, target={args.target}) --")
    print(files["app.roc"])
    print("-- ref_eval expected output --")
    print(ref_eval.eval_program(prog, seed_val=0))
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs, args.no_wasm)
    host_wasm = ensure_host_wasm() if _need_wasm(configs) else None
    all_ok = True
    total_stats = audit.AuditStats()

    for fdir in args.dirs:
        name = os.path.basename(os.path.normpath(fdir))
        with tempfile.TemporaryDirectory(prefix=f"box-reuse-chk-{name}-") as tmp:
            dirs, active, expected, expect_fail = stage_fixture_dir(fdir, tmp, host_wasm, configs)
            if "native" in dirs:
                ok_chk, err_chk = run_roc_check(dirs["native"], strict_warnings=False)
                if not ok_chk:
                    print(f"FAIL  {name}: B2:roc-check {err_chk}")
                    all_ok = False
                    continue
            j = judge_dirs(dirs, active, expected=expected)
            total_stats.merge(j.stats)

            if expect_fail:
                matched = any(expect_fail in rule or expect_fail in detail for _, rule, detail in j.violations)
                if matched:
                    print(f"OK    {name} (expected failure {expect_fail!r} caught!): {j.stats.summary()}")
                else:
                    print(f"FAIL  {name}: expected failure {expect_fail!r} was NOT triggered! violations={j.violations}")
                    all_ok = False
            elif j.passed:
                wasm_bal = ", ".join(
                    f"{c}={j.results[c].allocs}/{j.results[c].deallocs}"
                    for c in active
                    if CONFIGS[c][0] == "wasm" and j.results[c].status == "ok"
                )
                wpart = f" wasm=[{wasm_bal}]" if wasm_bal else ""
                print(f"OK    {name}: {j.stats.summary()}{wpart}")
            else:
                print(f"FAIL  {name}: {j.stats.summary()}")
                for cfg, rule, detail in j.violations:
                    print(f"  [{cfg}] {rule}: {detail}")
                all_ok = False

    print(f"TOTAL: {total_stats.summary()}")
    return 0 if all_ok else 1


def cmd_selftest(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs, args.no_wasm)
    host_wasm = ensure_host_wasm() if _need_wasm(configs) else None

    print("1) Checking generator + ref_eval self-consistency (seeds 1..5)...")
    for s in range(1, 6):
        p = gen.generate(s)
        out1 = ref_eval.eval_program(p, seed_val=0)
        out2 = ref_eval.eval_program(p, seed_val=0)
        assert out1 == out2 and len(out1) > 0, f"non-deterministic or empty ref_eval for seed {s}"

    print("2) Running fixtures in tests/...")
    total_stats = audit.AuditStats()
    fixtures = list(args.dirs)
    if not fixtures:
        tests_root = os.path.join(HERE, "tests")
        if os.path.isdir(tests_root):
            fixtures = sorted(
                os.path.join(tests_root, d)
                for d in os.listdir(tests_root)
                if os.path.isdir(os.path.join(tests_root, d))
            )

    all_ok = True
    for fdir in fixtures:
        name = os.path.basename(os.path.normpath(fdir))
        with tempfile.TemporaryDirectory(prefix=f"box-reuse-st-{name}-") as tmp:
            dirs, active, expected, expect_fail = stage_fixture_dir(fdir, tmp, host_wasm, configs)
            if "native" in dirs:
                ok_chk, err_chk = run_roc_check(dirs["native"], strict_warnings=False)
                if not ok_chk:
                    print(f"FAIL  fixture {name}: B2:roc-check {err_chk}")
                    all_ok = False
                    continue
            j = judge_dirs(dirs, active, expected=expected)
            total_stats.merge(j.stats)
            if expect_fail:
                matched = any(expect_fail in rule or expect_fail in detail for _, rule, detail in j.violations)
                if matched:
                    print(f"OK    fixture {name} (caught expected {expect_fail!r}): {j.stats.summary()}")
                else:
                    print(f"FAIL  fixture {name}: expected {expect_fail!r} not caught; violations={j.violations}")
                    all_ok = False
            elif j.passed:
                print(f"OK    fixture {name}: {j.stats.summary()}")
            else:
                print(f"FAIL  fixture {name}: {j.stats.summary()}")
                for cfg, rule, detail in j.violations:
                    print(f"  [{cfg}] {rule}: {detail}")
                all_ok = False

    print("3) Running 2-seed compositional fuzz sanity check...")
    for seed in (1, 2):
        prog = gen.generate(seed, include_known_alias=False)
        with tempfile.TemporaryDirectory(prefix=f"box-reuse-st-s{seed}-") as tmp:
            j, _ = evaluate_program(prog, tmp, host_wasm, configs, strict_check=True)
            total_stats.merge(j.stats)
            if j.passed:
                print(f"OK    fuzz seed={seed}: {j.stats.summary()}")
            else:
                print(f"FAIL  fuzz seed={seed}: {j.stats.summary()}")
                for cfg, rule, detail in j.violations:
                    print(f"  [{cfg}] {rule}: {detail}")
                all_ok = False

    print(f"SELFTEST REWRITES (B5): {total_stats.summary()}")
    has_audit_cfg = any(c in AUDIT_CONFIGS for c in configs)
    if has_audit_cfg:
        if total_stats.box_prepare_update_rewrites <= 0:
            print("FAIL  B5: expected box_prepare_update_rewrites > 0 in selftest!", file=sys.stderr)
            all_ok = False
        if total_stats.erased_pack_reuse_total <= 0:
            print("FAIL  B5: expected erased_pack_reuse_total > 0 in selftest!", file=sys.stderr)
            all_ok = False

    return 0 if all_ok else 1


def cmd_fuzz(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs, args.no_wasm)
    host_wasm = ensure_host_wasm() if _need_wasm(configs) else None
    fuzz_root = os.path.join(out_dir(), "fuzz")
    os.makedirs(fuzz_root, exist_ok=True)

    passed = 0
    failed = 0
    total_stats = audit.AuditStats()
    failures: list[tuple[int, list[tuple[str, str, str]]]] = []

    for offset in range(args.count):
        seed = args.seed + offset
        prog = gen.generate(seed, include_known_alias=args.include_known_alias)
        seed_dir = os.path.join(fuzz_root, str(seed))
        if os.path.isdir(seed_dir):
            shutil.rmtree(seed_dir)
        os.makedirs(seed_dir, exist_ok=True)

        j, _ = evaluate_program(
            prog,
            seed_dir,
            host_wasm,
            configs,
            strict_check=True,
            keep_obs=args.keep,
        )
        total_stats.merge(j.stats)

        if j.passed:
            passed += 1
            print(f"PASS  seed={seed:4d} ({j.stats.summary()})")
            if not args.keep:
                shutil.rmtree(seed_dir, ignore_errors=True)
        else:
            failed += 1
            failures.append((seed, j.violations))
            print(f"FAIL  seed={seed:4d} ({j.stats.summary()})")
            for cfg, rule, detail in j.violations:
                print(f"  [{cfg}] {rule}: {detail}")
            if not args.no_reduce:
                fail_cfgs = sorted({cfg for cfg, _, _ in j.violations if cfg in CONFIGS})
                if not fail_cfgs:
                    fail_cfgs = [configs[0]]
                min_dir = os.path.join(seed_dir, "min")
                min_prog, min_j = reduce_program(prog, fail_cfgs, host_wasm, min_dir)
                print(
                    f"  REDUCED seed={seed} -> {min_dir} "
                    f"(steps {len(prog.steps)} -> {len(min_prog.steps)}, "
                    f"violations={len(min_j.violations)})"
                )

    print(
        f"SUMMARY: passed={passed} failed={failed} total={args.count} "
        f"({total_stats.summary()})"
    )
    return 0 if failed == 0 else 1


def cmd_reduce(args: argparse.Namespace) -> int:
    configs = parse_configs(args.configs, args.no_wasm)
    host_wasm = ensure_host_wasm() if _need_wasm(configs) else None
    prog = gen.generate(args.seed, include_known_alias=args.include_known_alias)
    min_dir = os.path.join(out_dir(), "fuzz", str(args.seed), "min")
    min_prog, min_j = reduce_program(prog, configs, host_wasm, min_dir)
    if min_j.passed:
        print(f"seed={args.seed} passed on all selected configs; nothing to reduce.")
        return 0
    print(f"REDUCED seed={args.seed} -> {min_dir} (steps {len(prog.steps)} -> {len(min_prog.steps)})")
    for cfg, rule, detail in min_j.violations:
        print(f"  [{cfg}] {rule}: {detail}")
    return 1


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="Driver for the box-reuse formal model.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_st = sub.add_parser("selftest")
    p_st.add_argument("dirs", nargs="*")
    p_st.add_argument("--configs", default=None)
    p_st.add_argument("--no-wasm", action="store_true")

    p_ck = sub.add_parser("check")
    p_ck.add_argument("dirs", nargs="+")
    p_ck.add_argument("--configs", default=None)
    p_ck.add_argument("--no-wasm", action="store_true")

    p_fz = sub.add_parser("fuzz")
    p_fz.add_argument("count", nargs="?", type=int, default=20)
    p_fz.add_argument("--seed", type=int, default=1)
    p_fz.add_argument("--configs", default=None)
    p_fz.add_argument("--no-wasm", action="store_true")
    p_fz.add_argument("--no-reduce", action="store_true")
    p_fz.add_argument("--include-known-alias", action="store_true")
    p_fz.add_argument("--keep", action="store_true")

    p_gn = sub.add_parser("gen")
    p_gn.add_argument("seed", type=int)
    p_gn.add_argument("--target", choices=("native", "wasm"), default="native")
    p_gn.add_argument("--include-known-alias", action="store_true")

    p_rd = sub.add_parser("reduce")
    p_rd.add_argument("seed", type=int)
    p_rd.add_argument("--configs", default=None)
    p_rd.add_argument("--no-wasm", action="store_true")
    p_rd.add_argument("--include-known-alias", action="store_true")

    args = ap.parse_args(argv[1:])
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
    sys.exit(main(sys.argv))
