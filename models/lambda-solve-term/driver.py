"""Driver for the `lambda-solve-term` formal model.

Judges higher-order polymorphic Roc programs against three classes of rules
(see RULES.md):
  - T1: Convergence and crash-freedom under a bounded termination budget across
        `roc check`, `dev-lss` (`--opt=dev --specialize=yes`), `speed-lss`
        (`--opt=speed`), `dev-boxy` (`--opt=dev --specialize=no`), and
        `interpreter` (`--opt=interpreter`).
  - S1 / S2: Cross-strategy semantic equivalence and agreement with the
        pure-Python reference evaluator (or `.expected` fixture sidecar).
  - W1: Optional white-box `lambda_sets.solved` structural sanity via
        `ROC_OBSERVE` and `transport/structural.py` (schema integrity, bounded
        lambda-set sizes & specialization counts, and no unexpected erased
        fallbacks).
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

HERE = Path(__file__).resolve().parent
TRANSPORT = HERE.parents[1] / "transport"
if str(TRANSPORT) not in sys.path:
    sys.path.insert(0, str(TRANSPORT))

import hooks  # noqa: E402
import roc_env  # noqa: E402
import structural  # noqa: E402

import gen  # noqa: E402


DEFAULT_TIMEOUT = int(os.environ.get("TIMEOUT", "45"))
DEFAULT_JOBS = int(os.environ.get("JOBS", "4"))

ALL_PASS_RE = re.compile(r"All \((\d+)\) tests passed")
PASSED_RE = re.compile(r"^\s*(\d+)\s+passed\b", re.MULTILINE)
FAILED_RE = re.compile(r"^\s*(\d+)\s+failed\b", re.MULTILINE)
PANIC_RE = re.compile(r"thread\s+\S+\s+panic:", re.IGNORECASE)


@dataclass(frozen=True)
class WhiteBoxLimits:
    max_lifted_fns: int = 2048
    max_value_calls: int = 4096
    max_callee_specs: int = 256
    max_lambda_set_size: int = 128


@dataclass(frozen=True)
class StrategyOutcome:
    name: str
    status: str  # "ok", "timeout", "crash", "fail"
    returncode: int | None
    dbg_lines: tuple[str, ...]
    passed: int | None
    failed: int | None
    output: str
    detail: str = ""


@dataclass(frozen=True)
class WhiteBoxReport:
    available: bool
    records: int
    max_lifted_fns: int
    total_value_calls: int
    max_finite_size: int
    max_callee_specs: int
    erased_calls: int
    findings: tuple[str, ...]


@dataclass(frozen=True)
class ProgramVerdict:
    label: str
    strategies: tuple[StrategyOutcome, ...]
    whitebox: WhiteBoxReport
    findings: tuple[str, ...]

    @property
    def ok(self) -> bool:
        return not self.findings


def _is_crash_text(text: str) -> bool:
    low = text.lower()
    if "internal compiler error" in low:
        return True
    if "invariant violated" in low:
        return True
    if "segmentation fault" in low or "bus error" in low:
        return True
    if PANIC_RE.search(text):
        return True
    return False


def _crash_snippet(text: str) -> str:
    for line in text.splitlines():
        s = line.strip()
        if not s:
            continue
        low = s.lower()
        if (
            "invariant violated" in low
            or "panic:" in low
            or "internal compiler error" in low
            or "segmentation fault" in low
        ):
            return s[:200]
    for line in text.splitlines():
        s = line.strip()
        if s:
            return s[:200]
    return "no diagnostic output"


def _parse_test_output(text: str) -> tuple[tuple[str, ...], int | None, int | None]:
    dbg = tuple(
        line[6:] for line in text.splitlines() if line.startswith("[dbg] ")
    )
    m_all = ALL_PASS_RE.search(text)
    if m_all:
        return dbg, int(m_all.group(1)), 0
    m_pass = PASSED_RE.search(text)
    m_fail = FAILED_RE.search(text)
    passed = int(m_pass.group(1)) if m_pass else None
    failed = int(m_fail.group(1)) if m_fail else None
    return dbg, passed, failed


def _run_subprocess(
    name: str,
    cmd: list[str],
    *,
    cwd: Path,
    timeout: int,
    parse_tests: bool,
) -> StrategyOutcome:
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            capture_output=True,
            text=True,
            timeout=timeout,
            stdin=subprocess.DEVNULL,
        )
    except subprocess.TimeoutExpired:
        return StrategyOutcome(
            name=name,
            status="timeout",
            returncode=None,
            dbg_lines=(),
            passed=None,
            failed=None,
            output="",
            detail=f"exceeded {timeout}s termination budget",
        )

    combined = proc.stdout + proc.stderr
    dbg, passed, failed = _parse_test_output(combined) if parse_tests else ((), None, None)

    if proc.returncode < 0 or proc.returncode >= 128 or _is_crash_text(combined):
        return StrategyOutcome(
            name=name,
            status="crash",
            returncode=proc.returncode,
            dbg_lines=dbg,
            passed=passed,
            failed=failed,
            output=combined,
            detail=f"rc={proc.returncode}: {_crash_snippet(combined)}",
        )

    if proc.returncode != 0:
        return StrategyOutcome(
            name=name,
            status="fail",
            returncode=proc.returncode,
            dbg_lines=dbg,
            passed=passed,
            failed=failed,
            output=combined,
            detail=f"exit {proc.returncode}",
        )

    return StrategyOutcome(
        name=name,
        status="ok",
        returncode=0,
        dbg_lines=dbg,
        passed=passed,
        failed=failed,
        output=combined,
    )


def _run_dev_lss_with_observe(
    roc: str,
    src_path: Path,
    obs_path: Path,
    work_dir: Path,
    *,
    timeout: int,
) -> StrategyOutcome:
    """Run `--opt=dev --specialize=yes` via `transport/hooks.observe_structural`."""
    work_dir.mkdir(parents=True, exist_ok=True)
    status, combined = hooks.observe_structural(
        roc,
        str(src_path),
        str(obs_path),
        points="lambda_sets.solved",
        opt="dev",
        specialize=True,
        work_dir=str(work_dir),
        timeout=timeout,
    )
    if status == "timeout":
        return StrategyOutcome(
            name="dev-lss",
            status="timeout",
            returncode=None,
            dbg_lines=(),
            passed=None,
            failed=None,
            output="",
            detail=f"exceeded {timeout}s termination budget",
        )

    dbg, passed, failed = _parse_test_output(combined)
    if status == "compiler-crash" or _is_crash_text(combined):
        return StrategyOutcome(
            name="dev-lss",
            status="crash",
            returncode=None,
            dbg_lines=dbg,
            passed=passed,
            failed=failed,
            output=combined,
            detail=_crash_snippet(combined),
        )
    if status != "ok":
        return StrategyOutcome(
            name="dev-lss",
            status="fail",
            returncode=None,
            dbg_lines=dbg,
            passed=passed,
            failed=failed,
            output=combined,
            detail=status,
        )
    return StrategyOutcome(
        name="dev-lss",
        status="ok",
        returncode=0,
        dbg_lines=dbg,
        passed=passed,
        failed=failed,
        output=combined,
    )


def source_allows_erasure(src_text: str) -> bool:
    """Detect whether a Roc source file contains explicit erased-callable boundaries."""
    code_lines = [
        line.split("#", 1)[0]
        for line in src_text.splitlines()
    ]
    code = "\n".join(code_lines)
    if re.search(r"\bBox\s*[.(]", code):
        return True
    if re.search(r"^\s*(app|platform|hosted)\b", code, re.MULTILINE):
        return True
    if re.search(r":[^\n]*=>", code):
        return True
    return False


def check_lambda_sets_stream(
    stream: structural.ObservationStream,
    *,
    allows_erasure: bool,
    limits: WhiteBoxLimits = WhiteBoxLimits(),
) -> WhiteBoxReport:
    """Validate `lambda_sets.solved` records against W1a, W1b, and W1c."""
    findings: list[str] = []

    # W1a: Check schema type names have no unstable anonymous compiler names
    bad_names = [
        name
        for schema in stream.schemas.values()
        for name in schema.types
        if "__struct_" in name or "__union_" in name or "__enum_" in name
    ]
    if bad_names:
        findings.append(
            f"W1a: unstable anonymous names in lambda_sets.solved schema: {bad_names[:5]}"
        )

    ls_records = stream.by_point("lambda_sets.solved")
    if not ls_records:
        return WhiteBoxReport(
            available=False,
            records=0,
            max_lifted_fns=0,
            total_value_calls=0,
            max_finite_size=0,
            max_callee_specs=0,
            erased_calls=0,
            findings=tuple(findings),
        )

    max_lifted_fns = 0
    total_value_calls = 0
    max_finite_size = 0
    max_callee_specs = 0
    erased_calls = 0

    for rec in ls_records:
        data = rec.data
        prog = data["program"]
        fns = prog["fns"]
        fn_count = len(fns)
        vcs = data["value_calls"]
        vc_count = len(vcs)

        max_lifted_fns = max(max_lifted_fns, fn_count)
        total_value_calls += vc_count

        if fn_count > limits.max_lifted_fns:
            findings.append(
                f"W1b [run {rec.run}]: lifted function count {fn_count} exceeds budget {limits.max_lifted_fns}"
            )
        if vc_count > limits.max_value_calls:
            findings.append(
                f"W1b [run {rec.run}]: lowered value-call count {vc_count} exceeds budget {limits.max_value_calls}"
            )

        callee_counts: Counter[int] = Counter()
        for vc in vcs:
            callee = vc["callee"]
            target = vc["target"]
            callee_counts[callee] += 1
            if target.tag == "finite":
                members = target.value
                m_len = len(members)
                max_finite_size = max(max_finite_size, m_len)
                if m_len > limits.max_lambda_set_size:
                    findings.append(
                        f"W1b [run {rec.run}]: callee e{callee} finite lambda set size {m_len} exceeds budget {limits.max_lambda_set_size}"
                    )
                for fid in members:
                    if fid < 0 or fid >= fn_count:
                        findings.append(
                            f"W1a [run {rec.run}]: callee e{callee} references out-of-range FnId {fid} (fn_count={fn_count})"
                        )
            elif target.tag == "erased":
                erased_calls += 1
                if not allows_erasure:
                    findings.append(
                        f"W1c [run {rec.run}]: unexpected erased fallback at callee e{callee} without an explicit erasure boundary"
                    )
            else:
                findings.append(
                    f"W1a [run {rec.run}]: unknown ValueCallTarget tag {target.tag!r}"
                )

        if callee_counts:
            top_callee, top_cnt = callee_counts.most_common(1)[0]
            max_callee_specs = max(max_callee_specs, top_cnt)
            if top_cnt > limits.max_callee_specs:
                findings.append(
                    f"W1b [run {rec.run}]: callee e{top_callee} lowered across {top_cnt} specializations (budget {limits.max_callee_specs})"
                )

    return WhiteBoxReport(
        available=True,
        records=len(ls_records),
        max_lifted_fns=max_lifted_fns,
        total_value_calls=total_value_calls,
        max_finite_size=max_finite_size,
        max_callee_specs=max_callee_specs,
        erased_calls=erased_calls,
        findings=tuple(findings),
    )


def check_lambda_sets_file(
    obs_path: Path,
    src_text: str,
    *,
    limits: WhiteBoxLimits = WhiteBoxLimits(),
) -> WhiteBoxReport:
    if not obs_path.is_file() or obs_path.stat().st_size == 0:
        return WhiteBoxReport(
            available=False,
            records=0,
            max_lifted_fns=0,
            total_value_calls=0,
            max_finite_size=0,
            max_callee_specs=0,
            erased_calls=0,
            findings=(),
        )
    try:
        stream = structural.load_stream(obs_path)
    except Exception as exc:
        return WhiteBoxReport(
            available=True,
            records=0,
            max_lifted_fns=0,
            total_value_calls=0,
            max_finite_size=0,
            max_callee_specs=0,
            erased_calls=0,
            findings=(f"W1a: failed to parse/validate lambda_sets.solved stream: {exc}",),
        )
    return check_lambda_sets_stream(
        stream,
        allows_erasure=source_allows_erasure(src_text),
        limits=limits,
    )


def evaluate_file(
    roc: str,
    src_path: Path,
    *,
    expected_dbg: tuple[str, ...] | None = None,
    timeout: int = DEFAULT_TIMEOUT,
    jobs: int = DEFAULT_JOBS,
    limits: WhiteBoxLimits = WhiteBoxLimits(),
    work_dir: Path | None = None,
) -> ProgramVerdict:
    src_path = src_path.resolve()
    src_text = src_path.read_text(encoding="utf-8", errors="replace")

    owned_tmp: tempfile.TemporaryDirectory[str] | None = None
    if work_dir is None:
        owned_tmp = tempfile.TemporaryDirectory(prefix="lambda-solve-term-")
        wdir = Path(owned_tmp.name)
    else:
        wdir = work_dir
        wdir.mkdir(parents=True, exist_ok=True)

    obs_path = wdir / "lambda_sets.obs"

    def run_check() -> StrategyOutcome:
        return _run_subprocess(
            "check",
            [roc, "check", "--no-cache", str(src_path)],
            cwd=src_path.parent,
            timeout=timeout,
            parse_tests=False,
        )

    def run_dev_lss() -> StrategyOutcome:
        return _run_dev_lss_with_observe(
            roc, src_path, obs_path, wdir / "dev-lss", timeout=timeout
        )

    def run_speed_lss() -> StrategyOutcome:
        return _run_subprocess(
            "speed-lss",
            [roc, "test", "--no-cache", "--opt=speed", str(src_path)],
            cwd=src_path.parent,
            timeout=timeout,
            parse_tests=True,
        )

    def run_dev_boxy() -> StrategyOutcome:
        return _run_subprocess(
            "dev-boxy",
            [roc, "test", "--no-cache", "--opt=dev", "--specialize=no", str(src_path)],
            cwd=src_path.parent,
            timeout=timeout,
            parse_tests=True,
        )

    def run_interp() -> StrategyOutcome:
        return _run_subprocess(
            "interpreter",
            [roc, "test", "--no-cache", "--opt=interpreter", str(src_path)],
            cwd=src_path.parent,
            timeout=timeout,
            parse_tests=True,
        )

    tasks = [run_check, run_dev_lss, run_speed_lss, run_dev_boxy, run_interp]
    with ThreadPoolExecutor(max_workers=max(1, min(jobs, len(tasks)))) as pool:
        outcomes = tuple(pool.map(lambda fn: fn(), tasks))

    wb = check_lambda_sets_file(obs_path, src_text, limits=limits)

    findings: list[str] = []

    # T1: Convergence and crash-freedom
    for oc in outcomes:
        if oc.status == "timeout":
            findings.append(f"T1 [{oc.name}]: timeout ({oc.detail})")
        elif oc.status == "crash":
            findings.append(f"T1 [{oc.name}]: crash ({oc.detail})")
        elif oc.status == "fail":
            findings.append(f"T1 [{oc.name}]: failed ({oc.detail})")

    # S1: Cross-strategy semantic equivalence across the 4 test strategies
    test_outcomes = [oc for oc in outcomes if oc.name != "check" and oc.status in ("ok", "fail")]
    if len(test_outcomes) >= 2:
        ref = test_outcomes[0]
        ref_key = (ref.status, ref.passed, ref.failed, sorted(ref.dbg_lines))
        for other in test_outcomes[1:]:
            other_key = (other.status, other.passed, other.failed, sorted(other.dbg_lines))
            if other_key != ref_key:
                findings.append(
                    f"S1: {ref.name} vs {other.name} disagreed: "
                    f"{ref.name}=(status={ref.status}, passed={ref.passed}, failed={ref.failed}, dbg={sorted(ref.dbg_lines)}) vs "
                    f"{other.name}=(status={other.status}, passed={other.passed}, failed={other.failed}, dbg={sorted(other.dbg_lines)})"
                )

    # S2: Reference evaluator / expected sidecar agreement
    if expected_dbg is not None:
        exp_sorted = sorted(expected_dbg)
        for oc in test_outcomes:
            if oc.status != "ok":
                continue
            got_sorted = sorted(oc.dbg_lines)
            if got_sorted != exp_sorted:
                findings.append(
                    f"S2 [{oc.name}]: runtime [dbg] mismatch vs reference: expected {exp_sorted}, got {got_sorted}"
                )

    # W1: White-box lambda_sets.solved sanity
    findings.extend(wb.findings)

    if owned_tmp is not None:
        owned_tmp.cleanup()

    return ProgramVerdict(
        label=src_path.name,
        strategies=outcomes,
        whitebox=wb,
        findings=tuple(findings),
    )


def _load_sidecar_expected(roc_path: Path) -> tuple[str, ...] | None:
    sidecar = roc_path.with_suffix(".expected")
    if not sidecar.is_file():
        return None
    lines = [
        line.strip()
        for line in sidecar.read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    ]
    return tuple(lines)


def _format_verdict_line(v: ProgramVerdict) -> str:
    st = " ".join(f"{oc.name}:{oc.status}" for oc in v.strategies)
    if v.whitebox.available:
        wb = (
            f"wb(recs={v.whitebox.records},fns<={v.whitebox.max_lifted_fns},"
            f"vcs={v.whitebox.total_value_calls},max_lset={v.whitebox.max_finite_size},"
            f"max_specs={v.whitebox.max_callee_specs},erased={v.whitebox.erased_calls})"
        )
    else:
        wb = "wb(none)"
    tag = "PASS" if v.ok else "FAIL"
    return f"[{tag}] {v.label}: {st} {wb}"


def _save_failure(
    out_dir: Path,
    name: str,
    src_text: str,
    verdict: ProgramVerdict,
    expected_dbg: tuple[str, ...] | None,
    work_dir: Path | None,
) -> Path:
    dest = out_dir / name
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True, exist_ok=True)
    (dest / f"{Path(verdict.label).stem}.roc").write_text(src_text, encoding="utf-8")
    if expected_dbg is not None:
        (dest / f"{Path(verdict.label).stem}.expected").write_text(
            "\n".join(expected_dbg) + "\n", encoding="utf-8"
        )
    report_lines = [
        _format_verdict_line(verdict),
        "",
        "Findings:",
        *[f"  - {f}" for f in verdict.findings],
        "",
    ]
    for oc in verdict.strategies:
        if oc.status != "ok":
            report_lines.append(f"=== {oc.name} ({oc.status}: {oc.detail}) ===")
            report_lines.append(oc.output[:4000])
            report_lines.append("")
    (dest / "report.txt").write_text("\n".join(report_lines), encoding="utf-8")
    if work_dir is not None and (work_dir / "lambda_sets.obs").is_file():
        shutil.copy2(work_dir / "lambda_sets.obs", dest / "lambda_sets.obs")
    return dest


# ---------------------------------------------------------------------------
# Unit self-checks
# ---------------------------------------------------------------------------


def _run_unit_checks() -> None:
    # 1. Generator determinism & distinctness across seeds
    p1a = gen.generate(1)
    p1b = gen.generate(1)
    p2 = gen.generate(2)
    assert p1a.source == p1b.source, "gen.generate(1) not deterministic"
    assert p1a.expected_dbg == p1b.expected_dbg, "reference evaluator not deterministic"
    assert p1a.source != p2.source, "distinct seeds produced identical source"
    assert len(p1a.expected_dbg) == 5, f"expected 5 roots, got {len(p1a.expected_dbg)}"

    # 2. Pure-Python evaluator executes multiple seeds cleanly without overflow/fuel errors
    for s in range(1, 11):
        ps = gen.generate(s)
        assert len(ps.expected_dbg) == 5
        assert all(line.startswith('"r') and line.endswith('"') for line in ps.expected_dbg)

    # 3. White-box W1a / W1b / W1c checks on synthetic ObservationStreams
    def make_stream(fn_count: int, value_calls: list[dict[str, Any]]) -> structural.ObservationStream:
        dummy_schema = structural.Schema(schema_hash="h0", types={}, root=structural.Atom("void"))
        rec = structural.Observation(
            point="lambda_sets.solved",
            run=1,
            stage=1,
            schema_hash="h0",
            schema=dummy_schema,
            data={
                "program": {"fns": [None] * fn_count},
                "value_calls": value_calls,
            },
            checked_nodes=1,
        )
        return structural.ObservationStream(schemas={"h0": dummy_schema}, records=[rec])

    # Clean finite stream passes
    ok_stream = make_stream(
        4,
        [{"callee": 10, "target": structural.Tagged("finite", [0, 2])}],
    )
    rep_ok = check_lambda_sets_stream(ok_stream, allows_erasure=False)
    assert not rep_ok.findings, f"expected clean whitebox report, got {rep_ok.findings}"

    # Out-of-range FnId triggers W1a
    bad_fid = make_stream(
        2,
        [{"callee": 10, "target": structural.Tagged("finite", [0, 99])}],
    )
    rep_fid = check_lambda_sets_stream(bad_fid, allows_erasure=False)
    assert any("W1a" in f for f in rep_fid.findings), f"expected W1a finding, got {rep_fid.findings}"

    # Oversized lambda set triggers W1b
    big_lset = make_stream(
        200,
        [{"callee": 10, "target": structural.Tagged("finite", list(range(150)))}],
    )
    rep_big = check_lambda_sets_stream(
        big_lset, allows_erasure=False, limits=WhiteBoxLimits(max_lambda_set_size=64)
    )
    assert any("W1b" in f for f in rep_big.findings), f"expected W1b finding, got {rep_big.findings}"

    # Unexpected erased fallback triggers W1c when allows_erasure=False, allowed when True
    erased_stream = make_stream(
        2,
        [{"callee": 10, "target": structural.Tagged("erased", None)}],
    )
    rep_er_bad = check_lambda_sets_stream(erased_stream, allows_erasure=False)
    assert any("W1c" in f for f in rep_er_bad.findings), f"expected W1c finding, got {rep_er_bad.findings}"
    rep_er_ok = check_lambda_sets_stream(erased_stream, allows_erasure=True)
    assert not rep_er_ok.findings, f"expected erased allowed with Box, got {rep_er_ok.findings}"

    print("[PASS] unit checks (determinism, reference evaluator, W1a/W1b/W1c)")


# ---------------------------------------------------------------------------
# Subcommands
# ---------------------------------------------------------------------------


def cmd_selftest(args: argparse.Namespace) -> int:
    _run_unit_checks()
    roc = roc_env.resolve_roc()
    fixtures = sorted((HERE / "tests").glob("*.roc"))
    if not fixtures:
        print("selftest: no fixtures found in tests/", file=sys.stderr)
        return 2
    failures = 0
    for fp in fixtures:
        exp = _load_sidecar_expected(fp)
        v = evaluate_file(roc, fp, expected_dbg=exp, timeout=args.timeout, jobs=args.jobs)
        print(_format_verdict_line(v))
        if not v.ok:
            failures += 1
            for f in v.findings:
                print(f"  FAIL: {f}")
    if failures:
        print(f"selftest FAILED ({failures}/{len(fixtures)} fixtures failed)", file=sys.stderr)
        return 1
    print(f"selftest passed ({len(fixtures)} fixtures, all rules T1/S1/S2/W1 satisfied)")
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    roc = roc_env.resolve_roc()
    failures = 0
    for raw in args.files:
        fp = Path(raw).resolve()
        if not fp.is_file():
            print(f"[FAIL] {raw}: file not found", file=sys.stderr)
            failures += 1
            continue
        exp = _load_sidecar_expected(fp)
        v = evaluate_file(roc, fp, expected_dbg=exp, timeout=args.timeout, jobs=args.jobs)
        print(_format_verdict_line(v))
        if not v.ok:
            failures += 1
            for f in v.findings:
                print(f"  FAIL: {f}")
    return 1 if failures else 0


def cmd_fuzz(args: argparse.Namespace) -> int:
    roc = roc_env.resolve_roc()
    out_dir = Path(os.environ.get("OUT", str(HERE / "out")))
    out_dir.mkdir(parents=True, exist_ok=True)

    count = args.count
    start_seed = args.seed
    passed = 0
    failed = 0

    for offset in range(count):
        seed = start_seed + offset
        prog = gen.generate(seed)
        with tempfile.TemporaryDirectory(prefix=f"lst-seed-{seed}-") as td:
            td_path = Path(td)
            src_path = td_path / f"{prog.module_name}.roc"
            src_path.write_text(prog.source, encoding="utf-8")
            work_dir = td_path / "work"
            v = evaluate_file(
                roc,
                src_path,
                expected_dbg=prog.expected_dbg,
                timeout=args.timeout,
                jobs=args.jobs,
                work_dir=work_dir,
            )
            print(f"seed {seed}: {_format_verdict_line(v)}")
            if v.ok:
                passed += 1
                if args.keep:
                    keep_dir = out_dir / f"pass-seed-{seed}"
                    keep_dir.mkdir(parents=True, exist_ok=True)
                    (keep_dir / src_path.name).write_text(prog.source, encoding="utf-8")
            else:
                failed += 1
                saved = _save_failure(
                    out_dir,
                    f"fail-seed-{seed}",
                    prog.source,
                    v,
                    prog.expected_dbg,
                    work_dir,
                )
                for f in v.findings:
                    print(f"  FAIL: {f}")
                print(f"  saved reproducer to {saved}")

    print(f"fuzz summary: {passed} passed, {failed} failed (seeds {start_seed}..{start_seed + count - 1})")
    return 1 if failed else 0


def cmd_gen(args: argparse.Namespace) -> int:
    prog = gen.generate(args.seed)
    print(prog.source)
    print("# Expected [dbg] outputs (pure-Python reference evaluator):")
    for line in prog.expected_dbg:
        print(f"#   {line}")
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="lambda-solve-term")
    sub = p.add_subparsers(dest="cmd", required=True)

    p_st = sub.add_parser("selftest")
    p_st.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT)
    p_st.add_argument("--jobs", type=int, default=DEFAULT_JOBS)

    p_ch = sub.add_parser("check")
    p_ch.add_argument("files", nargs="+")
    p_ch.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT)
    p_ch.add_argument("--jobs", type=int, default=DEFAULT_JOBS)

    p_fz = sub.add_parser("fuzz")
    p_fz.add_argument("count", nargs="?", type=int, default=10)
    p_fz.add_argument("--seed", type=int, default=1)
    p_fz.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT)
    p_fz.add_argument("--jobs", type=int, default=DEFAULT_JOBS)
    p_fz.add_argument("--keep", action="store_true")

    p_gn = sub.add_parser("gen")
    p_gn.add_argument("seed", type=int)

    return p


def main(argv: list[str]) -> int:
    args = build_parser().parse_args(argv)
    if args.cmd == "selftest":
        return cmd_selftest(args)
    if args.cmd == "check":
        return cmd_check(args)
    if args.cmd == "fuzz":
        return cmd_fuzz(args)
    if args.cmd == "gen":
        return cmd_gen(args)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
