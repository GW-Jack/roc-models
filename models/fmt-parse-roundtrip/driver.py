"""Oracle and CLI driver for the fmt-parse-roundtrip formal model.

Checks F1-F5 (see RULES.md) against `roc fmt`, `roc fmt --stdin`, `roc fmt --check`,
`roc check`, `roc test`, and `roc run`, always operating on temporary copies so source
files are never mutated in place.
"""

from __future__ import annotations

import argparse
import difflib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
TRANSPORT = HERE.parent.parent / "transport"
for _p in (str(HERE), str(TRANSPORT)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import gen  # noqa: E402
import roc_env  # noqa: E402

OUT_DIR = Path(os.environ.get("OUT", str(HERE / "out")))

PANIC_RE = re.compile(
    r"panic|Segmentation fault|reached unreachable|Illegal instruction|Bus error|"
    r"invariant violated|internal compiler error|Abort trap|stack overflow in the Roc compiler",
    re.I,
)
SUMMARY_RE = re.compile(r"(\d+) errors? and (\d+) warnings?")
TEST_FAILED_RE = re.compile(r"Compilation failed with (\d+) errors?")
TIMEOUT_SECS = 60


@dataclass
class CmdResult:
    cmd: str
    rc: int | None
    stdout: bytes
    stderr: bytes
    status: str  # "ok", "panic", "signal(N)", "timeout"

    @property
    def text(self) -> str:
        return (self.stdout + self.stderr).decode("utf-8", errors="replace")


@dataclass
class CheckReport:
    label: str
    violations: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    orig_bytes: bytes = b""
    fmt1_bytes: bytes | None = None
    fmt2_bytes: bytes | None = None
    orig_check_errors: int | None = None
    fmt_check_errors: int | None = None
    eval_checked: bool = False
    test_checked: bool = False
    gen_error: bool = False

    @property
    def passed(self) -> bool:
        return not self.violations and not self.gen_error


def _classify_proc(rc: int | None, out: bytes, err: bytes) -> str:
    if rc is None:
        return "timeout"
    combined = (out + err).decode("utf-8", errors="replace")
    if PANIC_RE.search(combined):
        return "panic"
    if rc < 0 or rc >= 128:
        sig = -rc if rc < 0 else rc - 128
        return f"signal({sig})"
    return "ok"


def _run(
    roc: str,
    argv: list[str],
    cwd: Path,
    stdin_bytes: bytes | None = None,
    timeout: int = TIMEOUT_SECS,
) -> CmdResult:
    cmd_name = " ".join(argv[:2]) if len(argv) >= 2 else argv[0]
    try:
        p = subprocess.run(
            [roc, *argv],
            cwd=str(cwd),
            input=stdin_bytes,
            capture_output=True,
            timeout=timeout,
        )
        status = _classify_proc(p.returncode, p.stdout, p.stderr)
        return CmdResult(cmd_name, p.returncode, p.stdout, p.stderr, status)
    except subprocess.TimeoutExpired:
        return CmdResult(cmd_name, None, b"", b"", "timeout")


def _parse_check_errors(res: CmdResult) -> int:
    """Return error count reported by `roc check` (0 for clean or warnings-only)."""
    if res.status != "ok":
        return -1
    txt = res.text
    if "No errors found" in txt:
        return 0
    m = SUMMARY_RE.search(txt)
    if m:
        return int(m.group(1))
    if res.rc == 0:
        return 0
    if res.rc == 2:
        # Exit code 2 is warnings-only unless an error header appears
        if "── ✗ " not in txt:
            return 0
    # Fallback: count error headers
    errs = txt.count("── ✗ ")
    return errs if errs > 0 else (0 if res.rc == 0 else 1)


def _extract_raw_comment_payloads(src: str) -> list[str]:
    """Extract normalized `#` comment payloads from arbitrary Roc source (ignoring strings and `\\\\`)."""
    payloads: list[str] = []
    for line in src.splitlines():
        if line.lstrip(" \t").startswith("\\\\"):
            continue
        in_str = False
        in_char = False
        esc = False
        comment_start = -1
        for i, ch in enumerate(line):
            if esc:
                esc = False
                continue
            if in_str:
                if ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
                continue
            if in_char:
                if ch == "\\":
                    esc = True
                elif ch == "'":
                    in_char = False
                continue
            if ch == '"':
                in_str = True
            elif ch == "'":
                in_char = True
            elif ch == "#":
                comment_start = i
                break
        if comment_start >= 0:
            body = line[comment_start + 1 :].strip()
            if body:
                payloads.append(body)
    return payloads


def _has_main(src: str) -> bool:
    return bool(re.search(r"(?m)^\s*main!\s*=", src))


def _has_expect(src: str) -> bool:
    return bool(re.search(r"(?m)^\s*expect\b", src))


def check_source(
    roc: str,
    src_bytes: bytes,
    label: str,
    expected_markers: list[str] | None = None,
    expect_valid_gen: bool = False,
    do_eval: bool = True,
    filename: str = "Prog.roc",
) -> CheckReport:
    """Run F1-F5 checks on `src_bytes` inside an isolated temporary directory."""
    rep = CheckReport(label=label, orig_bytes=src_bytes)
    non_empty = bool(src_bytes.strip())
    src_text = src_bytes.decode("utf-8", errors="replace")

    with tempfile.TemporaryDirectory(prefix="roc_fmt_rt_") as td:
        tdir = Path(td)

        # ---- Step 1: `roc check` on original --------------------------------
        orig_path = tdir / f"orig_{filename}"
        orig_path.write_bytes(src_bytes)
        chk_orig = _run(roc, ["check", "--no-color", "--no-cache", orig_path.name], tdir)
        if chk_orig.status != "ok":
            rep.violations.append(f"F1:{chk_orig.status}:check-orig")
            rep.notes.append(f"check-orig output:\n{chk_orig.text[:1500]}")
            return rep
        orig_errs = _parse_check_errors(chk_orig)
        rep.orig_check_errors = orig_errs

        if expect_valid_gen and orig_errs != 0:
            rep.gen_error = True
            rep.notes.append(f"generator produced program with {orig_errs} check error(s):\n{chk_orig.text[:1500]}")
            return rep

        # ---- Step 2: `roc fmt` on temp file copy + `roc fmt --stdin` (F1) ---
        fmt_file_path = tdir / f"fmt1_{filename}"
        fmt_file_path.write_bytes(src_bytes)
        fmt_file_res = _run(roc, ["fmt", fmt_file_path.name], tdir)
        if fmt_file_res.status != "ok":
            rep.violations.append(f"F1:{fmt_file_res.status}:fmt-file")
            rep.notes.append(f"fmt-file output:\n{fmt_file_res.text[:1500]}")
            return rep
        fmt_file_after = fmt_file_path.read_bytes()

        fmt_stdin_res = _run(roc, ["fmt", "--stdin"], tdir, stdin_bytes=src_bytes)
        if fmt_stdin_res.status != "ok":
            rep.violations.append(f"F1:{fmt_stdin_res.status}:fmt-stdin")
            rep.notes.append(f"fmt-stdin output:\n{fmt_stdin_res.text[:1500]}")
            return rep

        if (fmt_file_res.rc == 0) != (fmt_stdin_res.rc == 0):
            rep.violations.append("F1:file-stdin-rc-diff")
            rep.notes.append(
                f"fmt file rc={fmt_file_res.rc} vs fmt --stdin rc={fmt_stdin_res.rc}\n"
                f"file err: {fmt_file_res.text[:600]}\nstdin err: {fmt_stdin_res.text[:600]}"
            )

        if fmt_file_res.rc != 0:
            # F1: failing `roc fmt <file>` MUST NOT modify or truncate the file
            if fmt_file_after != src_bytes:
                rep.violations.append("F1:corrupted-on-error")
                rep.notes.append(
                    f"file changed when `roc fmt` exited {fmt_file_res.rc}: "
                    f"orig={len(src_bytes)}B after={len(fmt_file_after)}B"
                )
            # F2: if original passed `roc check` with 0 errors, `roc fmt` must succeed
            if orig_errs == 0:
                rep.violations.append("F2:fmt-rejected-valid")
                rep.notes.append(f"orig passed check (0 errors) but `roc fmt` failed:\n{fmt_file_res.text[:1500]}")
            return rep

        # `roc fmt` succeeded
        fmt1_bytes = fmt_file_after
        rep.fmt1_bytes = fmt1_bytes

        if non_empty and not fmt1_bytes.strip():
            rep.violations.append("F1:truncation-file")
            rep.notes.append(f"non-empty input ({len(src_bytes)}B) truncated to {len(fmt1_bytes)}B by `roc fmt <file>`")

        if fmt_stdin_res.rc == 0:
            if non_empty and not fmt_stdin_res.stdout.strip():
                rep.violations.append("F1:truncation-stdin")
            if fmt_stdin_res.stdout != fmt1_bytes:
                rep.violations.append("F1:file-stdin-diff")
                diff = "".join(
                    difflib.unified_diff(
                        fmt1_bytes.decode("utf-8", errors="replace").splitlines(keepends=True),
                        fmt_stdin_res.stdout.decode("utf-8", errors="replace").splitlines(keepends=True),
                        fromfile="fmt_file",
                        tofile="fmt_stdin",
                    )
                )
                rep.notes.append(f"file vs stdin diff:\n{diff[:1500]}")

        # ---- Step 3: `roc fmt --check` on original (F3) ---------------------
        fchk_orig = _run(roc, ["fmt", "--check", orig_path.name], tdir)
        if fchk_orig.status != "ok":
            rep.violations.append(f"F1:{fchk_orig.status}:fmt-check-orig")
            rep.notes.append(f"fmt --check orig output:\n{fchk_orig.text[:1500]}")
        else:
            already_formatted = fmt1_bytes == src_bytes
            if already_formatted and fchk_orig.rc != 0:
                rep.violations.append("F3:check-disagreed-orig-already-formatted")
                rep.notes.append(f"fmt(p) == p but `roc fmt --check` exited {fchk_orig.rc}:\n{fchk_orig.text[:800]}")
            elif (not already_formatted) and fchk_orig.rc == 0:
                rep.violations.append("F3:check-disagreed-orig-unformatted")
                rep.notes.append("fmt(p) != p but `roc fmt --check` exited 0 on original")

        # ---- Step 4: Idempotence `fmt(fmt(p)) == fmt(p)` & `--check` (F2, F3)
        fchk_fmt1 = _run(roc, ["fmt", "--check", fmt_file_path.name], tdir)
        if fchk_fmt1.status != "ok":
            rep.violations.append(f"F1:{fchk_fmt1.status}:fmt-check-fmt1")
            rep.notes.append(f"fmt --check fmt1 output:\n{fchk_fmt1.text[:1500]}")
        elif fchk_fmt1.rc != 0:
            rep.violations.append("F3:check-rejected-formatted")
            rep.notes.append(f"`roc fmt --check` rejected fmt(p) (rc={fchk_fmt1.rc}):\n{fchk_fmt1.text[:1000]}")

        fmt2_path = tdir / f"fmt2_{filename}"
        fmt2_path.write_bytes(fmt1_bytes)
        fmt2_res = _run(roc, ["fmt", fmt2_path.name], tdir)
        if fmt2_res.status != "ok":
            rep.violations.append(f"F1:{fmt2_res.status}:fmt-second")
            rep.notes.append(f"second fmt output:\n{fmt2_res.text[:1500]}")
            return rep
        if fmt2_res.rc != 0:
            rep.violations.append("F2:second-parse-failed")
            rep.notes.append(f"second `roc fmt` failed (rc={fmt2_res.rc}):\n{fmt2_res.text[:1500]}")
            return rep

        fmt2_bytes = fmt2_path.read_bytes()
        rep.fmt2_bytes = fmt2_bytes
        if fmt2_bytes != fmt1_bytes:
            rep.violations.append("F3:not-idempotent")
            diff = "".join(
                difflib.unified_diff(
                    fmt1_bytes.decode("utf-8", errors="replace").splitlines(keepends=True),
                    fmt2_bytes.decode("utf-8", errors="replace").splitlines(keepends=True),
                    fromfile="fmt1",
                    tofile="fmt2",
                )
            )
            rep.notes.append(f"idempotence diff (fmt1 vs fmt2):\n{diff[:2000]}")

        fmt2_stdin = _run(roc, ["fmt", "--stdin"], tdir, stdin_bytes=fmt1_bytes)
        if fmt2_stdin.status != "ok":
            rep.violations.append(f"F1:{fmt2_stdin.status}:fmt-second-stdin")
        elif fmt2_stdin.rc != 0 or fmt2_stdin.stdout != fmt1_bytes:
            if "F3:not-idempotent" not in rep.violations:
                rep.violations.append("F3:not-idempotent-stdin")

        # ---- Step 5: Check preservation (F2) --------------------------------
        chk_fmt1 = _run(roc, ["check", "--no-color", "--no-cache", fmt_file_path.name], tdir)
        if chk_fmt1.status != "ok":
            rep.violations.append(f"F1:{chk_fmt1.status}:check-fmt1")
            rep.notes.append(f"check-fmt1 output:\n{chk_fmt1.text[:1500]}")
            return rep
        fmt_errs = _parse_check_errors(chk_fmt1)
        rep.fmt_check_errors = fmt_errs
        if orig_errs == 0 and fmt_errs != 0:
            rep.violations.append("F2:check-regression")
            rep.notes.append(
                f"orig had 0 check errors, fmt(p) had {fmt_errs} check error(s):\n{chk_fmt1.text[:1500]}"
            )

        # ---- Step 6: Comment preservation (F5) ------------------------------
        fmt1_text = fmt1_bytes.decode("utf-8", errors="replace")
        if expected_markers is not None:
            got_markers = gen.extract_comment_markers(fmt1_text)
            if got_markers != expected_markers:
                rep.violations.append("F5:comments-lost")
                rep.notes.append(
                    f"expected comment markers ({len(expected_markers)}): {expected_markers}\n"
                    f"got comment markers ({len(got_markers)}): {got_markers}"
                )
        else:
            orig_comments = _extract_raw_comment_payloads(src_text)
            fmt_comments = _extract_raw_comment_payloads(fmt1_text)
            if orig_comments != fmt_comments:
                rep.violations.append("F5:comments-changed")
                rep.notes.append(
                    f"orig comments ({len(orig_comments)}): {orig_comments[:10]}\n"
                    f"fmt comments ({len(fmt_comments)}): {fmt_comments[:10]}"
                )

        # ---- Step 7: Semantic preservation (F4) -----------------------------
        if do_eval and orig_errs == 0 and fmt_errs == 0:
            if _has_main(src_text):
                rep.eval_checked = True
                run_orig = _run(roc, ["run", "--no-color", "--no-cache", "--opt=interpreter", orig_path.name], tdir)
                run_fmt1 = _run(roc, ["run", "--no-color", "--no-cache", "--opt=interpreter", fmt_file_path.name], tdir)
                if run_orig.status != "ok":
                    rep.violations.append(f"F1:{run_orig.status}:run-orig")
                    rep.notes.append(f"run-orig output:\n{run_orig.text[:1200]}")
                elif run_fmt1.status != "ok":
                    rep.violations.append(f"F1:{run_fmt1.status}:run-fmt1")
                    rep.notes.append(f"run-fmt1 output:\n{run_fmt1.text[:1200]}")
                elif run_orig.rc != run_fmt1.rc or run_orig.stdout != run_fmt1.stdout:
                    rep.violations.append("F4:eval-mismatch")
                    rep.notes.append(
                        f"run orig rc={run_orig.rc} stdout={run_orig.stdout[:500]!r}\n"
                        f"run fmt1 rc={run_fmt1.rc} stdout={run_fmt1.stdout[:500]!r}"
                    )
            if _has_expect(src_text):
                rep.test_checked = True
                test_orig = _run(roc, ["test", "--no-color", "--no-cache", "--opt=dev", orig_path.name], tdir)
                test_fmt1 = _run(roc, ["test", "--no-color", "--no-cache", "--opt=dev", fmt_file_path.name], tdir)
                if test_orig.status != "ok":
                    rep.violations.append(f"F1:{test_orig.status}:test-orig")
                    rep.notes.append(f"test-orig output:\n{test_orig.text[:1200]}")
                elif test_fmt1.status != "ok":
                    rep.violations.append(f"F1:{test_fmt1.status}:test-fmt1")
                    rep.notes.append(f"test-fmt1 output:\n{test_fmt1.text[:1200]}")
                elif test_orig.rc != test_fmt1.rc:
                    rep.violations.append("F4:test-mismatch")
                    rep.notes.append(
                        f"test orig rc={test_orig.rc}:\n{test_orig.text[:800]}\n"
                        f"test fmt1 rc={test_fmt1.rc}:\n{test_fmt1.text[:800]}"
                    )

    return rep


def _save_failure(dest: Path, rep: CheckReport) -> None:
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "orig.roc").write_bytes(rep.orig_bytes)
    if rep.fmt1_bytes is not None:
        (dest / "fmt1.roc").write_bytes(rep.fmt1_bytes)
    if rep.fmt2_bytes is not None:
        (dest / "fmt2.roc").write_bytes(rep.fmt2_bytes)
    lines = [
        f"label: {rep.label}",
        f"gen_error: {rep.gen_error}",
        f"violations: {', '.join(rep.violations) or 'none'}",
        f"orig_check_errors: {rep.orig_check_errors}",
        f"fmt_check_errors: {rep.fmt_check_errors}",
        "",
    ]
    lines.extend(rep.notes)
    (dest / "report.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")


def _fuzz_one(args: tuple[str, int, bool, bool, bool]) -> tuple[int, CheckReport]:
    roc, seed, mut_syntax, do_eval, keep = args
    src, markers, _ = gen.generate(seed, mut_syntax=mut_syntax)
    tag = f"seed={seed}" + (" (mut-syntax)" if mut_syntax else "")
    rep = check_source(
        roc=roc,
        src_bytes=src.encode("utf-8"),
        label=tag,
        expected_markers=markers,
        expect_valid_gen=True,
        do_eval=do_eval,
        filename=f"S{seed}.roc",
    )
    if not rep.passed:
        sub = "gen-errors" if rep.gen_error else "fail"
        suffix = f"{seed}_mut" if mut_syntax else str(seed)
        _save_failure(OUT_DIR / "fuzz" / sub / suffix, rep)
    elif keep:
        suffix = f"{seed}_mut" if mut_syntax else str(seed)
        _save_failure(OUT_DIR / "fuzz" / "pass" / suffix, rep)
    return seed, rep


# ---- Commands ----------------------------------------------------------------


def cmd_gen(args: argparse.Namespace) -> int:
    src, _, _ = gen.generate(args.seed, mut_syntax=args.mut_syntax)
    sys.stdout.write(src)
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    roc = roc_env.resolve_roc()
    failures = 0
    for fpath_str in args.files:
        fpath = Path(fpath_str)
        if not fpath.is_file():
            print(f"ERROR: file not found: {fpath}", file=sys.stderr)
            failures += 1
            continue
        raw = fpath.read_bytes()
        rep = check_source(
            roc=roc,
            src_bytes=raw,
            label=str(fpath),
            expected_markers=None,
            expect_valid_gen=False,
            do_eval=not args.no_eval,
            filename=fpath.name,
        )
        # Double-check we never touched the caller's file
        assert fpath.read_bytes() == raw, "source file was modified in place!"
        if rep.passed:
            flags = []
            if rep.eval_checked:
                flags.append("eval")
            if rep.test_checked:
                flags.append("test")
            extra = f" [{','.join(flags)}]" if flags else ""
            print(f"PASS  {fpath}{extra}")
        else:
            failures += 1
            print(f"FAIL  {fpath}: {', '.join(rep.violations)}")
            for n in rep.notes:
                for ln in n.splitlines()[:12]:
                    print(f"      {ln}")
    return 1 if failures else 0


def cmd_fuzz(args: argparse.Namespace) -> int:
    roc = roc_env.resolve_roc()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    seeds = [args.seed + i for i in range(args.count)]
    tasks = [(roc, s, args.mut_syntax, not args.no_eval, args.keep) for s in seeds]

    passed = 0
    failed = 0
    gen_errors = 0

    def handle(seed: int, rep: CheckReport) -> None:
        nonlocal passed, failed, gen_errors
        if rep.passed:
            passed += 1
            flags = []
            if rep.eval_checked:
                flags.append("eval")
            if rep.test_checked:
                flags.append("test")
            print(f"PASS  {rep.label} [{','.join(flags)}]")
        elif rep.gen_error:
            gen_errors += 1
            print(f"GEN-ERR {rep.label} (saved to out/fuzz/gen-errors/)")
            for n in rep.notes:
                for ln in n.splitlines()[:8]:
                    print(f"      {ln}")
        else:
            failed += 1
            print(f"FAIL  {rep.label}: {', '.join(rep.violations)} (saved to out/fuzz/fail/)")
            for n in rep.notes:
                for ln in n.splitlines()[:10]:
                    print(f"      {ln}")

    if args.jobs > 1:
        with ProcessPoolExecutor(max_workers=args.jobs) as ex:
            for seed, rep in ex.map(_fuzz_one, tasks):
                handle(seed, rep)
    else:
        for task in tasks:
            seed, rep = _fuzz_one(task)
            handle(seed, rep)

    mode_s = "mut-syntax" if args.mut_syntax else "valid"
    print(f"\nSummary ({mode_s}): {passed} passed, {failed} failed, {gen_errors} gen-errors (total {len(seeds)})")
    return 1 if (failed or gen_errors) else 0


def _unit_checks() -> None:
    # 1. Determinism
    s1, m1, _ = gen.generate(42, mut_syntax=False)
    s2, m2, _ = gen.generate(42, mut_syntax=False)
    assert s1 == s2 and m1 == m2, "generator must be deterministic"
    assert len(s1.strip()) > 0, "generated program must be non-empty"
    assert gen.extract_comment_markers(s1) == m1, "extracted comment markers must match generated markers"

    # 2. Comment extractor ignores `#` inside strings and `\\` multiline strings
    tricky = (
        '# c1 real\n'
        's = "not # c99 a comment"\n'
        'm =\n'
        '    \\\\still # c88 not a comment\n'
        'x = 1 # c2 trailing\n'
    )
    assert gen.extract_comment_markers(tricky) == ["c1", "c2"], (
        f"bad marker extraction: {gen.extract_comment_markers(tricky)}"
    )

    # 3. mut_syntax determinism & markers
    sm1, mm1, _ = gen.generate(42, mut_syntax=True)
    sm2, mm2, _ = gen.generate(42, mut_syntax=True)
    assert sm1 == sm2 and mm1 == mm2, "mut_syntax generator must be deterministic"
    assert gen.extract_comment_markers(sm1) == mm1, "mut_syntax extracted markers must match"


def cmd_selftest(args: argparse.Namespace) -> int:
    roc = roc_env.resolve_roc()
    OUT_DIR.mkdir(parents=True, exist_ok=True)

    print("[1/4] Running generator & comment-extractor unit checks...")
    _unit_checks()
    print("      unit checks passed")

    print("[2/4] Checking F1 (no crash, no file truncation) on malformed syntax mutants...")
    for s in range(1, 5):
        base, _, _ = gen.generate(s, mut_syntax=True)
        broken = gen.mutate_to_syntax_error(base, s)
        rep = check_source(
            roc=roc,
            src_bytes=broken.encode("utf-8"),
            label=f"broken-syntax-{s}",
            expected_markers=None,
            expect_valid_gen=False,
            do_eval=False,
            filename=f"Broken{s}.roc",
        )
        # Only F1 violations matter on intentionally malformed syntax (or F2/F3 if roc fmt accepted it)
        if not rep.passed:
            print(f"FAIL  broken-syntax-{s}: {', '.join(rep.violations)}")
            for n in rep.notes:
                print(n[:600])
            return 1
    print("      malformed syntax checks passed (4/4)")

    print("[3/4] Running valid compositional round-trip checks (5 seeds)...")
    for s in range(1, 6):
        _, rep = _fuzz_one((roc, s, False, True, False))
        if not rep.passed:
            print(f"FAIL  valid seed={s}: gen_error={rep.gen_error} violations={rep.violations}")
            for n in rep.notes:
                print(n[:800])
            return 1
    print("      valid round-trip checks passed (5/5)")

    print("[4/4] Running --mut-syntax compositional round-trip checks (3 seeds)...")
    for s in range(101, 104):
        _, rep = _fuzz_one((roc, s, True, True, False))
        if not rep.passed:
            print(f"FAIL  mut-syntax seed={s}: gen_error={rep.gen_error} violations={rep.violations}")
            for n in rep.notes:
                print(n[:800])
            return 1
    print("      --mut-syntax checks passed (3/3)")
    print("selftest passed")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="fmt-parse-roundtrip")
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("selftest", help="run unit checks, malformed syntax F1 checks, and a small fuzz batch")

    p_fuzz = sub.add_parser("fuzz", help="generate and check N random compositional programs")
    p_fuzz.add_argument("count", nargs="?", type=int, default=25, help="number of seeds (default 25)")
    p_fuzz.add_argument("--seed", type=int, default=1, help="starting seed (default 1)")
    p_fuzz.add_argument("--mut-syntax", action="store_true", help="aggressive minimal-whitespace/layout stress mode")
    p_fuzz.add_argument("--keep", action="store_true", help="save passing programs under out/fuzz/pass/")
    p_fuzz.add_argument("--no-eval", action="store_true", help="skip F4 runtime evaluation")
    p_fuzz.add_argument("-j", "--jobs", type=int, default=1, help="parallel workers (default 1)")

    p_chk = sub.add_parser("check", help="check F1-F5 on one or more .roc files without mutating them")
    p_chk.add_argument("files", nargs="+", help=".roc files to check")
    p_chk.add_argument("--no-eval", action="store_true", help="skip F4 runtime evaluation")

    p_gen = sub.add_parser("gen", help="print the generated .roc program for a seed")
    p_gen.add_argument("seed", type=int, help="random seed")
    p_gen.add_argument("--mut-syntax", action="store_true", help="aggressive minimal-whitespace/layout stress mode")

    args = parser.parse_args(argv)
    if args.cmd == "selftest":
        return cmd_selftest(args)
    if args.cmd == "fuzz":
        return cmd_fuzz(args)
    if args.cmd == "check":
        return cmd_check(args)
    if args.cmd == "gen":
        return cmd_gen(args)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
