"""CLI driver for the `glue-layout` formal model.

Subcommands:
  selftest                  oracle unit tests, fixture checks in tests/*/, generator smoke check
  check <path>...           check fixture directories (with case.py) or external platform main.roc files
  fuzz [N] [--seed S] ...   fuzz N randomly composed platforms across all rules
  gen <seed>                print the generated platform and companion probe for <seed>
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Sequence

HERE = Path(__file__).resolve().parent
TRANSPORT = HERE.parents[1] / "transport"
if str(TRANSPORT) not in sys.path:
    sys.path.insert(0, str(TRANSPORT))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import hooks  # noqa: E402
import roc_env  # noqa: E402
import gen  # noqa: E402
import checker  # noqa: E402

ALL_RULES = ("T1", "W1", "W2", "W3", "S1", "S2", "A1", "A2")

_WARNED_NO_RUSTC = False


def _warn_no_rustc_once() -> None:
    global _WARNED_NO_RUSTC
    if not _WARNED_NO_RUSTC:
        _WARNED_NO_RUSTC = True
        print("note: rustc not found on PATH; skipping W3 (RustGlue.roc) checks", file=sys.stderr)


@dataclass
class RunResult:
    label: str
    violations: list[checker.Violation]
    rules_checked: tuple[str, ...]
    work_dir: Path | None = None

    def failing_rules(self) -> set[str]:
        return {v.rule for v in self.violations}


def resolve_glue_specs(roc: str) -> tuple[Path, Path | None, Path | None, Path | None]:
    inspect_spec = HERE / "InspectGlue.roc"
    repo = roc_env.resolve_roc_repo(roc)

    zig_env = os.environ.get("ROC_ZIG_GLUE")
    c_env = os.environ.get("ROC_C_GLUE")
    rust_env = os.environ.get("ROC_RUST_GLUE")

    zig_spec = Path(zig_env).resolve() if zig_env else (repo / "src/glue/src/ZigGlue.roc" if repo else None)
    c_spec = Path(c_env).resolve() if c_env else (repo / "src/glue/src/CGlue.roc" if repo else None)
    rust_spec = Path(rust_env).resolve() if rust_env else (repo / "src/glue/src/RustGlue.roc" if repo else None)

    if zig_spec is not None and not zig_spec.is_file():
        zig_spec = None
    if c_spec is not None and not c_spec.is_file():
        c_spec = None
    if rust_spec is not None and not rust_spec.is_file():
        rust_spec = None
    return inspect_spec, zig_spec, c_spec, rust_spec


def _run_roc_glue(
    roc: str,
    spec: Path,
    out_dir: Path,
    platform_main: Path,
    *,
    tag: str,
    timeout: int,
) -> tuple[bool, list[checker.Violation]]:
    out_dir.mkdir(parents=True, exist_ok=True)
    cmd = [roc, "glue", str(spec), str(out_dir), str(platform_main)]
    try:
        r = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout,
            stdin=subprocess.DEVNULL,
        )
    except subprocess.TimeoutExpired:
        return False, [
            checker.Violation("T1", f"roc-glue:{tag}", f"timed out after {timeout}s (possible non-termination)")
        ]
    combined = (r.stdout + "\n" + r.stderr).strip()
    if r.returncode < 0 or "panic" in combined.lower() or "invariant violated" in combined.lower():
        return False, [
            checker.Violation("T1", f"roc-glue:{tag}", f"compiler crash/panic (rc={r.returncode}): {combined[:500]}")
        ]
    if r.returncode != 0:
        return False, [
            checker.Violation("T1", f"roc-glue:{tag}", f"exited {r.returncode}: {combined[:500]}")
        ]
    return True, []


def evaluate_platform_file(
    roc: str,
    platform_main: Path,
    work_dir: Path,
    *,
    label: str,
    prog: gen.Prog | None = None,
    timeout: int = 30,
    skip_c: bool = False,
    skip_rust: bool = False,
    skip_observe: bool = False,
) -> RunResult:
    inspect_spec, zig_spec, c_spec, rust_spec = resolve_glue_specs(roc)
    violations: list[checker.Violation] = []
    checked: list[str] = ["T1"]

    # 1. Run InspectGlue.roc (T1)
    out_inspect = work_dir / "out_inspect"
    ok_i, v_i = _run_roc_glue(roc, inspect_spec, out_inspect, platform_main, tag="inspect", timeout=timeout)
    violations.extend(v_i)

    # 2. Run ZigGlue.roc (T1 + W1)
    zig_file: Path | None = None
    zig_src: str | None = None
    if zig_spec is not None:
        out_zig = work_dir / "out_zig"
        ok_z, v_z = _run_roc_glue(roc, zig_spec, out_zig, platform_main, tag="zig", timeout=timeout)
        violations.extend(v_z)
        if ok_z:
            zig_file = out_zig / "roc_platform_abi.zig"
            checked.append("W1")
            violations.extend(checker.run_zig_compile_checks(str(zig_file), str(work_dir), timeout=max(60, timeout)))
            if zig_file.is_file():
                zig_src = zig_file.read_text(encoding="utf-8", errors="replace")

    # 3. Run CGlue.roc (T1 + W2)
    c_file: Path | None = None
    c_src: str | None = None
    if not skip_c and c_spec is not None:
        out_c = work_dir / "out_c"
        ok_c, v_c = _run_roc_glue(roc, c_spec, out_c, platform_main, tag="c", timeout=timeout)
        violations.extend(v_c)
        if ok_c:
            c_file = out_c / "roc_platform_abi.h"
            checked.append("W2")
            violations.extend(checker.run_c_compile_checks(str(c_file), str(work_dir), timeout=max(60, timeout)))
            if c_file.is_file():
                c_src = c_file.read_text(encoding="utf-8", errors="replace")

    # 4. Run RustGlue.roc (T1 + W3) when rustc is available on PATH
    rust_file: Path | None = None
    rust_src: str | None = None
    if not skip_rust and rust_spec is not None:
        rustc_bin = checker.resolve_rustc()
        if rustc_bin is None:
            _warn_no_rustc_once()
        else:
            out_rust = work_dir / "out_rust"
            ok_r, v_r = _run_roc_glue(roc, rust_spec, out_rust, platform_main, tag="rust", timeout=timeout)
            violations.extend(v_r)
            if ok_r:
                rust_file = out_rust / "roc_platform_abi.rs"
                checked.append("W3")
                violations.extend(
                    checker.run_rust_compile_checks(
                        str(out_rust),
                        str(work_dir),
                        rustc=rustc_bin,
                        timeout=max(60, timeout),
                    )
                )
                if rust_file.is_file():
                    rust_src = rust_file.read_text(encoding="utf-8", errors="replace")

    # 5. Parse glue_dump.sexp and run S1 + S2
    dump: checker.GlueDump | None = None
    if ok_i:
        dump_path = out_inspect / "glue_dump.sexp"
        if not dump_path.is_file():
            violations.append(checker.Violation("T1", "roc-glue:inspect", "glue_dump.sexp was not written"))
        else:
            try:
                dump = checker.parse_glue_dump(dump_path.read_text(encoding="utf-8"))
            except Exception as exc:
                violations.append(checker.Violation("T1", "glue_dump.sexp", f"parse error: {exc}"))

    if dump is not None:
        checked.append("S1")
        violations.extend(checker.check_s1_abi_self_consistency(dump))
        if prog is not None:
            violations.extend(checker.check_s1_source_faithfulness(prog, dump))
        if zig_src is not None or c_src is not None or rust_src is not None:
            checked.append("S2")
            violations.extend(checker.check_s2_generated_aliases(dump, zig_src, c_src, rust_src))

    # 6. Companion Probe.roc under --specialize=yes (A1) and --specialize=no (A2)
    if prog is not None and dump is not None and not skip_observe:
        probe_dir = work_dir / "probe"
        probe_dir.mkdir(parents=True, exist_ok=True)
        probe_src, probe_map = gen.emit_probe_module(prog)
        probe_path = probe_dir / "Probe.roc"
        probe_path.write_text(probe_src, encoding="utf-8")

        for rule, spec_flag, tag in [("A1", True, "spec_yes"), ("A2", False, "spec_no")]:
            checked.append(rule)
            obs_path = probe_dir / f"{tag}.obs"
            obs_work = probe_dir / f"work_{tag}"
            obs_work.mkdir(parents=True, exist_ok=True)
            status, out_text = hooks.observe_structural(
                roc,
                str(probe_path),
                str(obs_path),
                points="lir.final",
                opt="dev",
                specialize=spec_flag,
                work_dir=str(obs_work),
                timeout=max(60, timeout),
            )
            if status != "ok":
                violations.append(
                    checker.Violation(
                        rule,
                        f"probe:{tag}",
                        f"roc test --opt=dev --specialize={'yes' if spec_flag else 'no'} failed ({status}): {out_text[:400]}",
                    )
                )
            elif not obs_path.is_file() or obs_path.stat().st_size == 0:
                violations.append(
                    checker.Violation(
                        rule,
                        f"probe:{tag}",
                        "ROC_OBSERVE produced no lir.final data (requires a Debug / -Ddev-diagnostics roc with ROC_OBSERVE)",
                    )
                )
            else:
                violations.extend(
                    checker.check_abi_vs_lir(rule, prog, probe_map, dump, str(obs_path))
                )

    return RunResult(
        label=label,
        violations=violations,
        rules_checked=tuple(checked),
        work_dir=work_dir,
    )


def evaluate_prog(
    roc: str,
    prog: gen.Prog,
    work_dir: Path,
    *,
    label: str,
    timeout: int = 30,
    skip_c: bool = False,
    skip_rust: bool = False,
    skip_observe: bool = False,
) -> RunResult:
    plat_dir = work_dir / "platform"
    plat_dir.mkdir(parents=True, exist_ok=True)
    for fname, content in gen.emit_platform_files(prog).items():
        (plat_dir / fname).write_text(content, encoding="utf-8")
    return evaluate_platform_file(
        roc,
        plat_dir / "main.roc",
        work_dir,
        label=label,
        prog=prog,
        timeout=timeout,
        skip_c=skip_c,
        skip_rust=skip_rust,
        skip_observe=skip_observe,
    )


# ---------------------------------------------------------------------------
# Fixture loading & known.txt handling
# ---------------------------------------------------------------------------

def load_case_module(case_py: Path) -> gen.Prog:
    spec = importlib.util.spec_from_file_location(f"glue_case_{case_py.parent.name}", case_py)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if hasattr(mod, "PROG"):
        return mod.PROG
    if hasattr(mod, "build_prog"):
        return mod.build_prog()
    raise ValueError(f"{case_py} must define PROG or build_prog()")


def load_known_rules(fixture_dir: Path) -> set[str]:
    known_file = fixture_dir / "known.txt"
    if not known_file.is_file():
        return set()
    rules: set[str] = set()
    for line in known_file.read_text(encoding="utf-8").splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            for tok in line.split():
                rules.add(tok)
    return rules


def check_target(
    roc: str,
    target: Path,
    out_root: Path,
    *,
    timeout: int = 30,
    skip_c: bool = False,
    skip_rust: bool = False,
    skip_observe: bool = False,
) -> tuple[bool, str]:
    target = target.resolve()
    if target.is_dir():
        case_py = target / "case.py"
        known = load_known_rules(target)
        work_dir = out_root / "check" / target.name
        if work_dir.exists():
            shutil.rmtree(work_dir)
        work_dir.mkdir(parents=True, exist_ok=True)

        if case_py.is_file():
            prog = load_case_module(case_py)
            res = evaluate_prog(
                roc,
                prog,
                work_dir,
                label=target.name,
                timeout=timeout,
                skip_c=skip_c,
                skip_rust=skip_rust,
                skip_observe=skip_observe,
            )
        elif (target / "main.roc").is_file():
            res = evaluate_platform_file(
                roc,
                target / "main.roc",
                work_dir,
                label=target.name,
                prog=None,
                timeout=timeout,
                skip_c=skip_c,
                skip_rust=skip_rust,
                skip_observe=skip_observe,
            )
        else:
            return False, f"FAIL {target}: directory contains neither case.py nor main.roc"

        failed = res.failing_rules()
        unexpected = failed - known
        missing_known = known - failed
        if unexpected or missing_known:
            lines = [f"FAIL {target.name} (checked={','.join(res.rules_checked)}):"]
            if unexpected:
                lines.append(f"  unexpected failures: {sorted(unexpected)}")
                for v in res.violations:
                    if v.rule in unexpected:
                        lines.append(f"    {v.format()}")
            if missing_known:
                lines.append(f"  expected known failures did NOT fire (bug fixed?): {sorted(missing_known)}")
            return False, "\n".join(lines)

        if known:
            sample = next((v.format() for v in res.violations if v.rule in known), "")
            return True, f"PASS {target.name} (known={','.join(sorted(known))}; checked={','.join(res.rules_checked)}) -- {sample}"
        return True, f"PASS {target.name} (checked={','.join(res.rules_checked)})"

    if target.is_file():
        work_dir = out_root / "check" / target.parent.name
        if work_dir.exists():
            shutil.rmtree(work_dir)
        work_dir.mkdir(parents=True, exist_ok=True)
        res = evaluate_platform_file(
            roc,
            target,
            work_dir,
            label=str(target),
            prog=None,
            timeout=timeout,
            skip_c=skip_c,
            skip_rust=skip_rust,
            skip_observe=skip_observe,
        )
        if res.violations:
            lines = [f"FAIL {target} (checked={','.join(res.rules_checked)}):"]
            for v in res.violations[:10]:
                lines.append(f"  {v.format()}")
            return False, "\n".join(lines)
        return True, f"PASS {target} (checked={','.join(res.rules_checked)})"

    return False, f"FAIL {target}: path does not exist"


# ---------------------------------------------------------------------------
# Oracle unit tests (run in selftest, independent of the compiler)
# ---------------------------------------------------------------------------

def run_oracle_unit_tests() -> None:
    # 1. Simultaneous substitution must swap (p0, p1) -> (p1, p0) without capture!
    ty = gen.RecordT((("first", gen.VarT("p0")), ("second", gen.VarT("p1"))))
    swapped = gen.subst_type(ty, {"p0": gen.VarT("p1"), "p1": gen.VarT("p0")})
    assert swapped == gen.RecordT((("first", gen.VarT("p1")), ("second", gen.VarT("p0")))), swapped
    concrete = gen.subst_type(swapped, {"p0": gen.Prim("U64"), "p1": gen.Prim("Str")})
    assert concrete == gen.RecordT((("first", gen.Prim("Str")), ("second", gen.Prim("U64")))), concrete

    # 2. StructMeasure matches shape.zig test case: [u8, u64, u16] -> offsets [0, 8, 16], size 24, align 8
    sz, al, offs = checker.measure_struct([(1, 1, False), (8, 8, False), (2, 2, False)])
    assert (sz, al, offs) == (24, 8, [0, 8, 16]), (sz, al, offs)

    # 3. TagUnionMeasure across discriminant boundaries
    assert checker.expected_disc_size(1) == 0
    assert checker.expected_disc_size(2) == 1
    assert checker.expected_disc_size(256) == 1
    assert checker.expected_disc_size(257) == 2
    assert checker.measure_tag_union(1, [(16, 8), (0, 1)]) == (24, 8, 16)
    assert checker.measure_tag_union(2, [(0, 1)] * 260) == (2, 2, 0)
    assert checker.measure_tag_union(2, [(1, 1), (0, 1)]) == (4, 2, 2)

    # 4. S2 catches #13569-style 1-tag union alias collapsing List(Item) -> Item
    item_t = checker.GlueType(
        id=2,
        shape_id=2,
        rc="noop",
        repr=checker.GlueRepr(kind="record", name="Types.Item", record_fields=()),
        layout=checker.GlueLayout(8, 8, 8, 8, False, "record"),
    )
    list_t = checker.GlueType(
        id=1,
        shape_id=1,
        rc="refcounted",
        repr=checker.GlueRepr(kind="list", child_id=2),
        layout=checker.GlueLayout(12, 4, 24, 8, True, "builtin"),
    )
    wrap_t = checker.GlueType(
        id=0,
        shape_id=0,
        rc="refcounted",
        repr=checker.GlueRepr(
            kind="tag_union",
            name="Types.WrapList",
            tags=(checker.GlueTagVariant("Items", (1,)),),
        ),
        layout=checker.GlueLayout(12, 4, 24, 8, True, "tag_union"),
    )
    fake_dump = checker.GlueDump(provides=(), hosted=(), types={0: wrap_t, 1: list_t, 2: item_t})
    bad_zig = "pub const TypesWrapList = TypesItem;\n"
    good_zig = "pub const TypesWrapList = RocList(TypesItem);\n"
    vs_bad = checker.check_s2_generated_aliases(fake_dump, bad_zig, None)
    assert len(vs_bad) == 1 and vs_bad[0].rule == "S2", vs_bad
    vs_good = checker.check_s2_generated_aliases(fake_dump, good_zig, None)
    assert vs_good == [], vs_good
    bad_rust = "pub type TypesWrapList = TypesItem;\n"
    good_rust = "pub type TypesWrapList = RocList<TypesItem>;\n"
    vs_rbad = checker.check_s2_generated_aliases(fake_dump, None, None, bad_rust)
    assert len(vs_rbad) == 1 and vs_rbad[0].rule == "S2", vs_rbad
    vs_rgood = checker.check_s2_generated_aliases(fake_dump, None, None, good_rust)
    assert vs_rgood == [], vs_rgood

    # 5. S1 catches simulated non-simultaneous substitution (e.g. Pair(U64, Str) swapped wrongly to (U64, U64))
    prog = gen.Prog(
        nominals=(
            gen.NominalDecl("Pair", ("a", "b"), gen.RecordT((("x", gen.VarT("a")), ("y", gen.VarT("b"))))),
            gen.NominalDecl("Swap", ("a", "b"), gen.NomApp("Pair", (gen.VarT("b"), gen.VarT("a")))),
        ),
        provides=(
            gen.ProvidesEntry("get_swapped", "get_swapped", (), gen.NomApp("Swap", (gen.Prim("U64"), gen.Prim("Str")))),
        ),
    )
    u64_t = checker.GlueType(1, 1, "noop", checker.GlueRepr("u64"), checker.GlueLayout(8, 8, 8, 8, False, "builtin"))
    unit_t = checker.GlueType(2, 2, "noop", checker.GlueRepr("unit"), checker.GlueLayout(0, 1, 0, 1, False, "builtin"))
    bad_rec = checker.GlueType(
        0,
        0,
        "noop",
        checker.GlueRepr(
            "record",
            name="Types.Pair",
            record_fields=(
                checker.GlueRecordField("x", 1, False),
                checker.GlueRecordField("y", 1, False),  # bug: both u64 instead of (Str, U64)
            ),
        ),
        checker.GlueLayout(16, 8, 16, 8, False, "record"),
    )
    bad_dump = checker.GlueDump(
        provides=(checker.GlueProvides("get_swapped", "get_swapped", "procedure", (2,), 0),),
        hosted=(),
        types={0: bad_rec, 1: u64_t, 2: unit_t},
    )
    vs_subst = checker.check_s1_source_faithfulness(prog, bad_dump)
    assert any(v.rule == "S1" and ".x" in v.path for v in vs_subst), vs_subst


# ---------------------------------------------------------------------------
# CLI commands
# ---------------------------------------------------------------------------

def cmd_selftest(args: argparse.Namespace) -> int:
    roc = roc_env.resolve_roc()
    out_root = Path(os.environ.get("OUT", str(HERE / "out")))
    out_root.mkdir(parents=True, exist_ok=True)

    run_oracle_unit_tests()
    print("PASS oracle-unit-tests")

    # Smoke-check compositional generator on 2 deterministic seeds with `roc check`
    with tempfile.TemporaryDirectory(prefix="glue_selftest_gen_") as td:
        for seed in (0, 1):
            prog = gen.gen_prog(seed)
            pdir = Path(td) / f"s{seed}"
            pdir.mkdir()
            for fname, content in gen.emit_platform_files(prog).items():
                (pdir / fname).write_text(content, encoding="utf-8")
            probe_src, _ = gen.emit_probe_module(prog)
            (pdir / "Probe.roc").write_text(probe_src, encoding="utf-8")
            for target_f in (pdir / "main.roc", pdir / "Probe.roc"):
                r = subprocess.run(
                    [roc, "check", "--no-cache", str(target_f)],
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                if r.returncode != 0:
                    print(f"FAIL generator-smoke seed={seed} ({target_f.name}):\n{r.stdout}{r.stderr}", file=sys.stderr)
                    return 1
    print("PASS generator-smoke (seeds 0,1)")

    fixtures = [Path(p) for p in args.fixtures] if args.fixtures else sorted((HERE / "tests").glob("*/"))
    all_ok = True
    for fx in fixtures:
        if not fx.is_dir():
            continue
        ok, msg = check_target(
            roc,
            fx,
            out_root,
            timeout=args.timeout,
            skip_c=args.skip_c,
            skip_rust=args.skip_rust,
            skip_observe=args.skip_observe,
        )
        print(msg)
        if not ok:
            all_ok = False

    return 0 if all_ok else 1


def cmd_check(args: argparse.Namespace) -> int:
    roc = roc_env.resolve_roc()
    out_root = Path(os.environ.get("OUT", str(HERE / "out")))
    out_root.mkdir(parents=True, exist_ok=True)

    all_ok = True
    for raw in args.paths:
        ok, msg = check_target(
            roc,
            Path(raw),
            out_root,
            timeout=args.timeout,
            skip_c=args.skip_c,
            skip_rust=args.skip_rust,
            skip_observe=args.skip_observe,
        )
        print(msg)
        if not ok:
            all_ok = False
    return 0 if all_ok else 1


def _classify_fuzz_violation(v: checker.Violation, all_rules_failed: set[str]) -> str | None:
    """Tag violations matching known open upstream issues so fuzz output is easy to triage."""
    if v.rule == "A2" and "A1" not in all_rules_failed and "64-bit size/align mismatch" in v.detail:
        return "known:#13581"
    if v.rule == "S2" and "collapsing container to element" in v.detail:
        return "known:#13569"
    return None


def cmd_fuzz(args: argparse.Namespace) -> int:
    roc = roc_env.resolve_roc()
    out_root = Path(os.environ.get("OUT", str(HERE / "out")))
    fuzz_root = out_root / "fuzz"
    fuzz_root.mkdir(parents=True, exist_ok=True)

    n = args.count
    start_seed = args.seed
    passed = 0
    known_hits = 0
    new_fails = 0

    for i in range(n):
        seed = start_seed + i
        prog = gen.gen_prog(seed)
        work_dir = fuzz_root / f"seed_{seed}"
        if work_dir.exists():
            shutil.rmtree(work_dir)
        work_dir.mkdir(parents=True, exist_ok=True)

        res = evaluate_prog(
            roc,
            prog,
            work_dir,
            label=f"seed={seed}",
            timeout=args.timeout,
            skip_c=args.skip_c,
            skip_rust=args.skip_rust,
            skip_observe=args.skip_observe,
        )
        if not res.violations:
            passed += 1
            print(f"seed {seed}: PASS (checked={','.join(res.rules_checked)})")
            if not args.keep:
                shutil.rmtree(work_dir, ignore_errors=True)
            continue

        tags: list[str] = []
        unknown_vs: list[checker.Violation] = []
        failed_set = res.failing_rules()
        for v in res.violations:
            tag = _classify_fuzz_violation(v, failed_set)
            if tag is not None:
                if tag not in tags:
                    tags.append(tag)
            else:
                unknown_vs.append(v)

        if not unknown_vs:
            known_hits += 1
            first = res.violations[0].format()
            print(f"seed {seed}: KNOWN({','.join(tags)}) -- {first}")
            if not args.keep:
                shutil.rmtree(work_dir, ignore_errors=True)
        else:
            new_fails += 1
            rules = sorted({v.rule for v in unknown_vs})
            print(f"seed {seed}: FAIL({','.join(rules)}) saved in {work_dir}")
            for v in unknown_vs[:5]:
                print(f"  {v.format()}")

    print(f"summary: total={n} pass={passed} known={known_hits} fail={new_fails}")
    return 0 if new_fails == 0 else 1


def cmd_gen(args: argparse.Namespace) -> int:
    prog = gen.gen_prog(args.seed)
    files = gen.emit_platform_files(prog)
    for fname, content in files.items():
        print(f"=== {fname} ===")
        print(content)
    probe_src, _ = gen.emit_probe_module(prog)
    print("=== Probe.roc ===")
    print(probe_src)
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="glue-layout")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_st = sub.add_parser("selftest")
    p_st.add_argument("fixtures", nargs="*")
    p_st.add_argument("--timeout", type=int, default=30)
    p_st.add_argument("--skip-c", action="store_true")
    p_st.add_argument("--skip-rust", action="store_true")
    p_st.add_argument("--skip-observe", action="store_true")

    p_chk = sub.add_parser("check")
    p_chk.add_argument("paths", nargs="+")
    p_chk.add_argument("--timeout", type=int, default=30)
    p_chk.add_argument("--skip-c", action="store_true")
    p_chk.add_argument("--skip-rust", action="store_true")
    p_chk.add_argument("--skip-observe", action="store_true")

    p_fz = sub.add_parser("fuzz")
    p_fz.add_argument("count", nargs="?", type=int, default=10)
    p_fz.add_argument("--seed", type=int, default=0)
    p_fz.add_argument("--timeout", type=int, default=30)
    p_fz.add_argument("--keep", action="store_true")
    p_fz.add_argument("--skip-c", action="store_true")
    p_fz.add_argument("--skip-rust", action="store_true")
    p_fz.add_argument("--skip-observe", action="store_true")

    p_gen = sub.add_parser("gen")
    p_gen.add_argument("seed", type=int)

    args = parser.parse_args(argv)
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
    sys.exit(main())
