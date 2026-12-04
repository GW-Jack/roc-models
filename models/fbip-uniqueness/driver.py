"""Driver for the `fbip-uniqueness` model.

Compiles Roc programs across the 4-mode matrix:
  - `--specialize=no --opt=dev`   (Boxy, dev)
  - `--specialize=no --opt=speed` (Boxy, speed)
  - `--specialize=yes --opt=dev`  (LSS, dev)
  - `--specialize=yes --opt=speed` (LSS, speed)

Captures `lir.final` via `ROC_OBSERVE="lir.final@..."` using `../../transport/`
helpers (`roc_env`, `hooks`, `hooks.sh`), strictly decodes every stream with
`structural.py`, and runs `analyze.py` to decide the FBIP / uniqueness-preservation
judgment.
"""

from __future__ import annotations

import argparse
import os
import shlex
import shutil
import subprocess
import sys
from typing import Any

HERE = os.path.dirname(os.path.abspath(__file__))
TRANSPORT_DIR = os.path.abspath(os.path.join(HERE, "..", "..", "transport"))
sys.path.insert(0, HERE)
sys.path.insert(0, TRANSPORT_DIR)

import analyze  # noqa: E402
import gen  # noqa: E402
import hooks  # noqa: E402
import roc_env  # noqa: E402
import structural  # noqa: E402


DEFAULT_MODES: tuple[tuple[str, str], ...] = (
    ("no", "dev"),
    ("no", "speed"),
    ("yes", "dev"),
    ("yes", "speed"),
)


def parse_modes(spec: str | None) -> list[tuple[str, str]]:
    if not spec:
        return list(DEFAULT_MODES)
    out: list[tuple[str, str]] = []
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if "/" not in part:
            raise ValueError(f"invalid mode {part!r}; expected 'no/dev', 'no/speed', 'yes/dev', or 'yes/speed'")
        sp, opt = part.split("/", 1)
        if sp not in ("no", "yes") or opt not in ("dev", "speed"):
            raise ValueError(f"invalid mode {part!r}; expected specialize in {{no,yes}} and opt in {{dev,speed}}")
        out.append((sp, opt))
    if not out:
        raise ValueError("empty --modes specification")
    return out


def _is_app_file(src_path: str) -> bool:
    with open(src_path, encoding="utf-8", errors="replace") as f:
        head = f.read(4000)
    return "app [" in head or head.lstrip().startswith("app")


def observe_lir_final(
    roc: str,
    src_path: str,
    obs_path: str,
    log_path: str,
    *,
    specialize: str,
    opt: str,
    timeout: int = 180,
) -> tuple[str, str]:
    """Compile and run `src_path` capturing `lir.final` via `ROC_OBSERVE`.

    Uses `transport/hooks.observe_structural` for `--specialize=yes` and
    `transport/hooks.sh`'s `roc_observe_structural` for explicit `--specialize=no`
    (since `roc test --opt=speed` defaults `--specialize` to `yes`).
    """
    src_abs = os.path.abspath(src_path)
    obs_abs = os.path.abspath(obs_path)
    log_abs = os.path.abspath(log_path)
    os.makedirs(os.path.dirname(obs_abs), exist_ok=True)
    os.makedirs(os.path.dirname(log_abs), exist_ok=True)
    if os.path.exists(obs_abs):
        os.remove(obs_abs)

    if specialize == "yes":
        work_dir = os.path.dirname(log_abs)
        status, text = hooks.observe_structural(
            roc,
            src_abs,
            obs_abs,
            points="lir.final",
            opt=opt,
            specialize=True,
            work_dir=work_dir,
            timeout=timeout,
        )
        with open(log_abs, "w", encoding="utf-8") as f:
            f.write(text)
        return status, text

    # Explicit `--specialize=no` routed through `../../transport/hooks.sh`.
    work_dir = os.path.dirname(src_abs)
    fname = os.path.basename(src_abs)
    is_app = _is_app_file(src_abs)
    if is_app:
        out_bin = os.path.join(os.path.dirname(obs_abs), f"app_{specialize}_{opt}.bin")
        subcmd = ["build", "--no-cache", f"--opt={opt}", "--specialize=no", "--output", out_bin, fname]
    else:
        subcmd = ["test", "--no-cache", f"--opt={opt}", "--specialize=no", fname]

    hooks_sh = os.path.join(TRANSPORT_DIR, "hooks.sh")
    shell_cmd = (
        f"source {shlex.quote(hooks_sh)} && "
        f"roc_observe_structural {shlex.quote(work_dir)} lir.final "
        f"{shlex.quote(obs_abs)} {shlex.quote(log_abs)} "
        + " ".join(shlex.quote(a) for a in subcmd)
    )
    env = dict(os.environ)
    env["ROC"] = roc
    try:
        p = subprocess.run(
            ["bash", "-c", shell_cmd],
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return "timeout", ""

    text = ""
    if os.path.exists(log_abs):
        with open(log_abs, encoding="utf-8", errors="replace") as f:
            text = f.read()
    if p.returncode < 0 or "panic" in text or "invariant violated" in text:
        return "compiler-crash", text
    return ("ok" if p.returncode == 0 else f"exit {p.returncode}"), text


def check_one_file(
    roc: str,
    src_path: str,
    out_dir: str,
    *,
    modes: list[tuple[str, str]],
    linear: bool = False,
    strict_rc: bool = False,
    strict_speed_proofs: bool = False,
    include_builtins: bool = False,
    verbose: bool = False,
) -> tuple[bool, dict[tuple[str, str], dict[str, Any]]]:
    """Run all requested modes on `src_path`; return `(all_clean, per_mode_results)`."""
    os.makedirs(out_dir, exist_ok=True)
    results: dict[tuple[str, str], dict[str, Any]] = {}
    all_clean = True

    for sp, opt in modes:
        tag = f"spec_{sp}_opt_{opt}"
        obs_path = os.path.join(out_dir, f"{tag}.obs")
        log_path = os.path.join(out_dir, f"{tag}.log")
        status, text = observe_lir_final(
            roc, src_path, obs_path, log_path, specialize=sp, opt=opt
        )
        mode_res: dict[str, Any] = {
            "status": status,
            "obs_path": obs_path,
            "log_path": log_path,
            "findings": [],
            "stats": None,
            "ok": False,
        }
        results[(sp, opt)] = mode_res

        if status not in ("ok", "exit 2"):
            all_clean = False
            mode_res["error"] = f"roc failed ({status}); see {log_path}"
            continue

        if not os.path.isfile(obs_path) or os.path.getsize(obs_path) == 0:
            all_clean = False
            mode_res["error"] = (
                f"no ROC_OBSERVE lir.final stream written to {obs_path}; "
                f"compiler must be a Debug or -Ddev-diagnostics build supporting ROC_OBSERVE"
            )
            continue

        try:
            stream = structural.load_stream(obs_path)
            if not stream.by_point("lir.final"):
                all_clean = False
                mode_res["error"] = f"{obs_path} contains no lir.final records"
                continue
            findings, stats = analyze.analyze_obs_file(
                obs_path,
                opt=opt,
                linear=linear,
                strict_rc=strict_rc,
                strict_speed_proofs=strict_speed_proofs,
                include_builtins=include_builtins,
            )
        except Exception as exc:  # noqa: BLE001
            all_clean = False
            mode_res["error"] = f"decode/analyze error: {exc}"
            continue

        mode_res["findings"] = findings
        mode_res["stats"] = stats
        errors = [f for f in findings if f.severity == "error"]
        mode_res["ok"] = len(errors) == 0
        if not mode_res["ok"]:
            all_clean = False

    return all_clean, results


def _print_mode_results(
    label: str,
    modes: list[tuple[str, str]],
    results: dict[tuple[str, str], dict[str, Any]],
    *,
    verbose: bool = False,
) -> None:
    for sp, opt in modes:
        r = results[(sp, opt)]
        mode_str = f"--specialize={sp} --opt={opt}"
        if "error" in r:
            print(f"FAIL  {label} [{mode_str}]: {r['error']}")
            continue
        stats: analyze.Stats = r["stats"]
        findings: list[analyze.Finding] = r["findings"]
        verdict = "ok  " if r["ok"] else "FAIL"
        print(f"{verdict}  {label} [{mode_str}] {stats.format_line(findings)}")
        for f in findings:
            if f.severity == "error" or verbose:
                print("  " + f.format_line())


def cmd_check(args: argparse.Namespace) -> int:
    roc = roc_env.resolve_roc()
    modes = parse_modes(args.modes)
    out_root = os.path.join(HERE, "out", "check")
    overall_ok = True

    for src in args.files:
        src_abs = os.path.abspath(src)
        key = os.path.splitext(os.path.basename(src_abs))[0]
        all_clean, results = check_one_file(
            roc,
            src_abs,
            os.path.join(out_root, key),
            modes=modes,
            linear=args.linear,
            strict_rc=args.strict_rc,
            strict_speed_proofs=args.strict_speed_proofs,
            include_builtins=args.include_builtins,
            verbose=args.verbose,
        )
        _print_mode_results(src, modes, results, verbose=args.verbose)
        if not all_clean:
            overall_ok = False

    return 0 if overall_ok else 1


def cmd_fuzz(args: argparse.Namespace) -> int:
    roc = roc_env.resolve_roc()
    modes = parse_modes(args.modes)
    out_root = os.path.join(HERE, "out", "fuzz")
    os.makedirs(out_root, exist_ok=True)

    n = args.count
    seed0 = args.seed
    bad_seeds = 0
    mode_fail_counts: dict[tuple[str, str], int] = {m: 0 for m in modes}
    rule_counts: dict[str, int] = {}

    for seed in range(seed0, seed0 + n):
        sdir = os.path.join(out_root, f"s{seed}")
        if os.path.isdir(sdir):
            shutil.rmtree(sdir)
        os.makedirs(sdir, exist_ok=True)
        main_roc = os.path.join(sdir, "Main.roc")
        gen.generate_to_path(
            main_roc,
            seed=seed,
            depth=args.depth,
            n_iters=args.iters,
            cross_module=not args.no_cross_module,
        )
        all_clean, results = check_one_file(
            roc,
            main_roc,
            os.path.join(sdir, "obs"),
            modes=modes,
            linear=True,
            strict_rc=args.strict_rc,
            strict_speed_proofs=args.strict_speed_proofs,
            include_builtins=args.include_builtins,
            verbose=args.verbose,
        )

        if all_clean:
            if not args.keep_all:
                shutil.rmtree(sdir)
            print(f"seed {seed}: ok (all {len(modes)} modes clean)")
        else:
            bad_seeds += 1
            mode_summary = []
            for m in modes:
                r = results[m]
                if "error" in r:
                    mode_fail_counts[m] += 1
                    mode_summary.append(f"{m[0]}/{m[1]}=ERR")
                elif not r["ok"]:
                    mode_fail_counts[m] += 1
                    errs = [f for f in r["findings"] if f.severity == "error"]
                    rules = sorted({f.rule for f in errs})
                    for f in errs:
                        rule_counts[f.rule] = rule_counts.get(f.rule, 0) + 1
                    mode_summary.append(f"{m[0]}/{m[1]}={','.join(rules)}")
                else:
                    mode_summary.append(f"{m[0]}/{m[1]}=ok")
            print(f"seed {seed}: FINDING [{'; '.join(mode_summary)}] (kept in {sdir})")
            if args.verbose:
                _print_mode_results(f"seed {seed}", modes, results, verbose=True)

    mode_totals = ", ".join(f"{m[0]}/{m[1]}:{c}" for m, c in mode_fail_counts.items())
    rule_totals = ", ".join(f"{k}={v}" for k, v in sorted(rule_counts.items())) or "none"
    print(f"fuzz: {n} programs, {bad_seeds} with findings; failures_by_mode=[{mode_totals}] rules=[{rule_totals}]")
    return 0 if bad_seeds == 0 else 1


def cmd_selftest(args: argparse.Namespace) -> int:
    # 1. Offline synthetic unit tests covering every U-* rule and gen.py determinism.
    p = subprocess.run(
        [sys.executable, "-I", os.path.join(HERE, "tests", "selftest.py")],
        check=False,
    )
    if p.returncode != 0:
        return p.returncode

    roc = roc_env.resolve_roc()
    out_dir = os.path.join(HERE, "out", "selftest")
    os.makedirs(out_dir, exist_ok=True)

    # 2. Clean linear fixture: MUST pass with 0 findings across all 4 modes.
    clean_roc = os.path.join(HERE, "tests", "clean_linear.roc")
    ok_clean, res_clean = check_one_file(
        roc, clean_roc, os.path.join(out_dir, "clean_linear"),
        modes=list(DEFAULT_MODES), linear=True,
    )
    _print_mode_results("tests/clean_linear.roc", list(DEFAULT_MODES), res_clean)
    if not ok_clean:
        print("FAIL selftest: tests/clean_linear.roc had findings")
        return 1

    # 3. Intentionally shared fixture: MUST pass with 0 findings across all 4 modes (no false positives).
    shared_roc = os.path.join(HERE, "tests", "legit_shared.roc")
    ok_shared, res_shared = check_one_file(
        roc, shared_roc, os.path.join(out_dir, "legit_shared"),
        modes=list(DEFAULT_MODES), linear=False,
    )
    _print_mode_results("tests/legit_shared.roc", list(DEFAULT_MODES), res_shared)
    if not ok_shared:
        print("FAIL selftest: tests/legit_shared.roc had false positive findings")
        return 1

    # 4. Real compiler observation check on `tests/dismantle_across_join.roc`:
    #    Verify all 4 modes pass `roc test` (semantic correctness) and decode cleanly;
    #    Boxy (`no/dev`, `no/speed`) and `yes/speed` must be clean; report whether
    #    `yes/dev` reproduces the known missed-dismantle bug (does not fail selftest
    #    if fixed upstream!).
    neg_roc = os.path.join(HERE, "tests", "dismantle_across_join.roc")
    _, res_neg = check_one_file(
        roc, neg_roc, os.path.join(out_dir, "dismantle_across_join"),
        modes=list(DEFAULT_MODES), linear=True,
    )
    for m in (("no", "dev"), ("no", "speed"), ("yes", "speed")):
        if not res_neg[m]["ok"]:
            _print_mode_results("tests/dismantle_across_join.roc", [m], res_neg)
            print(f"FAIL selftest: expected {m} clean on tests/dismantle_across_join.roc")
            return 1
    r_yd = res_neg[("yes", "dev")]
    if "error" in r_yd:
        print(f"FAIL selftest: tests/dismantle_across_join.roc [yes/dev]: {r_yd['error']}")
        return 1
    yd_rules = sorted({f.rule for f in r_yd["findings"] if f.severity == "error"})
    if yd_rules:
        print(f"ok   tests/dismantle_across_join.roc [yes/dev] caught known compiler FBIP violation: {yd_rules}")
    else:
        print("ok   tests/dismantle_across_join.roc [yes/dev] clean (known compiler FBIP violation fixed!)")

    # 5. Compositional generator smoke test: generate seed 1 (with cross-module helper),
    #    verify `roc test` (reference oracle) passes and `lir.final` decodes cleanly across all 4 modes.
    gen_dir = os.path.join(out_dir, "gen1")
    if os.path.isdir(gen_dir):
        shutil.rmtree(gen_dir)
    os.makedirs(gen_dir, exist_ok=True)
    gen_roc = os.path.join(gen_dir, "Main.roc")
    gen.generate_to_path(gen_roc, seed=1, depth=2, n_iters=5, cross_module=True)
    _, res_gen = check_one_file(
        roc, gen_roc, os.path.join(gen_dir, "obs"),
        modes=list(DEFAULT_MODES), linear=True,
    )
    for m in DEFAULT_MODES:
        r = res_gen[m]
        if "error" in r:
            print(f"FAIL selftest: generated seed 1 [{m[0]}/{m[1]}]: {r['error']}")
            return 1
    gen_status = ", ".join(
        f"{m[0]}/{m[1]}={'ok' if res_gen[m]['ok'] else len([f for f in res_gen[m]['findings'] if f.severity == 'error'])}"
        for m in DEFAULT_MODES
    )
    print(f"ok   generated compositional program (seed 1, cross-module) compiles, passes reference expect, decodes lir.final [{gen_status}]")
    print("selftest: passed")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="FBIP / uniqueness-preservation model driver.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    sub.add_parser("selftest", help="Run offline unit tests and live compiler fixture checks")

    p_check = sub.add_parser("check", help="Check one or more .roc files across compilation modes")
    p_check.add_argument("files", nargs="+")
    p_check.add_argument("--modes", default=None, help="Comma-separated modes, e.g. no/dev,no/speed,yes/dev,yes/speed")
    p_check.add_argument("--linear", action="store_true")
    p_check.add_argument("--strict-rc", action="store_true")
    p_check.add_argument("--strict-speed-proofs", action="store_true")
    p_check.add_argument("--include-builtins", action="store_true")
    p_check.add_argument("--verbose", action="store_true")

    p_fuzz = sub.add_parser("fuzz", help="Generate and check N compositional linear pipeline programs")
    p_fuzz.add_argument("count", nargs="?", type=int, default=10)
    p_fuzz.add_argument("--seed", type=int, default=1)
    p_fuzz.add_argument("--depth", type=int, default=3)
    p_fuzz.add_argument("--iters", type=int, default=5)
    p_fuzz.add_argument("--modes", default=None)
    p_fuzz.add_argument("--no-cross-module", action="store_true")
    p_fuzz.add_argument("--strict-rc", action="store_true")
    p_fuzz.add_argument("--strict-speed-proofs", action="store_true")
    p_fuzz.add_argument("--include-builtins", action="store_true")
    p_fuzz.add_argument("--keep-all", action="store_true")
    p_fuzz.add_argument("--verbose", action="store_true")

    args = ap.parse_args(argv)
    if args.cmd == "selftest":
        return cmd_selftest(args)
    if args.cmd == "check":
        return cmd_check(args)
    if args.cmd == "fuzz":
        return cmd_fuzz(args)
    return 2


if __name__ == "__main__":
    sys.exit(main())
