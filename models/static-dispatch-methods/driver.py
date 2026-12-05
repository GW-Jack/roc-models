"""Differential oracle driver for the `static-dispatch-methods` formal model.

Called by `run.sh`; see README.md and RULES.md.

  driver.py selftest [DIR...] [--configs a,b,..]
  driver.py check TARGET... [--configs a,b,..]
  driver.py fuzz [N] [--seed S] [--cases K] [--configs a,b,..] [--keep] [--no-reduce]
  driver.py gen SEED [--cases K]
  driver.py reduce SEED [--cases K] [--configs a,b,..]

Environment:
  ROC       compiler binary (resolved via ../../transport/roc_env.py)
  OUT       output directory (default: ./out)
  JOBS      parallel configs per program (default: 4)
  TIMEOUT   per-invocation termination budget in seconds (default: 120)
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
import os
import pickle
import re
import shutil
import subprocess
import sys
from typing import Any

HERE = os.path.dirname(os.path.abspath(__file__))
TRANSPORT = os.path.abspath(os.path.join(HERE, "..", "..", "transport"))
if TRANSPORT not in sys.path:
    sys.path.insert(0, TRANSPORT)
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import roc_env  # noqa: E402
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
TIMEOUT = int(os.environ.get("TIMEOUT", "120"))
JOBS = int(os.environ.get("JOBS", "4"))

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


def tail(s: str, n: int = 14) -> str:
    lines = [ln for ln in s.strip().splitlines() if ln.strip() and not ln.lstrip().startswith("at ")]
    return "\n".join(lines[-n:])


def panic_line(s: str) -> str | None:
    for ln in s.splitlines():
        if SPECIFIC_PANIC_RE.search(ln):
            return ln.strip()[:220]
    for ln in s.splitlines():
        if PANIC_RE.search(ln):
            return ln.strip()[:220]
    return None


def _norm_panic(msg: str) -> str:
    msg = re.sub(r"\bthread\s+\d+\s+", "", msg)
    msg = re.sub(r"0x[0-9a-fA-F]+", "0xADDR", msg)
    return msg


def format_expectation(exp: gen.Expectation) -> str:
    if exp.mode == "exact":
        return f"EXACT {exp.exact_value}"
    toks = ",".join(repr(t) for t in exp.must_contain)
    return f"INSPECT c{exp.case_id} forbid_empty={exp.forbid_empty_record} must_contain=[{toks}]"


def write_program(prog: gen.Program, base: str) -> tuple[str, list[gen.Expectation]]:
    if os.path.isdir(base):
        shutil.rmtree(base)
    os.makedirs(base)
    lib_src, app_src = gen.emit_modules(prog)
    with open(os.path.join(base, "Lib.roc"), "w", encoding="utf-8") as fh:
        fh.write(lib_src)
    with open(os.path.join(base, "app.roc"), "w", encoding="utf-8") as fh:
        fh.write(app_src)
    exps = gen.evaluate_program(prog)
    with open(os.path.join(base, "expected.txt"), "w", encoding="utf-8") as fh:
        for e in exps:
            fh.write(format_expectation(e) + "\n")
    with open(os.path.join(base, "prog.pickle"), "wb") as fh:
        pickle.dump(prog, fh)
    return os.path.abspath(base), exps


def roc_check(work_dir: str, app_name: str = "app.roc") -> str | None:
    try:
        p = subprocess.run(
            [roc(), "check", "--no-cache", app_name],
            cwd=work_dir,
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
            stdin=subprocess.DEVNULL,
        )
    except subprocess.TimeoutExpired:
        return "panic: timeout during roc check"
    both = p.stdout + p.stderr
    pl = panic_line(both)
    if pl:
        return "panic: " + pl
    if p.returncode < 0 or p.returncode >= 128:
        return f"panic: rc={p.returncode} {tail(both, 12)}"
    m = re.search(r"(\d+) errors? and", both)
    if (m and int(m.group(1)) > 0) or p.returncode not in (0, 2):
        return tail(both, 30)
    return None


def run_config(work_dir: str, name: str, app_name: str = "app.roc") -> tuple[str, str]:
    """Return ('ok', stdout) | ('compile', msg) | ('panic', msg) | ('crash', msg)."""
    kind, opt, spec = CONFIGS[name]
    flags = [f"--opt={opt}", f"--specialize={spec}", "--no-cache"]
    try:
        if kind == "run":
            p = subprocess.run(
                [roc()] + flags + [app_name],
                cwd=work_dir,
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

        out_bin = os.path.join(work_dir, f"bin-{name}")
        if os.path.exists(out_bin):
            os.remove(out_bin)
        cmd = [roc(), "build"] + flags + [f"--output={out_bin}", app_name]
        p = subprocess.run(
            cmd,
            cwd=work_dir,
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
        return ("crash", f"timeout ({TIMEOUT}s)")


def check_against_expectations(
    actual_text: str,
    exps: list[gen.Expectation],
) -> list[tuple[int, str, str]]:
    """Verify each stdout line against its reference Expectation (exact or inspect invariant)."""
    got = actual_text.rstrip("\n").split("\n") if actual_text.strip() else []
    diffs: list[tuple[int, str, str]] = []
    n = max(len(exps), len(got))
    for i in range(n):
        if i >= len(exps):
            diffs.append((i, "<missing>", got[i]))
            continue
        if i >= len(got):
            diffs.append((i, format_expectation(exps[i]), "<missing>"))
            continue
        exp = exps[i]
        line = got[i]
        if exp.mode == "exact":
            if line != exp.exact_value:
                diffs.append((i, exp.exact_value or "", line))
        else:
            prefix = f"c{exp.case_id} "
            if not line.startswith(prefix):
                diffs.append((i, f"prefix {prefix!r}", line))
                continue
            payload = line[len(prefix):].strip()
            if not payload:
                diffs.append((i, "non-empty inspect output", line))
                continue
            if exp.forbid_empty_record and payload == "{}":
                diffs.append((i, "non-'{}' inspect output (caught default '{}' bug)", line))
                continue
            missing = [tok for tok in exp.must_contain if tok not in payload]
            if missing:
                diffs.append((i, f"inspect containing {missing!r}", line))
    return diffs


def diff_raw_lines(actual_text: str, ref_lines: list[str]) -> list[tuple[int, str, str]]:
    got = actual_text.rstrip("\n").split("\n") if actual_text.strip() else []
    diffs: list[tuple[int, str, str]] = []
    n = max(len(ref_lines), len(got))
    for i in range(n):
        w = ref_lines[i] if i < len(ref_lines) else "<missing>"
        g = got[i] if i < len(got) else "<missing>"
        if w != g:
            diffs.append((i, w, g))
    return diffs


def check_cross_backend_agreement(
    done: dict[str, tuple[str, str]],
    configs: list[str],
) -> list[str]:
    """Verify byte-for-byte identical stdout across all configs that ran successfully."""
    ok_outputs = [(c, done[c][1]) for c in configs if done[c][0] == "ok"]
    if len(ok_outputs) < 2:
        return []
    ref_c, ref_out = ok_outputs[0]
    ref_lines = ref_out.rstrip("\n").split("\n") if ref_out.strip() else []
    mismatches: list[str] = []
    for other_c, other_out in ok_outputs[1:]:
        if other_out != ref_out:
            d = diff_raw_lines(other_out, ref_lines)
            preview = "; ".join(f"line {i}: {ref_c}={w!r} vs {other_c}={g!r}" for i, w, g in d[:3])
            if len(d) > 3:
                preview += f" (+{len(d) - 3} more)"
            mismatches.append(f"{ref_c} != {other_c}: {preview}")
    return mismatches


def judge_prog(prog: gen.Program, base: str, configs: list[str]) -> dict[str, tuple]:
    work_dir, exps = write_program(prog, base)
    checked = roc_check(work_dir)
    with open(os.path.join(base, "check.txt"), "w", encoding="utf-8") as fh:
        fh.write((checked or "ok") + "\n")

    with ThreadPoolExecutor(max_workers=max(1, min(JOBS, len(configs)))) as pool:
        done = dict(zip(configs, pool.map(lambda c: run_config(work_dir, c), configs)))

    res: dict[str, tuple] = {}
    for c in configs:
        kind, text = done[c]
        if kind != "ok":
            res[c] = (kind, text)
        else:
            diffs = check_against_expectations(text, exps)
            if not diffs:
                res[c] = ("ok", "")
            else:
                res[c] = ("wrong", diffs, text)

    cross = check_cross_backend_agreement(done, configs)
    if cross:
        res["cross-backend"] = ("disagree", "; ".join(cross))

    if checked:
        res["roc-check"] = ("panic", checked) if checked.startswith("panic: ") else ("ill-typed", checked)

    with open(os.path.join(base, "verdicts.txt"), "w", encoding="utf-8") as fh:
        for c, v in res.items():
            fh.write(f"== {c}: {v[0]}\n{v[1:]}\n")
    return res


def judge_roc_target(
    src_path: str,
    base: str,
    configs: list[str],
    expected_lines: list[str] | None,
    lib_path: str | None = None,
) -> dict[str, tuple]:
    if os.path.isdir(base):
        shutil.rmtree(base)
    os.makedirs(base)
    dst_app = os.path.join(base, "app.roc")
    shutil.copy2(src_path, dst_app)
    if lib_path and os.path.isfile(lib_path):
        shutil.copy2(lib_path, os.path.join(base, "Lib.roc"))

    checked = roc_check(base)
    with ThreadPoolExecutor(max_workers=max(1, min(JOBS, len(configs)))) as pool:
        done = dict(zip(configs, pool.map(lambda c: run_config(base, c), configs)))

    res: dict[str, tuple] = {}
    for c in configs:
        kind, text = done[c]
        if kind != "ok":
            res[c] = (kind, text)
        elif expected_lines is not None:
            diffs = diff_raw_lines(text, expected_lines)
            res[c] = ("ok", "") if not diffs else ("wrong", diffs, text)
        else:
            res[c] = ("ok", "")

    cross = check_cross_backend_agreement(done, configs)
    if cross:
        res["cross-backend"] = ("disagree", "; ".join(cross))

    if checked:
        res["roc-check"] = ("panic", checked) if checked.startswith("panic: ") else ("ill-typed", checked)
    return res


def bad(res: dict[str, tuple]) -> list[str]:
    return sorted(c for c, v in res.items() if v[0] != "ok")


def describe(res: dict[str, tuple]) -> str:
    lines = []
    for c, v in sorted(res.items()):
        if v[0] == "ok":
            continue
        if v[0] == "wrong":
            preview = "; ".join(f"line {i}: want={w!r} got={g!r}" for i, w, g in v[1][:3])
            if len(v[1]) > 3:
                preview += f" (+{len(v[1]) - 3} more)"
            lines.append(f"  {c}: wrong {preview}")
        else:
            detail = str(v[1]).replace("\n", "\n      ")
            lines.append(f"  {c}: {v[0]} {detail}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Automatic Reducer
# ---------------------------------------------------------------------------


def _signature(res: dict[str, tuple]) -> dict[str, tuple]:
    sig: dict[str, tuple] = {}
    for c, v in res.items():
        if v[0] != "ok":
            sig[c] = (v[0], _norm_panic(v[1]) if v[0] == "panic" else None)
    return sig


def _same_failure(cand_sig: dict[str, tuple], target_sig: dict[str, tuple]) -> bool:
    for k, want in target_sig.items():
        got = cand_sig.get(k)
        if got is None or got[0] != want[0]:
            return False
        if want[0] == "panic" and got[1] != want[1]:
            return False
    return True


def _sub_val_exprs(expr: gen.ValExpr) -> list[gen.ValExpr]:
    """Candidate simpler subexpressions of the SAME type as `expr`."""
    cands: list[gen.ValExpr] = []
    k = expr.kind
    d = expr.data
    if k == "if_expr":
        cands.extend([d["then"], d["else"]])
    elif k == "combine":
        cands.extend([d["left"], d["right"]])
    elif k == "map_box" and d["box"].ty == expr.ty:
        cands.append(d["box"])
    elif k == "map_tagged" and d["tagged"].ty == expr.ty:
        cands.append(d["tagged"])
    return cands


def reduce_prog(
    prog: gen.Program,
    base: str,
    configs: list[str],
    res: dict[str, tuple],
) -> gen.Program:
    """Isolate a minimal failing Program while preserving the failure signature."""
    target = _signature(res)
    if not target:
        return prog

    # Run the cheapest subset of checks that reproduces the failure signature during search:
    # - If roc-check itself panicked, `roc check` alone reproduces it in milliseconds!
    # - If cross-backend disagreement, run all configs.
    # - Otherwise run only the failing config(s) (preferring run-interp if it also fails).
    if "roc-check" in target and target["roc-check"][0] == "panic":
        want_configs: list[str] = []
        match_target = {"roc-check": target["roc-check"]}
    elif "cross-backend" in target:
        want_configs = list(configs)
        match_target = target
    else:
        failing_cfgs = [c for c in configs if c in target]
        if "run-interp" in failing_cfgs:
            want_configs = ["run-interp"]
            match_target = {"run-interp": target["run-interp"]}
        elif failing_cfgs:
            want_configs = [failing_cfgs[0]]
            match_target = {failing_cfgs[0]: target[failing_cfgs[0]]}
        else:
            want_configs = list(configs)
            match_target = target

    step_n = 0

    def still(cand: gen.Program) -> bool:
        nonlocal step_n
        step_n += 1
        r = judge_prog(cand, os.path.join(base, "reduce", f"s{step_n}"), want_configs)
        return _same_failure(_signature(r), match_target)

    cur = copy.deepcopy(prog)

    # 1. Isolate a single failing case if possible
    if len(cur.cases) > 1:
        isolated = False
        for c in cur.cases:
            cand = copy.deepcopy(cur)
            cand.cases = [c]
            cand = gen.prune_unused(cand)
            if still(cand):
                cur = cand
                isolated = True
                break
        if not isolated:
            # Delta-debugging drop halves
            n = 2
            while len(cur.cases) >= 2:
                chunk = max(1, len(cur.cases) // n)
                reduced_any = False
                for i in range(0, len(cur.cases), chunk):
                    rem = cur.cases[:i] + cur.cases[i + chunk:]
                    if not rem:
                        continue
                    cand = copy.deepcopy(cur)
                    cand.cases = rem
                    cand = gen.prune_unused(cand)
                    if still(cand):
                        cur = cand
                        n = max(2, n - 1)
                        reduced_any = True
                        break
                if not reduced_any:
                    if n >= len(cur.cases):
                        break
                    n = min(len(cur.cases), n * 2)

    # 2. Prune unused declarations even if there was only 1 case initially
    pruned = gen.prune_unused(cur)
    if len(pruned.mono_noms) < len(cur.mono_noms) or len(pruned.opt_recs) < len(cur.opt_recs):
        if still(pruned):
            cur = pruned

    # 3. Shrink top-level ValExprs in the remaining case(s)
    if len(cur.cases) == 1:
        changed = True
        while changed:
            changed = False
            case_data = cur.cases[0].data
            for key, val in list(case_data.items()):
                if isinstance(val, gen.ValExpr):
                    for sub in _sub_val_exprs(val):
                        cand = copy.deepcopy(cur)
                        cand.cases[0].data[key] = sub
                        cand = gen.prune_unused(cand)
                        if still(cand):
                            cur = cand
                            changed = True
                            break
                    if changed:
                        break

    min_dir = os.path.join(base, "min")
    judge_prog(cur, min_dir, configs)
    return cur


# ---------------------------------------------------------------------------
# Unit Checks
# ---------------------------------------------------------------------------


def unit_checks() -> None:
    # 1. Determinism & distinctness across seeds
    p1a = gen.generate(1, cases=8)
    p1b = gen.generate(1, cases=8)
    p2 = gen.generate(2, cases=8)
    assert gen.emit_modules(p1a) == gen.emit_modules(p1b), "generator not deterministic"
    assert gen.evaluate_program(p1a) == gen.evaluate_program(p1b), "reference evaluator not deterministic"
    assert gen.emit_modules(p1a) != gen.emit_modules(p2), "distinct seeds produced identical modules"

    # 2. Generator + reference evaluator + pruning smoke over 40 seeds
    for s in range(1, 41):
        p = gen.generate(s, cases=8)
        exps = gen.evaluate_program(p)
        assert len(exps) == 8
        lib_src, app_src = gen.emit_modules(p)
        assert "Lib :: [].{" in lib_src
        assert "import Lib" in app_src
        assert "main! = |args|" in app_src
        p_single = copy.deepcopy(p)
        p_single.cases = [p.cases[0]]
        pruned = gen.prune_unused(p_single)
        assert len(gen.evaluate_program(pruned)) == 1

    # 3. Oracle synthetic checks: catch '{}' inspect bug (#13613), missing tokens, and cross-backend mismatch
    exp_ins = [gen.Expectation(0, "inspect", must_contain=("Boxed(", "42"), forbid_empty_record=True)]
    assert not check_against_expectations("c0 Boxed(42)\n", exp_ins)
    d_empty = check_against_expectations("c0 {}\n", exp_ins)
    assert d_empty and "{}" in d_empty[0][1], f"expected '{{}}' inspect bug detection, got {d_empty}"
    d_tok = check_against_expectations("c0 Boxed(99)\n", exp_ins)
    assert d_tok and "42" in d_tok[0][1], f"expected missing token detection, got {d_tok}"

    done_bad = {
        "run-interp": ("ok", "c0 Boxed(42)\n"),
        "dev": ("ok", "c0 {}\n"),
    }
    cb = check_cross_backend_agreement(done_bad, ["run-interp", "dev"])
    assert cb and "run-interp != dev" in cb[0], f"expected cross-backend disagreement, got {cb}"

    print("[PASS] unit checks (determinism, ref evaluator, pruning, inspect '{}' & cross-backend oracle)")


# ---------------------------------------------------------------------------
# Subcommands
# ---------------------------------------------------------------------------


def _load_known(path: str) -> set[str]:
    if not os.path.exists(path):
        return set()
    with open(path, encoding="utf-8") as fh:
        return {ln.split()[0] for ln in fh if ln.strip() and not ln.lstrip().startswith("#")}


def cmd_check(args: argparse.Namespace) -> int:
    configs = args.configs.split(",") if args.configs else DEFAULT_CONFIGS
    rc = 0
    for target in args.targets:
        norm = os.path.normpath(target)
        name = os.path.basename(norm)
        work = os.path.join(out_dir(), "check", name)
        if os.path.isdir(norm):
            app_file = os.path.join(norm, "app.roc")
            lib_file = os.path.join(norm, "Lib.roc")
            exp_file = os.path.join(norm, "expected.txt")
            exp = (
                open(exp_file, encoding="utf-8").read().rstrip("\n").split("\n")
                if os.path.isfile(exp_file)
                else None
            )
            known = _load_known(os.path.join(norm, "known.txt"))
            res = judge_roc_target(
                app_file,
                work,
                configs,
                exp,
                lib_path=lib_file if os.path.isfile(lib_file) else None,
            )
        elif os.path.isfile(norm):
            sib_lib = os.path.join(os.path.dirname(norm), "Lib.roc")
            exp_cand = os.path.splitext(norm)[0] + ".expected.txt"
            exp = (
                open(exp_cand, encoding="utf-8").read().rstrip("\n").split("\n")
                if os.path.isfile(exp_cand)
                else None
            )
            known = set()
            res = judge_roc_target(
                norm,
                work,
                configs,
                exp,
                lib_path=sib_lib if os.path.isfile(sib_lib) and os.path.basename(norm) != "Lib.roc" else None,
            )
        else:
            print(f"[FAIL] {target}: not found")
            rc = 1
            continue

        b = set(bad(res))
        want_bad = known & (set(configs) | {"roc-check", "cross-backend"})
        if b != want_bad:
            print(f"[FAIL] {target}: expected failing {sorted(want_bad)}, got {sorted(b)}\n{describe(res)}")
            rc = 1
        else:
            suffix = f" (known: {', '.join(sorted(b))})" if b else ""
            print(f"[PASS] {target}: ok ({','.join(configs)}){suffix}")
    return rc


def cmd_fuzz(args: argparse.Namespace) -> int:
    configs = args.configs.split(",") if args.configs else DEFAULT_CONFIGS
    base = os.path.join(out_dir(), "fuzz")
    os.makedirs(base, exist_ok=True)
    failed = 0
    for k in range(args.n):
        seed = args.seed + k
        prog = gen.generate(
            seed,
            cases=args.cases,
            allow_computed_alias=not getattr(args, "no_computed_alias", False),
        )
        d = os.path.join(base, str(seed))
        res = judge_prog(prog, d, configs)
        b = bad(res)
        if not b:
            has_big = any(m.backing == "big_union" for m in prog.mono_noms)
            tag = " +big_union" if has_big else ""
            print(f"seed {seed}: ok ({len(prog.cases)} cases, {len(prog.mono_noms)} noms{tag})", flush=True)
            if not args.keep:
                shutil.rmtree(d)
            continue

        failed += 1
        if "roc-check" in res and res["roc-check"][0] == "ill-typed" and not any(
            v[0] == "panic" for v in res.values()
        ):
            print(
                f"seed {seed}: GENERATOR BUG (program did not type-check)\n"
                f"{describe({'roc-check': res['roc-check']})}",
                flush=True,
            )
            continue

        print(f"seed {seed}: DISAGREE [{','.join(b)}]\n{describe(res)}", flush=True)
        if not args.no_reduce:
            m = reduce_prog(prog, d, configs, res)
            print(
                f"  reduced to {len(m.cases)} case(s), {len(m.mono_noms)} nom(s) -> {d}/min",
                flush=True,
            )

    print(f"fuzz summary: {args.n - failed} passed, {failed} failed (seeds {args.seed}..{args.seed + args.n - 1})")
    return 1 if failed else 0


def cmd_selftest(args: argparse.Namespace) -> int:
    unit_checks()
    rc = 0
    if args.dirs:
        rc = cmd_check(argparse.Namespace(targets=args.dirs, configs=args.configs))
    f = cmd_fuzz(
        argparse.Namespace(
            n=3,
            seed=900001,
            cases=8,
            configs=args.configs,
            keep=False,
            no_reduce=True,
            no_computed_alias=True,
        )
    )
    return rc or f


def cmd_gen(args: argparse.Namespace) -> int:
    prog = gen.generate(args.seed, cases=args.cases)
    lib_src, app_src = gen.emit_modules(prog)
    exps = gen.evaluate_program(prog)
    print("# === Lib.roc ===")
    print(lib_src)
    print("# === app.roc ===")
    print(app_src)
    print("# === expected ===")
    for e in exps:
        print(f"# {format_expectation(e)}")
    return 0


def cmd_reduce(args: argparse.Namespace) -> int:
    configs = args.configs.split(",") if args.configs else DEFAULT_CONFIGS
    prog = gen.generate(args.seed, cases=args.cases)
    d = os.path.join(out_dir(), "fuzz", str(args.seed))
    res = judge_prog(prog, d, configs)
    if not bad(res):
        print(f"seed {args.seed}: no disagreement")
        return 0
    m = reduce_prog(prog, d, configs, res)
    print(f"reduced to {len(m.cases)} case(s), {len(m.mono_noms)} nom(s) -> {d}/min")
    return 0


def main() -> None:
    ap = argparse.ArgumentParser(description="Differential oracle for static-dispatch-methods")
    sub = ap.add_subparsers(dest="cmd", required=True)

    f = sub.add_parser("fuzz")
    f.add_argument("n", type=int, nargs="?", default=10)
    f.add_argument("--seed", type=int, default=1)
    f.add_argument("--cases", type=int, default=10)
    f.add_argument("--configs")
    f.add_argument("--keep", action="store_true")
    f.add_argument("--no-reduce", action="store_true")
    f.add_argument("--no-computed-alias", action="store_true")

    c = sub.add_parser("check")
    c.add_argument("targets", nargs="+")
    c.add_argument("--configs")

    s = sub.add_parser("selftest")
    s.add_argument("dirs", nargs="*")
    s.add_argument("--configs")

    g = sub.add_parser("gen")
    g.add_argument("seed", type=int)
    g.add_argument("--cases", type=int, default=10)

    r = sub.add_parser("reduce")
    r.add_argument("seed", type=int)
    r.add_argument("--cases", type=int, default=10)
    r.add_argument("--configs")

    a = ap.parse_args()
    fn = {
        "fuzz": cmd_fuzz,
        "check": cmd_check,
        "selftest": cmd_selftest,
        "gen": cmd_gen,
        "reduce": cmd_reduce,
    }
    sys.exit(fn[a.cmd](a) or 0)


if __name__ == "__main__":
    main()
