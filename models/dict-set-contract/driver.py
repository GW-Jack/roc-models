"""Driver for the dict-set-contract model. Called by run.sh; see README.md.

  driver.py selftest [DIR...] [--configs a,b,..]
  driver.py check TARGET... [--configs a,b,..]
  driver.py fuzz [N] [--seed S] [--suite all|dict|set] [--cases K] [--configs a,b,..] [--keep] [--no-reduce]
  driver.py gen SEED [--suite all|dict|set] [--cases K]
  driver.py reduce SEED [--suite all|dict|set] [--cases K] [--configs a,b,..]

Environment: ROC (the compiler, resolved via ../../transport/roc_env.py), OUT (output directory),
JOBS (parallel configs per program, default 3).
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
import ref_eval as ref  # noqa: E402
import gen  # noqa: E402

# name: (kind, opt, specialize)
CONFIGS = {
    "run-interp": ("run", "interpreter", "no"),
    "dev": ("build", "dev", "no"),
    "dev-spec": ("build", "dev", "yes"),
    "speed": ("build", "speed", "yes"),
    "speed-boxy": ("build", "speed", "no"),
}
DEFAULT = list(CONFIGS)
TIMEOUT = 300
JOBS = int(os.environ.get("JOBS", "3"))

KNOWN_PANICS: dict[str, str] = {}


def roc() -> str:
    return roc_env.resolve_roc()


def out_dir() -> str:
    return os.environ.get("OUT", os.path.join(HERE, "out"))


def tail(s: str, n: int = 12) -> str:
    lines = [ln for ln in s.strip().splitlines() if ln.strip() and not ln.lstrip().startswith("at ")]
    return "\n".join(lines[-n:])


def panic_line(s: str) -> str | None:
    for ln in s.splitlines():
        if "panic:" in ln or "invariant violated" in ln or "reached unreachable" in ln:
            return ln.strip()
    return None


def write_program(prog: ref.Prog, base: str) -> tuple[str, list[str]]:
    if os.path.isdir(base):
        shutil.rmtree(base)
    os.makedirs(base)
    app_src = gen.emit_app(prog)
    with open(os.path.join(base, "app.roc"), "w", encoding="utf-8") as fh:
        fh.write(app_src)
    expected = ref.expected_lines(prog)
    with open(os.path.join(base, "expected.txt"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(expected) + "\n")
    with open(os.path.join(base, "prog.pickle"), "wb") as fh:
        pickle.dump(prog, fh)
    return os.path.abspath(base), expected


def roc_check(work_dir: str, app_name: str = "app.roc") -> str | None:
    p = subprocess.run(
        [roc(), "check", "--no-cache", app_name],
        cwd=work_dir,
        capture_output=True,
        text=True,
        timeout=TIMEOUT,
        stdin=subprocess.DEVNULL,
    )
    both = p.stdout + p.stderr
    pl = panic_line(both)
    if pl:
        return "panic: " + pl
    m = re.search(r"(\d+) errors? and", both)
    if (m and int(m.group(1)) > 0) or p.returncode not in (0, 2):
        return tail(both, 30)
    return None


def run_config(work_dir: str, name: str, app_name: str = "app.roc") -> tuple[str, str]:
    """('ok', stdout) | ('compile', msg) | ('panic', msg) | ('crash', msg)."""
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
            if p.returncode not in (0, 2):
                return ("crash", f"rc={p.returncode} {tail(both)}")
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
        if not os.path.exists(out_bin):
            return ("compile", f"rc={p.returncode} {tail(both, 30)}")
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
        if q.returncode != 0:
            return ("crash", f"rc={q.returncode} {tail(q.stderr or q.stdout)}")
        return ("ok", q.stdout)
    except subprocess.TimeoutExpired:
        return ("crash", "timeout")


def diff_lines(actual_text: str, expected: list[str]) -> list[tuple[int, str, str]]:
    got = actual_text.rstrip("\n").split("\n") if actual_text.strip() else []
    diffs = []
    n = max(len(expected), len(got))
    for i in range(n):
        w = expected[i] if i < len(expected) else "<missing>"
        g = got[i] if i < len(got) else "<missing>"
        if w != g:
            diffs.append((i, w, g))
    return diffs


def judge_prog(prog: ref.Prog, base: str, configs: list[str]) -> dict[str, tuple]:
    work_dir, expected = write_program(prog, base)
    checked = roc_check(work_dir)
    with open(os.path.join(base, "check.txt"), "w", encoding="utf-8") as fh:
        fh.write((checked or "ok") + "\n")

    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        done = dict(zip(configs, pool.map(lambda c: run_config(work_dir, c), configs)))

    res: dict[str, tuple] = {}
    for c in configs:
        kind, text = done[c]
        if kind != "ok":
            res[c] = (kind, text)
        else:
            diffs = diff_lines(text, expected)
            if not diffs:
                res[c] = ("ok", "")
            else:
                res[c] = ("wrong", diffs, text)

    if checked:
        res["roc-check"] = ("panic", checked) if checked.startswith("panic: ") else ("ill-typed", checked)

    with open(os.path.join(base, "verdicts.txt"), "w", encoding="utf-8") as fh:
        for c, v in res.items():
            fh.write(f"== {c}: {v[0]}\n{v[1:]}\n")
    return res


def judge_roc_file(roc_path: str, base: str, configs: list[str], expected: list[str] | None) -> dict[str, tuple]:
    if os.path.isdir(base):
        shutil.rmtree(base)
    os.makedirs(base)
    dst = os.path.join(base, "app.roc")
    shutil.copy2(roc_path, dst)

    checked = roc_check(base)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        done = dict(zip(configs, pool.map(lambda c: run_config(base, c), configs)))

    res: dict[str, tuple] = {}
    ref_out = expected
    if ref_out is None:
        for c in configs:
            if done[c][0] == "ok":
                ref_out = done[c][1].rstrip("\n").split("\n") if done[c][1].strip() else []
                break

    for c in configs:
        kind, text = done[c]
        if kind != "ok":
            res[c] = (kind, text)
        elif ref_out is None:
            res[c] = ("ok", "")
        else:
            diffs = diff_lines(text, ref_out)
            res[c] = ("ok", "") if not diffs else ("wrong", diffs, text)

    if checked:
        res["roc-check"] = ("panic", checked) if checked.startswith("panic: ") else ("ill-typed", checked)
    return res


def bad(res: dict[str, tuple]) -> list[str]:
    return sorted(c for c, v in res.items() if v[0] != "ok")


def classify(res: dict[str, tuple]) -> tuple[list[str], bool]:
    """Return (known_ids, has_new_disagreement)."""
    ids: set[str] = set()
    unexplained = False
    for c, v in res.items():
        if v[0] == "ok":
            continue
        hit = [issue for msg, issue in KNOWN_PANICS.items() if isinstance(v[1], str) and msg in v[1]]
        if hit:
            ids.update(hit)
        else:
            unexplained = True
    return sorted(ids), unexplained


def describe(res: dict[str, tuple]) -> str:
    lines = []
    for c, v in sorted(res.items()):
        if v[0] == "ok":
            continue
        if v[0] == "wrong":
            preview = "; ".join(f"line {i}: want={w[:120]!r} got={g[:120]!r}" for i, w, g in v[1][:3])
            if len(v[1]) > 3:
                preview += f" (+{len(v[1]) - 3} more)"
            lines.append(f"  {c}: wrong {preview}")
        else:
            detail = str(v[1]).replace("\n", "\n      ")
            lines.append(f"  {c}: {v[0]} {detail}")
    return "\n".join(lines)


# --------------------------------------------------------------------------------------------- DAG reduction

def _step_sources(op: str, args: tuple[Any, ...]) -> list[str]:
    if op in ("insert", "remove", "update", "clear", "reserve", "release_excess_capacity", "keep_if", "drop_if", "map", "churn"):
        return [args[0]]
    if op in ("insert_all", "remove_all", "keep_shared", "union", "intersection", "difference"):
        return [args[0], args[1]]
    return []


def _prune_statics(prog: ref.Prog) -> ref.Prog:
    used_d: set[str] = set()
    for c in prog.dict_cases:
        used_d.update(c.static_refs)
        for st in c.steps:
            if st.op == "static":
                used_d.add(st.args[0])
    used_s: set[str] = set()
    for c in prog.set_cases:
        used_s.update(c.static_refs)
        for st in c.steps:
            if st.op == "static":
                used_s.add(st.args[0])
    prog.static_dicts = [sd for sd in prog.static_dicts if sd.name in used_d]
    prog.static_sets = [ss for ss in prog.static_sets if ss.name in used_s]
    return prog


def _drop_step_from_case(case: ref.DictCase | ref.SetCase, idx: int) -> ref.DictCase | ref.SetCase | None:
    """Drop step `idx` if no later step depends on its output variable."""
    target_var = case.steps[idx].out_var
    for later in case.steps[idx + 1 :]:
        if target_var in _step_sources(later.op, later.args):
            return None
    if len(case.steps) <= 1:
        return None
    nc = copy.deepcopy(case)
    nc.steps.pop(idx)
    # Recompute static_refs to only those still used in steps before filtering observations.
    still_static = {st.args[0] for st in nc.steps if st.op == "static"}
    nc.static_refs = [s for s in nc.static_refs if s in still_static]
    defined = {st.out_var for st in nc.steps} | set(nc.static_refs)
    nc.watch_vars = [w for w in nc.watch_vars if w in defined]
    if not nc.watch_vars:
        nc.watch_vars = [nc.steps[-1].out_var]
    nc.fold_vars = [w for w in nc.fold_vars if w in defined]
    nc.eq_pairs = [(a, b) for a, b in nc.eq_pairs if a in defined and b in defined]
    if isinstance(nc, ref.DictCase):
        nc.kv_proj_vars = [w for w in nc.kv_proj_vars if w in defined]
    return nc


def _norm_panic(msg: str) -> str:
    msg = re.sub(r"^thread \d+ ", "", msg)
    msg = re.sub(r"; borrowed .*$", "", msg)
    return msg


def _signature(res: dict[str, tuple]) -> dict[str, tuple]:
    sig = {}
    for c, v in res.items():
        if v[0] != "ok":
            sig[c] = (v[0], _norm_panic(v[1]) if v[0] == "panic" else None)
    return sig


def reduce_prog(prog: ref.Prog, base: str, configs: list[str], res: dict[str, tuple]) -> ref.Prog:
    """Isolate a single failing case and shrink its DAG while preserving the failure signature."""
    target = _signature(res)
    want = [c for c in configs if c in target]
    if not want:
        return prog

    step_n = 0

    def still(cand: ref.Prog) -> bool:
        nonlocal step_n
        step_n += 1
        r = judge_prog(cand, os.path.join(base, "reduce", f"s{step_n}"), want)
        s = _signature(r)
        return all(s.get(c, ("ok",))[0] == target[c][0] for c in want) and all(
            s.get(c) == target[c] for c in want if target[c][0] == "panic"
        )

    cur = copy.deepcopy(prog)

    # 1. Isolate one failing DictCase or SetCase.
    isolated = False
    for i in range(len(cur.dict_cases)):
        cand = _prune_statics(
            ref.Prog(
                static_dicts=list(cur.static_dicts),
                static_sets=[],
                dict_cases=[copy.deepcopy(cur.dict_cases[i])],
                set_cases=[],
            )
        )
        if still(cand):
            cur = cand
            isolated = True
            break
    if not isolated:
        for i in range(len(cur.set_cases)):
            cand = _prune_statics(
                ref.Prog(
                    static_dicts=[],
                    static_sets=list(cur.static_sets),
                    dict_cases=[],
                    set_cases=[copy.deepcopy(cur.set_cases[i])],
                )
            )
            if still(cand):
                cur = cand
                isolated = True
                break

    # 2. Shrink DAG steps in the isolated case.
    if len(cur.dict_cases) + len(cur.set_cases) == 1:
        is_dict = len(cur.dict_cases) == 1
        changed = True
        while changed:
            changed = False
            case_obj = cur.dict_cases[0] if is_dict else cur.set_cases[0]
            # Try removing steps from end backwards.
            for idx in range(len(case_obj.steps) - 1, -1, -1):
                shrunk_case = _drop_step_from_case(case_obj, idx)
                if shrunk_case is None:
                    continue
                cand = copy.deepcopy(cur)
                if is_dict:
                    cand.dict_cases[0] = shrunk_case  # type: ignore[assignment]
                else:
                    cand.set_cases[0] = shrunk_case  # type: ignore[assignment]
                cand = _prune_statics(cand)
                if still(cand):
                    cur = cand
                    changed = True
                    break

        # 3. Shrink churn step sequences if present.
        case_obj = cur.dict_cases[0] if is_dict else cur.set_cases[0]
        for idx, st in enumerate(case_obj.steps):
            if st.op != "churn":
                continue
            src, ins1, rems1, ins2, rems2 = st.args
            seqs = [list(ins1), list(rems1), list(ins2), list(rems2)]
            for s_i in range(4):
                while len(seqs[s_i]) > 1:
                    half = seqs[s_i][: len(seqs[s_i]) // 2]
                    cand = copy.deepcopy(cur)
                    c_obj = cand.dict_cases[0] if is_dict else cand.set_cases[0]
                    new_seqs = [list(x) for x in seqs]
                    new_seqs[s_i] = half
                    c_obj.steps[idx].args = (src, new_seqs[0], new_seqs[1], new_seqs[2], new_seqs[3])
                    if still(cand):
                        cur = cand
                        seqs[s_i] = half
                    else:
                        break

        # 4. Drop unnecessary extra observations (probe_keys, fold_vars, kv_proj_vars, eq_pairs).
        for attr in ("eq_pairs", "fold_vars", "kv_proj_vars", "probe_keys"):
            case_obj = cur.dict_cases[0] if is_dict else cur.set_cases[0]
            if not hasattr(case_obj, attr) or not getattr(case_obj, attr):
                continue
            cand = copy.deepcopy(cur)
            c_obj = cand.dict_cases[0] if is_dict else cand.set_cases[0]
            setattr(c_obj, attr, [])
            if still(cand):
                cur = cand

    write_program(cur, os.path.join(base, "min"))
    return cur


# --------------------------------------------------------------------------------------------- Unit checks

def unit_checks() -> None:
    # Escaping & UTF-8 sorting
    assert ref.esc_str('a"b\\c\n') == '"a\\"b\\\\c\\n"'
    assert ref.sort_utf8(["b", "a", "café", ""]) == ["", "a", "b", "café"]

    # Pure Dict step evaluation & value semantics (no aliasing side effects!)
    sd0 = ref.StaticDict("sd0", "Str", "U64", [("a", 1), ("b", 2), ("a", 9)])
    statics = {"sd0": ref.eval_static_dict(sd0)}
    assert statics["sd0"] == {"a": 9, "b": 2}

    env: dict[str, dict[Any, Any]] = {}
    d0, _ = ref.eval_dict_step(env, statics, "Str", "U64", ref.DictStep("d0", "static", ("sd0",)))
    env["d0"] = d0
    d1, _ = ref.eval_dict_step(env, statics, "Str", "U64", ref.DictStep("d1", "insert", ("d0", "c", 3)))
    env["d1"] = d1
    assert env["d0"] == {"a": 9, "b": 2}
    assert env["d1"] == {"a": 9, "b": 2, "c": 3}

    d2, _ = ref.eval_dict_step(env, statics, "Str", "U64", ref.DictStep("d2", "remove", ("d1", "missing")))
    assert d2 == env["d1"]
    d3, _ = ref.eval_dict_step(env, statics, "Str", "U64", ref.DictStep("d3", "update", ("d1", "b", "toggle", "inc", 99)))
    assert d3 == {"a": 9, "c": 3}
    d4, _ = ref.eval_dict_step(env, statics, "Str", "U64", ref.DictStep("d4", "update", ("d1", "z", "upsert", "inc", 77)))
    assert d4 == {"a": 9, "b": 2, "c": 3, "z": 77}

    # Pure Set step evaluation
    ss0 = ref.StaticSet("ss0", "U64", [3, 1, 3, 2])
    s_statics = {"ss0": ref.eval_static_set(ss0)}
    assert s_statics["ss0"] == {1, 2, 3}
    s_env: dict[str, set[Any]] = {}
    s0, _ = ref.eval_set_step(s_env, s_statics, "U64", ref.SetStep("s0", "static", ("ss0",)))
    s_env["s0"] = s0
    s1, _ = ref.eval_set_step(s_env, s_statics, "U64", ref.SetStep("s1", "map", ("s0", "mod4")))
    assert s1 == {1, 2, 3}
    s2, _ = ref.eval_set_step(s_env, s_statics, "U64", ref.SetStep("s2", "difference", ("s0", "s0")))
    assert s2 == set()

    # Generator smoke check across 100 seeds (no crashes, valid reference + emission)
    for seed in range(100):
        p = gen.generate(seed, suite="all", cases=6)
        exp = ref.expected_lines(p)
        src = gen.emit_app(p)
        assert len(exp) == len(p.dict_cases) + len(p.set_cases)
        assert "main! = |args|" in src

    print("unit checks passed")


# --------------------------------------------------------------------------------------------- CLI commands

def cmd_fuzz(args: argparse.Namespace) -> int:
    configs = args.configs.split(",") if args.configs else DEFAULT
    base = os.path.join(out_dir(), "fuzz")
    new_found = 0
    known_found = 0
    for k in range(args.n):
        seed = args.seed + k
        prog = gen.generate(seed, suite=args.suite, cases=args.cases)
        d = os.path.join(base, str(seed))
        res = judge_prog(prog, d, configs)
        b = bad(res)
        if not b:
            print(
                f"seed {seed}: ok ({len(prog.dict_cases)} dict, {len(prog.set_cases)} set)",
                flush=True,
            )
            if not args.keep:
                shutil.rmtree(d)
            continue

        if "roc-check" in res and res["roc-check"][0] == "ill-typed" and not any(
            v[0] == "panic" for v in res.values()
        ):
            print(
                f"seed {seed}: GENERATOR BUG (program does not type-check)\n"
                f"{describe({'roc-check': res['roc-check']})}",
                flush=True,
            )
            new_found += 1
            continue

        ids, unexplained = classify(res)
        if ids and not unexplained:
            known_found += 1
            tag = "known " + ",".join(ids)
            print(f"seed {seed}: DISAGREE [{tag}] {','.join(b)}\n{describe(res)}", flush=True)
            if not args.keep:
                shutil.rmtree(d)
            continue

        new_found += 1
        tag = "NEW" + (" with " + ",".join(ids) if ids else "")
        print(f"seed {seed}: DISAGREE [{tag}] {','.join(b)}\n{describe(res)}", flush=True)
        if not args.no_reduce:
            m = reduce_prog(prog, d, configs, res)
            print(
                f"  reduced to {len(m.dict_cases)} dict, {len(m.set_cases)} set -> {d}/min",
                flush=True,
            )

    print(f"{args.n} programs: {args.n - new_found - known_found} ok, {known_found} known, {new_found} NEW")
    return 1 if new_found else 0


def _load_known(path: str) -> set[str]:
    if not os.path.exists(path):
        return set()
    with open(path, encoding="utf-8") as fh:
        return {ln.split()[0] for ln in fh if ln.strip() and not ln.lstrip().startswith("#")}


def cmd_check(args: argparse.Namespace) -> int:
    configs = args.configs.split(",") if args.configs else DEFAULT
    rc = 0
    for target in args.targets:
        norm = os.path.normpath(target)
        name = os.path.basename(norm)
        work = os.path.join(out_dir(), "check", name)
        if os.path.isdir(norm):
            case_py = os.path.join(norm, "case.py")
            if os.path.isfile(case_py):
                with open(case_py, encoding="utf-8") as fh:
                    src = fh.read()
                ns = {"gen": gen, "ref": ref}
                prog = eval(src, ns)
                known = _load_known(os.path.join(norm, "known.txt"))
                res = judge_prog(prog, work, configs)
            else:
                roc_file = os.path.join(norm, "app.roc")
                exp_file = os.path.join(norm, "expected.txt")
                exp = (
                    open(exp_file, encoding="utf-8").read().rstrip("\n").split("\n")
                    if os.path.isfile(exp_file)
                    else None
                )
                known = _load_known(os.path.join(norm, "known.txt"))
                res = judge_roc_file(roc_file, work, configs, exp)
        elif os.path.isfile(norm):
            exp_cand = os.path.splitext(norm)[0] + ".expected.txt"
            exp = (
                open(exp_cand, encoding="utf-8").read().rstrip("\n").split("\n")
                if os.path.isfile(exp_cand)
                else None
            )
            known = set()
            res = judge_roc_file(norm, work, configs, exp)
        else:
            print(f"{target}: FAIL not found")
            rc = 1
            continue

        b = set(bad(res))
        want_bad = known & set(configs)
        if b != want_bad:
            print(f"{target}: FAIL expected failing {sorted(want_bad)}, got {sorted(b)}\n{describe(res)}")
            rc = 1
        else:
            suffix = f" (known: {', '.join(sorted(b))})" if b else ""
            print(f"{target}: ok{suffix}")
    return rc


def cmd_selftest(args: argparse.Namespace) -> int:
    unit_checks()
    rc = 0
    if args.dirs:
        rc = cmd_check(argparse.Namespace(targets=args.dirs, configs=args.configs))
    f = cmd_fuzz(
        argparse.Namespace(
            n=2,
            seed=900000,
            suite="all",
            cases=6,
            configs=args.configs,
            keep=False,
            no_reduce=True,
        )
    )
    return rc or f


def cmd_gen(args: argparse.Namespace) -> int:
    prog = gen.generate(args.seed, suite=args.suite, cases=args.cases)
    print(gen.emit_app(prog))
    print("# expected output:")
    for ln in ref.expected_lines(prog):
        print(f"# {ln}")
    return 0


def cmd_reduce(args: argparse.Namespace) -> int:
    configs = args.configs.split(",") if args.configs else DEFAULT
    prog = gen.generate(args.seed, suite=args.suite, cases=args.cases)
    d = os.path.join(out_dir(), "fuzz", str(args.seed))
    res = judge_prog(prog, d, configs)
    if not bad(res):
        print("no disagreement")
        return 0
    m = reduce_prog(prog, d, configs, res)
    print(f"reduced to {len(m.dict_cases)} dict, {len(m.set_cases)} set in {d}/min")
    return 0


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    f = sub.add_parser("fuzz")
    f.add_argument("n", type=int, nargs="?", default=10)
    f.add_argument("--seed", type=int, default=1)
    f.add_argument("--suite", choices=["all", "dict", "set"], default="all")
    f.add_argument("--cases", type=int, default=6)
    f.add_argument("--configs")
    f.add_argument("--keep", action="store_true")
    f.add_argument("--no-reduce", action="store_true")

    c = sub.add_parser("check")
    c.add_argument("targets", nargs="+")
    c.add_argument("--configs")

    s = sub.add_parser("selftest")
    s.add_argument("dirs", nargs="*")
    s.add_argument("--configs")

    g = sub.add_parser("gen")
    g.add_argument("seed", type=int)
    g.add_argument("--suite", choices=["all", "dict", "set"], default="all")
    g.add_argument("--cases", type=int, default=6)

    r = sub.add_parser("reduce")
    r.add_argument("seed", type=int)
    r.add_argument("--suite", choices=["all", "dict", "set"], default="all")
    r.add_argument("--cases", type=int, default=6)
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
