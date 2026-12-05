"""Driver for the str-iter-contract model. Called by run.sh; see README.md.

  driver.py selftest [DIR...] [--configs a,b,..]
  driver.py check TARGET... [--configs a,b,..]
  driver.py fuzz [N] [--seed S] [--suite all|str|iter] [--cases K] [--configs a,b,..] [--keep] [--no-reduce]
  driver.py gen SEED [--suite all|str|iter] [--cases K]
  driver.py reduce SEED [--suite all|str|iter] [--cases K] [--configs a,b,..]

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

def _str_step_deps(step: ref.StrStep) -> list[str]:
    op = step.op
    a = step.args
    if op in ("static", "runtime", "with_capacity", "from_utf8_lossy", "from_utf8"):
        return []
    if op == "concat":
        return [a[0], a[1]]
    if op == "interpolate":
        return list(a[1])
    return [a[0]]


def _iter_step_deps(step: ref.IterStep) -> list[str]:
    op = step.op
    a = step.args
    if op in (
        "list_iter",
        "list_iter_rev",
        "str_iter_utf8",
        "str_slice_iter_utf8",
        "dict_iter",
        "dict_iter_rev",
        "set_iter",
        "set_iter_rev",
        "iter_single",
        "iter_custom",
        "range_iter",
    ):
        return []
    if op == "concat":
        return [a[0], a[1]]
    return [a[0]]


def _iter_step_source_ref(step: ref.IterStep) -> str | None:
    if step.op in (
        "list_iter",
        "list_iter_rev",
        "str_iter_utf8",
        "str_slice_iter_utf8",
        "dict_iter",
        "dict_iter_rev",
        "set_iter",
        "set_iter_rev",
        "iter_custom",
    ):
        return step.args[0]
    return None


def _prune_statics(prog: ref.Prog) -> ref.Prog:
    used: set[str] = set()
    for c in prog.str_cases:
        used.update(c.static_refs)
        for st in c.steps:
            if st.op == "static":
                used.add(st.args[0])
    prog.static_strs = [ss for ss in prog.static_strs if ss.name in used]
    return prog


def _drop_str_step(case: ref.StrCase, idx: int) -> ref.StrCase | None:
    if len(case.steps) <= 1:
        return None
    target = case.steps[idx].out_var
    for later in case.steps[idx + 1 :]:
        if target in _str_step_deps(later):
            return None
    nc = copy.deepcopy(case)
    nc.steps.pop(idx)
    still_static = {st.args[0] for st in nc.steps if st.op == "static"}
    nc.static_refs = [s for s in nc.static_refs if s in still_static]
    defined = {st.out_var for st in nc.steps} | set(nc.static_refs)
    nc.watch_vars = [w for w in nc.watch_vars if w in defined]
    if not nc.watch_vars:
        nc.watch_vars = [nc.steps[-1].out_var]
    nc.pred_probes = [p for p in nc.pred_probes if p[1] in defined]
    nc.eq_pairs = [(a, b) for a, b in nc.eq_pairs if a in defined and b in defined]
    return nc


def _drop_iter_step(case: ref.IterCase, idx: int) -> ref.IterCase | None:
    if len(case.steps) <= 1:
        return None
    target = case.steps[idx].out_var
    for later in case.steps[idx + 1 :]:
        if target in _iter_step_deps(later):
            return None
    for cons in case.consumers:
        if cons.it_var == target:
            return None
    nc = copy.deepcopy(case)
    nc.steps.pop(idx)
    used_srcs = {s for st in nc.steps if (s := _iter_step_source_ref(st)) is not None}
    nc.sources = [s for s in nc.sources if s.name in used_srcs]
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

    # 1. Isolate one failing StrCase or IterCase.
    isolated = False
    for i in range(len(cur.str_cases)):
        cand = _prune_statics(
            ref.Prog(
                static_strs=list(cur.static_strs),
                str_cases=[copy.deepcopy(cur.str_cases[i])],
                iter_cases=[],
            )
        )
        if still(cand):
            cur = cand
            isolated = True
            break
    if not isolated:
        for i in range(len(cur.iter_cases)):
            cand = ref.Prog(
                static_strs=[],
                str_cases=[],
                iter_cases=[copy.deepcopy(cur.iter_cases[i])],
            )
            if still(cand):
                cur = cand
                isolated = True
                break

    # 2. Shrink the isolated case.
    if len(cur.str_cases) == 1 and not cur.iter_cases:
        changed = True
        while changed:
            changed = False
            sc = cur.str_cases[0]
            for idx in range(len(sc.steps) - 1, -1, -1):
                shrunk = _drop_str_step(sc, idx)
                if shrunk is None:
                    continue
                cand = _prune_statics(ref.Prog(static_strs=list(cur.static_strs), str_cases=[shrunk], iter_cases=[]))
                if still(cand):
                    cur = cand
                    changed = True
                    break

        # Drop extra probes/eq_pairs/watch_vars
        for attr in ("eq_pairs", "pred_probes"):
            if getattr(cur.str_cases[0], attr):
                cand = copy.deepcopy(cur)
                setattr(cand.str_cases[0], attr, [])
                if still(cand):
                    cur = cand
        while len(cur.str_cases[0].watch_vars) > 1:
            dropped = False
            for wi in range(len(cur.str_cases[0].watch_vars)):
                cand = copy.deepcopy(cur)
                cand.str_cases[0].watch_vars.pop(wi)
                if still(cand):
                    cur = cand
                    dropped = True
                    break
            if not dropped:
                break

    elif len(cur.iter_cases) == 1 and not cur.str_cases:
        # First drop unnecessary consumers so dead iterator steps can also be dropped.
        while len(cur.iter_cases[0].consumers) > 1:
            dropped = False
            for ci in range(len(cur.iter_cases[0].consumers) - 1, -1, -1):
                cand = copy.deepcopy(cur)
                cand.iter_cases[0].consumers.pop(ci)
                if still(cand):
                    cur = cand
                    dropped = True
                    break
            if not dropped:
                break

        changed = True
        while changed:
            changed = False
            ic = cur.iter_cases[0]
            for idx in range(len(ic.steps) - 1, -1, -1):
                shrunk = _drop_iter_step(ic, idx)
                if shrunk is None:
                    continue
                cand = ref.Prog(static_strs=[], str_cases=[], iter_cases=[shrunk])
                if still(cand):
                    cur = cand
                    changed = True
                    break

    write_program(cur, os.path.join(base, "min"))
    return cur


# --------------------------------------------------------------------------------------------- Unit checks

def unit_checks() -> None:
    # Whitespace & trim
    assert ref.roc_trim(" \t\n\r\u00A0\u3000Roc\u200E ") == "Roc"
    assert ref.roc_trim_start("  abc  ") == "abc  "
    assert ref.roc_trim_end("  abc  ") == "  abc"
    assert ref.roc_trim("   \t\n  ") == ""

    # ASCII case folding leaves non-ASCII untouched
    assert ref.roc_ascii_lower("CALFÉ") == "calfÉ"
    assert ref.roc_ascii_upper("café") == "CAFé"
    assert ref.roc_caseless_ascii_eq("café", "CAFé")
    assert not ref.roc_caseless_ascii_eq("café", "CAFÉ")
    assert ref.roc_drop_prefix_caseless_ascii("Cache-Control: 0", "cache-control") == (True, ": 0")
    assert ref.roc_drop_prefix_caseless_ascii("CAFÉ", "café") == (False, "")

    # Split & replace empty-delimiter semantics
    assert ref.roc_split_on("a,b", "") == ["a,b"]
    assert ref.roc_split_first("abc", "") == (True, "", "abc")
    assert ref.roc_split_last("abc", "") == (True, "abc", "")
    assert ref.roc_replace_each("abc", "", "X") == "abc"
    assert ref.roc_replace_first("a,b,a", ",", "-") == "a-b,a"
    assert ref.roc_replace_last("a,b,a", ",", "-") == "a,b-a"

    # Byte boundary drops
    assert ref.roc_drop_first_bytes("éa", 1) == (False, "")
    assert ref.roc_drop_first_bytes("éa", 2) == (True, "a")
    assert ref.roc_drop_last_bytes("aé", 1) == (False, "")
    assert ref.roc_drop_last_bytes("aé", 2) == (True, "a")
    assert ref.roc_drop_first_bytes("é", 99) == (True, "")

    # UTF-8 validation precedence & lossy replacement
    assert ref.validate_utf8(list("Roc🚀中é".encode("utf-8"))) is None
    assert ref.validate_utf8([0xFF]) == ("InvalidStartByte", 0)
    assert ref.validate_utf8([0x80]) == ("InvalidStartByte", 0)
    assert ref.validate_utf8([0xC3]) == ("UnexpectedEndOfSequence", 0)
    assert ref.validate_utf8([0xC0]) == ("UnexpectedEndOfSequence", 0)
    assert ref.validate_utf8([0xC3, 0x41]) == ("ExpectedContinuation", 0)
    assert ref.validate_utf8([0xC0, 0xAF]) == ("OverlongEncoding", 0)
    assert ref.validate_utf8([0xED, 0xA0, 0x80]) == ("EncodesSurrogateHalf", 0)
    assert ref.validate_utf8([0xF4, 0x90, 0x80, 0x80]) == ("CodepointTooLarge", 0)
    assert ref.roc_from_utf8_lossy([82, 255, 99]) == "R\uFFFDc"
    assert ref.roc_from_utf8_lossy([82, 0x80, 0xBF, 0xFF, 99]) == "R\uFFFDc"
    assert ref.roc_from_utf8_lossy([82, 0xED, 0xA0, 0xBD, 99]) == "R\uFFFDc"
    assert ref.roc_from_utf8_lossy([0xC3, 0x41]) == "\uFFFDA"

    # Non-backtracking string pattern semantics
    arm_exact = ref.StrPatArm("interp", "a", ["b"], [True], "exact", "m0")
    assert ref.eval_str_pat_arm("a12b", arm_exact) == "m0:12"
    assert ref.eval_str_pat_arm("a1b2b", arm_exact) is None  # first "b" leaves cursor < len!
    arm_tail = ref.StrPatArm("interp", "a", [":", ""], [True, True], "tail", "m1")
    assert ref.eval_str_pat_arm("a1:2:3", arm_tail) == "m1:1|2:3"
    arm_disc = ref.StrPatArm("interp", "p:", ["-", ""], [False, True], "tail", "m2")
    assert ref.eval_str_pat_arm("p:skip-keep", arm_disc) == "m2:keep"

    # Iter len_if_known & step_by(0)
    src = ref.IterSource("s0", "list", "U64", [1, 2, 3, 4, 5])
    ic = ref.IterCase("x" * 24, [1, 2], "p:", [src], [], [])
    env = {"it0": ref.eval_iter_step({}, {"s0": src}, ic, ref.IterStep("it0", "U64", "list_iter", ("s0",)))}
    it1 = ref.eval_iter_step(env, {"s0": src}, ic, ref.IterStep("it1", "U64", "step_by", ("it0", 2)))
    assert it1.items == [1, 3, 5] and it1.known_len == 3
    it2 = ref.eval_iter_step(env, {"s0": src}, ic, ref.IterStep("it2", "U64", "step_by", ("it0", 0)))
    assert it2.items == [] and it2.known_len == 0
    it3 = ref.eval_iter_step(env, {"s0": src}, ic, ref.IterStep("it3", "U64", "keep_if", ("it0", "u64_even")))
    assert it3.items == [2, 4] and it3.known_len is None
    env["it3"] = it3
    it4 = ref.eval_iter_step(env, {"s0": src}, ic, ref.IterStep("it4", "U64", "take_first", ("it3", 0)))
    assert it4.items == [] and it4.known_len == 0

    # Generator smoke check across 80 seeds (valid reference + emission, zero crashes)
    for seed in range(80):
        p = gen.generate(seed, suite="all", cases=6)
        exp = ref.expected_lines(p)
        src_txt = gen.emit_app(p)
        assert len(exp) == len(p.str_cases) + len(p.iter_cases)
        assert "main! = |args|" in src_txt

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
                f"seed {seed}: ok ({len(prog.str_cases)} str, {len(prog.iter_cases)} iter)",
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
                f"  reduced to {len(m.str_cases)} str, {len(m.iter_cases)} iter -> {d}/min",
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
    print(f"reduced to {len(m.str_cases)} str, {len(m.iter_cases)} iter in {d}/min")
    return 0


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    f = sub.add_parser("fuzz")
    f.add_argument("n", type=int, nargs="?", default=10)
    f.add_argument("--seed", type=int, default=1)
    f.add_argument("--suite", choices=["all", "str", "iter"], default="all")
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
    g.add_argument("--suite", choices=["all", "str", "iter"], default="all")
    g.add_argument("--cases", type=int, default=6)

    r = sub.add_parser("reduce")
    r.add_argument("seed", type=int)
    r.add_argument("--suite", choices=["all", "str", "iter"], default="all")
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
