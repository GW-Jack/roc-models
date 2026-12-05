"""Differential oracle driver for the `record-pattern-mut` formal model.

Called by `run.sh`; see README.md and RULES.md.

  driver.py selftest [DIR...] [--configs a,b,..]
  driver.py check TARGET... [--configs a,b,..]
  driver.py fuzz [N] [--seed S] [--cases K] [--configs a,b,..] [--keep] [--no-reduce]
  driver.py gen SEED [--cases K]
  driver.py reduce SEED [--cases K] [--configs a,b,..]

Environment:
  ROC       compiler binary (resolved via ../../transport/roc_env.py)
  OUT       output directory (default: ./out)
  JOBS      parallel configs per program (default: 3)
  TIMEOUT   per-invocation timeout in seconds (default: 180)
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


# name -> (kind, opt, specialize)
CONFIGS: dict[str, tuple[str, str, str]] = {
    "run-interp": ("run", "interpreter", "no"),
    "dev": ("build", "dev", "no"),
    "dev-spec": ("build", "dev", "yes"),
    "speed": ("build", "speed", "yes"),
    "speed-boxy": ("build", "speed", "no"),
}
DEFAULT_CONFIGS = list(CONFIGS)
TIMEOUT = int(os.environ.get("TIMEOUT", "180"))
JOBS = int(os.environ.get("JOBS", "3"))

KNOWN_PANICS: dict[str, str] = {}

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


def tail(s: str, n: int = 16) -> str:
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


def _norm_panic(msg: str) -> str:
    msg = re.sub(r"\bthread\s+\d+\s+", "", msg)
    msg = re.sub(r"0x[0-9a-fA-F]+", "0xADDR", msg)
    msg = re.sub(r"; borrowed .*$", "", msg)
    return msg


def write_program(prog: ref.Prog, base: str) -> tuple[str, list[str]]:
    if os.path.isdir(base):
        shutil.rmtree(base)
    os.makedirs(base)
    helper_src, app_src = gen.emit_modules(prog)
    if prog.helper_funcs:
        with open(os.path.join(base, "Helper.roc"), "w", encoding="utf-8") as fh:
            fh.write(helper_src)
    with open(os.path.join(base, "app.roc"), "w", encoding="utf-8") as fh:
        fh.write(app_src)
    expected = ref.expected_lines(prog)
    with open(os.path.join(base, "expected.txt"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(expected) + "\n")
    with open(os.path.join(base, "prog.pickle"), "wb") as fh:
        pickle.dump(prog, fh)
    return os.path.abspath(base), expected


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


def diff_lines(actual_text: str, expected: list[str]) -> list[tuple[int, str, str]]:
    got = actual_text.rstrip("\n").split("\n") if actual_text.strip() else []
    diffs: list[tuple[int, str, str]] = []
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


def judge_roc_dir_or_file(
    src_path: str,
    base: str,
    configs: list[str],
    expected: list[str] | None,
) -> dict[str, tuple]:
    if os.path.isdir(base):
        shutil.rmtree(base)
    os.makedirs(base)
    if os.path.isdir(src_path):
        for fn in os.listdir(src_path):
            if fn.endswith(".roc"):
                shutil.copy2(os.path.join(src_path, fn), os.path.join(base, fn))
    else:
        shutil.copy2(src_path, os.path.join(base, "app.roc"))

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
    """Return `(known_ids, has_new_disagreement)`."""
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
            preview = "; ".join(f"line {i}: want={w[:140]!r} got={g[:140]!r}" for i, w, g in v[1][:3])
            if len(v[1]) > 3:
                preview += f" (+{len(v[1]) - 3} more)"
            lines.append(f"  {c}: wrong {preview}")
        else:
            detail = str(v[1]).replace("\n", "\n      ")
            lines.append(f"  {c}: {v[0]} {detail}")
    return "\n".join(lines)


# --------------------------------------------------------------------------------------------- AST / Case Reducer

def _collect_helper_calls_expr(e: ref.Expr, out: set[tuple[str, str]]) -> None:
    if isinstance(e, ref.EHelperCall):
        out.add((e.mod, e.name))
        for a in e.args:
            _collect_helper_calls_expr(a, out)
    elif isinstance(e, (ref.EBinOp, ref.ESubSat, ref.EAddU8Safe, ref.EStrConcat, ref.EListAppend, ref.EListConcat)):
        if isinstance(e, ref.EListAppend):
            _collect_helper_calls_expr(e.lst, out)
            _collect_helper_calls_expr(e.item, out)
        else:
            _collect_helper_calls_expr(e.left, out)
            _collect_helper_calls_expr(e.right, out)
    elif isinstance(e, (ref.ENot, ref.EStrLen, ref.EU64ToStr, ref.EU8ToStr, ref.EU8ToU64, ref.EShow)):
        _collect_helper_calls_expr(e.expr, out)
    elif isinstance(e, ref.EListLen):
        _collect_helper_calls_expr(e.lst, out)
    elif isinstance(e, ref.EListLit):
        for it in e.items:
            _collect_helper_calls_expr(it, out)
    elif isinstance(e, ref.ERecLit):
        for _, v in e.fields:
            _collect_helper_calls_expr(v, out)
    elif isinstance(e, ref.ERecField):
        _collect_helper_calls_expr(e.rec, out)
    elif isinstance(e, ref.ERecUpdate):
        _collect_helper_calls_expr(e.base, out)
        for _, v in e.updates:
            _collect_helper_calls_expr(v, out)
    elif isinstance(e, ref.ETupLit):
        for el in e.elems:
            _collect_helper_calls_expr(el, out)
    elif isinstance(e, ref.ETupIdx):
        _collect_helper_calls_expr(e.tup, out)
    elif isinstance(e, ref.ETagLit):
        for a in e.args:
            _collect_helper_calls_expr(a, out)
    elif isinstance(e, ref.ELambda):
        _collect_helper_calls_expr(e.body, out)
    elif isinstance(e, ref.ECall):
        _collect_helper_calls_expr(e.fn_expr, out)
        for a in e.args:
            _collect_helper_calls_expr(a, out)
    elif isinstance(e, ref.EIf):
        _collect_helper_calls_expr(e.cond, out)
        _collect_helper_calls_expr(e.then_br, out)
        _collect_helper_calls_expr(e.else_br, out)
    elif isinstance(e, ref.EMatch):
        _collect_helper_calls_expr(e.scrutinee, out)
        for arm in e.arms:
            if arm.guard is not None:
                _collect_helper_calls_expr(arm.guard, out)
            _collect_helper_calls_expr(arm.body, out)
    elif isinstance(e, ref.EBlock):
        for st in e.stmts:
            _collect_helper_calls_stmt(st, out)
        _collect_helper_calls_expr(e.result, out)


def _collect_helper_calls_stmt(st: ref.Stmt, out: set[tuple[str, str]]) -> None:
    if isinstance(st, (ref.SLet, ref.SVarDecl, ref.SVarAssign, ref.SPatReassign)):
        _collect_helper_calls_expr(st.rhs, out)
    elif isinstance(st, ref.SWhile):
        _collect_helper_calls_expr(st.cond, out)
        for s in st.body:
            _collect_helper_calls_stmt(s, out)
    elif isinstance(st, ref.SFor):
        _collect_helper_calls_expr(st.iterable, out)
        for s in st.body:
            _collect_helper_calls_stmt(s, out)
    elif isinstance(st, ref.SIfStmt):
        _collect_helper_calls_expr(st.cond, out)
        for s in st.then_body:
            _collect_helper_calls_stmt(s, out)
        for s in st.else_body:
            _collect_helper_calls_stmt(s, out)
    elif isinstance(st, ref.SMatchStmt):
        _collect_helper_calls_expr(st.scrutinee, out)
        for arm in st.arms:
            if arm.guard is not None:
                _collect_helper_calls_expr(arm.guard, out)
            for s in arm.body:
                _collect_helper_calls_stmt(s, out)
    elif isinstance(st, ref.SReturn):
        _collect_helper_calls_expr(st.expr, out)


def _prune_helpers(prog: ref.Prog) -> ref.Prog:
    used: set[tuple[str, str]] = set()
    for c in prog.cases:
        for st in c.stmts:
            _collect_helper_calls_stmt(st, used)
        _collect_helper_calls_expr(c.result, used)
    # Transitive closure over helper/local funcs.
    fmap = {(f.mod, f.name): f for f in prog.helper_funcs + prog.local_funcs}
    changed = True
    while changed:
        changed = False
        for key in list(used):
            fn = fmap.get(key)
            if fn is None:
                continue
            before = len(used)
            _collect_helper_calls_expr(fn.body, used)
            if len(used) > before:
                changed = True
    prog.helper_funcs = [f for f in prog.helper_funcs if (f.mod, f.name) in used]
    prog.local_funcs = [f for f in prog.local_funcs if (f.mod, f.name) in used]
    return prog


def _split_joined_shows(expr: ref.Expr) -> list[ref.Expr]:
    """Flatten `Str.concat(a, Str.concat(" | ", b))` observation lists."""
    if (
        isinstance(expr, ref.EStrConcat)
        and isinstance(expr.right, ref.EStrConcat)
        and isinstance(expr.right.left, ref.EStr)
        and expr.right.left.val == " | "
    ):
        return _split_joined_shows(expr.left) + _split_joined_shows(expr.right.right)
    return [expr]


def _join_shows(exprs: list[ref.Expr]) -> ref.Expr:
    acc = exprs[0]
    for e in exprs[1:]:
        acc = ref.EStrConcat(acc, ref.EStrConcat(ref.EStr(" | "), e))
    return acc


def _signature(res: dict[str, tuple]) -> dict[str, tuple]:
    sig = {}
    for c, v in res.items():
        if v[0] != "ok":
            sig[c] = (v[0], _norm_panic(v[1]) if v[0] == "panic" else None)
    return sig


def _valid_candidate(cand: ref.Prog) -> bool:
    """Verify `cand` still evaluates cleanly in `ref_eval` before invoking `roc`."""
    try:
        ref.expected_lines(cand)
        return True
    except Exception:
        return False


def reduce_prog(prog: ref.Prog, base: str, configs: list[str], res: dict[str, tuple]) -> ref.Prog:
    """Isolate one failing case, shrink observations, drop unneeded statements, and prune helpers."""
    target = _signature(res)
    want = [c for c in configs if c in target]
    if not want:
        return prog

    step_n = 0
    max_steps = 45

    def still(cand: ref.Prog) -> bool:
        nonlocal step_n
        if step_n >= max_steps:
            return False
        if not _valid_candidate(cand):
            return False
        step_n += 1
        r = judge_prog(cand, os.path.join(base, "reduce", f"s{step_n}"), want)
        s = _signature(r)
        return all(s.get(c, ("ok",))[0] == target[c][0] for c in want) and all(
            s.get(c) == target[c] for c in want if target[c][0] == "panic"
        )

    cur = copy.deepcopy(prog)

    # 1. Isolate one failing case.
    for i in range(len(cur.cases)):
        cand = _prune_helpers(
            ref.Prog(
                seed=cur.seed,
                tag_aliases=list(cur.tag_aliases),
                helper_funcs=list(cur.helper_funcs),
                local_funcs=list(cur.local_funcs),
                cases=[copy.deepcopy(cur.cases[i])],
            )
        )
        if still(cand):
            cur = cand
            break

    # 2. Shrink watched observations in the isolated case.
    if len(cur.cases) == 1:
        parts = _split_joined_shows(cur.cases[0].result)
        if len(parts) > 1:
            idx = len(parts) - 1
            while idx >= 0 and len(parts) > 1:
                trial = parts[:idx] + parts[idx + 1 :]
                cand = copy.deepcopy(cur)
                cand.cases[0].result = _join_shows(trial)
                cand = _prune_helpers(cand)
                if still(cand):
                    cur = cand
                    parts = trial
                idx -= 1

        # 3. Drop statements from the isolated case (backwards fixpoint).
        changed = True
        while changed:
            changed = False
            stmts = list(cur.cases[0].stmts)
            for idx in range(len(stmts) - 1, -1, -1):
                trial_stmts = tuple(stmts[:idx] + stmts[idx + 1 :])
                cand = copy.deepcopy(cur)
                cand.cases[0].stmts = trial_stmts
                cand = _prune_helpers(cand)
                if still(cand):
                    cur = cand
                    changed = True
                    break

    write_program(cur, os.path.join(base, "min"))
    return cur


# --------------------------------------------------------------------------------------------- Unit checks

def unit_checks() -> None:
    # 1. Record value semantics & snapshot isolation
    r0 = ref.make_rec_val({"a": 1, "b": "hi", "c": ref.ListVal((10, 20))})
    r1 = r0.updated({"a": 99})
    assert r0.get("a") == 1 and r1.get("a") == 99 and r1.get("b") == "hi"
    r_rest = r1.without({"a"})
    assert r_rest == ref.make_rec_val({"b": "hi", "c": ref.ListVal((10, 20))})

    # 2. Pattern matching: list rest, record rest, as-pattern, or-pattern, guard fallthrough
    tag0 = ref.TTag("T", (("A", (ref.U64_TY,)), ("B", (ref.STR_TY, ref.TList(ref.U64_TY))), ("C", ())))
    ev = ref.Evaluator(ref.Prog(seed=0))

    p_list = ref.PAs(
        ref.PList(
            prefix=(ref.PVar("hd", ref.U64_TY),),
            has_rest=True,
            rest_name="mid",
            suffix=(ref.PVar("tl", ref.U64_TY),),
            elem_ty=ref.U64_TY,
        ),
        "whole",
        ref.TList(ref.U64_TY),
    )
    m = ev.match_pat(p_list, ref.ListVal((1, 2, 3, 4)))
    assert m is not None
    assert m[0]["hd"] == 1 and m[0]["tl"] == 4
    assert m[0]["mid"] == ref.ListVal((2, 3))
    assert m[0]["whole"] == ref.ListVal((1, 2, 3, 4))
    assert ev.match_pat(p_list, ref.ListVal((1,))) is None

    # Guard failure falls through to next arm
    m_expr = ref.EMatch(
        ref.ETagLit("A", (ref.EU64(3),), tag0),
        (
            ref.MatchArm(ref.PTag("A", (ref.PVar("x", ref.U64_TY),)), ref.EBinOp(">", ref.EVar("x"), ref.EU64(5)), ref.EStr("big")),
            ref.MatchArm(ref.PTag("A", (ref.PVar("x", ref.U64_TY),)), None, ref.EStr("small")),
            ref.MatchArm(ref.PWild(), None, ref.EStr("other")),
        ),
    )
    assert ev.eval_expr(m_expr, {}, {}) == "small"

    # 3. Closure captures `$var` by snapshot at creation time + loop break + mixed reassign
    blk = ref.EBlock(
        stmts=(
            ref.SVarDecl("n", ref.EU64(2)),
            ref.SLet(
                ref.PVar("f", ref.TFn((ref.U64_TY,), ref.U64_TY)),
                ref.ELambda((("k", ref.U64_TY),), ref.EBinOp("+", ref.EVar("n", is_mut=True), ref.EVar("k"))),
            ),
            ref.SPatReassign(
                ref.PTup((ref.PVar("n", ref.U64_TY, is_mut=True), ref.PVar("s", ref.STR_TY))),
                ref.ETupLit((ref.EU64(50), ref.EStr("ok"))),
            ),
        ),
        result=ref.EBinOp("+", ref.ECall(ref.EVar("f"), (ref.EU64(5),)), ref.EVar("n", is_mut=True)),
    )
    assert ev.eval_expr(blk, {}, {}) == 57  # f(5) == 2+5 == 7; $n == 50; total == 57

    # 4. Generator + evaluator + 2-module emitter smoke test across 60 seeds
    for s in range(1, 61):
        p = gen.generate(s, cases=6)
        exp = ref.expected_lines(p)
        hsrc, asrc = gen.emit_modules(p)
        assert len(exp) == 6
        assert "Helper :: [].{" in hsrc
        assert "import Helper" in asrc
        assert "main! = |args|" in asrc

    print("unit checks passed")


# --------------------------------------------------------------------------------------------- CLI commands

def cmd_fuzz(args: argparse.Namespace) -> int:
    configs = args.configs.split(",") if args.configs else DEFAULT_CONFIGS
    base = os.path.join(out_dir(), "fuzz")
    new_found = 0
    known_found = 0
    for k in range(args.n):
        seed = args.seed + k
        prog = gen.generate(seed, cases=args.cases)
        d = os.path.join(base, str(seed))
        res = judge_prog(prog, d, configs)
        b = bad(res)
        if not b:
            print(f"seed {seed}: ok ({len(prog.cases)} cases)", flush=True)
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
                f"  reduced to {len(m.cases)} case(s), {len(m.cases[0].stmts) if m.cases else 0} stmts, "
                f"{len(m.helper_funcs)} helper(s) -> {d}/min",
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
    configs = args.configs.split(",") if args.configs else DEFAULT_CONFIGS
    rc = 0
    for target in args.targets:
        norm = os.path.normpath(target)
        name = os.path.basename(norm)
        work = os.path.join(out_dir(), "check", name)
        if os.path.isdir(norm):
            case_py = os.path.join(norm, "case.py")
            known = _load_known(os.path.join(norm, "known.txt"))
            if os.path.isfile(case_py):
                with open(case_py, encoding="utf-8") as fh:
                    src = fh.read()
                ns = {"gen": gen, "ref": ref}
                prog = eval(src, ns)
                res = judge_prog(prog, work, configs)
            else:
                exp_file = os.path.join(norm, "expected.txt")
                exp = (
                    open(exp_file, encoding="utf-8").read().rstrip("\n").split("\n")
                    if os.path.isfile(exp_file)
                    else None
                )
                res = judge_roc_dir_or_file(norm, work, configs, exp)
        elif os.path.isfile(norm):
            exp_cand = os.path.splitext(norm)[0] + ".expected.txt"
            exp = (
                open(exp_cand, encoding="utf-8").read().rstrip("\n").split("\n")
                if os.path.isfile(exp_cand)
                else None
            )
            known = set()
            res = judge_roc_dir_or_file(norm, work, configs, exp)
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
            cases=6,
            configs=args.configs,
            keep=False,
            no_reduce=True,
        )
    )
    return rc or f


def cmd_gen(args: argparse.Namespace) -> int:
    prog = gen.generate(args.seed, cases=args.cases)
    helper_src, app_src = gen.emit_modules(prog)
    print("# === Helper.roc ===")
    print(helper_src)
    print("# === app.roc ===")
    print(app_src)
    print("# === expected output ===")
    for ln in ref.expected_lines(prog):
        print(f"# {ln}")
    return 0


def cmd_reduce(args: argparse.Namespace) -> int:
    configs = args.configs.split(",") if args.configs else DEFAULT_CONFIGS
    prog = gen.generate(args.seed, cases=args.cases)
    d = os.path.join(out_dir(), "fuzz", str(args.seed))
    res = judge_prog(prog, d, configs)
    if not bad(res):
        print("no disagreement")
        return 0
    m = reduce_prog(prog, d, configs, res)
    print(
        f"reduced to {len(m.cases)} case(s), {len(m.cases[0].stmts) if m.cases else 0} stmts, "
        f"{len(m.helper_funcs)} helper(s) in {d}/min"
    )
    return 0


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    f = sub.add_parser("fuzz")
    f.add_argument("n", type=int, nargs="?", default=10)
    f.add_argument("--seed", type=int, default=1)
    f.add_argument("--cases", type=int, default=8)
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
    g.add_argument("--cases", type=int, default=8)

    r = sub.add_parser("reduce")
    r.add_argument("seed", type=int)
    r.add_argument("--cases", type=int, default=8)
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
