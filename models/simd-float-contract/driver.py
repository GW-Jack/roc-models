"""Driver for the simd-float-contract model. Called by run.sh; see README.md.

  driver.py selftest [DIR...] [--configs a,b,..]
  driver.py check TARGET... [--configs a,b,..]
  driver.py fuzz [N] [--seed S] [--suite all|simd|float|int128|abi] [--cases K] [--configs a,b,..] [--keep] [--no-reduce]
  driver.py gen SEED [--suite all|simd|float|int128|abi] [--cases K]
  driver.py reduce SEED [--suite all|simd|float|int128|abi] [--cases K] [--configs a,b,..]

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
            preview = "; ".join(f"line {i}: want={w[:140]!r} got={g[:140]!r}" for i, w, g in v[1][:3])
            if len(v[1]) > 3:
                preview += f" (+{len(v[1]) - 3} more)"
            lines.append(f"  {c}: wrong {preview}")
        else:
            detail = str(v[1]).replace("\n", "\n      ")
            lines.append(f"  {c}: {v[0]} {detail}")
    return "\n".join(lines)


# --------------------------------------------------------------------------------------------- DAG reduction

def _step_var_refs(step: Any) -> set[str]:
    op = step.op
    args = step.args
    if isinstance(step, ref.SimdStep):
        if op in ("static", "default", "splat", "from_u128_bits", "from_list"):
            return set()
        if op in ("bitcast", "negate_wrap", "abs_wrap", "bitwise_not", "reverse_lanes", "widen_lo", "widen_hi",
                  "pairwise_plus", "shl_wrap", "shr_wrap", "shr_zf_wrap", "shift_right_rounded_by",
                  "broadcast_lane", "with_lane"):
            return {args[0]}
        if op == "bit_select":
            return {args[0], args[1], args[2]}
        return {args[0], args[1]}
    if isinstance(step, ref.FloatStep):
        if op in ("static", "from_bits", "const_special"):
            return set()
        if op in ("negate", "abs", "sqrt_or", "sqrt_safe", "to_f64", "to_f32_wrap", "to_f32_try_or"):
            return {args[0]}
        return {args[0], args[1]}
    if isinstance(step, ref.Int128Step):
        if op in ("static", "const"):
            return set()
        if op in ("shl_wrap", "shr_wrap", "shr_zf_wrap", "bitwise_not", "negate", "abs", "to_i128_wrap", "to_u128_wrap"):
            return {args[0]}
        return {args[0], args[1]}
    return set()


def _prune_statics(prog: ref.Prog) -> ref.Prog:
    used_s: set[str] = set()
    for c in prog.simd_cases:
        used_s.update(c.static_refs)
        for st in c.steps:
            if st.op == "static":
                used_s.add(st.args[0])
    used_f: set[str] = set()
    for c in prog.float_cases:
        used_f.update(c.static_refs)
        for st in c.steps:
            if st.op == "static":
                used_f.add(st.args[0])
    used_i: set[str] = set()
    for c in prog.int128_cases:
        used_i.update(c.static_refs)
        for st in c.steps:
            if st.op == "static":
                used_i.add(st.args[0])
    prog.static_simds = [s for s in prog.static_simds if s.name in used_s]
    prog.static_floats = [s for s in prog.static_floats if s.name in used_f]
    prog.static_int128s = [s for s in prog.static_int128s if s.name in used_i]
    return prog


def _drop_step(case: Any, idx: int) -> Any | None:
    if len(case.steps) <= 1:
        return None
    target_var = case.steps[idx].out_var
    for later in case.steps[idx + 1 :]:
        if target_var in _step_var_refs(later):
            return None
    nc = copy.deepcopy(case)
    nc.steps.pop(idx)
    still_static = {st.args[0] for st in nc.steps if st.op == "static"}
    nc.static_refs = [s for s in nc.static_refs if s in still_static]
    defined = {st.out_var for st in nc.steps} | set(nc.static_refs)
    nc.watch_vars = [w for w in nc.watch_vars if w in defined]
    if not nc.watch_vars:
        nc.watch_vars = [nc.steps[-1].out_var]
    if isinstance(nc, ref.SimdCase):
        nc.lane_probes = [(w, li) for w, li in nc.lane_probes if w in defined]
        nc.eq_pairs = [(a, b) for a, b in nc.eq_pairs if a in defined and b in defined]
        nc.mem_checks = [mc for mc in nc.mem_checks if mc[0] != "load_store" or mc[1] in defined]
    elif isinstance(nc, ref.FloatCase):
        nc.cmp_pairs = [(a, b) for a, b in nc.cmp_pairs if a in defined and b in defined]
        nc.approx_checks = [t for t in nc.approx_checks if t[0] in defined and t[1] in defined]
        nc.conv_checks = [t for t in nc.conv_checks if t[0] in defined]
        nc.str_roundtrip_vars = [w for w in nc.str_roundtrip_vars if w in defined]
    elif isinstance(nc, ref.Int128Case):
        nc.try_checks = [t for t in nc.try_checks if t[1] in defined and (not t[2] or t[2] in defined)]
        nc.cmp_pairs = [(a, b) for a, b in nc.cmp_pairs if a in defined and b in defined]
        nc.conv_checks = [t for t in nc.conv_checks if t[0] in defined]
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

    # 1. Isolate one failing case across the four suites.
    for attr, s_attr in (
        ("simd_cases", "static_simds"),
        ("float_cases", "static_floats"),
        ("int128_cases", "static_int128s"),
        ("abi_cases", None),
    ):
        lst = getattr(cur, attr)
        isolated = False
        for i in range(len(lst)):
            cand = ref.Prog()
            if s_attr:
                setattr(cand, s_attr, copy.deepcopy(getattr(cur, s_attr)))
            setattr(cand, attr, [copy.deepcopy(lst[i])])
            cand = _prune_statics(cand)
            if still(cand):
                cur = cand
                isolated = True
                break
        if isolated:
            break

    # 2. Shrink isolated DAG case or AbiCase.
    for attr in ("simd_cases", "float_cases", "int128_cases"):
        lst = getattr(cur, attr)
        if len(lst) == 1 and (
            len(cur.simd_cases) + len(cur.float_cases) + len(cur.int128_cases) + len(cur.abi_cases) == 1
        ):
            changed = True
            while changed:
                changed = False
                c_obj = getattr(cur, attr)[0]
                for idx in range(len(c_obj.steps) - 1, -1, -1):
                    shrunk = _drop_step(c_obj, idx)
                    if shrunk is None:
                        continue
                    cand = copy.deepcopy(cur)
                    getattr(cand, attr)[0] = shrunk
                    cand = _prune_statics(cand)
                    if still(cand):
                        cur = cand
                        changed = True
                        break

            # Drop auxiliary checks that aren't needed for the failure
            for extra_attr in (
                "lane_probes", "eq_pairs", "mem_checks",
                "cmp_pairs", "approx_checks", "conv_checks", "str_checks", "str_roundtrip_vars",
                "try_checks", "le_bytes_checks",
            ):
                c_obj = getattr(cur, attr)[0]
                if not hasattr(c_obj, extra_attr) or not getattr(c_obj, extra_attr):
                    continue
                cand = copy.deepcopy(cur)
                setattr(getattr(cand, attr)[0], extra_attr, [])
                if still(cand):
                    cur = cand

            if attr == "float_cases" and cur.float_cases[0].ctfe_check:
                cand = copy.deepcopy(cur)
                cand.float_cases[0].ctfe_check = False
                if still(cand):
                    cur = cand

    if len(cur.abi_cases) == 1 and (
        len(cur.simd_cases) + len(cur.float_cases) + len(cur.int128_cases) == 0
    ):
        while len(cur.abi_cases[0].items) > 1:
            cand = copy.deepcopy(cur)
            cand.abi_cases[0].items = cand.abi_cases[0].items[: max(1, len(cand.abi_cases[0].items) // 2)]
            if still(cand):
                cur = cand
            else:
                break

    write_program(cur, os.path.join(base, "min"))
    return cur


# --------------------------------------------------------------------------------------------- Unit checks

def unit_checks() -> None:
    # Exact IEEE-754 int->float rounding (including U128.highest -> +Inf in F32!)
    assert ref.int_to_f32_bits(ref.U128_MAX) == ref.F32_POS_INF_BITS
    assert ref.int_to_f32_bits(ref.I128_MIN) == 0xFF000000
    assert ref.int_to_f64_bits(ref.U128_MAX) == 5183643171103440896
    assert ref.int_to_f64_bits(ref.I128_MIN) == 14402511608330846208
    assert ref.int_to_f64_bits(ref.I128_MAX) == 5179139571476070400

    # Exact F32 NaN canonicalization, signed zero, subnormal, rounding
    assert ref.f32_canon_bits(0xFFFFFFFF) == ref.F32_CANON_NAN_BITS
    assert ref.f64_canon_bits(0xFFFFFFFFFFFFFFFF) == ref.F64_CANON_NAN_BITS
    assert ref.f_add(ref.F32_NEG_ZERO_BITS, ref.F32_NEG_ZERO_BITS, 32) == ref.F32_NEG_ZERO_BITS
    assert ref.f_add(ref.F32_NEG_ZERO_BITS, ref.F32_POS_ZERO_BITS, 32) == ref.F32_POS_ZERO_BITS
    assert ref.f_sqrt_try(ref.F32_NEG_ZERO_BITS, 32) == ref.F32_NEG_ZERO_BITS
    assert ref.f_sqrt_try(0xBF800000, 32) is None  # sqrt(-1.0)
    assert ref.f_sqrt_try(ref.F32_CANON_NAN_BITS, 32) == ref.F32_CANON_NAN_BITS
    assert ref.f64_to_f32_try_bits(0x47EFFFFFE0000000) == 0x7F7FFFFF
    assert ref.f64_to_f32_try_bits(0x47EFFFFFE0000001) is None
    assert ref.f_from_str("-0.0", 32) == ref.F32_NEG_ZERO_BITS
    assert ref.f_from_str("1e400", 32) is None
    assert ref.f_from_str("inf", 32) == ref.F32_POS_INF_BITS

    # Exact 128-bit integer ops
    assert ref.int128_shl_wrap(1, 128, False) == 1
    assert ref.int128_shr_zf_wrap(-1, 124, True) == 15
    assert ref.int128_shr_wrap(-32, 2, True) == -8
    assert ref.int128_clz(0) == 128 and ref.int128_ctz(0) == 128 and ref.int128_popcount(-1) == 128
    assert ref.i128_div_try(ref.I128_MIN, -1, True) == ("Overflow", 0)
    assert ref.i128_div_ceil_try(-7, -2, True) == ("Ok", 4)
    assert ref.i128_div_floor(-7, 2) == -4
    assert ref.int128_pow_try(1, -1, True) == ("Ok", 1)
    assert ref.int128_pow_try(-1, -3, True) == ("Ok", -1)
    assert ref.int128_pow_try(-1, -2, True) == ("Ok", 1)
    assert ref.int128_pow_try(2, -1, True) == ("Underflow", 0)

    # Exact SIMD ops
    _, q15 = ref.simd_eval_op("times_fixed_q15_saturated", "I16x8", [ref.simd_splat("I16x8", -32768), ref.simd_splat("I16x8", -32768)])
    assert ref.simd_unpack("I16x8", q15) == [32767] * 8
    _, clm = ref.simd_eval_op("carryless_times_lo", "U64x2", [ref.simd_splat("U64x2", 3), ref.simd_splat("U64x2", 3)])
    assert ref.simd_unpack("U64x2", clm) == [5, 0]
    _, rsh = ref.simd_eval_op("shift_right_rounded_by", "I16x8", [ref.simd_splat("I16x8", 32767), 1])
    assert ref.simd_unpack("I16x8", rsh) == [16384] * 8
    _, tbl = ref.simd_eval_op("table_lookup", "U8x16", [ref.simd_splat("U8x16", 42), ref.simd_pack("U8x16", [0, 15, 16, 255] + [0] * 12)])
    assert ref.simd_unpack("U8x16", tbl)[:4] == [42, 42, 0, 0]
    _, sad = ref.simd_eval_op("sums_of_abs_diffs", "U8x16", [ref.simd_splat("U8x16", 9), ref.simd_splat("U8x16", 6)])
    assert ref.simd_unpack("U64x2", sad) == [24, 24]

    # Generator smoke check across 100 seeds
    for seed in range(100):
        p = gen.generate(seed, suite="all", cases=6)
        exp = ref.expected_lines(p)
        src = gen.emit_app(p)
        total = len(p.simd_cases) + len(p.float_cases) + len(p.int128_cases) + len(p.abi_cases)
        assert len(exp) == total
        assert "main! = |args|" in src

    print("unit checks passed")


# --------------------------------------------------------------------------------------------- CLI commands

def _counts_str(prog: ref.Prog) -> str:
    return (
        f"{len(prog.simd_cases)} simd, {len(prog.float_cases)} float, "
        f"{len(prog.int128_cases)} int128, {len(prog.abi_cases)} abi"
    )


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
            print(f"seed {seed}: ok ({_counts_str(prog)})", flush=True)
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
            print(f"  reduced to {_counts_str(m)} -> {d}/min", flush=True)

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
            cases=4,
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
    print(f"reduced to {_counts_str(m)} in {d}/min")
    return 0


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    f = sub.add_parser("fuzz")
    f.add_argument("n", type=int, nargs="?", default=10)
    f.add_argument("--seed", type=int, default=1)
    f.add_argument("--suite", choices=["all", "simd", "float", "int128", "abi"], default="all")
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
    g.add_argument("--suite", choices=["all", "simd", "float", "int128", "abi"], default="all")
    g.add_argument("--cases", type=int, default=6)

    r = sub.add_parser("reduce")
    r.add_argument("seed", type=int)
    r.add_argument("--suite", choices=["all", "simd", "float", "int128", "abi"], default="all")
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
