"""Driver, oracle, and AST-aware delta reducer for diagnostic-crash-fuzzer.

Checks Property D1: for every generated or provided Roc program (valid or ill-typed),
every compiler invocation (`check`, `test`, `build-dev`, `build-speed`, plus optional
extra modes) must terminate cleanly with exit code 0, 1, or 2 and never panic, hit a
compiler invariant/unreachable, terminate by signal, or hang past timeout.

Any crashing seed is saved under `out/fuzz/<seed>/orig/` and automatically delta-reduced
into `out/fuzz/<seed>/min/`.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import os
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Callable, Dict, List, Optional, Sequence, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen  # noqa: E402

ROC = os.environ.get("ROC", "roc")
OUT = os.environ.get("OUT", os.path.join(HERE, "out"))

# Default 4 commands checked by Property D1
DEFAULT_COMMANDS: List[Tuple[str, List[str]]] = [
    ("check", ["check", "--no-cache"]),
    ("test", ["test", "--no-cache"]),
    ("build-dev", ["build", "--no-cache", "--opt=dev", "--specialize=no"]),
    ("build-speed", ["build", "--no-cache", "--opt=speed", "--specialize=yes"]),
]

# Optional extra modes selectable via --commands
EXTRA_COMMANDS: List[Tuple[str, List[str]]] = [
    ("build-speed-boxy", ["build", "--no-cache", "--opt=speed", "--specialize=no"]),
    ("build-dev-spec", ["build", "--no-cache", "--opt=dev", "--specialize=yes"]),
    ("test-speed", ["test", "--no-cache", "--opt=speed", "--specialize=yes"]),
]

ALL_COMMANDS: Dict[str, List[str]] = dict(DEFAULT_COMMANDS + EXTRA_COMMANDS)
DEFAULT_COMMAND_NAMES: List[str] = [name for name, _ in DEFAULT_COMMANDS]

PANIC_RE = re.compile(
    r"(?:thread \d+ )?panic:|"
    r"\binvariant violated\b|"
    r"\breached unreachable\b|"
    r"\binternal compiler error\b|"
    r"\bsegmentation fault\b|"
    r"\billegal instruction\b|"
    r"\bbus error\b|"
    r"\babort trap\b|"
    r"stack overflow in the roc compiler|"
    r"\bassertion failed\b",
    re.I,
)

SPECIFIC_PANIC_LINE_RE = re.compile(
    r"^.*(?:thread \d+ panic:|panic:|invariant violated|reached unreachable|"
    r"segmentation fault|illegal instruction|bus error|abort trap|"
    r"stack overflow in the roc compiler|assertion failed).*$",
    re.M | re.I,
)

GENERIC_ICE_LINE_RE = re.compile(r"^.*internal compiler error.*$", re.M | re.I)

STACK_FRAME_RE = re.compile(
    r"^\s*(?:/[^\s:]+|src/[^\s:]+|[A-Za-z0-9_./-]+\.zig):\d+:\d+:.*$|"
    r"^\s*0x[0-9a-f]+ in .*$|"
    r"^\s*\?:\?:\?:.*$",
    re.M,
)

SUMMARY_RE = re.compile(r"(\d+) errors? and (\d+) warnings?")
TEST_FAILED_RE = re.compile(r"Compilation failed with (\d+) errors?")


@dataclass
class RunResult:
    cmd: str
    status: str  # "clean", "diag", "panic", "signal(N)", "timeout", "bad-exit(N)"
    rc: Optional[int]
    errors: int
    panic_line: str
    stack_top: List[str]
    output: str

    @property
    def crashed(self) -> bool:
        return self.status not in ("clean", "diag")

    def short(self) -> str:
        if self.status == "clean":
            return "clean"
        if self.status == "diag":
            return f"diag({self.errors})" if self.errors >= 0 else f"diag(rc={self.rc})"
        return self.status


def extract_panic_line(out: str) -> str:
    m = SPECIFIC_PANIC_LINE_RE.search(out)
    if m:
        return m.group(0).strip()[:240]
    m2 = GENERIC_ICE_LINE_RE.search(out)
    if m2:
        return m2.group(0).strip()[:240]
    return ""


def normalize_frame(line: str) -> str:
    line = line.strip()
    # Keep relative `src/...` path if an absolute checkout path appears
    m = re.search(r"(src/[^\s:]+\.zig:\d+:\d+.*)", line)
    if m:
        line = m.group(1)
    # Strip volatile ASLR hex addresses so signatures are stable across runs
    line = re.sub(r"\b0x[0-9a-fA-F]+\b\s*", "", line)
    return line[:180]


def extract_stack_top(out: str, max_frames: int = 5) -> List[str]:
    frames: List[str] = []
    for m in STACK_FRAME_RE.finditer(out):
        f = normalize_frame(m.group(0))
        if f and f not in frames:
            frames.append(f)
            if len(frames) >= max_frames:
                break
    return frames


def normalize_panic_key(panic_line: str) -> str:
    # Strip volatile thread IDs, addresses, and numeric indices for deduplication
    s = re.sub(r"0x[0-9a-fA-F]+", "0xADDR", panic_line)
    s = re.sub(r"thread \d+ ", "thread N ", s)
    s = re.sub(r"\b\d+\b", "N", s)
    return s.strip()


def primary_stack_frame(stack_top: Sequence[str]) -> str:
    """Skip generic invariant/panic wrapper frames to identify the real culprit frame."""
    for fr in stack_top:
        if "src/base/invariant.zig:" not in fr and "std/debug.zig:" not in fr:
            return fr
    return stack_top[0] if stack_top else ""


def crash_signature(r: RunResult) -> Tuple[str, str, str]:
    """Deduplication signature: (status_kind, normalized_panic_line, primary_frame)."""
    kind = r.status.split("(")[0]
    top = primary_stack_frame(r.stack_top)
    return (kind, normalize_panic_key(r.panic_line), top)


def classify_run(cmd: str, rc: Optional[int], out: str) -> Tuple[str, int, str, List[str]]:
    if rc is None:
        return "timeout", -1, "command timed out", []
    if PANIC_RE.search(out):
        return "panic", -1, extract_panic_line(out), extract_stack_top(out)
    if rc < 0 or rc >= 128:
        sig = -rc if rc < 0 else rc - 128
        return f"signal({sig})", -1, extract_panic_line(out) or f"terminated by signal {sig}", extract_stack_top(out)
    if rc not in (0, 1, 2):
        return f"bad-exit({rc})", -1, f"unexpected exit code {rc}", extract_stack_top(out)

    # Normal exit code (0, 1, or 2) with no panic/signal
    errs = -1
    m = TEST_FAILED_RE.search(out)
    if m:
        errs = int(m.group(1))
    else:
        m2 = SUMMARY_RE.search(out)
        if m2:
            errs = int(m2.group(1))
        elif "No errors found" in out:
            errs = 0
        elif cmd.startswith("test") and rc == 0:
            errs = 0

    if rc == 0 and (errs == 0 or errs == -1):
        return "clean", 0, "", []
    return "diag", errs, "", []


def clean_build_artifacts(workdir: str) -> None:
    if not os.path.isdir(workdir):
        return
    for entry in os.listdir(workdir):
        if entry.endswith(".bin") or entry.endswith(".bin.dSYM"):
            p = os.path.join(workdir, entry)
            if os.path.isdir(p):
                shutil.rmtree(p, ignore_errors=True)
            else:
                try:
                    os.remove(p)
                except OSError:
                    pass


def run_single_command(
    workdir: str,
    entry_file: str,
    cmd_name: str,
    argv: Sequence[str],
    timeout: int,
) -> RunResult:
    full_args = [ROC] + list(argv)
    if argv[0] == "build":
        full_args.append(f"--output={os.path.join(workdir, cmd_name + '.bin')}")
    full_args.append(entry_file)

    try:
        proc = subprocess.run(
            full_args,
            cwd=workdir,
            capture_output=True,
            text=True,
            timeout=timeout,
            errors="replace",
        )
        rc: Optional[int] = proc.returncode
        out = (proc.stdout or "") + (proc.stderr or "")
    except subprocess.TimeoutExpired as exc:
        rc = None
        stdout = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        stderr = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        out = stdout + stderr
    finally:
        clean_build_artifacts(workdir)

    status, errs, panic_line, stack_top = classify_run(cmd_name, rc, out)
    return RunResult(
        cmd=cmd_name,
        status=status,
        rc=rc,
        errors=errs,
        panic_line=panic_line,
        stack_top=stack_top,
        output=out,
    )


def write_program_files(workdir: str, files: Dict[str, str]) -> str:
    os.makedirs(workdir, exist_ok=True)
    # Remove stale .roc files so dropping Helper.roc during reduction truly removes it
    for existing in os.listdir(workdir):
        if existing.endswith(".roc"):
            os.remove(os.path.join(workdir, existing))
    for fname, content in files.items():
        with open(os.path.join(workdir, fname), "w", encoding="utf-8") as f:
            f.write(content)
    return "app.roc" if "app.roc" in files else sorted(files.keys())[0]


def run_program_files(
    files: Dict[str, str],
    workdir: str,
    commands: Sequence[str],
    timeout: int,
) -> List[RunResult]:
    entry = write_program_files(workdir, files)
    results: List[RunResult] = []
    for cmd_name in commands:
        argv = ALL_COMMANDS[cmd_name]
        results.append(run_single_command(workdir, entry, cmd_name, argv, timeout))
    return results


def resolve_commands(spec: Optional[str]) -> List[str]:
    if not spec:
        return list(DEFAULT_COMMAND_NAMES)
    if spec.strip() == "all":
        return list(ALL_COMMANDS.keys())
    names = [s.strip() for s in spec.split(",") if s.strip()]
    for n in names:
        if n not in ALL_COMMANDS:
            raise ValueError(f"unknown command '{n}'; choose from: {', '.join(ALL_COMMANDS.keys())}, all")
    return names


# ---------------------------------------------------------------------------
# AST-aware Delta Reducer
# ---------------------------------------------------------------------------


def _iter_block_containers(prog: gen.Program) -> List[Tuple[str, Any]]:
    """Collect references to every mutable list of Stmts inside `prog` (blocks and for loops)."""
    found: List[Tuple[str, Any]] = []

    def walk_stmt(st: gen.Stmt) -> None:
        k, d = st.kind, st.data
        if k == "bind":
            walk_expr(d[1])
        elif k == "ann_bind":
            walk_expr(d[2])
        elif k == "destruct":
            walk_expr(d[1])
        elif k in ("var_decl", "var_assign"):
            walk_expr(d[1])
        elif k in ("dbg_stmt", "expect_stmt", "discard"):
            walk_expr(d)
        elif k == "for_loop":
            _, iterable, body_stmts = d
            walk_expr(iterable)
            found.append(("for_stmts", body_stmts))
            for bs in body_stmts:
                walk_stmt(bs)

    def walk_expr(e: gen.Expr) -> None:
        k, d = e.kind, e.data
        if k in ("lit", "var", "raw"):
            return
        if k in ("dbg", "json_parse", "try"):
            walk_expr(d)
        elif k == "interp":
            for _, sub in d[0]:
                walk_expr(sub)
        elif k == "json_to_str":
            walk_expr(d[1])
        elif k in ("tuple", "list"):
            for item in d:
                walk_expr(item)
        elif k == "record":
            for _, fv in d:
                walk_expr(fv)
        elif k == "record_update":
            walk_expr(d[0])
            for _, fv in d[1]:
                walk_expr(fv)
        elif k in ("field", "tuple_idx"):
            walk_expr(d[0])
        elif k == "tag":
            for a in d[1]:
                walk_expr(a)
        elif k == "rec_ctor":
            for _, fv in d[1]:
                walk_expr(fv)
        elif k == "lambda":
            walk_expr(d[1])
        elif k == "call":
            walk_expr(d[0])
            for a in d[1]:
                walk_expr(a)
        elif k == "method_call":
            walk_expr(d[0])
            for a in d[2]:
                walk_expr(a)
        elif k == "binop":
            walk_expr(d[1])
            walk_expr(d[2])
        elif k == "if":
            walk_expr(d[0])
            walk_expr(d[1])
            walk_expr(d[2])
        elif k == "match":
            walk_expr(d[0])
            for _, g, b in d[1]:
                if g is not None:
                    walk_expr(g)
                walk_expr(b)
        elif k == "block":
            stmts, tail = d
            found.append(("block_stmts", stmts))
            for st in stmts:
                walk_stmt(st)
            walk_expr(tail)

    for mod in [prog.helper, prog.app]:
        if mod is None:
            continue
        for td in mod.type_decls:
            for m in td.methods:
                walk_expr(m.expr)
        for df in mod.defs:
            walk_expr(df.expr)
        for ex in mod.expects:
            walk_expr(ex.expr)
        if mod.main_def is not None:
            walk_expr(mod.main_def.expr)
    return found


def _collect_expr_nodes(prog: gen.Program) -> List[gen.Expr]:
    """Return every Expr object in `prog` (pre-order) for in-place simplification."""
    nodes: List[gen.Expr] = []

    def walk_stmt(st: gen.Stmt) -> None:
        k, d = st.kind, st.data
        if k in ("bind", "destruct", "var_decl", "var_assign"):
            walk_expr(d[1])
        elif k == "ann_bind":
            walk_expr(d[2])
        elif k in ("dbg_stmt", "expect_stmt", "discard"):
            walk_expr(d)
        elif k == "for_loop":
            walk_expr(d[1])
            for bs in d[2]:
                walk_stmt(bs)

    def walk_expr(e: gen.Expr) -> None:
        nodes.append(e)
        k, d = e.kind, e.data
        if k in ("lit", "var", "raw"):
            return
        if k in ("dbg", "json_parse", "try"):
            walk_expr(d)
        elif k == "interp":
            for _, sub in d[0]:
                walk_expr(sub)
        elif k == "json_to_str":
            walk_expr(d[1])
        elif k in ("tuple", "list"):
            for item in d:
                walk_expr(item)
        elif k == "record":
            for _, fv in d:
                walk_expr(fv)
        elif k == "record_update":
            walk_expr(d[0])
            for _, fv in d[1]:
                walk_expr(fv)
        elif k in ("field", "tuple_idx"):
            walk_expr(d[0])
        elif k == "tag":
            for a in d[1]:
                walk_expr(a)
        elif k == "rec_ctor":
            for _, fv in d[1]:
                walk_expr(fv)
        elif k == "lambda":
            walk_expr(d[1])
        elif k == "call":
            walk_expr(d[0])
            for a in d[1]:
                walk_expr(a)
        elif k == "method_call":
            walk_expr(d[0])
            for a in d[2]:
                walk_expr(a)
        elif k == "binop":
            walk_expr(d[1])
            walk_expr(d[2])
        elif k == "if":
            walk_expr(d[0])
            walk_expr(d[1])
            walk_expr(d[2])
        elif k == "match":
            walk_expr(d[0])
            for _, g, b in d[1]:
                if g is not None:
                    walk_expr(g)
                walk_expr(b)
        elif k == "block":
            for st in d[0]:
                walk_stmt(st)
            walk_expr(d[1])

    for mod in [prog.helper, prog.app]:
        if mod is None:
            continue
        for td in mod.type_decls:
            for m in td.methods:
                walk_expr(m.expr)
        for df in mod.defs:
            walk_expr(df.expr)
        for ex in mod.expects:
            walk_expr(ex.expr)
        if mod.main_def is not None:
            walk_expr(mod.main_def.expr)
    return nodes


def _expr_replacements(e: gen.Expr) -> List[gen.Expr]:
    """Candidate simpler expressions to try in place of `e`."""
    k, d = e.kind, e.data
    if k == "lit" and d in ("0.I64", "{}"):
        return []
    cands: List[gen.Expr] = []
    if k in ("dbg", "json_parse", "try"):
        cands.append(d)
    elif k == "json_to_str":
        cands.append(d[1])
    elif k == "interp":
        for _, sub in d[0]:
            cands.append(sub)
        if len(d[0]) > 1:
            for i in range(len(d[0])):
                cands.append(gen.Expr("interp", (d[0][:i] + d[0][i + 1 :], d[1])))
    elif k == "if":
        cands.extend([d[1], d[2], d[0]])
    elif k == "match":
        cands.append(d[0])
        for _, _, b in d[1]:
            cands.append(b)
        if len(d[1]) > 1:
            for i in range(len(d[1])):
                cands.append(gen.Expr("match", (d[0], d[1][:i] + d[1][i + 1 :])))
    elif k == "block":
        cands.append(d[1])
    elif k == "lambda":
        cands.append(d[1])
    elif k == "binop":
        cands.extend([d[1], d[2]])
    elif k == "call":
        cands.append(d[0])
        cands.extend(d[1])
    elif k == "method_call":
        cands.append(d[0])
        cands.extend(d[2])
    elif k in ("field", "tuple_idx"):
        cands.append(d[0])
    elif k == "record_update":
        cands.append(d[0])
        for _, fv in d[1]:
            cands.append(fv)
    elif k == "tuple":
        cands.extend(d)
        if len(d) > 2:
            for i in range(len(d)):
                cands.append(gen.Expr("tuple", d[:i] + d[i + 1 :]))
    elif k == "list":
        cands.extend(d)
        if len(d) > 1:
            for i in range(len(d)):
                cands.append(gen.Expr("list", d[:i] + d[i + 1 :]))
    elif k == "record":
        for _, fv in d:
            cands.append(fv)
        if len(d) > 1:
            for i in range(len(d)):
                cands.append(gen.Expr("record", d[:i] + d[i + 1 :]))
    elif k == "tag":
        cands.extend(d[1])
    elif k == "rec_ctor":
        for _, fv in d[1]:
            cands.append(fv)

    # Always try minimal leaves last
    if k not in ("lit",):
        cands.append(gen.Expr("lit", "0.I64"))
        cands.append(gen.Expr("lit", "{}"))
    return cands


def pick_primary_crash(results: Sequence[RunResult]) -> Optional[RunResult]:
    """Pick the fastest-to-run crashing command to guide delta reduction."""
    order = ["check", "test", "build-dev", "build-dev-spec", "test-speed", "build-speed-boxy", "build-speed"]
    crashed = [r for r in results if r.crashed]
    if not crashed:
        return None
    crashed.sort(key=lambda r: order.index(r.cmd) if r.cmd in order else 99)
    return crashed[0]


def reduce_program(
    prog: gen.Program,
    initial_results: Sequence[RunResult],
    workdir: str,
    timeout: int,
    budget: int = 120,
) -> Tuple[gen.Program, List[RunResult]]:
    """Delta-reduce `prog` while preserving the primary crash signature."""
    primary = pick_primary_crash(initial_results)
    if primary is None:
        return prog, list(initial_results)

    target_sig = crash_signature(primary)
    target_cmd = primary.cmd
    target_argv = ALL_COMMANDS[target_cmd]
    runs = [0]

    def still_crashes(cand: gen.Program) -> bool:
        if runs[0] >= budget:
            return False
        runs[0] += 1
        entry = write_program_files(workdir, cand.files())
        res = run_single_command(workdir, entry, target_cmd, target_argv, timeout)
        return res.crashed and crash_signature(res) == target_sig

    best = prog.clone()
    changed = True

    while changed and runs[0] < budget:
        changed = False

        # 1. Try dropping Helper.roc entirely
        if best.helper is not None and runs[0] < budget:
            cand = best.clone()
            cand.helper = None
            cand.app.imports = [imp for imp in cand.app.imports if imp != "Helper"]
            if still_crashes(cand):
                best = cand
                changed = True

        # 2. Try dropping individual imports
        i = 0
        while i < len(best.app.imports) and runs[0] < budget:
            cand = best.clone()
            cand.app.imports.pop(i)
            if still_crashes(cand):
                best = cand
                changed = True
            else:
                i += 1

        # 3. Try dropping main! (keep main! if any build-* command also crashed, so min/ reproduces build crashes too)
        any_build_crashed = any(r.cmd.startswith("build") and r.crashed for r in initial_results)
        if best.app.main_def is not None and not any_build_crashed and runs[0] < budget:
            cand = best.clone()
            cand.app.main_def = None
            if still_crashes(cand):
                best = cand
                changed = True

        # 4. Drop expects, defs, type_decls from both modules
        for mod_attr in ("app", "helper"):
            if getattr(best, mod_attr) is None:
                continue
            for list_attr in ("expects", "defs", "type_decls"):
                i = 0
                while i < len(getattr(getattr(best, mod_attr), list_attr)) and runs[0] < budget:
                    cand = best.clone()
                    getattr(getattr(cand, mod_attr), list_attr).pop(i)
                    if still_crashes(cand):
                        best = cand
                        changed = True
                    else:
                        i += 1

        # 5. Drop methods and derived items on remaining type_decls
        for mod_attr in ("app", "helper"):
            mod = getattr(best, mod_attr)
            if mod is None:
                continue
            for ti in range(len(mod.type_decls)):
                mi = 0
                while mi < len(getattr(best, mod_attr).type_decls[ti].methods) and runs[0] < budget:
                    cand = best.clone()
                    getattr(cand, mod_attr).type_decls[ti].methods.pop(mi)
                    if still_crashes(cand):
                        best = cand
                        changed = True
                    else:
                        mi += 1
                di_d = 0
                while di_d < len(getattr(best, mod_attr).type_decls[ti].derived) and runs[0] < budget:
                    cand = best.clone()
                    getattr(cand, mod_attr).type_decls[ti].derived.pop(di_d)
                    if still_crashes(cand):
                        best = cand
                        changed = True
                    else:
                        di_d += 1

        # 6. Drop `where` clauses and type annotations on defs
        for mod_attr in ("app", "helper"):
            mod = getattr(best, mod_attr)
            if mod is None:
                continue
            for di in range(len(mod.defs)):
                if runs[0] >= budget:
                    break
                cur_def = getattr(best, mod_attr).defs[di]
                if cur_def.where_clause is not None:
                    cand = best.clone()
                    getattr(cand, mod_attr).defs[di].where_clause = None
                    if still_crashes(cand):
                        best = cand
                        changed = True
                cur_def = getattr(best, mod_attr).defs[di]
                if cur_def.ann is not None and runs[0] < budget:
                    cand = best.clone()
                    getattr(cand, mod_attr).defs[di].ann = None
                    getattr(cand, mod_attr).defs[di].where_clause = None
                    if still_crashes(cand):
                        best = cand
                        changed = True

        # 7. Drop individual statements in every block / for-loop
        containers = _iter_block_containers(best)
        for ci in range(len(containers)):
            if runs[0] >= budget:
                break
            si = 0
            while runs[0] < budget:
                cur_containers = _iter_block_containers(best)
                if ci >= len(cur_containers):
                    break
                if si >= len(cur_containers[ci][1]):
                    break
                cand = best.clone()
                cand_containers = _iter_block_containers(cand)
                cand_containers[ci][1].pop(si)
                if still_crashes(cand):
                    best = cand
                    changed = True
                else:
                    si += 1

        # 8. Simplify subexpressions (unwrap or replace with leaves)
        expr_idx = 0
        while runs[0] < budget:
            nodes = _collect_expr_nodes(best)
            if expr_idx >= len(nodes):
                break
            replacements = _expr_replacements(nodes[expr_idx])
            simplified = False
            for repl in replacements:
                if runs[0] >= budget:
                    break
                cand = best.clone()
                cand_nodes = _collect_expr_nodes(cand)
                if expr_idx >= len(cand_nodes):
                    break
                cand_nodes[expr_idx].kind = repl.kind
                cand_nodes[expr_idx].data = copy_expr_data(repl)
                if still_crashes(cand):
                    best = cand
                    changed = True
                    simplified = True
                    break
            if not simplified:
                expr_idx += 1

    # Re-run all originally requested commands on the minimized program
    all_cmds = [r.cmd for r in initial_results]
    final_results = run_program_files(best.files(), workdir, all_cmds, timeout)
    return best, final_results


def copy_expr_data(e: gen.Expr) -> Any:
    import copy
    return copy.deepcopy(e.data)


# ---------------------------------------------------------------------------
# Artifact Persistence
# ---------------------------------------------------------------------------


def save_artifact_dir(dest: str, files: Dict[str, str], results: Sequence[RunResult], header_note: str = "") -> None:
    os.makedirs(dest, exist_ok=True)
    for fname, content in files.items():
        with open(os.path.join(dest, fname), "w", encoding="utf-8") as f:
            f.write(content)

    report_lines: List[str] = []
    if header_note:
        report_lines.append(header_note)
    for r in results:
        report_lines.append(f"cmd={r.cmd} status={r.status} rc={r.rc} errors={r.errors}")
        if r.panic_line:
            report_lines.append(f"  panic: {r.panic_line}")
        for fr in r.stack_top:
            report_lines.append(f"  frame: {fr}")
    with open(os.path.join(dest, "report.txt"), "w", encoding="utf-8") as f:
        f.write("\n".join(report_lines) + "\n")

    for r in results:
        if r.crashed or r.output:
            log_path = os.path.join(dest, f"log-{r.cmd}.txt")
            text = r.output
            if len(text) > 20000:
                text = text[:8000] + "\n[... truncated ...]\n" + text[-12000:]
            with open(log_path, "w", encoding="utf-8") as f:
                f.write(text)


# ---------------------------------------------------------------------------
# CLI Subcommands
# ---------------------------------------------------------------------------


def load_target_files(path: str) -> Tuple[str, Dict[str, str], Optional[str]]:
    """Load a `.roc` file or fixture directory, returning (label, files_dict, expectation)."""
    if os.path.isdir(path):
        files: Dict[str, str] = {}
        for fn in sorted(os.listdir(path)):
            if fn.endswith(".roc"):
                with open(os.path.join(path, fn), "r", encoding="utf-8") as f:
                    files[fn] = f.read()
        if not files:
            raise ValueError(f"no .roc files found in directory: {path}")
        entry_src = files.get("app.roc", next(iter(files.values())))
        exp = parse_expectation(entry_src)
        return os.path.basename(os.path.normpath(path)), files, exp

    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    files = {"app.roc": src}
    # If sibling Helper.roc exists and is imported, include it too
    parent = os.path.dirname(os.path.abspath(path))
    helper_path = os.path.join(parent, "Helper.roc")
    if "import Helper" in src and os.path.isfile(helper_path):
        with open(helper_path, "r", encoding="utf-8") as hf:
            files["Helper.roc"] = hf.read()
    return os.path.basename(path), files, parse_expectation(src)


def parse_expectation(src: str) -> Optional[str]:
    m = re.search(r"^#\s*expect:\s*(.+)$", src, re.M)
    return m.group(1).strip() if m else None


def cmd_gen(args: argparse.Namespace) -> int:
    prog = gen.generate(args.seed)
    for fname, content in prog.files().items():
        print(f"=== {fname} ===")
        print(content, end="")
        if not content.endswith("\n"):
            print()
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    commands = resolve_commands(args.commands)
    any_crash = False
    for target in args.paths:
        label, files, _ = load_target_files(target)
        workdir = tempfile.mkdtemp(prefix=f"dcf_check_{label}_", dir=OUT)
        try:
            results = run_program_files(files, workdir, commands, args.timeout)
        finally:
            shutil.rmtree(workdir, ignore_errors=True)
        crashed = [r for r in results if r.crashed]
        verdict = "CRASH" if crashed else "PASS"
        summary = " ".join(f"{r.cmd}={r.short()}" for r in results)
        print(f"{target}: {verdict} [{summary}]")
        for r in crashed:
            any_crash = True
            print(f"  {r.cmd}: {r.status} | {r.panic_line}")
            for fr in r.stack_top[:3]:
                print(f"    at {fr}")
    return 1 if any_crash else 0


def _fuzz_one_seed(
    seed: int,
    commands: Sequence[str],
    timeout: int,
    do_reduce: bool,
    keep_all: bool,
    budget: int,
) -> dict:
    prog = gen.generate(seed)
    files = prog.files()
    seed_dir = os.path.join(OUT, "fuzz", str(seed))
    workdir = os.path.join(seed_dir, "work")
    os.makedirs(workdir, exist_ok=True)
    try:
        results = run_program_files(files, workdir, commands, timeout)
        crashed = [r for r in results if r.crashed]
        min_dir: Optional[str] = None
        min_results: Optional[List[RunResult]] = None
        if crashed:
            orig_dir = os.path.join(seed_dir, "orig")
            save_artifact_dir(orig_dir, files, results, header_note=f"seed={seed} stage=orig")
            if do_reduce:
                min_prog, min_results = reduce_program(prog, results, workdir, timeout, budget=budget)
                min_dir = os.path.join(seed_dir, "min")
                save_artifact_dir(min_dir, min_prog.files(), min_results, header_note=f"seed={seed} stage=min")
        elif keep_all:
            save_artifact_dir(os.path.join(seed_dir, "orig"), files, results, header_note=f"seed={seed} stage=ok")
    finally:
        shutil.rmtree(workdir, ignore_errors=True)
        if not keep_all and os.path.isdir(seed_dir) and not os.listdir(seed_dir):
            shutil.rmtree(seed_dir, ignore_errors=True)

    return {
        "seed": seed,
        "two_mod": prog.helper is not None,
        "results": results,
        "crashed": bool(crashed),
        "min_dir": min_dir,
        "min_results": min_results,
    }


def cmd_fuzz(args: argparse.Namespace) -> int:
    commands = resolve_commands(args.commands)
    fuzz_root = os.path.join(OUT, "fuzz")
    os.makedirs(fuzz_root, exist_ok=True)
    seeds = list(range(args.seed, args.seed + args.n))

    tsv_path = os.path.join(fuzz_root, "results.tsv")
    pass_count = 0
    crash_count = 0
    distinct: Dict[Tuple[str, str, str, str], dict] = {}

    with open(tsv_path, "w", encoding="utf-8") as tsv:
        tsv.write("seed\tmodules\tresults\tverdict\tmin_dir\tpanic\n")
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futs = {
                pool.submit(
                    _fuzz_one_seed,
                    s,
                    commands,
                    args.timeout,
                    not args.no_reduce,
                    args.keep,
                    args.budget,
                ): s
                for s in seeds
            }
            for fut in as_completed(futs):
                rec = fut.result()
                seed = rec["seed"]
                results: List[RunResult] = rec["results"]
                summary = " ".join(f"{r.cmd}={r.short()}" for r in results)
                mod_tag = "2mod" if rec["two_mod"] else "1mod"
                if rec["crashed"]:
                    crash_count += 1
                    crashed_res = [r for r in results if r.crashed]
                    first_panic = crashed_res[0].panic_line.replace("\t", " ")
                    verdict = "CRASH:" + ",".join(f"{r.cmd}:{r.status}" for r in crashed_res)
                    rel_min = os.path.relpath(rec["min_dir"], OUT) if rec["min_dir"] else ""
                    tsv.write(f"{seed}\t{mod_tag}\t{summary}\t{verdict}\t{rel_min}\t{first_panic}\n")
                    tsv.flush()
                    print(f"CRASH seed={seed} ({mod_tag}): {summary}", flush=True)
                    for r in crashed_res:
                        print(f"  [{r.cmd}] {r.status}: {r.panic_line}", flush=True)
                        for fr in r.stack_top[:3]:
                            print(f"    at {fr}", flush=True)
                        sig = (r.cmd,) + crash_signature(r)
                        if sig not in distinct:
                            distinct[sig] = {
                                "seed": seed,
                                "cmd": r.cmd,
                                "status": r.status,
                                "panic_line": r.panic_line,
                                "stack_top": r.stack_top,
                                "min_dir": rec["min_dir"],
                                "orig_dir": os.path.join(fuzz_root, str(seed), "orig"),
                                "seeds": [seed],
                            }
                        else:
                            distinct[sig]["seeds"].append(seed)
                    if rec["min_dir"]:
                        print(f"  minimized -> {rec['min_dir']}", flush=True)
                else:
                    pass_count += 1
                    tsv.write(f"{seed}\t{mod_tag}\t{summary}\tPASS\t\t\n")
                    tsv.flush()

    print(f"\nfuzz summary: {len(seeds)} seeds ({pass_count} pass, {crash_count} crash, {len(distinct)} distinct crash signatures)")
    print(f"results: {tsv_path}")
    if distinct:
        print("\ndistinct crashes:")
        for idx, (_, info) in enumerate(sorted(distinct.items(), key=lambda kv: kv[1]["seed"]), start=1):
            print(f"  #{idx} [{info['cmd']}] {info['status']} (seeds: {sorted(info['seeds'])})")
            print(f"      panic: {info['panic_line']}")
            for fr in info["stack_top"][:4]:
                print(f"      frame: {fr}")
            print(f"      repro: {info['min_dir'] or info['orig_dir']}")
    return 1 if crash_count > 0 else 0


def cmd_reduce(args: argparse.Namespace) -> int:
    commands = resolve_commands(args.commands)
    prog = gen.generate(args.seed)
    seed_dir = os.path.join(OUT, "fuzz", str(args.seed))
    workdir = os.path.join(seed_dir, "work")
    os.makedirs(workdir, exist_ok=True)
    try:
        results = run_program_files(prog.files(), workdir, commands, args.timeout)
        crashed = [r for r in results if r.crashed]
        if not crashed:
            summary = " ".join(f"{r.cmd}={r.short()}" for r in results)
            print(f"seed {args.seed} did not crash: {summary}")
            return 0
        save_artifact_dir(os.path.join(seed_dir, "orig"), prog.files(), results, header_note=f"seed={args.seed} stage=orig")
        min_prog, min_results = reduce_program(prog, results, workdir, args.timeout, budget=args.budget)
        min_dir = os.path.join(seed_dir, "min")
        save_artifact_dir(min_dir, min_prog.files(), min_results, header_note=f"seed={args.seed} stage=min")
        summary = " ".join(f"{r.cmd}={r.short()}" for r in min_results)
        print(f"reduced seed {args.seed} -> {min_dir} [{summary}]")
        for r in min_results:
            if r.crashed:
                print(f"  [{r.cmd}] {r.status}: {r.panic_line}")
                for fr in r.stack_top[:4]:
                    print(f"    at {fr}")
    finally:
        shutil.rmtree(workdir, ignore_errors=True)
    return 0


def cmd_selftest(args: argparse.Namespace) -> int:
    # 1. Pure generator + AST sanity across 200 seeds
    required_markers = {
        "dbg": "dbg ",
        "interp": "${",
        "json_to_str": "Json.to_str",
        "json_parse": "Json.parse(",
        "where": " where [",
        "opaque": " :: ",
        "dict_empty": "Dict.empty()",
        "try_op": "?",
        "expect": "expect ",
        "dead_helper": "dead0",
        "two_mod": "import Helper",
        "destruct_ok": "Ok(",
        "destruct_rec": "..rest",
        "for_loop": "for ",
    }
    seen_markers = set()
    two_mod_count = 0

    for seed in range(1, 201):
        p1 = gen.generate(seed)
        p2 = gen.generate(seed)
        f1, f2 = p1.files(), p2.files()
        if f1 != f2:
            print(f"selftest FAIL: non-deterministic generation for seed {seed}")
            return 1
        if p1.helper is not None:
            two_mod_count += 1
        # Verify AST clone and reducer helpers run cleanly
        cloned = p1.clone()
        _ = _iter_block_containers(cloned)
        _ = _collect_expr_nodes(cloned)
        combined = "\n".join(f1.values())
        for tag, needle in required_markers.items():
            if needle in combined:
                seen_markers.add(tag)

    missing = sorted(set(required_markers.keys()) - seen_markers)
    if missing:
        print(f"selftest FAIL: generator never produced markers: {', '.join(missing)}")
        return 1
    if two_mod_count == 0 or two_mod_count == 200:
        print(f"selftest FAIL: expected mix of 1-mod and 2-mod seeds, got {two_mod_count}/200 two-mod")
        return 1
    print(f"selftest: generator ok (200 seeds, {two_mod_count} two-module, {len(seen_markers)}/{len(required_markers)} construct markers)")

    # 2. Classifier unit checks
    assert classify_run("check", 0, "No errors found")[0] == "clean"
    assert classify_run("check", 1, "2 errors and 0 warnings")[0] == "diag"
    assert classify_run("build-speed", 2, "0 errors and 1 warning")[0] == "diag"
    sample_ice = (
        "Roc hit an internal compiler error.\n"
        "thread 123 panic: Boxy lowering invariant violated: test\n"
        "/abs/path/src/base/invariant.zig:11:50: 0x107a23b0b in invariant (roc)\n"
        "/abs/path/src/postcheck/boxy/body.zig:9241:21: 0x107a23aab in scopeDictionary (roc)\n"
    )
    st_ice, _, pl_ice, fr_ice = classify_run("check", -6, sample_ice)
    assert st_ice == "panic"
    assert "Boxy lowering invariant violated" in pl_ice
    assert "0x" not in fr_ice[0]
    assert primary_stack_frame(fr_ice).startswith("src/postcheck/boxy/body.zig:9241:21")
    assert classify_run("check", -11, "")[0] == "signal(11)"
    assert classify_run("check", None, "")[0] == "timeout"
    assert classify_run("check", 42, "weird")[0] == "bad-exit(42)"
    print("selftest: oracle classifier unit checks ok")

    # 3. Fixture tests against real compiler
    commands = resolve_commands(args.commands)
    tests_dir = os.path.join(HERE, "tests")
    fixtures: List[str] = []
    if os.path.isdir(tests_dir):
        for name in sorted(os.listdir(tests_dir)):
            full = os.path.join(tests_dir, name)
            if os.path.isdir(full) or name.endswith(".roc"):
                fixtures.append(full)
    if len(fixtures) < 3:
        print(f"selftest FAIL: expected at least 3 fixtures in {tests_dir}, found {len(fixtures)}")
        return 1

    fails = 0
    for fx in fixtures:
        label, files, exp = load_target_files(fx)
        workdir = tempfile.mkdtemp(prefix=f"dcf_selftest_{label}_", dir=OUT)
        try:
            results = run_program_files(files, workdir, commands, args.timeout)
        finally:
            shutil.rmtree(workdir, ignore_errors=True)
        crashed = [r for r in results if r.crashed]
        has_diag = any(r.status == "diag" for r in results)
        actual = "crash" if crashed else ("diag" if has_diag else "clean")
        if exp in ("clean", "diag"):
            ok = actual == exp
        elif exp == "pass" or exp is None:
            ok = not crashed
        else:
            ok = actual == exp
        summary = " ".join(f"{r.cmd}={r.short()}" for r in results)
        print(f"selftest: fixture {label:<24} {'ok' if ok else 'FAIL'} (expect={exp or 'pass'} got={actual}) [{summary}]")
        if not ok:
            fails += 1
            for r in crashed:
                print(f"  [{r.cmd}] {r.status}: {r.panic_line}")
                for fr in r.stack_top[:3]:
                    print(f"    at {fr}")

    return 1 if fails else 0


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(prog="run.sh")
    sub = ap.add_subparsers(dest="cmd", required=True)

    st = sub.add_parser("selftest", help="run generator checks, classifier checks, and fixture tests")
    st.add_argument("--commands", default=None, help="comma-separated commands or 'all'")
    st.add_argument("--timeout", type=int, default=90, help="per-command timeout in seconds")

    gn = sub.add_parser("gen", help="print generated program for a seed")
    gn.add_argument("seed", type=int)

    ck = sub.add_parser("check", help="check one or more .roc files or fixture directories")
    ck.add_argument("paths", nargs="+")
    ck.add_argument("--commands", default=None, help="comma-separated commands or 'all'")
    ck.add_argument("--timeout", type=int, default=90)

    fz = sub.add_parser("fuzz", help="fuzz N seeds and delta-reduce crashes")
    fz.add_argument("n", nargs="?", type=int, default=40)
    fz.add_argument("--seed", type=int, default=1)
    fz.add_argument("-j", "--jobs", type=int, default=min(4, os.cpu_count() or 2))
    fz.add_argument("--commands", default=None, help="comma-separated commands or 'all'")
    fz.add_argument("--timeout", type=int, default=90)
    fz.add_argument("--no-reduce", action="store_true", help="skip delta reduction")
    fz.add_argument("--keep", action="store_true", help="keep non-crashing generated programs")
    fz.add_argument("--budget", type=int, default=120, help="max compiler calls per reduction")

    rd = sub.add_parser("reduce", help="regenerate a seed and delta-reduce its crash")
    rd.add_argument("seed", type=int)
    rd.add_argument("--commands", default=None, help="comma-separated commands or 'all'")
    rd.add_argument("--timeout", type=int, default=90)
    rd.add_argument("--budget", type=int, default=120)

    return ap


def main() -> None:
    os.makedirs(OUT, exist_ok=True)
    ap = build_parser()
    args = ap.parse_args()
    handlers: Dict[str, Callable[[argparse.Namespace], int]] = {
        "selftest": cmd_selftest,
        "gen": cmd_gen,
        "check": cmd_check,
        "fuzz": cmd_fuzz,
        "reduce": cmd_reduce,
    }
    sys.exit(handlers[args.cmd](args))


if __name__ == "__main__":
    main()
