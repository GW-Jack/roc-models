"""Differential + white-box driver for the `trmc-tailcall` formal model.

Called by `run.sh`; see README.md.

  driver.py selftest [--configs a,b,..]
  driver.py check FILE.roc... [--configs a,b,..] [--no-obs]
  driver.py fuzz [N] [--seed S] [--deep-n D] [--configs a,b,..] [--keep] [--no-reduce] [--no-obs]
  driver.py gen SEED [--deep-n D]
  driver.py reduce SEED [--deep-n D] [--configs a,b,..]

Environment: ROC (compiler, resolved via ../../transport/roc_env.py), OUT (output dir),
JOBS (parallel configs per program, default 3).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
from dataclasses import dataclass, replace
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
import structural  # noqa: E402
import gen  # noqa: E402


# name: (kind, opt, specialize, observe_lir)
CONFIGS: dict[str, tuple[str, str, str, bool]] = {
    "run-interp": ("run", "interpreter", "no", False),
    "dev": ("build", "dev", "no", True),
    "dev-spec": ("build", "dev", "yes", True),
    "speed": ("build", "speed", "yes", False),
    "speed-boxy": ("build", "speed", "no", False),
}
DEFAULT_CONFIGS = list(CONFIGS)
NATIVE_CONFIGS = ["dev", "dev-spec", "speed", "speed-boxy"]
TIMEOUT = 300
JOBS = int(os.environ.get("JOBS", "3"))


def roc() -> str:
    return roc_env.resolve_roc()


def out_dir() -> str:
    return os.environ.get("OUT", os.path.join(HERE, "out"))


def tail_text(s: str, n: int = 12) -> str:
    lines = [ln for ln in s.strip().splitlines() if ln.strip() and not ln.lstrip().startswith("at ")]
    return "\n".join(lines[-n:])


def panic_line(s: str) -> str | None:
    for ln in s.splitlines():
        if "panic:" in ln or "invariant violated" in ln or "reached unreachable" in ln:
            return ln.strip()
    return None


# --------------------------------------------------------------------------------------------- White-box lir.final verifier

@dataclass(frozen=True)
class Finding:
    rule: str
    proc_id: int
    proc_name: str
    detail: str

    def format(self) -> str:
        return f"[{self.rule}] proc {self.proc_id} ({self.proc_name}): {self.detail}"


def _stmt_successors(stmt: structural.Tagged) -> list[int]:
    tag = stmt.tag
    v = stmt.value
    if tag in (
        "init_uninitialized",
        "assign_ref",
        "assign_literal",
        "assign_call",
        "assign_call_erased",
        "assign_packed_erased_fn",
        "assign_low_level",
        "assign_list",
        "assign_struct",
        "assign_tag",
        "store_struct",
        "store_tag",
        "set_local",
        "debug",
        "expect",
        "dyn",
        "incref",
        "decref",
        "decref_if_initialized",
        "free",
    ):
        return [v["next"]]
    if tag == "switch_stmt":
        succs = [v["default_branch"]]
        for br in v["branches"]:
            succs.append(br["body"])
        return succs
    if tag == "switch_initialized_payload":
        return [v["uninitialized_branch"], v["initialized_branch"]]
    if tag == "str_match":
        return [v["on_miss"], v["on_match"]]
    if tag == "str_match_set":
        succs = [v["on_miss"]]
        for arm in v["arms"]:
            succs.append(arm["body"])
        return succs
    if tag == "join":
        return [v["remainder"], v["body"]]
    return []


def _takes_tail_carry(spec: dict[str, Any]) -> bool:
    return spec["abi"] == "roc" and bool(spec["tail_carry"])


def _check_trmc_hole_init(
    pid: int,
    pname: str,
    entry_id: int,
    stmt_map: dict[int, structural.Tagged],
    alloca_targets: set[int],
) -> list[Finding]:
    """Forward dataflow over CFG: every path from `ptr_alloca(head)` to `ptr_load(head_alias)`
    must execute at least one `ptr_store` before loading `head`."""
    findings: list[Finding] = []
    if not alloca_targets or entry_id not in stmt_map:
        return findings

    # Transitively track join-param / set_local aliases of the `ptr_alloca` head slot.
    head_locals = set(alloca_targets)
    changed = True
    while changed:
        changed = False
        for st in stmt_map.values():
            if st.tag == "set_local" and st.value["value"] in head_locals:
                tgt = st.value["target"]
                if tgt not in head_locals:
                    head_locals.add(tgt)
                    changed = True

    join_bodies: dict[int, int] = {}
    for st in stmt_map.values():
        if st.tag == "join":
            join_bodies[st.value["id"]] = st.value["body"]

    # State per stmt_id: set of reached booleans `has_stored` in {False, True}
    seen: set[tuple[int, bool]] = set()
    stack: list[tuple[int, bool]] = [(entry_id, False)]
    reported_loads: set[int] = set()

    while stack:
        sid, stored = stack.pop()
        if (sid, stored) in seen or sid not in stmt_map:
            continue
        seen.add((sid, stored))
        st = stmt_map[sid]
        tag = st.tag
        v = st.value

        if tag == "assign_low_level":
            op = v["op"]
            if op == "ptr_store":
                stored = True
            elif op == "ptr_load":
                args = v["args"]
                if args and args[0] in head_locals and not stored and sid not in reported_loads:
                    reported_loads.add(sid)
                    findings.append(
                        Finding(
                            "TRMC-HOLE-INIT",
                            pid,
                            pname,
                            f"ptr_load of head local {args[0]} at stmt {sid} reachable without preceding ptr_store",
                        )
                    )
            stack.append((v["next"], stored))
        elif tag == "join":
            # `join` introduces the join point and continues in `remainder`; `body` is entered via `jump`.
            stack.append((v["remainder"], stored))
        elif tag == "jump":
            target_join = v["target"]
            if target_join in join_bodies:
                stack.append((join_bodies[target_join], stored))
        else:
            for nxt in _stmt_successors(st):
                stack.append((nxt, stored))

    return findings


def verify_lir_snapshot(snap: dict[str, Any]) -> tuple[list[Finding], dict[str, dict[str, Any]]]:
    """Verify all TRMC, TCE, frame-call, tail-carry, and tail-drive structural invariants on one
    `lir.final` ProgramSnapshot.

    Returns `(findings, proc_summaries_by_name)`.
    """
    findings: list[Finding] = []
    procs_by_id: dict[int, dict[str, Any]] = {p["id"]: p for p in snap["procedures"]}
    locals_by_id: dict[int, dict[str, Any]] = {entry["id"]: entry["local"] for entry in snap["locals"]}
    layouts_by_id: dict[int, dict[str, Any]] = {entry["id"]: entry for entry in snap["layouts"]}

    summaries: dict[str, dict[str, Any]] = {}

    for proc in snap["procedures"]:
        pid: int = proc["id"]
        pname: str = proc["debug_name"] or f"p{pid}"
        spec: dict[str, Any] = proc["spec"]
        tt: str = spec["tail_transform"]
        tg = spec["tail_group"]
        body_id = spec["body"]

        # Record summary for optimization witness checks (aggregate across specialization/wrapper variants)
        base_name = pname.split(".")[-1]
        for key in (pname, base_name):
            info = summaries.setdefault(
                key,
                {
                    "tail_transforms": set(),
                    "tail_groups": set(),
                    "tail_carry": False,
                    "frame_calls": set(),
                    "deferred_erased": False,
                },
            )
            info["tail_transforms"].add(tt)
            if tg is not None:
                info["tail_groups"].add(tg)
            if spec["tail_carry"]:
                info["tail_carry"] = True

        # Rule TC-CONSUMED-SITES: post-TRMC `lir.final` must have no unconsumed `tail_calls`
        if body_id is not None and spec["hosted"] is None and spec["abi"] == "roc":
            if spec["tail_calls"] is not None:
                findings.append(
                    Finding(
                        "TC-CONSUMED-SITES",
                        pid,
                        pname,
                        f"unconsumed tail_calls={spec['tail_calls']!r} in lir.final (tail_transform={tt})",
                    )
                )

        if body_id is None:
            continue

        stmt_map: dict[int, structural.Tagged] = {se["id"]: se["stmt"] for se in proc["stmts"]}
        join_ids: set[int] = set()
        jumped_joins: set[int] = set()
        ll_ops: set[str] = set()
        alloca_targets: set[int] = set()
        ptr_locals: set[int] = set()

        for lid in spec["frame_locals"]:
            loc = locals_by_id.get(lid)
            if loc is not None:
                lay = layouts_by_id.get(loc["layout_idx"])
                if lay is not None and lay["tag"] == "ptr":
                    ptr_locals.add(lid)
                    if lay["contains_refcounted"]:
                        findings.append(
                            Finding(
                                "TRMC-HOLE-OPS",
                                pid,
                                pname,
                                f"ptr layout {loc['layout_idx']} for local {lid} has contains_refcounted=True",
                            )
                        )

        for se in proc["stmts"]:
            sid: int = se["id"]
            st: structural.Tagged = se["stmt"]
            tag = st.tag
            v = st.value

            if tag == "join":
                join_ids.add(v["id"])
            elif tag == "jump":
                jumped_joins.add(v["target"])
            elif tag in ("incref", "decref", "decref_if_initialized", "free"):
                target_local = v.get("value")
                if target_local in ptr_locals:
                    findings.append(
                        Finding(
                            "TRMC-HOLE-OPS",
                            pid,
                            pname,
                            f"{tag} applied to ptr local {target_local} at stmt {sid}",
                        )
                    )
            elif tag == "assign_low_level":
                op = v["op"]
                rc = v["rc_effect"]
                args = v["args"]
                ll_ops.add(op)
                if op == "ptr_alloca":
                    alloca_targets.add(v["target"])
                    if rc["consume_args"] != 0 or rc["retain_args"] != 0:
                        findings.append(
                            Finding("TRMC-HOLE-OPS", pid, pname, f"ptr_alloca stmt {sid} has non-zero rc_effect {rc}")
                        )
                elif op == "box_alloc_zeroed":
                    if not rc["result_unique"] or rc["consume_args"] != 0:
                        findings.append(
                            Finding(
                                "TRMC-HOLE-OPS",
                                pid,
                                pname,
                                f"box_alloc_zeroed stmt {sid} bad rc_effect: result_unique={rc['result_unique']} consume_args={rc['consume_args']}",
                            )
                        )
                elif op == "ptr_store":
                    if len(args) != 2:
                        findings.append(
                            Finding("TRMC-HOLE-OPS", pid, pname, f"ptr_store stmt {sid} expected 2 args, got {len(args)}")
                        )
                    elif rc["args_stored_into"] != 1 or rc["consume_args"] != 2 or rc["retain_result"]:
                        findings.append(
                            Finding(
                                "TRMC-HOLE-OPS",
                                pid,
                                pname,
                                f"ptr_store stmt {sid} bad rc_effect: args_stored_into={rc['args_stored_into']} consume_args={rc['consume_args']} retain_result={rc['retain_result']}",
                            )
                        )
                elif op in ("ptr_cast", "ptr_load"):
                    if rc["consume_args"] != 0 or rc["retain_args"] != 0:
                        findings.append(
                            Finding("TRMC-HOLE-OPS", pid, pname, f"{op} stmt {sid} has non-zero rc_effect {rc}")
                        )

            elif tag == "assign_call":
                callee_id: int = v["proc"]
                callee = procs_by_id.get(callee_id)
                extra = v["extra"] or {"is_cold": False, "frame_call": "ordinary", "drive": "none"}
                plan: str = extra["frame_call"]
                drive: str = extra["drive"]

                # Rule TC-LOOP-STRUCTURE (no remaining self-tail call in a `tce` proc)
                if tt == "tce" and callee_id == pid:
                    nxt = stmt_map.get(v["next"])
                    if nxt is not None and nxt.tag == "ret" and nxt.value["value"] == v["target"]:
                        findings.append(
                            Finding(
                                "TC-LOOP-STRUCTURE",
                                pid,
                                pname,
                                f"tce proc still has direct self-tail call at stmt {sid}",
                            )
                        )

                # Rule FC-DIRECT-RETURN & FC-CARRY-ABI
                if plan != "ordinary":
                    for key in (pname, base_name):
                        summaries[key]["frame_calls"].add(plan)
                    nxt = stmt_map.get(v["next"])
                    if nxt is None or nxt.tag != "ret" or nxt.value["value"] != v["target"]:
                        findings.append(
                            Finding(
                                "FC-DIRECT-RETURN",
                                pid,
                                pname,
                                f"frame_call={plan} at stmt {sid} not immediately followed by ret({v['target']})",
                            )
                        )
                    if drive in ("always", "unless_caller_drives"):
                        findings.append(
                            Finding(
                                "FC-DIRECT-RETURN",
                                pid,
                                pname,
                                f"frame_call={plan} at stmt {sid} also drives pending calls (drive={drive})",
                            )
                        )
                    if spec["abi"] != "roc" or spec["hosted"] is not None:
                        findings.append(
                            Finding(
                                "FC-DIRECT-RETURN",
                                pid,
                                pname,
                                f"frame_call={plan} in non-roc/hosted caller at stmt {sid}",
                            )
                        )
                    if callee is not None:
                        cspec = callee["spec"]
                        if cspec["abi"] != "roc" or cspec["hosted"] is not None:
                            findings.append(
                                Finding(
                                    "FC-DIRECT-RETURN",
                                    pid,
                                    pname,
                                    f"frame_call={plan} targets non-roc/hosted callee {callee_id} at stmt {sid}",
                                )
                            )
                        if tg is None or cspec["tail_group"] != tg:
                            findings.append(
                                Finding(
                                    "FC-DIRECT-RETURN",
                                    pid,
                                    pname,
                                    f"frame_call={plan} at stmt {sid} crosses tail_group {tg} -> {cspec['tail_group']}",
                                )
                            )
                        # Exact arc_certify.zig checkFrameCall contract:
                        callee_carry = _takes_tail_carry(cspec)
                        caller_carry = _takes_tail_carry(spec)
                        if callee_carry != (plan != "forward") or (plan == "transfer" and not caller_carry):
                            findings.append(
                                Finding(
                                    "FC-CARRY-ABI",
                                    pid,
                                    pname,
                                    f"frame_call={plan} at stmt {sid} disagrees with carry ABI (caller_carry={caller_carry}, callee_carry={callee_carry})",
                                )
                            )
                        if plan != "relocate":
                            c_params = cspec["args"]
                            c_args = v["args"]
                            for i in range(min(len(c_params), len(c_args))):
                                ploc = locals_by_id.get(c_params[i])
                                if ploc is None or ploc["dyn"] is None:
                                    continue
                                aloc = locals_by_id.get(c_args[i])
                                if aloc is None or aloc["dyn"] is None or aloc["dyn"]["storage"] != "param" or (
                                    caller_carry and plan != "transfer"
                                ):
                                    findings.append(
                                        Finding(
                                            "FC-CARRY-ABI",
                                            pid,
                                            pname,
                                            f"frame_call={plan} at stmt {sid} forwards non-param dyn local {c_args[i]} (caller_carry={caller_carry})",
                                        )
                                    )

                # Rule TD-PENDING-COHERENCE for direct calls
                if drive != "none":
                    if not spec["uses_pending_cell"]:
                        findings.append(
                            Finding(
                                "TD-PENDING-COHERENCE",
                                pid,
                                pname,
                                f"assign_call drive={drive} at stmt {sid} without uses_pending_cell",
                            )
                        )
                    if drive == "unless_caller_drives" and not spec["reads_caller_drives"]:
                        findings.append(
                            Finding(
                                "TD-PENDING-COHERENCE",
                                pid,
                                pname,
                                f"assign_call drive=unless_caller_drives at stmt {sid} without reads_caller_drives",
                            )
                        )
                    if drive in ("handed_up", "unless_caller_drives") and not spec["may_leave_pending"]:
                        findings.append(
                            Finding(
                                "TD-PENDING-COHERENCE",
                                pid,
                                pname,
                                f"assign_call drive={drive} at stmt {sid} without may_leave_pending",
                            )
                        )
                    if callee is not None and not callee["spec"]["may_leave_pending"]:
                        findings.append(
                            Finding(
                                "TD-PENDING-COHERENCE",
                                pid,
                                pname,
                                f"assign_call drive={drive} at stmt {sid} calls callee {callee_id} with may_leave_pending=False",
                            )
                        )

            elif tag == "assign_call_erased":
                ed = v["data"]
                if ed["deferred"]:
                    for key in (pname, base_name):
                        summaries[key]["deferred_erased"] = True
                    drive = ed["drive"]
                    if not spec["uses_pending_cell"]:
                        findings.append(
                            Finding(
                                "TD-PENDING-COHERENCE",
                                pid,
                                pname,
                                f"deferred assign_call_erased at stmt {sid} without uses_pending_cell",
                            )
                        )
                    if drive == "unless_caller_drives" and not spec["reads_caller_drives"]:
                        findings.append(
                            Finding(
                                "TD-PENDING-COHERENCE",
                                pid,
                                pname,
                                f"deferred assign_call_erased drive=unless_caller_drives at stmt {sid} without reads_caller_drives",
                            )
                        )
                    if drive in ("handed_up", "unless_caller_drives") and not spec["may_leave_pending"]:
                        findings.append(
                            Finding(
                                "TD-PENDING-COHERENCE",
                                pid,
                                pname,
                                f"deferred assign_call_erased drive={drive} at stmt {sid} without may_leave_pending",
                            )
                        )

            elif tag == "dyn" and v["data"].tag == "call_erased":
                ce = v["data"].value
                if ce["deferred"]:
                    for key in (pname, base_name):
                        summaries[key]["deferred_erased"] = True
                    drive = ce["drive"]
                    if not spec["uses_pending_cell"]:
                        findings.append(
                            Finding(
                                "TD-PENDING-COHERENCE",
                                pid,
                                pname,
                                f"deferred dyn.call_erased at stmt {sid} without uses_pending_cell",
                            )
                        )
                    if drive == "unless_caller_drives" and not spec["reads_caller_drives"]:
                        findings.append(
                            Finding(
                                "TD-PENDING-COHERENCE",
                                pid,
                                pname,
                                f"deferred dyn.call_erased drive=unless_caller_drives at stmt {sid} without reads_caller_drives",
                            )
                        )
                    if drive in ("handed_up", "unless_caller_drives") and not spec["may_leave_pending"]:
                        findings.append(
                            Finding(
                                "TD-PENDING-COHERENCE",
                                pid,
                                pname,
                                f"deferred dyn.call_erased drive={drive} at stmt {sid} without may_leave_pending",
                            )
                        )

        # Rule TC-LOOP-STRUCTURE: tce / trmc must contain an active join loop
        if tt in ("tce", "trmc"):
            if not (join_ids & jumped_joins):
                findings.append(
                    Finding(
                        "TC-LOOP-STRUCTURE",
                        pid,
                        pname,
                        f"tail_transform={tt} proc has no active join loop (joins={sorted(join_ids)}, jumps={sorted(jumped_joins)})",
                    )
                )

        # Rule TRMC-HOLE-OPS & TRMC-HOLE-INIT
        if tt == "trmc":
            required_ops = {"ptr_alloca", "box_alloc_zeroed", "ptr_store", "ptr_cast", "ptr_load"}
            missing = required_ops - ll_ops
            if missing:
                findings.append(
                    Finding(
                        "TRMC-HOLE-OPS",
                        pid,
                        pname,
                        f"tail_transform=trmc proc missing required TRMC ops: {sorted(missing)}",
                    )
                )
            findings.extend(_check_trmc_hole_init(pid, pname, body_id, stmt_map, alloca_targets))

    return findings, summaries


def verify_lir_obs_file(
    obs_path: str,
    prog: gen.Prog | None = None,
    *,
    check_witnesses: bool = False,
) -> tuple[list[Finding], dict[str, dict[str, Any]]]:
    """Load and verify every `lir.final` snapshot in `obs_path`."""
    stream = structural.load_stream(obs_path)
    records = stream.by_point("lir.final")
    if not records:
        return [Finding("OBS-EMPTY", -1, "<stream>", f"no lir.final records in {obs_path}")], {}

    all_findings: list[Finding] = []
    merged_summaries: dict[str, dict[str, Any]] = {}
    for rec in records:
        fs, sums = verify_lir_snapshot(rec.data)
        all_findings.extend(fs)
        for k, v in sums.items():
            dst = merged_summaries.setdefault(
                k,
                {
                    "tail_transforms": set(),
                    "tail_groups": set(),
                    "tail_carry": False,
                    "frame_calls": set(),
                    "deferred_erased": False,
                },
            )
            dst["tail_transforms"].update(v["tail_transforms"])
            dst["tail_groups"].update(v["tail_groups"])
            dst["tail_carry"] = dst["tail_carry"] or v["tail_carry"]
            dst["frame_calls"].update(v["frame_calls"])
            dst["deferred_erased"] = dst["deferred_erased"] or v["deferred_erased"]

    if check_witnesses and prog is not None:
        for f in prog.funcs:
            if f.expected_tail is None:
                continue
            info = merged_summaries.get(f.name)
            if info is None:
                # Could be specialized under a suffixed name like `poly_a@U64`
                matching = [v for k, v in merged_summaries.items() if k == f.name or k.startswith(f.name + "@")]
                if matching:
                    info = {
                        "tail_transforms": set().union(*(m["tail_transforms"] for m in matching)),
                        "tail_groups": set().union(*(m["tail_groups"] for m in matching)),
                        "tail_carry": any(m["tail_carry"] for m in matching),
                        "frame_calls": set().union(*(m["frame_calls"] for m in matching)),
                    }
            if info is None:
                continue
            if f.expected_tail == "trmc" and "trmc" not in info["tail_transforms"]:
                all_findings.append(
                    Finding(
                        "OPT-WITNESS",
                        -1,
                        f.name,
                        f"expected tail_transform=trmc, observed {sorted(info['tail_transforms'])}",
                    )
                )
            elif f.expected_tail == "tce" and not (info["tail_transforms"] & {"tce", "trmc"}):
                all_findings.append(
                    Finding(
                        "OPT-WITNESS",
                        -1,
                        f.name,
                        f"expected tail_transform=tce/trmc, observed {sorted(info['tail_transforms'])}",
                    )
                )
            elif f.expected_tail == "mutual" and not info["tail_groups"] and not (info["tail_transforms"] & {"tce", "trmc"}):
                all_findings.append(
                    Finding(
                        "OPT-WITNESS",
                        -1,
                        f.name,
                        f"expected mutual tail_group (or tce), observed tail_groups=[] tt={sorted(info['tail_transforms'])}",
                    )
                )

    return all_findings, merged_summaries


# --------------------------------------------------------------------------------------------- Compiler execution & differential oracle

def write_program(prog: gen.Prog, base: str) -> tuple[str, list[str]]:
    if os.path.isdir(base):
        shutil.rmtree(base)
    os.makedirs(base)
    src = gen.emit_app(prog)
    with open(os.path.join(base, "app.roc"), "w", encoding="utf-8") as fh:
        fh.write(src)
    expected = gen.expected_lines(prog)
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
        return tail_text(both, 30)
    return None


def run_config(
    work_dir: str,
    name: str,
    app_name: str = "app.roc",
    *,
    enable_obs: bool = True,
) -> tuple[str, str, str | None]:
    """Returns `(status, text, obs_path_or_none)` where status is ok|compile|panic|crash."""
    kind, opt, spec, want_obs = CONFIGS[name]
    flags = [f"--opt={opt}", f"--specialize={spec}", "--no-cache"]
    obs_path: str | None = None
    env = dict(os.environ)
    if enable_obs and want_obs:
        obs_path = os.path.join(work_dir, f"lir-{name}.obs")
        if os.path.exists(obs_path):
            os.remove(obs_path)
        env["ROC_OBSERVE"] = f"lir.final@{obs_path}"

    try:
        if kind == "run":
            p = subprocess.run(
                [roc()] + flags + [app_name],
                cwd=work_dir,
                env=env,
                capture_output=True,
                text=True,
                timeout=TIMEOUT,
                stdin=subprocess.DEVNULL,
            )
            both = p.stdout + p.stderr
            pl = panic_line(p.stderr) or panic_line(both)
            if pl:
                return ("panic", pl, None)
            if p.returncode not in (0, 2):
                return ("crash", f"rc={p.returncode} {tail_text(both)}", None)
            return ("ok", p.stdout, None)

        out_bin = os.path.join(work_dir, f"bin-{name}")
        if os.path.exists(out_bin):
            os.remove(out_bin)
        cmd = [roc(), "build"] + flags + [f"--output={out_bin}", app_name]
        p = subprocess.run(
            cmd,
            cwd=work_dir,
            env=env,
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
            stdin=subprocess.DEVNULL,
        )
        both = p.stdout + p.stderr
        pl = panic_line(both)
        if pl:
            return ("panic", pl, obs_path if (obs_path and os.path.exists(obs_path)) else None)
        if not os.path.exists(out_bin):
            return ("compile", f"rc={p.returncode} {tail_text(both, 30)}", None)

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
        actual_obs = obs_path if (obs_path and os.path.exists(obs_path)) else None
        if q.returncode != 0:
            return ("crash", f"rc={q.returncode} {tail_text(q.stderr or q.stdout)}", actual_obs)
        return ("ok", q.stdout, actual_obs)
    except subprocess.TimeoutExpired:
        return ("crash", "timeout", None)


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


def judge_prog(
    prog: gen.Prog,
    base: str,
    configs: list[str],
    *,
    enable_obs: bool = True,
    check_witnesses: bool = True,
) -> dict[str, tuple]:
    work_dir, expected = write_program(prog, base)
    checked = roc_check(work_dir)
    with open(os.path.join(base, "check.txt"), "w", encoding="utf-8") as fh:
        fh.write((checked or "ok") + "\n")

    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        done = dict(
            zip(
                configs,
                pool.map(lambda c: run_config(work_dir, c, enable_obs=enable_obs), configs),
            )
        )

    res: dict[str, tuple] = {}
    for c in configs:
        status, text, obs_path = done[c]
        if status != "ok":
            res[c] = (status, text)
        else:
            diffs = diff_lines(text, expected)
            if not diffs:
                res[c] = ("ok", "")
            else:
                res[c] = ("wrong", diffs, text)

        if enable_obs and obs_path is not None:
            try:
                # Check opt-witness on `dev` (unspecialized .boxy — preserves all function boundaries!)
                findings, _ = verify_lir_obs_file(
                    obs_path,
                    prog=prog,
                    check_witnesses=(check_witnesses and c == "dev"),
                )
                if findings:
                    res[f"obs:{c}"] = ("whitebox", [f.format() for f in findings[:8]])
                else:
                    res[f"obs:{c}"] = ("ok", "")
            except Exception as exc:  # noqa: BLE001
                res[f"obs:{c}"] = ("whitebox", [f"obs parse error: {exc}"])
            finally:
                # Clean up multi-MB .obs file unless there was a finding
                if f"obs:{c}" in res and res[f"obs:{c}"][0] == "ok":
                    try:
                        os.remove(obs_path)
                    except OSError:
                        pass

    if checked:
        res["roc-check"] = ("panic", checked) if checked.startswith("panic: ") else ("ill-typed", checked)

    with open(os.path.join(base, "verdicts.txt"), "w", encoding="utf-8") as fh:
        for c, v in res.items():
            fh.write(f"== {c}: {v[0]}\n{v[1:]}\n")
    return res


def judge_roc_file(
    roc_path: str,
    base: str,
    configs: list[str],
    *,
    enable_obs: bool = True,
) -> dict[str, tuple]:
    if os.path.isdir(base):
        shutil.rmtree(base)
    os.makedirs(base)
    dst = os.path.join(base, "app.roc")
    shutil.copy2(roc_path, dst)

    checked = roc_check(base)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        done = dict(
            zip(
                configs,
                pool.map(lambda c: run_config(base, c, enable_obs=enable_obs), configs),
            )
        )

    res: dict[str, tuple] = {}
    ref_out: list[str] | None = None
    for c in configs:
        if done[c][0] == "ok":
            txt = done[c][1]
            ref_out = txt.rstrip("\n").split("\n") if txt.strip() else []
            break

    for c in configs:
        status, text, obs_path = done[c]
        if status != "ok":
            res[c] = (status, text)
        elif ref_out is None:
            res[c] = ("ok", "")
        else:
            diffs = diff_lines(text, ref_out)
            res[c] = ("ok", "") if not diffs else ("wrong", diffs, text)

        if enable_obs and obs_path is not None:
            try:
                findings, _ = verify_lir_obs_file(obs_path, prog=None, check_witnesses=False)
                if findings:
                    res[f"obs:{c}"] = ("whitebox", [f.format() for f in findings[:8]])
                else:
                    res[f"obs:{c}"] = ("ok", "")
            except Exception as exc:  # noqa: BLE001
                res[f"obs:{c}"] = ("whitebox", [f"obs parse error: {exc}"])
            finally:
                if f"obs:{c}" in res and res[f"obs:{c}"][0] == "ok":
                    try:
                        os.remove(obs_path)
                    except OSError:
                        pass

    if checked:
        res["roc-check"] = ("panic", checked) if checked.startswith("panic: ") else ("ill-typed", checked)
    return res


def bad_keys(res: dict[str, tuple]) -> list[str]:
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
        elif v[0] == "whitebox":
            lines.append(f"  {c}: whitebox " + "; ".join(v[1][:4]))
        else:
            detail = str(v[1]).replace("\n", "\n      ")
            lines.append(f"  {c}: {v[0]} {detail}")
    return "\n".join(lines)


# --------------------------------------------------------------------------------------------- Automatic AST Reducer

def _norm_sig(res: dict[str, tuple], target_keys: list[str]) -> tuple:
    sig = []
    for k in target_keys:
        v = res.get(k)
        if v is None:
            sig.append((k, "missing"))
        elif v[0] == "panic":
            msg = re.sub(r"^thread \d+ ", "", str(v[1]))
            msg = re.sub(r"\d+", "N", msg)
            sig.append((k, "panic", msg))
        elif v[0] == "whitebox":
            rules = tuple(sorted(set(item.split("]")[0] for item in v[1])))
            sig.append((k, "whitebox", rules))
        else:
            sig.append((k, v[0]))
    return tuple(sig)


def _scale_lit_u64(e: gen.Expr, old_v: int, new_v: int) -> gen.Expr:
    if isinstance(e, gen.LitU64):
        return gen.LitU64(new_v) if e.val == old_v else e
    if isinstance(e, gen.BinOp):
        return replace(e, left=_scale_lit_u64(e.left, old_v, new_v), right=_scale_lit_u64(e.right, old_v, new_v))
    if isinstance(e, gen.UnaryOp):
        return replace(e, arg=_scale_lit_u64(e.arg, old_v, new_v))
    if isinstance(e, gen.MkList):
        return replace(e, elems=tuple(_scale_lit_u64(el, old_v, new_v) for el in e.elems))
    if isinstance(e, gen.MkRec):
        return replace(e, fields=tuple((k, _scale_lit_u64(fv, old_v, new_v)) for k, fv in e.fields))
    if isinstance(e, gen.MkTup):
        return replace(e, left=_scale_lit_u64(e.left, old_v, new_v), right=_scale_lit_u64(e.right, old_v, new_v))
    if isinstance(e, gen.FieldGet):
        return replace(e, rec=_scale_lit_u64(e.rec, old_v, new_v))
    if isinstance(e, gen.TupGet):
        return replace(e, tup=_scale_lit_u64(e.tup, old_v, new_v))
    if isinstance(e, gen.MkTag):
        return replace(e, args=tuple(_scale_lit_u64(a, old_v, new_v) for a in e.args))
    if isinstance(e, gen.IfExpr):
        return replace(
            e,
            cond=_scale_lit_u64(e.cond, old_v, new_v),
            then_e=_scale_lit_u64(e.then_e, old_v, new_v),
            else_e=_scale_lit_u64(e.else_e, old_v, new_v),
        )
    if isinstance(e, gen.Call):
        return replace(e, args=tuple(_scale_lit_u64(a, old_v, new_v) for a in e.args))
    if isinstance(e, gen.BlockExpr):
        stmts = tuple(_scale_stmt_u64(s, old_v, new_v) for s in e.stmts)
        return replace(e, stmts=stmts, result=_scale_lit_u64(e.result, old_v, new_v))
    return e


def _scale_stmt_u64(s: gen.Stmt, old_v: int, new_v: int) -> gen.Stmt:
    if isinstance(s, (gen.LetStmt, gen.VarDecl, gen.VarSet, gen.ReturnStmt, gen.DbgStmt)):
        return replace(s, expr=_scale_lit_u64(s.expr, old_v, new_v))
    return s


def _strip_dbg_expr(e: gen.Expr) -> gen.Expr:
    if isinstance(e, gen.LambdaApply):
        return replace(e, body=_strip_dbg_expr(e.body), arg=_strip_dbg_expr(e.arg), dbg_result=False)
    if isinstance(e, gen.BinOp):
        return replace(e, left=_strip_dbg_expr(e.left), right=_strip_dbg_expr(e.right))
    if isinstance(e, gen.UnaryOp):
        return replace(e, arg=_strip_dbg_expr(e.arg))
    if isinstance(e, gen.MkList):
        return replace(e, elems=tuple(_strip_dbg_expr(el) for el in e.elems))
    if isinstance(e, gen.MkRec):
        return replace(e, fields=tuple((k, _strip_dbg_expr(fv)) for k, fv in e.fields))
    if isinstance(e, gen.MkTup):
        return replace(e, left=_strip_dbg_expr(e.left), right=_strip_dbg_expr(e.right))
    if isinstance(e, gen.IfExpr):
        return replace(e, cond=_strip_dbg_expr(e.cond), then_e=_strip_dbg_expr(e.then_e), else_e=_strip_dbg_expr(e.else_e))
    if isinstance(e, gen.MatchNom):
        return replace(e, scrut=_strip_dbg_expr(e.scrut), arms=tuple(replace(a, body=_strip_dbg_expr(a.body)) for a in e.arms))
    if isinstance(e, gen.Call):
        return replace(e, args=tuple(_strip_dbg_expr(a) for a in e.args))
    if isinstance(e, gen.BlockExpr):
        return replace(e, stmts=_strip_dbg_stmts(e.stmts), result=_strip_dbg_expr(e.result))
    return e


def _strip_dbg_stmts(stmts: tuple[gen.Stmt, ...]) -> tuple[gen.Stmt, ...]:
    out: list[gen.Stmt] = []
    for s in stmts:
        if isinstance(s, gen.DbgStmt):
            continue
        if isinstance(s, (gen.LetStmt, gen.VarDecl, gen.VarSet, gen.ReturnStmt)):
            out.append(replace(s, expr=_strip_dbg_expr(s.expr)))
        elif isinstance(s, gen.WhileStmt):
            out.append(replace(s, cond=_strip_dbg_expr(s.cond), body=_strip_dbg_stmts(s.body)))
        elif isinstance(s, gen.ForStmt):
            out.append(replace(s, iterable=_strip_dbg_expr(s.iterable), body=_strip_dbg_stmts(s.body)))
        elif isinstance(s, gen.IfStmt):
            out.append(
                replace(
                    s,
                    cond=_strip_dbg_expr(s.cond),
                    then_stmts=_strip_dbg_stmts(s.then_stmts),
                    else_stmts=_strip_dbg_stmts(s.else_stmts),
                )
            )
        else:
            out.append(s)
    return tuple(out)


def reduce_prog(
    prog: gen.Prog,
    initial_res: dict[str, tuple],
    configs: list[str],
    min_dir: str,
    *,
    enable_obs: bool = True,
) -> tuple[gen.Prog, dict[str, tuple]]:
    """Shrink a failing `Prog` to a minimal reproducing subset of cases, functions, and inputs."""
    failing = bad_keys(initial_res)
    if not failing:
        return prog, initial_res

    # Only re-run the configs involved in the failure (plus obs configs if whitebox failed)
    needed_cfgs: list[str] = []
    for k in failing:
        if k.startswith("obs:"):
            c = k.split(":", 1)[1]
            if c in CONFIGS and c not in needed_cfgs:
                needed_cfgs.append(c)
        elif k in CONFIGS and k not in needed_cfgs:
            needed_cfgs.append(k)
    if not needed_cfgs:
        needed_cfgs = [configs[0]]

    target_sig = _norm_sig(initial_res, failing)
    best = gen.prune_program(prog)
    best_res = initial_res
    probe_dir = os.path.join(min_dir, "_probe")

    def reproduces(cand: gen.Prog) -> dict[str, tuple] | None:
        pruned = gen.prune_program(cand)
        if not pruned.cases:
            return None
        r = judge_prog(pruned, probe_dir, needed_cfgs, enable_obs=enable_obs, check_witnesses=False)
        if _norm_sig(r, failing) == target_sig:
            return r
        return None

    # Phase 1: Delta-debug `cases`
    if len(best.cases) > 1:
        # Try single cases first (fastest!)
        found_single = False
        for c in best.cases:
            cand = replace(best, cases=[c])
            r = reproduces(cand)
            if r is not None:
                best = gen.prune_program(cand)
                best_res = r
                found_single = True
                break
        if not found_single:
            i = 0
            while i < len(best.cases) and len(best.cases) > 1:
                cand = replace(best, cases=best.cases[:i] + best.cases[i + 1 :])
                r = reproduces(cand)
                if r is not None:
                    best = gen.prune_program(cand)
                    best_res = r
                else:
                    i += 1

    # Phase 2: Try removing `dbg` statements/flags if not needed to reproduce
    cand_no_dbg = replace(
        best,
        funcs=[replace(f, body=_strip_dbg_expr(f.body)) for f in best.funcs],
        cases=[replace(c, body=_strip_dbg_expr(c.body)) for c in best.cases],
    )
    if cand_no_dbg != best:
        r = reproduces(cand_no_dbg)
        if r is not None:
            best = gen.prune_program(cand_no_dbg)
            best_res = r

    # Phase 3: Shrink large numeric inputs in remaining cases (`2000 -> 200 -> 20 -> 5 -> 2 -> 1`)
    for big in (2000, 500, 200, 50, 25, 15, 12):
        for small in (1, 2, 5, 20, 100):
            if small >= big:
                continue
            cand = replace(
                best,
                cases=[replace(c, body=_scale_lit_u64(c.body, big, small)) for c in best.cases],
            )
            if cand != best:
                r = reproduces(cand)
                if r is not None:
                    best = gen.prune_program(cand)
                    best_res = r
                    break

    if os.path.isdir(probe_dir):
        shutil.rmtree(probe_dir)
    final_res = judge_prog(best, min_dir, configs, enable_obs=enable_obs, check_witnesses=False)
    return best, final_res


# --------------------------------------------------------------------------------------------- Selftest

def _run_whitebox_negative_tests(clean_obs_path: str) -> None:
    """Mutate a real captured `lir.final` snapshot to pin every white-box rule."""
    stream = structural.load_stream(clean_obs_path)
    records = stream.by_point("lir.final")
    assert records, "no lir.final records for negative tests"

    # Find the app snapshot (contains a trmc proc, a tce proc, and a frame_call proc)
    app_snap = None
    for rec in records:
        snap = rec.data
        has_trmc = any(p["spec"]["tail_transform"] == "trmc" for p in snap["procedures"])
        has_tce = any(p["spec"]["tail_transform"] == "tce" for p in snap["procedures"])
        has_fc = any(
            se["stmt"].tag == "assign_call"
            and se["stmt"].value["extra"] is not None
            and se["stmt"].value["extra"]["frame_call"] != "ordinary"
            for p in snap["procedures"]
            for se in p["stmts"]
        )
        if has_trmc and has_tce and has_fc:
            app_snap = snap
            break
    assert app_snap is not None, "could not find snapshot with trmc + tce + frame_call"

    # Sanity: clean snapshot produces 0 findings
    clean_findings, _ = verify_lir_snapshot(app_snap)
    assert not clean_findings, f"clean snapshot had unexpected findings: {[f.format() for f in clean_findings]}"

    # Negative 1: TC-CONSUMED-SITES (set tail_calls on a transformed proc)
    m1 = copy.deepcopy(app_snap)
    for p in m1["procedures"]:
        if p["spec"]["tail_transform"] == "tce":
            p["spec"]["tail_calls"] = {"head": 0, "tail": 0}
            break
    f1, _ = verify_lir_snapshot(m1)
    assert any(f.rule == "TC-CONSUMED-SITES" for f in f1), f"expected TC-CONSUMED-SITES, got {f1}"

    # Negative 2: TRMC-HOLE-OPS (corrupt ptr_store consume_args)
    m2 = copy.deepcopy(app_snap)
    mutated = False
    for p in m2["procedures"]:
        if p["spec"]["tail_transform"] == "trmc":
            for se in p["stmts"]:
                if se["stmt"].tag == "assign_low_level" and se["stmt"].value["op"] == "ptr_store":
                    se["stmt"].value["rc_effect"]["consume_args"] = 0
                    mutated = True
                    break
        if mutated:
            break
    assert mutated
    f2, _ = verify_lir_snapshot(m2)
    assert any(f.rule == "TRMC-HOLE-OPS" for f in f2), f"expected TRMC-HOLE-OPS, got {f2}"

    # Negative 3: TRMC-HOLE-INIT (replace ptr_store with a no-op so ptr_load reads uninitialized head)
    m3 = copy.deepcopy(app_snap)
    for p in m3["procedures"]:
        if p["spec"]["tail_transform"] == "trmc":
            for se in p["stmts"]:
                if se["stmt"].tag == "assign_low_level" and se["stmt"].value["op"] == "ptr_store":
                    se["stmt"].value["op"] = "ptr_cast"
                    se["stmt"].value["rc_effect"]["consume_args"] = 0
                    se["stmt"].value["rc_effect"]["args_stored_into"] = 0
            break
    f3, _ = verify_lir_snapshot(m3)
    assert any(f.rule == "TRMC-HOLE-INIT" for f in f3), f"expected TRMC-HOLE-INIT, got {f3}"

    # Negative 4: FC-DIRECT-RETURN (break tail_group on a frame_call callee)
    m4 = copy.deepcopy(app_snap)
    mutated = False
    for p in m4["procedures"]:
        for se in p["stmts"]:
            st = se["stmt"]
            if st.tag == "assign_call" and st.value["extra"] and st.value["extra"]["frame_call"] != "ordinary":
                p["spec"]["tail_group"] = None
                mutated = True
                break
        if mutated:
            break
    assert mutated
    f4, _ = verify_lir_snapshot(m4)
    assert any(f.rule == "FC-DIRECT-RETURN" for f in f4), f"expected FC-DIRECT-RETURN, got {f4}"

    # Negative 5: FC-CARRY-ABI (flip tail_carry on a frame_call callee)
    m5 = copy.deepcopy(app_snap)
    by_id = {p["id"]: p for p in m5["procedures"]}
    mutated = False
    for p in m5["procedures"]:
        for se in p["stmts"]:
            st = se["stmt"]
            if st.tag == "assign_call" and st.value["extra"] and st.value["extra"]["frame_call"] != "ordinary":
                callee = by_id[st.value["proc"]]
                callee["spec"]["tail_carry"] = not callee["spec"]["tail_carry"]
                mutated = True
                break
        if mutated:
            break
    assert mutated
    f5, _ = verify_lir_snapshot(m5)
    assert any(f.rule == "FC-CARRY-ABI" for f in f5), f"expected FC-CARRY-ABI, got {f5}"

    # Negative 6: TD-PENDING-COHERENCE (clear uses_pending_cell on a proc with deferred call or drive != none)
    m6 = copy.deepcopy(app_snap)
    mutated = False
    for p in m6["procedures"]:
        if p["spec"]["uses_pending_cell"]:
            p["spec"]["uses_pending_cell"] = False
            mutated = True
            break
    if not mutated:
        # Synthesize a direct call with drive="always" on a proc with uses_pending_cell=False
        for p in m6["procedures"]:
            if not p["spec"]["uses_pending_cell"]:
                for se in p["stmts"]:
                    if se["stmt"].tag == "assign_call":
                        se["stmt"].value["extra"] = {"is_cold": False, "frame_call": "ordinary", "drive": "always"}
                        mutated = True
                        break
            if mutated:
                break
    assert mutated
    f6, _ = verify_lir_snapshot(m6)
    assert any(f.rule == "TD-PENDING-COHERENCE" for f in f6), f"expected TD-PENDING-COHERENCE, got {f6}"

    print("selftest: 6/6 white-box negative rule tests caught their mutations")


def _run_deep_stack_stress(base: str, configs: list[str]) -> None:
    """Verify constant-stack execution at n=50000 for TRMC + TCE + mutual tail + polymorphic mutual tail
    on all native configs (non-tail recursion at depth 50000 overflows the native OS stack)."""
    native = [c for c in configs if c in NATIVE_CONFIGS]
    if not native:
        return
    p = gen.generate_program(seed=1, deep_n=50000)
    # Keep only deep cases so it stays crisp and fast
    deep_prog = gen.prune_program(
        replace(p, cases=[c for c in p.cases if c.kind in ("deep_trmc", "deep_mutual")])
    )
    res = judge_prog(deep_prog, base, native, enable_obs=False, check_witnesses=False)
    b = bad_keys(res)
    if b:
        raise AssertionError(f"deep-stack (n=50000) stress failed:\n{describe(res)}")
    print(f"selftest: deep-stack stress (n=50000) passed on {','.join(native)}")


def cmd_selftest(configs: list[str]) -> int:
    # 1. Generator determinism & reference evaluator checks
    p1 = gen.generate_program(1)
    p1b = gen.generate_program(1)
    assert gen.emit_app(p1) == gen.emit_app(p1b), "generator is not deterministic"
    assert gen.expected_lines(p1) == gen.expected_lines(p1b), "ref evaluator is not deterministic"
    pruned = gen.prune_program(replace(p1, cases=p1.cases[:1]))
    assert gen.expected_lines(pruned) == gen.expected_lines(p1)[:1], "pruning changed evaluation"
    print("selftest: generator determinism, ref evaluator, and pruning OK")

    # 2. Capture real `lir.final` snapshot on seed 1 (`dev` = boxy) and verify clean + 6 negative rules
    st_root = os.path.join(out_dir(), "selftest")
    neg_dir = os.path.join(st_root, "obs-check")
    write_program(p1, neg_dir)
    status, text, obs_path = run_config(neg_dir, "dev", enable_obs=True)
    if status != "ok" or obs_path is None:
        print(f"selftest: failed to capture lir.final on dev: status={status} text={text}", file=sys.stderr)
        return 1
    _run_whitebox_negative_tests(obs_path)
    try:
        os.remove(obs_path)
    except OSError:
        pass

    # 3. Deep-stack constant-space test (n=50000 on native configs)
    _run_deep_stack_stress(os.path.join(st_root, "deep-50k"), configs)

    # 4. End-to-end 3-seed differential + white-box fuzz across all configs
    for seed in (1, 2, 3):
        prog = gen.generate_program(seed, deep_n=2000)
        res = judge_prog(prog, os.path.join(st_root, f"seed-{seed}"), configs, enable_obs=True, check_witnesses=True)
        b = bad_keys(res)
        if b:
            print(f"selftest: seed {seed} FAILED:\n{describe(res)}", file=sys.stderr)
            return 1
        print(f"selftest: seed {seed} passed ({len(configs)} configs + white-box lir.final)")

    return 0


def cmd_fuzz(
    count: int,
    start_seed: int,
    deep_n: int,
    configs: list[str],
    *,
    keep: bool,
    do_reduce: bool,
    enable_obs: bool,
) -> int:
    fuzz_root = os.path.join(out_dir(), "fuzz")
    os.makedirs(fuzz_root, exist_ok=True)
    failures = 0

    for i in range(count):
        seed = start_seed + i
        prog = gen.generate_program(seed, deep_n=deep_n)
        seed_dir = os.path.join(fuzz_root, str(seed))
        res = judge_prog(prog, seed_dir, configs, enable_obs=enable_obs, check_witnesses=True)
        b = bad_keys(res)
        if not b:
            print(f"seed {seed}: ok ({len(prog.cases)} cases, {len(configs)} configs)")
            if not keep and os.path.isdir(seed_dir):
                shutil.rmtree(seed_dir)
        else:
            failures += 1
            print(f"seed {seed}: FAIL ({', '.join(b)})")
            print(describe(res))
            if do_reduce:
                min_dir = os.path.join(seed_dir, "min")
                min_prog, min_res = reduce_prog(prog, res, configs, min_dir, enable_obs=enable_obs)
                print(
                    f"  reduced -> {min_dir}/app.roc "
                    f"({len(min_prog.cases)} cases, {len(min_prog.funcs)} funcs, {len(min_prog.nominals)} nominals)"
                )
                print(describe(min_res))

    print(f"fuzz summary: {count - failures}/{count} passed, {failures} failed")
    return 1 if failures else 0


def cmd_check(paths: list[str], configs: list[str], *, enable_obs: bool) -> int:
    check_root = os.path.join(out_dir(), "check")
    os.makedirs(check_root, exist_ok=True)
    failures = 0
    for idx, p in enumerate(paths):
        abs_p = os.path.abspath(p)
        work = os.path.join(check_root, f"{idx}_{os.path.basename(abs_p).replace('.', '_')}")
        res = judge_roc_file(abs_p, work, configs, enable_obs=enable_obs)
        b = bad_keys(res)
        if not b:
            print(f"check {p}: ok")
        else:
            failures += 1
            print(f"check {p}: FAIL ({', '.join(b)})")
            print(describe(res))
    return 1 if failures else 0


def cmd_gen(seed: int, deep_n: int) -> int:
    prog = gen.generate_program(seed, deep_n=deep_n)
    print(gen.emit_app(prog))
    print("# --- EXPECTED ---")
    for ln in gen.expected_lines(prog):
        print(f"# {ln}")
    return 0


def cmd_reduce(seed: int, deep_n: int, configs: list[str], *, enable_obs: bool) -> int:
    prog = gen.generate_program(seed, deep_n=deep_n)
    seed_dir = os.path.join(out_dir(), "fuzz", str(seed))
    res = judge_prog(prog, seed_dir, configs, enable_obs=enable_obs, check_witnesses=True)
    b = bad_keys(res)
    if not b:
        print(f"seed {seed}: no failure to reduce")
        return 0
    min_dir = os.path.join(seed_dir, "min")
    min_prog, min_res = reduce_prog(prog, res, configs, min_dir, enable_obs=enable_obs)
    print(f"reduced seed {seed} -> {min_dir}/app.roc ({len(min_prog.cases)} cases, {len(min_prog.funcs)} funcs)")
    print(describe(min_res))
    return 1


def parse_configs(raw: str | None) -> list[str]:
    if not raw:
        return list(DEFAULT_CONFIGS)
    cfgs = [c.strip() for c in raw.split(",") if c.strip()]
    for c in cfgs:
        if c not in CONFIGS:
            raise SystemExit(f"unknown config {c!r}; choose from {', '.join(CONFIGS)}")
    return cfgs


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(prog="driver.py")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_st = sub.add_parser("selftest")
    p_st.add_argument("--configs", default=None)

    p_fuzz = sub.add_parser("fuzz")
    p_fuzz.add_argument("count", nargs="?", type=int, default=15)
    p_fuzz.add_argument("--seed", type=int, default=1)
    p_fuzz.add_argument("--deep-n", type=int, default=2000)
    p_fuzz.add_argument("--configs", default=None)
    p_fuzz.add_argument("--keep", action="store_true")
    p_fuzz.add_argument("--no-reduce", action="store_true")
    p_fuzz.add_argument("--no-obs", action="store_true")

    p_chk = sub.add_parser("check")
    p_chk.add_argument("files", nargs="+")
    p_chk.add_argument("--configs", default=None)
    p_chk.add_argument("--no-obs", action="store_true")

    p_gen = sub.add_parser("gen")
    p_gen.add_argument("seed", type=int)
    p_gen.add_argument("--deep-n", type=int, default=2000)

    p_red = sub.add_parser("reduce")
    p_red.add_argument("seed", type=int)
    p_red.add_argument("--deep-n", type=int, default=2000)
    p_red.add_argument("--configs", default=None)
    p_red.add_argument("--no-obs", action="store_true")

    args = ap.parse_args(argv)
    if args.cmd == "selftest":
        return cmd_selftest(parse_configs(args.configs))
    if args.cmd == "fuzz":
        return cmd_fuzz(
            args.count,
            args.seed,
            args.deep_n,
            parse_configs(args.configs),
            keep=args.keep,
            do_reduce=not args.no_reduce,
            enable_obs=not args.no_obs,
        )
    if args.cmd == "check":
        return cmd_check(args.files, parse_configs(args.configs), enable_obs=not args.no_obs)
    if args.cmd == "gen":
        return cmd_gen(args.seed, args.deep_n)
    if args.cmd == "reduce":
        return cmd_reduce(args.seed, args.deep_n, parse_configs(args.configs), enable_obs=not args.no_obs)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
