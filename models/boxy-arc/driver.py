"""Driver for the `boxy-arc` formal model.

Orchestrates compilation with `ROC_VERIFY_ARC=1`,
`ROC_VERIFY_BOXY_OBJECT_REUSE=1`, and `ROC_OBSERVE="lir.final@..."` at Roc's
default `.boxy` strategy (`--specialize=no`), then validates every emitted
`lir.final` observation record using `checker.py`.

Commands:
  selftest                  determinism, `.obs` positive/negative fixtures,
                            synthetic rule tests, clean `.roc` fixtures, 3-seed fuzz
  check FILE.roc...         compile and verify `.roc` files (dev + speed)
  check-obs FILE.obs...     verify `.obs` files directly
  fuzz [N] [--seed S]       generate and verify N `.boxy` programs
  gen SEED                  print generated program for SEED
"""

from __future__ import annotations

import copy
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any

HERE = Path(__file__).resolve().parent
TRANSPORT = (HERE.parent.parent / "transport").resolve()
if str(TRANSPORT) not in sys.path:
    sys.path.insert(0, str(TRANSPORT))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import hooks  # noqa: E402
import roc_env  # noqa: E402
import structural  # noqa: E402
import checker  # noqa: E402
import gen  # noqa: E402


# ---------------------------------------------------------------------------
# Compiler Invocation (`.boxy` with ARC & Boxy Object Reuse Verification)
# ---------------------------------------------------------------------------


def compile_and_observe_boxy(
    roc: str,
    src_path: Path,
    obs_path: Path,
    *,
    opt: str = "dev",
    work_dir: Path | None = None,
    timeout: int = 180,
) -> tuple[str, str]:
    """Run `roc test` (or `roc build` for apps) under `.boxy` (`--specialize=no`)
    with `ROC_VERIFY_ARC=1`, `ROC_VERIFY_BOXY_OBJECT_REUSE=1`, and
    `ROC_OBSERVE="lir.final@<obs_path>"`.
    """
    obs_path.parent.mkdir(parents=True, exist_ok=True)
    if obs_path.exists():
        obs_path.unlink()

    env = hooks.boxy_verify_env(os.environ, enabled=True)
    env["ROC_VERIFY_ARC"] = "1"
    env["ROC_OBSERVE"] = f"lir.final@{obs_path}"

    head = src_path.read_text(encoding="utf-8", errors="replace")[:4000]
    is_app = "app [" in head or head.lstrip().startswith("app")
    opt_flags = [f"--opt={opt}"] if opt != "dev" else []
    if is_app:
        out_bin = str((work_dir or obs_path.parent) / "app.bin")
        cmd = [roc, "build", "--no-cache", "--specialize=no", *opt_flags, "--output", out_bin, str(src_path)]
    else:
        cmd = [roc, "test", "--no-cache", "--specialize=no", *opt_flags, str(src_path)]

    try:
        p = subprocess.run(
            cmd,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            cwd=str(src_path.parent),
        )
    except subprocess.TimeoutExpired:
        return "timeout", ""

    text = p.stdout + p.stderr
    if work_dir is not None:
        (work_dir / f"compile_{opt}.log").write_text(" ".join(cmd) + "\n" + text, encoding="utf-8")

    if p.returncode < 0 or "panic" in text or "invariant violated" in text or "ARC:" in text:
        return "compiler-crash", text
    if p.returncode != 0:
        return f"exit {p.returncode}", text
    return "ok", text


def check_roc_file(
    roc: str,
    src_path: Path,
    *,
    opts: tuple[str, ...] = ("dev", "speed"),
    out_dir: Path | None = None,
) -> tuple[bool, list[str]]:
    """Compile `src_path` under each opt mode and verify `lir.final`."""
    messages: list[str] = []
    ok = True
    src_path = src_path.resolve()

    with tempfile.TemporaryDirectory(prefix="boxy_arc_") as td:
        work = out_dir if out_dir is not None else Path(td)
        work.mkdir(parents=True, exist_ok=True)
        for opt in opts:
            obs = work / f"{src_path.stem}_{opt}.obs"
            status, text = compile_and_observe_boxy(roc, src_path, obs, opt=opt, work_dir=work)
            if status != "ok":
                ok = False
                snippet = "\n".join(text.splitlines()[:25])
                messages.append(f"FAIL {src_path.name} [--opt={opt}]: compiler {status}\n{snippet}")
                continue
            if not obs.exists():
                ok = False
                messages.append(f"FAIL {src_path.name} [--opt={opt}]: no lir.final .obs written (is roc built with debug/dev-diagnostics?)")
                continue
            res = checker.verify_obs_file(str(obs))
            st = res.stats
            if res.ok:
                messages.append(
                    f"OK {src_path.name} [--opt={opt}]: procs={st.procs_checked}/{st.procs_total} "
                    f"dyn={st.dyn_stmts} erased={st.erased_calls} packed={st.packed_fns} "
                    f"frame_fn={st.frame_callables} takes={st.takes} box_rel={st.recursion_box_releases} "
                    f"shells={st.residual_shells} heap_paths={st.heap_paths_completed}"
                )
            else:
                ok = False
                messages.append(f"FAIL {src_path.name} [--opt={opt}]: {len(res.findings)} finding(s)")
                for f in res.findings:
                    messages.append(f"  {f.format()}")
    return ok, messages


# ---------------------------------------------------------------------------
# Synthetic Negative Unit Tests (pinning every rule in RULES.md)
# ---------------------------------------------------------------------------


def _mk_rc_effect(**overrides: Any) -> dict[str, Any]:
    base = {
        "may_allocate": False,
        "may_retain_or_release": False,
        "may_runtime_uniqueness_check_args": 0,
        "consume_args": 0,
        "result_aliases_consumed_args": 0,
        "retain_args": 0,
        "retain_result": False,
        "result_borrows_args": 0,
        "result_shares_args": 0,
        "result_unique": False,
        "args_stored_into": 0,
    }
    base.update(overrides)
    return base


def _mk_base_snapshot() -> dict[str, Any]:
    """Minimal clean ProgramSnapshot dict used by synthetic rule tests."""
    T = structural.Tagged
    layouts = [
        {"id": 0, "tag": "scalar", "contains_refcounted": False, "detail": T("int", "u64")},
        {"id": 1, "tag": "scalar", "contains_refcounted": True, "detail": T("str", None)},
        {"id": 2, "tag": "scalar", "contains_refcounted": False, "detail": T("opaque_ptr", None)},
        {"id": 3, "tag": "erased_callable", "contains_refcounted": True, "detail": T("erased_callable", None)},
        {"id": 4, "tag": "dynamic", "contains_refcounted": True, "detail": T("dynamic", None)},
        {"id": 5, "tag": "list", "contains_refcounted": True, "detail": T("list", 0)},
        {
            "id": 6,
            "tag": "struct_",
            "contains_refcounted": True,
            "detail": T("struct_", [{"index": 0, "layout": 1}, {"index": 1, "layout": 1}]),
        },
        {
            "id": 7,
            "tag": "tag_union",
            "contains_refcounted": True,
            "detail": T("tag_union", {"discriminant_size": 1, "variants": [1, 0]}),
        },
    ]
    return {
        "label": "synthetic",
        "procedures": [],
        "locals": [],
        "layouts": layouts,
        "static_data": [],
        "root_procs": [],
        "exported_procs": [],
        "root_metadata": [],
    }


def _mk_proc(
    pid: int,
    name: str,
    args: list[int],
    ret_layout: int,
    body: int | None,
    stmts: list[tuple[int, structural.Tagged]],
    **spec_overrides: Any,
) -> dict[str, Any]:
    spec: dict[str, Any] = {
        "args": args,
        "erased_reuse_arg": None,
        "erased_call_args": None,
        "frame_locals": list(args),
        "join_points": [],
        "body": body,
        "ret_layout": ret_layout,
        "erased_capture_arg": None,
        "dyn_result": None,
        "abi": "roc",
        "is_static_initializer": False,
        "hosted": None,
        "external": False,
        "tail_carry": False,
        "rc_borrowed_params": 0,
        "rc_ret_borrowed": False,
        "rc_ret_lenders": 0,
        "rc_ret_unique": False,
        "rc_outcomes": [],
        "nonescaping_fn_params": 0,
    }
    spec.update(spec_overrides)
    return {
        "id": pid,
        "debug_name": name,
        "spec": spec,
        "stmts": [{"id": sid, "stmt": st} for sid, st in stmts],
    }


def run_synthetic_negative_tests() -> list[str]:
    """Run synthetic tests verifying each ownership/boxy/heap rule catches violations."""
    T = structural.Tagged
    failures: list[str] = []

    def expect_rule(label: str, snap: dict[str, Any], expected_rule: str, *, run_heap: bool = True) -> None:
        res = checker.verify_program(snap, run_heap=run_heap)
        rules = {f.rule for f in res.findings}
        if expected_rule not in rules:
            failures.append(f"synthetic {label}: expected {expected_rule}, got {sorted(rules)}")

    # 1. Release of borrowed parameter -> B-Own-ReleaseBorrowed
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 1, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 0, "dyn": None, "product": None}},
    ]
    snap["procedures"] = [
        _mk_proc(
            0,
            "release_borrowed",
            [0],
            0,
            0,
            [
                (0, T("decref", {"value": 0, "rc": T("concrete", {"op": "decref", "layout_idx": 1}), "atomicity": "atomic", "next": 1})),
                (1, T("assign_literal", {"target": 1, "value": T("i64_literal", {"value": 0, "layout_idx": 0}), "next": 2})),
                (2, T("ret", {"value": 1})),
            ],
            rc_borrowed_params=1,
        )
    ]
    expect_rule("release_borrowed", snap, "B-Own-ReleaseBorrowed", run_heap=False)

    # 2. Dynamic RC helper layout mismatch -> B-Dyn-RcHelper
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 2, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 4, "dyn": {"desc": 0, "storage": "param"}, "product": None}},
        {"id": 2, "local": {"layout_idx": 0, "dyn": None, "product": None}},
    ]
    snap["procedures"] = [
        _mk_proc(
            0,
            "dyn_rc_helper_mismatch",
            [0, 1],
            0,
            0,
            [
                (0, T("decref", {"value": 1, "rc": T("concrete", {"op": "decref", "layout_idx": 1}), "atomicity": "atomic", "next": 1})),
                (1, T("assign_literal", {"target": 2, "value": T("i64_literal", {"value": 0, "layout_idx": 0}), "next": 2})),
                (2, T("ret", {"value": 2})),
            ],
        )
    ]
    expect_rule("dyn_rc_helper_mismatch", snap, "B-Dyn-RcHelper", run_heap=False)

    # 3. dyn.copy self-copy -> B-Dyn-SelfCopy
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 2, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 4, "dyn": {"desc": 0, "storage": "param"}, "product": None}},
    ]
    snap["procedures"] = [
        _mk_proc(
            0,
            "dyn_self_copy",
            [0, 1],
            4,
            0,
            [
                (0, T("dyn", {"target": 1, "data": T("copy", {"src": 1, "desc": 0}), "next": 1})),
                (1, T("ret", {"value": 1})),
            ],
        )
    ]
    expect_rule("dyn_self_copy", snap, "B-Dyn-SelfCopy", run_heap=False)

    # 4. Frame callable RC / escape / reuse violations -> B-FrameFn-Rc, B-FrameFn-Escape, B-FrameFn-Reuse
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 1, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 3, "dyn": None, "product": None}},
    ]
    snap["procedures"] = [
        _mk_proc(
            0,
            "frame_fn_rc",
            [0],
            0,
            0,
            [
                (0, T("assign_packed_erased_fn", {"target": 1, "data": {"proc": 0, "capture": 0, "capture_layout": 1, "on_drop": T("none"), "on_copy": T("none"), "frozen_capture_layout": None, "reuse": None, "reuse_unique": False, "frame": True}, "next": 1})),
                (1, T("decref", {"value": 1, "rc": T("concrete", {"op": "decref", "layout_idx": 3}), "atomicity": "atomic", "next": 2})),
                (2, T("decref", {"value": 0, "rc": T("concrete", {"op": "decref", "layout_idx": 1}), "atomicity": "atomic", "next": 3})),
                (3, T("ret", {"value": 1})),
            ],
        )
    ]
    expect_rule("frame_fn_rc", snap, "B-FrameFn-Rc", run_heap=False)
    expect_rule("frame_fn_escape", snap, "B-FrameFn-Escape", run_heap=False)

    # 5. Dead-lender low-level op retained post-ARC -> B-Own-DeadLender
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 1, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 1, "dyn": None, "product": None}},
    ]
    snap["procedures"] = [
        _mk_proc(
            0,
            "dead_lender",
            [0],
            1,
            0,
            [
                (0, T("assign_low_level", {"target": 1, "op": "box_unbox", "rc_effect": _mk_rc_effect(consume_args=1), "extra": None, "args": [0], "next": 1})),
                (1, T("ret", {"value": 1})),
            ],
        )
    ]
    expect_rule("dead_lender", snap, "B-Own-DeadLender", run_heap=False)

    # 6. RcEffect mask exceeds arg count -> B-Own-MaskBounds & unique_args out of mask -> B-Own-UniqueMask
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 5, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 0, "dyn": None, "product": None}},
    ]
    snap["procedures"] = [
        _mk_proc(
            0,
            "mask_bounds",
            [0],
            0,
            0,
            [
                (0, T("assign_low_level", {"target": 1, "op": "list_len", "rc_effect": _mk_rc_effect(consume_args=0b10), "extra": {"unique_args": 1, "dyn_elem_desc": False}, "args": [0], "next": 1})),
                (1, T("decref", {"value": 0, "rc": T("concrete", {"op": "decref", "layout_idx": 5}), "atomicity": "atomic", "next": 2})),
                (2, T("ret", {"value": 1})),
            ],
        )
    ]
    expect_rule("mask_bounds", snap, "B-Own-MaskBounds", run_heap=False)
    expect_rule("unique_mask", snap, "B-Own-UniqueMask", run_heap=False)

    # 7. Dead struct alias missing residual_shell_absent_fields -> B-Shell-Missing
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 6, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 6, "dyn": None, "product": None}},
        {"id": 2, "local": {"layout_idx": 0, "dyn": None, "product": None}},
    ]
    snap["procedures"] = [
        _mk_proc(
            0,
            "shell_missing",
            [0],
            0,
            0,
            [
                (0, T("decref", {"value": 0, "rc": T("concrete", {"op": "decref", "layout_idx": 6}), "atomicity": "atomic", "next": 1})),
                (1, T("assign_ref", {"target": 1, "op": {"kind": "local", "source": 0, "index": 0, "variant_index": 0, "tag_discriminant": 0, "reserved": 0}, "extra": None, "next": 2})),
                (2, T("assign_literal", {"target": 2, "value": T("i64_literal", {"value": 0, "layout_idx": 0}), "next": 3})),
                (3, T("ret", {"value": 2})),
            ],
        )
    ]
    expect_rule("shell_missing", snap, "B-Shell-Missing", run_heap=False)

    # 8. Conditional payload double release -> B-Cond-DoubleRelease
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 0, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 1, "dyn": None, "product": None}},
    ]
    snap["procedures"] = [
        _mk_proc(
            0,
            "cond_double_release",
            [0, 1],
            0,
            0,
            [
                (0, T("decref_if_initialized", {"cond": 0, "value": 1, "data": {"cond_mask": 1, "rc": T("concrete", {"op": "decref", "layout_idx": 1}), "atomicity": "atomic"}, "next": 1})),
                (1, T("decref_if_initialized", {"cond": 0, "value": 1, "data": {"cond_mask": 1, "rc": T("concrete", {"op": "decref", "layout_idx": 1}), "atomicity": "atomic"}, "next": 2})),
                (2, T("ret", {"value": 0})),
            ],
        )
    ]
    expect_rule("cond_double_release", snap, "B-Cond-DoubleRelease", run_heap=False)

    # 9. Loop per-iteration ownership growth -> B-Join-Growth
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 1, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 0, "dyn": None, "product": None}},
    ]
    snap["procedures"] = [
        _mk_proc(
            0,
            "join_growth",
            [0, 1],
            1,
            0,
            [
                (0, T("join", {"id": 0, "params": [], "extra": None, "body": 2, "remainder": 1})),
                (1, T("jump", {"target": 0})),
                (2, T("switch_stmt", {"cond": 1, "branches": [{"value": 0, "body": 4}], "default_branch": 3, "default_is_cold": False, "continuation": None})),
                (3, T("incref", {"value": 0, "rc": T("concrete", {"op": "incref", "layout_idx": 1}), "count": 1, "atomicity": "atomic", "next": 5})),
                (5, T("jump", {"target": 0})),
                (4, T("ret", {"value": 0})),
            ],
        )
    ]
    expect_rule("join_growth", snap, "B-Join-Growth", run_heap=False)

    # 10. Heap machine: SHARED-MUTATION on stamped unique list with rc=2 -> B-Heap-SharedMutation
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 0, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 5, "dyn": None, "product": None}},
        {"id": 2, "local": {"layout_idx": 5, "dyn": None, "product": None}},
    ]
    snap["root_procs"] = [0]
    snap["procedures"] = [
        _mk_proc(
            0,
            "heap_shared_mut",
            [],
            0,
            0,
            [
                (0, T("assign_literal", {"target": 0, "value": T("i64_literal", {"value": 1, "layout_idx": 0}), "next": 1})),
                (1, T("assign_list", {"target": 1, "elems": [0], "next": 2})),
                (2, T("incref", {"value": 1, "rc": T("concrete", {"op": "incref", "layout_idx": 5}), "count": 1, "atomicity": "atomic", "next": 3})),
                (3, T("assign_low_level", {"target": 2, "op": "list_append_unsafe", "rc_effect": _mk_rc_effect(may_runtime_uniqueness_check_args=1, consume_args=1, result_aliases_consumed_args=1, result_unique=True), "extra": {"unique_args": 1, "dyn_elem_desc": False}, "args": [1, 0], "next": 4})),
                (4, T("decref", {"value": 1, "rc": T("concrete", {"op": "decref", "layout_idx": 5}), "atomicity": "atomic", "next": 5})),
                (5, T("decref", {"value": 2, "rc": T("concrete", {"op": "decref", "layout_idx": 5}), "atomicity": "atomic", "next": 6})),
                (6, T("ret", {"value": 0})),
            ],
        )
    ]
    expect_rule("heap_shared_mut", snap, "B-Heap-SharedMutation", run_heap=True)

    # 11. Heap machine: STALE-REUSE reading old handle after in-place reuse -> B-Heap-StaleReuse
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 0, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 5, "dyn": None, "product": None}},
        {"id": 2, "local": {"layout_idx": 5, "dyn": None, "product": None}},
        {"id": 3, "local": {"layout_idx": 5, "dyn": None, "product": None}},
    ]
    snap["root_procs"] = [0]
    snap["procedures"] = [
        _mk_proc(
            0,
            "heap_stale_reuse",
            [],
            0,
            0,
            [
                (0, T("assign_literal", {"target": 0, "value": T("i64_literal", {"value": 1, "layout_idx": 0}), "next": 1})),
                (1, T("assign_list", {"target": 1, "elems": [0], "next": 2})),
                (2, T("assign_ref", {"target": 2, "op": {"kind": "local", "source": 1, "index": 0, "variant_index": 0, "tag_discriminant": 0, "reserved": 0}, "extra": None, "next": 3})),
                (3, T("assign_low_level", {"target": 3, "op": "list_append_unsafe", "rc_effect": _mk_rc_effect(may_runtime_uniqueness_check_args=1, consume_args=1, result_aliases_consumed_args=1, result_unique=True), "extra": None, "args": [1, 0], "next": 4})),
                (4, T("assign_low_level", {"target": 0, "op": "list_get_unsafe", "rc_effect": _mk_rc_effect(), "extra": None, "args": [2, 0], "next": 5})),
                (5, T("decref", {"value": 3, "rc": T("concrete", {"op": "decref", "layout_idx": 5}), "atomicity": "atomic", "next": 6})),
                (6, T("ret", {"value": 0})),
            ],
        )
    ]
    expect_rule("heap_stale_reuse", snap, "B-Heap-StaleReuse", run_heap=True)

    # 12. Heap machine: reading absent field from residual shell -> B-Heap-ReadAbsentField
    snap = _mk_base_snapshot()
    snap["locals"] = [
        {"id": 0, "local": {"layout_idx": 1, "dyn": None, "product": None}},
        {"id": 1, "local": {"layout_idx": 6, "dyn": None, "product": None}},
        {"id": 2, "local": {"layout_idx": 6, "dyn": None, "product": None}},
        {"id": 3, "local": {"layout_idx": 1, "dyn": None, "product": None}},
    ]
    snap["root_procs"] = [0]
    snap["procedures"] = [
        _mk_proc(
            0,
            "heap_read_absent",
            [],
            1,
            0,
            [
                (0, T("assign_literal", {"target": 0, "value": T("str_literal", "long-string-01234567890123456789"), "next": 1})),
                (1, T("assign_struct", {"target": 1, "fields": [0, 0], "next": 2})),
                (2, T("assign_ref", {"target": 2, "op": {"kind": "local", "source": 1, "index": 0, "variant_index": 0, "tag_discriminant": 0, "reserved": 0}, "extra": {"take_kind": "none", "residual_shell_absent_fields": [0], "payload_boxable": False, "releases_recursion_box": False}, "next": 3})),
                (3, T("assign_ref", {"target": 3, "op": {"kind": "field", "source": 2, "index": 0, "variant_index": 0, "tag_discriminant": 0, "reserved": 0}, "extra": None, "next": 4})),
                (4, T("ret", {"value": 3})),
            ],
        )
    ]
    expect_rule("heap_read_absent", snap, "B-Heap-ReadAbsentField", run_heap=True)

    return failures


# ---------------------------------------------------------------------------
# Subcommands
# ---------------------------------------------------------------------------


OBS_NEGATIVE_EXPECTATIONS: dict[str, set[str]] = {
    "neg_leak.obs": {"B-Own-Leak", "B-Heap-Leak"},
    "neg_double_free.obs": {"B-Own-DoubleFree", "B-Heap-DoubleFree"},
    "neg_use_after_decref.obs": {"B-Own-UseAfterDead", "B-Heap-UseAfterFree"},
    "neg_erased_reuse_source.obs": {"B-Erased-ReuseSource"},
    "neg_dyn_free.obs": {"B-Dyn-Free"},
    "neg_frame_alloc_order.obs": {"B-Dyn-DescOrder"},
    "neg_abi_reuse_pos.obs": {"B-ABI-ReusePos"},
    "neg_box_stamp.obs": {"B-Take-BoxStamp"},
    "neg_box_take_view.obs": {"B-Take-BoxView"},
    "neg_read_after_take.obs": {"B-Take-ReadAfterTake"},
}


def cmd_selftest(roc: str) -> int:
    ok = True

    # 1. Generator determinism
    g1 = gen.generate(42)
    g2 = gen.generate(42)
    if g1 != g2:
        print("FAIL selftest: generator is not deterministic for seed 42")
        return 1
    print("OK selftest: generator determinism")

    # 2. Schema-validated .obs fixtures (clean + negative)
    obs_dir = HERE / "tests" / "obs"
    clean_obs = obs_dir / "clean_boxy.obs"
    res = checker.verify_obs_file(str(clean_obs))
    if not res.ok:
        ok = False
        print(f"FAIL selftest: {clean_obs.name} unexpectedly failed:")
        for f in res.findings:
            print(f"  {f.format()}")
    else:
        print(f"OK selftest: {clean_obs.name}")

    for fname, expected_rules in sorted(OBS_NEGATIVE_EXPECTATIONS.items()):
        fpath = obs_dir / fname
        res = checker.verify_obs_file(str(fpath))
        got = {f.rule for f in res.findings}
        if not expected_rules.issubset(got):
            ok = False
            print(f"FAIL selftest: {fname} expected {sorted(expected_rules)}, got {sorted(got)}")
        else:
            print(f"OK selftest: {fname} rejected with {sorted(got)}")

    # 3. Synthetic negative unit tests
    synth_fails = run_synthetic_negative_tests()
    if synth_fails:
        ok = False
        for m in synth_fails:
            print(f"FAIL selftest: {m}")
    else:
        print("OK selftest: 12 synthetic negative rule tests")

    # 4. Real `.roc` fixtures compiled at --specialize=no (dev + speed)
    roc_fixtures = [
        HERE / "tests" / "smoke_boxy.roc",
        HERE / "tests" / "recursive_take.roc",
        HERE / "tests" / "closures_reuse.roc",
        HERE / "tests" / "multi_mod" / "main.roc",
    ]
    for rf in roc_fixtures:
        fok, msgs = check_roc_file(roc, rf, opts=("dev", "speed"))
        for m in msgs:
            print(f"  {m}")
        if not fok:
            ok = False

    # 5. Small fuzz batch (3 seeds)
    fuzz_rc = cmd_fuzz(roc, count=3, start_seed=1, opts=("dev",), keep=False)
    if fuzz_rc != 0:
        ok = False

    return 0 if ok else 1


def cmd_check(roc: str, paths: list[str], opts: tuple[str, ...]) -> int:
    ok = True
    for raw in paths:
        p = Path(raw)
        if p.is_dir():
            p = p / "main.roc"
        fok, msgs = check_roc_file(roc, p, opts=opts)
        for m in msgs:
            print(m)
        if not fok:
            ok = False
    return 0 if ok else 1


def cmd_check_obs(paths: list[str]) -> int:
    return checker.main(["checker.py", *paths])


def cmd_fuzz(
    roc: str,
    *,
    count: int = 10,
    start_seed: int = 1,
    opts: tuple[str, ...] = ("dev",),
    keep: bool = False,
) -> int:
    out_root = HERE / "out"
    out_root.mkdir(parents=True, exist_ok=True)
    passed = 0
    failed = 0
    totals = checker.ProgramStats()

    for seed in range(start_seed, start_seed + count):
        files = gen.generate(seed)
        with tempfile.TemporaryDirectory(prefix=f"boxy_arc_seed_{seed}_") as td:
            tdir = Path(td)
            for fname, src in files.items():
                (tdir / fname).write_text(src, encoding="utf-8")
            seed_ok = True
            seed_msgs: list[str] = []
            for opt in opts:
                obs = tdir / f"seed_{seed}_{opt}.obs"
                status, text = compile_and_observe_boxy(roc, tdir / "main.roc", obs, opt=opt, work_dir=tdir)
                if status != "ok":
                    seed_ok = False
                    seed_msgs.append(f"compiler {status} [--opt={opt}]:\n" + "\n".join(text.splitlines()[:25]))
                    continue
                if not obs.exists():
                    seed_ok = False
                    seed_msgs.append(f"no lir.final .obs emitted [--opt={opt}]")
                    continue
                res = checker.verify_obs_file(str(obs))
                st = res.stats
                for f_name in totals.__dataclass_fields__:
                    setattr(totals, f_name, getattr(totals, f_name) + getattr(st, f_name))
                if not res.ok:
                    seed_ok = False
                    seed_msgs.append(
                        f"[--opt={opt}] {len(res.findings)} finding(s):\n"
                        + "\n".join(f"  {f.format()}" for f in res.findings[:10])
                    )
                else:
                    seed_msgs.append(
                        f"[--opt={opt}] procs={st.procs_checked} dyn={st.dyn_stmts} erased={st.erased_calls} "
                        f"packed={st.packed_fns} frame_fn={st.frame_callables} takes={st.takes} "
                        f"box_rel={st.recursion_box_releases} shells={st.residual_shells} heap_paths={st.heap_paths_completed}"
                    )

            split_tag = "multi-mod" if "Lib.roc" in files else "single"
            if seed_ok:
                passed += 1
                print(f"OK seed={seed} ({split_tag}): " + " | ".join(seed_msgs))
                if keep:
                    dest = out_root / f"seed_{seed}"
                    if dest.exists():
                        shutil.rmtree(dest)
                    shutil.copytree(tdir, dest)
            else:
                failed += 1
                dest = out_root / f"fail_seed_{seed}"
                if dest.exists():
                    shutil.rmtree(dest)
                shutil.copytree(tdir, dest)
                print(f"FAIL seed={seed} ({split_tag}) -> saved to {dest}:")
                for m in seed_msgs:
                    print(f"  {m}")

    print(
        f"fuzz summary: passed={passed}/{count} failed={failed} "
        f"(total procs={totals.procs_checked}, dyn={totals.dyn_stmts}, erased={totals.erased_calls}, "
        f"packed={totals.packed_fns}, frame_fn={totals.frame_callables}, takes={totals.takes}, "
        f"box_rel={totals.recursion_box_releases}, shells={totals.residual_shells}, "
        f"heap_paths={totals.heap_paths_completed})"
    )
    return 0 if failed == 0 else 1


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print("usage: driver.py <selftest|check|check-obs|fuzz|gen> [args...]", file=sys.stderr)
        return 2

    cmd = argv[1]
    rest = argv[2:]
    if cmd == "gen":
        return gen.main(["gen.py", *rest])
    if cmd == "check-obs":
        return cmd_check_obs(rest)

    roc = roc_env.resolve_roc()
    if cmd == "selftest":
        return cmd_selftest(roc)

    if cmd == "check":
        opts: tuple[str, ...] = ("dev", "speed")
        files: list[str] = []
        i = 0
        while i < len(rest):
            if rest[i] == "--opt" and i + 1 < len(rest):
                val = rest[i + 1]
                opts = ("dev", "speed") if val == "both" else (val,)
                i += 2
            else:
                files.append(rest[i])
                i += 1
        if not files:
            print("usage: driver.py check [--opt dev|speed|both] <file.roc>...", file=sys.stderr)
            return 2
        return cmd_check(roc, files, opts)

    if cmd == "fuzz":
        count = 10
        start_seed = 1
        opts = ("dev",)
        keep = False
        i = 0
        if i < len(rest) and rest[i].isdigit():
            count = int(rest[i])
            i += 1
        while i < len(rest):
            if rest[i] == "--seed" and i + 1 < len(rest):
                start_seed = int(rest[i + 1])
                i += 2
            elif rest[i] == "--opt" and i + 1 < len(rest):
                val = rest[i + 1]
                opts = ("dev", "speed") if val == "both" else (val,)
                i += 2
            elif rest[i] == "--keep":
                keep = True
                i += 1
            else:
                print(f"unknown fuzz option: {rest[i]}", file=sys.stderr)
                return 2
        return cmd_fuzz(roc, count=count, start_seed=start_seed, opts=opts, keep=keep)

    print(f"unknown command: {cmd}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
