"""White-box `ROC_OBSERVE` auditor for `src/lir/box_reuse.zig`.

Consumes `ROC_OBSERVE=lir.checkpoint,lir.final` streams decoded via
`../../transport/structural.py` and independently checks every soundness
precondition of `box_reuse` and final ARC-inserted pointer sequences:

  B1-BOX-READS:    For every `box_unbox -> box_prepare_update` rewrite, verify on
                   the pre-`box_reuse` LIR that `reads(boxed) == 1`,
                   `reads(result_box) == 1`, and `boxed != result_box`.
                   (Catches roc-lang/roc#13516 directly in white-box IR!)
  B1-BOX-LAYOUT:   For every `box_prepare_update` rewrite, verify on pre-`box_reuse`
                   LIR that `layout(boxed) == layout(result_box) == proc.ret_layout`,
                   tag is `.box`, payload does not violate `payloadNeedsOwnedUnbox`,
                   and unbox target / stored payload layouts equal `payload_layout`.
  B1-PACK-PRECOND: For every `assign_packed_erased_fn` whose `reuse` was set by
                   `box_reuse.rewritePackedErasedAt`, verify `reads(old_target) == 0`,
                   every local along the return alias chain has `reads == 1`,
                   `new_capture != old_target`, `old_target != new_target`,
                   layouts match `.erased_callable`, and capture size/alignment match.
                   Also verifies basic sanity on all other `reuse != none` packs.
  B1-FINAL-PTR:    In `lir.final`, every `box_prepare_update` is properly paired
                   with `ptr_cast` -> `ptr_load` / `ptr_store` before returning the
                   box, never returns an uninitialized box slot, and never double-
                   decrefs the consumed `boxed` local without a prior matching incref.
  B5:              Reports exact counts of observed `box_prepare_update` and
                   `erased_pack_reuse` rewrites across checkpoints and `lir.final`.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import os
import sys
from typing import Any

HERE = os.path.dirname(os.path.abspath(__file__))
TRANSPORT_DIR = os.path.abspath(os.path.join(HERE, "..", "..", "transport"))
if TRANSPORT_DIR not in sys.path:
    sys.path.insert(0, TRANSPORT_DIR)

import structural  # noqa: E402


# ---------------------------------------------------------------------------
# Data structures
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Finding:
    rule: str  # B1-BOX-READS | B1-BOX-LAYOUT | B1-PACK-PRECOND | B1-FINAL-PTR
    severity: str  # "error" | "warn"
    proc_id: int
    proc_name: str
    stmt_id: int
    detail: str
    known_issue: str | None = None  # e.g. "#13516"

    def format_line(self) -> str:
        tag = f" [{self.known_issue}]" if self.known_issue else ""
        return (
            f"FINDING [{self.rule}]{tag} ({self.severity}) "
            f"proc={self.proc_name}(p{self.proc_id}) s{self.stmt_id}: {self.detail}"
        )


@dataclass
class AuditStats:
    executions: int = 0
    box_reuse_checkpoints: int = 0
    final_records: int = 0
    box_prepare_update_rewrites: int = 0
    joined_box_rewrites: int = 0
    box_prepare_update_final: int = 0
    erased_pack_reuse_pass: int = 0
    erased_pack_reuse_total: int = 0
    erased_pack_reuse_final: int = 0
    rewritten_box_procs: list[str] = field(default_factory=list)
    reused_pack_procs: list[str] = field(default_factory=list)

    def merge(self, other: "AuditStats") -> None:
        self.executions += other.executions
        self.box_reuse_checkpoints += other.box_reuse_checkpoints
        self.final_records += other.final_records
        self.box_prepare_update_rewrites += other.box_prepare_update_rewrites
        self.joined_box_rewrites += other.joined_box_rewrites
        self.box_prepare_update_final += other.box_prepare_update_final
        self.erased_pack_reuse_pass += other.erased_pack_reuse_pass
        self.erased_pack_reuse_total += other.erased_pack_reuse_total
        self.erased_pack_reuse_final += other.erased_pack_reuse_final
        for p in other.rewritten_box_procs:
            if p not in self.rewritten_box_procs:
                self.rewritten_box_procs.append(p)
        for p in other.reused_pack_procs:
            if p not in self.reused_pack_procs:
                self.reused_pack_procs.append(p)

    def summary(self) -> str:
        return (
            f"bpu_rewrites={self.box_prepare_update_rewrites}"
            f"(joined={self.joined_box_rewrites}) "
            f"bpu_final={self.box_prepare_update_final} "
            f"ep_reuse_pass={self.erased_pack_reuse_pass} "
            f"ep_reuse_total={self.erased_pack_reuse_total} "
            f"ep_reuse_final={self.erased_pack_reuse_final}"
        )


# ---------------------------------------------------------------------------
# LIR Snapshot helpers
# ---------------------------------------------------------------------------

class SnapshotView:
    """Indexed view over one `ProgramSnapshot` (`lir.checkpoint` or `lir.final`)."""

    def __init__(self, data: dict[str, Any]) -> None:
        self.label: str = str(data.get("label", ""))
        self.layouts: dict[int, dict[str, Any]] = {e["id"]: e for e in data["layouts"]}
        self.locals: dict[int, dict[str, Any]] = {e["id"]: e["local"] for e in data["locals"]}
        self.procs: dict[int, dict[str, Any]] = {p["id"]: p for p in data["procedures"]}
        self.proc_stmts: dict[int, dict[int, structural.Tagged]] = {
            p["id"]: {se["id"]: se["stmt"] for se in p["stmts"]}
            for p in data["procedures"]
        }
        self._size_align_cache: dict[int, tuple[int, int]] = {}

    def proc_name(self, proc_id: int) -> str:
        p = self.procs.get(proc_id)
        if not p:
            return f"proc_{proc_id}"
        name = p.get("debug_name")
        return str(name) if name else f"proc_{proc_id}"

    def local_layout_idx(self, local_id: int) -> int | None:
        loc = self.locals.get(local_id)
        return loc["layout_idx"] if loc is not None else None

    def layout(self, layout_idx: int | None) -> dict[str, Any] | None:
        if layout_idx is None:
            return None
        return self.layouts.get(layout_idx)

    def payload_needs_owned_unbox(self, payload_layout_idx: int) -> bool:
        """Exact mirror of `box_reuse.zig:payloadNeedsOwnedUnbox`."""
        lay = self.layouts.get(payload_layout_idx)
        if lay is None:
            return False
        if not lay.get("contains_refcounted", False):
            return False
        return lay["tag"] in ("list", "struct_", "tag_union", "closure", "erased_callable")

    def layout_size_align(self, layout_idx: int | None, word_bytes: int = 8) -> tuple[int, int]:
        """Compute `(size, align)` for a layout (default 64-bit native target)."""
        if layout_idx is None:
            return (0, 1)
        if layout_idx in self._size_align_cache:
            return self._size_align_cache[layout_idx]
        lay = self.layouts.get(layout_idx)
        if lay is None:
            return (0, 1)
        # Guard cycles via placeholder
        self._size_align_cache[layout_idx] = (0, 1)
        tag = lay["tag"]
        det = lay["detail"]
        if tag in ("zst", "box_of_zst", "list_of_zst", "hole"):
            res = (0, 1)
        elif tag in ("box", "ptr", "erased_callable"):
            res = (word_bytes, word_bytes)
        elif tag == "list":
            res = (3 * word_bytes, word_bytes)
        elif tag == "dynamic":
            res = (2 * word_bytes, word_bytes)
        elif tag == "scalar":
            if det.tag == "str":
                res = (3 * word_bytes, word_bytes)
            elif det.tag == "opaque_ptr":
                res = (word_bytes, word_bytes)
            elif det.tag == "vector":
                res = (16, 16)
            elif det.tag == "int":
                bits = int(det.value[1:])
                sz = bits // 8
                res = (sz, sz)
            elif det.tag == "frac":
                if det.value == "f32":
                    res = (4, 4)
                elif det.value == "f64":
                    res = (8, 8)
                else:  # dec
                    res = (16, 16)
            else:
                res = (word_bytes, word_bytes)
        elif tag == "closure":
            cap_idx = det.value
            res = self.layout_size_align(cap_idx, word_bytes)
        elif tag == "struct_":
            fields = det.value  # list of {'index': u32, 'layout': idx}
            # Roc lays out struct fields sorted by descending alignment, then index.
            sized = []
            for f in fields:
                fsz, fal = self.layout_size_align(f["layout"], word_bytes)
                sized.append((fsz, fal, f["index"]))
            sized.sort(key=lambda item: (-item[1], item[2]))
            offset = 0
            max_align = 1
            for fsz, fal, _ in sized:
                if fsz == 0:
                    continue
                if fal > max_align:
                    max_align = fal
                offset = _align_up(offset, fal) + fsz
            res = (_align_up(offset, max_align), max_align)
        elif tag == "tag_union":
            disc_sz = int(det.value["discriminant_size"])
            max_sz = 0
            max_al = max(1, disc_sz)
            for v_idx in det.value["variants"]:
                vsz, val = self.layout_size_align(v_idx, word_bytes)
                if vsz > max_sz:
                    max_sz = vsz
                if val > max_al:
                    max_al = val
            total = _align_up(max_sz, max(1, disc_sz)) + disc_sz
            res = (_align_up(total, max_al), max_al)
        else:
            res = (word_bytes, word_bytes)
        self._size_align_cache[layout_idx] = res
        return res


def _align_up(n: int, align: int) -> int:
    if align <= 1:
        return n
    rem = n % align
    return n if rem == 0 else n + (align - rem)


# ---------------------------------------------------------------------------
# Exact CFG traversal and reachable operand read counts (mirrors body_clone.zig)
# ---------------------------------------------------------------------------

def stmt_successors(st: structural.Tagged) -> list[int]:
    tag = st.tag
    v = st.value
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
        "dyn",
        "debug",
        "expect",
        "expect_err",
        "incref",
        "decref",
        "decref_if_initialized",
        "free",
    ):
        return [v["next"]]
    if tag == "join":
        return [v["body"], v["remainder"]]
    if tag == "switch_stmt":
        out = [b["body"] for b in v["branches"]]
        if v.get("default_branch") is not None:
            out.append(v["default_branch"])
        if v.get("continuation") is not None:
            out.append(v["continuation"])
        return out
    if tag == "switch_initialized_payload":
        return [v["initialized_branch"], v["uninitialized_branch"]]
    if tag in ("str_match", "str_match_set"):
        out = [b["body"] for b in v["branches"]]
        out.append(v["default_branch"])
        return out
    # ret, jump, crash, runtime_error, comptime_exhaustiveness_failed
    return []


def _dyn_index_local(idx_val: Any) -> list[int]:
    if isinstance(idx_val, structural.Tagged) and idx_val.tag == "local":
        return [idx_val.value]
    return []


def dyn_op_reads(dyn_data: structural.Tagged) -> list[int]:
    """Exact mirror of `src/lir/dyn_ops.zig:Operands.of`."""
    t = dyn_data.tag
    v = dyn_data.value
    if t == "frame_alloc":
        return []
    if t == "table_entry":
        return [v["table"]]
    if t == "copy":
        return [v["src"], v["desc"]]
    if t == "field_addr":
        return [v["base"], v["desc"]] + _dyn_index_local(v["field_index"])
    if t == "list_item_addr":
        return [v["list"], v["elem_desc"], v["index"]]
    if t == "box_payload_addr":
        return [v["box"], v["desc"]]
    if t == "tag_discriminant":
        return [v["base"], v["desc"]]
    if t == "tag_payload_addr":
        return [v["base"], v["desc"]]
    if t == "record":
        return [v["desc"]] + list(v["fields"])
    if t == "slot_alloc":
        return [v["desc"]]
    if t == "slot_store":
        return [v["slot"], v["value"], v["desc"]]
    if t == "record_update":
        return [v["base"], v["base_desc"], v["desc"], v["plan"]] + list(v["values"])
    if t == "tag":
        return [v["desc"]] + _dyn_index_local(v["discriminant"]) + list(v["payloads"])
    if t == "list":
        return [v["elem_desc"]] + list(v["elems"])
    if t == "box":
        return [v["desc"], v["payload"]]
    if t == "eq":
        return [v["lhs"], v["rhs"], v["desc"]]
    if t == "hash":
        return [v["hasher"], v["value"], v["desc"]]
    if t == "inspect":
        return [v["value"], v["desc"], v["names"]]
    if t == "call_erased":
        out = [v["closure"]]
        if v.get("args") is not None:
            out.append(v["args"])
        if v.get("reuse_source") is not None:
            out.append(v["reuse_source"])
        return out
    if t == "closure":
        out = [v["capture"]]
        if v.get("reuse") is not None:
            out.append(v["reuse"])
        if v.get("frame") is not None:
            out.append(v["frame"])
        return out
    if t == "view":
        out = [v["address"]]
        if v.get("owner") is not None:
            out.append(v["owner"])
        return out
    if t == "adapt":
        return [v["src"], v["plan"]]
    return []


def stmt_reads(st: structural.Tagged) -> list[int]:
    """Exact mirror of `body_clone.zig:forEachStmtRead`."""
    tag = st.tag
    v = st.value
    if tag == "assign_ref":
        return [v["op"]["source"]]
    if tag == "assign_call":
        return list(v["args"])
    if tag == "assign_call_erased":
        d = v["data"]
        out = [d["closure"]] + list(d["args"])
        if d.get("reuse_source") is not None:
            out.append(d["reuse_source"])
        return out
    if tag == "assign_packed_erased_fn":
        d = v["data"]
        out: list[int] = []
        if d.get("capture") is not None:
            out.append(d["capture"])
        if d.get("reuse") is not None:
            out.append(d["reuse"])
        return out
    if tag == "assign_low_level":
        return list(v["args"])
    if tag == "assign_list":
        return list(v["elems"])
    if tag == "assign_struct":
        return list(v["fields"])
    if tag == "assign_tag":
        return [v["payload"]] if v.get("payload") is not None else []
    if tag == "dyn":
        return dyn_op_reads(v["data"])
    if tag == "store_struct":
        return [v["dest"]] + list(v["fields"])
    if tag == "store_tag":
        out = [v["dest"]]
        if v.get("payload") is not None:
            out.append(v["payload"])
        return out
    if tag in ("set_local", "ret", "incref", "decref", "free"):
        return [v["value"]]
    if tag in ("debug", "expect_err"):
        return [v["message"]]
    if tag == "expect":
        return [v["condition"]]
    if tag == "switch_stmt":
        return [v["cond"]]
    if tag == "switch_initialized_payload":
        return [v["cond"], v["payload"]]
    if tag in ("str_match", "str_match_set"):
        return [v["source"]]
    if tag == "crash":
        msg = v.get("msg")
        if isinstance(msg, structural.Tagged) and msg.tag == "local":
            return [msg.value]
        return []
    if tag == "decref_if_initialized":
        return [v["cond"], v["value"]]
    return []


def reachable_stmt_ids(body: int | None, stmts: dict[int, structural.Tagged]) -> set[int]:
    if body is None or body not in stmts:
        return set()
    visited: set[int] = set()
    work = [body]
    while work:
        sid = work.pop()
        if sid in visited or sid not in stmts:
            continue
        visited.add(sid)
        for nxt in stmt_successors(stmts[sid]):
            if nxt not in visited and nxt in stmts:
                work.append(nxt)
    return visited


def count_reachable_reads(proc: dict[str, Any], stmts: dict[int, structural.Tagged]) -> dict[int, int]:
    body = proc["spec"].get("body")
    counts: dict[int, int] = {}
    for sid in reachable_stmt_ids(body, stmts):
        for loc in stmt_reads(stmts[sid]):
            counts[loc] = counts.get(loc, 0) + 1
    return counts


def forward_local_alias_chain(
    stmts: dict[int, structural.Tagged],
    locals_map: dict[int, dict[str, Any]],
    start_local: int,
    first_stmt: int,
) -> tuple[int, int, list[int]]:
    """Follow `assign_ref .local` chain matching `body_clone.forwardLocalAliasChainInto`."""
    value = start_local
    current = first_stmt
    chain = [start_local]
    visited: set[int] = set()
    while current in stmts and current not in visited:
        visited.add(current)
        st = stmts[current]
        if st.tag != "assign_ref":
            break
        v = st.value
        if v["op"]["kind"] != "local":
            break
        if v["op"]["source"] != value:
            break
        t_lay = locals_map.get(v["target"], {}).get("layout_idx")
        v_lay = locals_map.get(value, {}).get("layout_idx")
        if t_lay != v_lay:
            break
        value = v["target"]
        chain.append(value)
        current = v["next"]
    return value, current, chain


# ---------------------------------------------------------------------------
# White-box checks: B1-BOX-READS, B1-BOX-LAYOUT, B1-PACK-PRECOND, B1-FINAL-PTR
# ---------------------------------------------------------------------------

def _audit_box_reuse_pair(
    pre: SnapshotView,
    post: SnapshotView,
    findings: list[Finding],
    stats: AuditStats,
) -> None:
    """Compare pre-`box_reuse` vs `after_box_reuse` for every procedure."""
    for proc_id, post_proc in post.procs.items():
        pre_proc = pre.procs.get(proc_id)
        if pre_proc is None:
            continue
        post_stmts = post.proc_stmts[proc_id]
        pre_stmts = pre.proc_stmts[proc_id]
        post_body = post_proc["spec"].get("body")
        if post_body is None:
            continue
        post_reach = reachable_stmt_ids(post_body, post_stmts)

        pre_reads: dict[int, int] | None = None
        pname = post.proc_name(proc_id)

        # 1. Check every `box_prepare_update` newly introduced at `sid`
        for sid in post_reach:
            st = post_stmts[sid]
            if st.tag == "assign_low_level" and st.value["op"] == "box_prepare_update":
                pre_st = pre_stmts.get(sid)
                was_already_bpu = (
                    pre_st is not None
                    and pre_st.tag == "assign_low_level"
                    and pre_st.value["op"] == "box_prepare_update"
                )
                if was_already_bpu:
                    continue

                stats.box_prepare_update_rewrites += 1
                if pname not in stats.rewritten_box_procs:
                    stats.rewritten_box_procs.append(pname)

                if pre_reads is None:
                    pre_reads = count_reachable_reads(pre_proc, pre_stmts)

                result_box = st.value["target"]
                args = st.value["args"]
                boxed = args[0] if args else -1

                # Locate the pre-rewrite `box_unbox` and `box_box`
                if pre_st is None or pre_st.tag != "assign_low_level" or pre_st.value["op"] != "box_unbox":
                    findings.append(Finding(
                        rule="B1-BOX-LAYOUT",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"box_prepare_update replaced non-box_unbox stmt {pre_st}",
                    ))
                    continue

                unbox_target = pre_st.value["target"]
                pre_boxed = pre_st.value["args"][0] if pre_st.value["args"] else -1

                # Find matching `box_box` defining `result_box` in `pre`
                pre_box_sid: int | None = None
                pre_box_payload: int | None = None
                for psid, pst in pre_stmts.items():
                    if (
                        pst.tag == "assign_low_level"
                        and pst.value["op"] == "box_box"
                        and pst.value["target"] == result_box
                    ):
                        pre_box_sid = psid
                        bargs = pst.value["args"]
                        pre_box_payload = bargs[0] if bargs else None
                        break

                # Detect whether the pre-rewrite shape routed through a `join`
                had_join = False
                for psid in reachable_stmt_ids(pre_proc["spec"].get("body"), pre_stmts):
                    if pre_stmts[psid].tag == "join":
                        # Check if this join's body reaches pre_box_sid
                        j_body = pre_stmts[psid].value["body"]
                        if pre_box_sid is not None and pre_box_sid in reachable_stmt_ids(j_body, pre_stmts):
                            had_join = True
                            break
                if had_join:
                    stats.joined_box_rewrites += 1

                # B1-BOX-READS: reads(boxed) == 1, reads(result_box) == 1, boxed != result_box
                boxed_reads = pre_reads.get(boxed, 0)
                res_reads = pre_reads.get(result_box, 0)
                if boxed == result_box:
                    findings.append(Finding(
                        rule="B1-BOX-READS",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"boxed == result_box (l{boxed})",
                    ))
                if boxed_reads != 1:
                    known = "#13516" if had_join else None
                    note = " (joined-box missing read-count check; #13516)" if had_join else ""
                    findings.append(Finding(
                        rule="B1-BOX-READS",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=(
                            f"pre-rewrite reads(boxed=l{boxed})={boxed_reads} != 1 "
                            f"(pre_boxed=l{pre_boxed}, result_box=l{result_box}){note}"
                        ),
                        known_issue=known,
                    ))
                if res_reads != 1:
                    known = "#13516" if had_join else None
                    note = " (joined-box missing read-count check; #13516)" if had_join else ""
                    findings.append(Finding(
                        rule="B1-BOX-READS",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=(
                            f"pre-rewrite reads(result_box=l{result_box})={res_reads} != 1{note}"
                        ),
                        known_issue=known,
                    ))

                # B1-BOX-LAYOUT: layout(boxed) == layout(result_box) == proc.ret_layout,
                # tag == .box, !payloadNeedsOwnedUnbox, payload layouts match.
                boxed_lay_idx = pre.local_layout_idx(boxed)
                res_lay_idx = pre.local_layout_idx(result_box)
                ret_lay_idx = pre_proc["spec"]["ret_layout"]
                if not (boxed_lay_idx == res_lay_idx == ret_lay_idx):
                    findings.append(Finding(
                        rule="B1-BOX-LAYOUT",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=(
                            f"layout mismatch: boxed={boxed_lay_idx} "
                            f"result_box={res_lay_idx} ret={ret_lay_idx}"
                        ),
                    ))
                boxed_lay = pre.layout(boxed_lay_idx)
                if boxed_lay is None or boxed_lay["tag"] != "box":
                    findings.append(Finding(
                        rule="B1-BOX-LAYOUT",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"boxed layout {boxed_lay_idx} is not .box: {boxed_lay}",
                    ))
                else:
                    payload_lay_idx = boxed_lay["detail"].value
                    if pre.payload_needs_owned_unbox(payload_lay_idx):
                        findings.append(Finding(
                            rule="B1-BOX-LAYOUT",
                            severity="error",
                            proc_id=proc_id,
                            proc_name=pname,
                            stmt_id=sid,
                            detail=(
                                f"payload layout {payload_lay_idx} ({pre.layout(payload_lay_idx)}) "
                                f"violates payloadNeedsOwnedUnbox"
                            ),
                        ))
                    unbox_lay_idx = pre.local_layout_idx(unbox_target)
                    if unbox_lay_idx != payload_lay_idx:
                        findings.append(Finding(
                            rule="B1-BOX-LAYOUT",
                            severity="error",
                            proc_id=proc_id,
                            proc_name=pname,
                            stmt_id=sid,
                            detail=f"unbox target layout {unbox_lay_idx} != payload {payload_lay_idx}",
                        ))
                    if pre_box_payload is not None:
                        bp_lay = pre.local_layout_idx(pre_box_payload)
                        if bp_lay != payload_lay_idx:
                            findings.append(Finding(
                                rule="B1-BOX-LAYOUT",
                                severity="error",
                                proc_id=proc_id,
                                proc_name=pname,
                                stmt_id=sid,
                                detail=f"box_box payload layout {bp_lay} != payload {payload_lay_idx}",
                            ))

            # 2. Check every `assign_packed_erased_fn` with `reuse != None`
            elif st.tag == "assign_packed_erased_fn":
                post_data = st.value["data"]
                reuse_loc = post_data.get("reuse")
                if reuse_loc is None:
                    continue

                stats.erased_pack_reuse_total += 1
                if pname not in stats.reused_pack_procs:
                    stats.reused_pack_procs.append(pname)

                new_target = st.value["target"]
                new_cap = post_data.get("capture")

                # Always-true sanity on any erased pack reuse (pass or lowerer):
                if reuse_loc == new_target:
                    findings.append(Finding(
                        rule="B1-PACK-PRECOND",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"assign_packed_erased_fn reuse == target (l{new_target})",
                    ))
                if new_cap is not None and new_cap == reuse_loc:
                    findings.append(Finding(
                        rule="B1-PACK-PRECOND",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"assign_packed_erased_fn capture == reuse (l{reuse_loc})",
                    ))
                t_lay = post.layout(post.local_layout_idx(new_target))
                r_lay = post.layout(post.local_layout_idx(reuse_loc))
                if t_lay is None or t_lay["tag"] != "erased_callable":
                    findings.append(Finding(
                        rule="B1-PACK-PRECOND",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"new_target layout is not erased_callable: {t_lay}",
                    ))
                if r_lay is None or r_lay["tag"] != "erased_callable":
                    findings.append(Finding(
                        rule="B1-PACK-PRECOND",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"reuse layout is not erased_callable: {r_lay}",
                    ))

                # Check if `box_reuse.rewritePackedErasedAt` set `reuse` during this pass:
                pre_st = pre_stmts.get(sid)
                newly_set = (
                    pre_st is not None
                    and pre_st.tag == "assign_packed_erased_fn"
                    and pre_st.value["data"].get("reuse") is None
                )
                if not newly_set:
                    continue

                stats.erased_pack_reuse_pass += 1
                if pre_reads is None:
                    pre_reads = count_reachable_reads(pre_proc, pre_stmts)

                # Precondition 1: reads(old_target) == 0 on pre-rewrite LIR
                old_reads = pre_reads.get(reuse_loc, 0)
                if old_reads != 0:
                    findings.append(Finding(
                        rule="B1-PACK-PRECOND",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"rewritePackedErasedAt set reuse=l{reuse_loc} but pre reads={old_reads} != 0",
                    ))

                # Precondition 2: return chain locals all have reads == 1 and end in `ret`
                ret_val, ret_sid, chain = forward_local_alias_chain(
                    pre_stmts, pre.locals, new_target, pre_st.value["next"]
                )
                ret_st = pre_stmts.get(ret_sid)
                if ret_st is None or ret_st.tag != "ret" or ret_st.value["value"] != ret_val:
                    findings.append(Finding(
                        rule="B1-PACK-PRECOND",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"rewritePackedErasedAt new_target l{new_target} does not reach ret (stopped at s{ret_sid})",
                    ))
                for cloc in chain:
                    if pre_reads.get(cloc, 0) != 1:
                        findings.append(Finding(
                            rule="B1-PACK-PRECOND",
                            severity="error",
                            proc_id=proc_id,
                            proc_name=pname,
                            stmt_id=sid,
                            detail=f"rewritePackedErasedAt return-chain local l{cloc} has pre reads={pre_reads.get(cloc, 0)} != 1",
                        ))

                # Precondition 3: find defining old `assign_packed_erased_fn` and check capture size/align
                old_cap_lay: int | None = None
                found_old = False
                for pst in pre_stmts.values():
                    if pst.tag == "assign_packed_erased_fn" and pst.value["target"] == reuse_loc:
                        old_cap_lay = pst.value["data"].get("capture_layout")
                        found_old = True
                        break
                new_cap_lay = pre_st.value["data"].get("capture_layout")
                if not found_old:
                    findings.append(Finding(
                        rule="B1-PACK-PRECOND",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"rewritePackedErasedAt reuse=l{reuse_loc} has no defining assign_packed_erased_fn",
                    ))
                else:
                    if (old_cap_lay is None) != (new_cap_lay is None):
                        findings.append(Finding(
                            rule="B1-PACK-PRECOND",
                            severity="error",
                            proc_id=proc_id,
                            proc_name=pname,
                            stmt_id=sid,
                            detail=f"capture presence mismatch: old={old_cap_lay} new={new_cap_lay}",
                        ))
                    elif old_cap_lay is not None and new_cap_lay is not None:
                        old_sa = pre.layout_size_align(old_cap_lay)
                        new_sa = pre.layout_size_align(new_cap_lay)
                        if old_sa != new_sa:
                            findings.append(Finding(
                                rule="B1-PACK-PRECOND",
                                severity="error",
                                proc_id=proc_id,
                                proc_name=pname,
                                stmt_id=sid,
                                detail=f"capture size/align mismatch: old={old_sa} new={new_sa}",
                            ))


def _callee_writes_ptr_param(
    final: SnapshotView,
    proc_id: int,
    param_idx: int,
    visited_procs: frozenset[tuple[int, int]] = frozenset(),
) -> bool:
    """Verify a return-slot callee actually writes to its `param_idx` pointer parameter."""
    key = (proc_id, param_idx)
    if key in visited_procs:
        return True
    proc = final.procs.get(proc_id)
    if proc is None:
        return False
    args = proc["spec"].get("args", [])
    if param_idx >= len(args):
        return False
    body = proc["spec"].get("body")
    if body is None:
        return False
    stmts = final.proc_stmts[proc_id]
    reach = reachable_stmt_ids(body, stmts)
    ptrs: set[int] = {args[param_idx]}
    # Propagate local aliases of the dest pointer
    changed = True
    while changed:
        changed = False
        for sid in reach:
            st = stmts[sid]
            if st.tag == "assign_ref" and st.value["op"]["kind"] == "local":
                if st.value["op"]["source"] in ptrs and st.value["target"] not in ptrs:
                    ptrs.add(st.value["target"])
                    changed = True
    for sid in reach:
        st = stmts[sid]
        if st.tag == "assign_low_level" and st.value["op"] == "ptr_store":
            if st.value["args"] and st.value["args"][0] in ptrs:
                return True
        elif st.tag in ("store_struct", "store_tag"):
            if st.value["dest"] in ptrs:
                return True
        elif st.tag == "assign_call":
            cargs = st.value["args"]
            for idx, arg_loc in enumerate(cargs):
                if arg_loc in ptrs:
                    if _callee_writes_ptr_param(final, st.value["proc"], idx, visited_procs | {key}):
                        return True
    return False


def _audit_final_snapshot(
    final: SnapshotView,
    findings: list[Finding],
    stats: AuditStats,
) -> None:
    """B1-FINAL-PTR & B5 accounting over `lir.final` (post-ARC)."""
    for proc_id, proc in final.procs.items():
        body = proc["spec"].get("body")
        if body is None:
            continue
        stmts = final.proc_stmts[proc_id]
        reach = reachable_stmt_ids(body, stmts)
        pname = final.proc_name(proc_id)

        # Build join map for CFG path walking
        joins: dict[int, int] = {}
        for sid in reach:
            st = stmts[sid]
            if st.tag == "join":
                joins[st.value["id"]] = st.value["body"]

        for sid in reach:
            st = stmts[sid]
            if st.tag == "assign_packed_erased_fn" and st.value["data"].get("reuse") is not None:
                stats.erased_pack_reuse_final += 1
                reuse_loc = st.value["data"]["reuse"]
                new_target = st.value["target"]
                new_cap = st.value["data"].get("capture")
                if reuse_loc == new_target or (new_cap is not None and new_cap == reuse_loc):
                    findings.append(Finding(
                        rule="B1-PACK-PRECOND",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"final assign_packed_erased_fn has invalid reuse=l{reuse_loc} target=l{new_target} cap={new_cap}",
                    ))

            if st.tag == "assign_low_level" and st.value["op"] == "box_prepare_update":
                stats.box_prepare_update_final += 1
                result_box = st.value["target"]
                boxed = st.value["args"][0] if st.value["args"] else -1

                # Walk CFG forward from `st.value["next"]` tracking:
                # - whether `ptr = ptr_cast(result_box)` was seen
                # - whether `ptr_load(ptr)` was seen
                # - whether `ptr_store(ptr, _)` was seen before `ret`
                # - whether `boxed` was decref'd/free'd after `box_prepare_update`
                #   (note: `box_prepare_update` consumes `boxed`, so a subsequent
                #    `decref(boxed)` without an intervening `incref(boxed)` on the
                #    same local would be a double-free!)
                # Check if `boxed` was incref'd before `sid` anywhere in the proc
                boxed_had_pre_incref = any(
                    stmts[psid].tag == "incref" and stmts[psid].value["value"] == boxed
                    for psid in reach
                )

                # Bounded DFS over paths starting after `box_prepare_update`
                # State: (cur_sid, ptr_locals, saw_load, saw_store, boxed_extra_rc)
                saw_cast_any = False
                saw_load_any = False
                saw_store_any = False
                uninit_ret_found = False
                double_free_found = False

                stack: list[tuple[int, frozenset[int], bool, bool, int, frozenset[int]]] = [
                    (st.value["next"], frozenset(), False, False, 1 if boxed_had_pre_incref else 0, frozenset())
                ]
                steps = 0
                MAX_STEPS = 4000
                while stack and steps < MAX_STEPS:
                    steps += 1
                    cur, ptrs, saw_load, saw_store, extra_rc, seen_here = stack.pop()
                    if cur not in stmts:
                        continue
                    # Prevent infinite loops on cyclic joins
                    if cur in seen_here:
                        continue
                    next_seen = seen_here | {cur}
                    cst = stmts[cur]
                    ctag = cst.tag
                    cv = cst.value

                    if ctag == "assign_low_level":
                        op = cv["op"]
                        cargs = cv["args"]
                        if op == "ptr_cast" and cargs and cargs[0] == result_box:
                            ptrs = ptrs | {cv["target"]}
                            saw_cast_any = True
                        elif op == "ptr_load" and cargs and cargs[0] in ptrs:
                            saw_load = True
                            saw_load_any = True
                        elif op == "ptr_store" and cargs and cargs[0] in ptrs:
                            saw_store = True
                            saw_store_any = True
                        stack.append((cv["next"], ptrs, saw_load, saw_store, extra_rc, next_seen))
                    elif ctag in ("store_struct", "store_tag"):
                        if cv["dest"] in ptrs:
                            saw_store = True
                            saw_store_any = True
                        stack.append((cv["next"], ptrs, saw_load, saw_store, extra_rc, next_seen))
                    elif ctag == "assign_call":
                        cargs = cv["args"]
                        for arg_idx, arg_loc in enumerate(cargs):
                            if arg_loc in ptrs and _callee_writes_ptr_param(final, cv["proc"], arg_idx):
                                saw_store = True
                                saw_store_any = True
                                break
                        stack.append((cv["next"], ptrs, saw_load, saw_store, extra_rc, next_seen))
                    elif ctag == "assign_ref":
                        if cv["op"]["kind"] == "local" and cv["op"]["source"] in ptrs:
                            ptrs = ptrs | {cv["target"]}
                        stack.append((cv["next"], ptrs, saw_load, saw_store, extra_rc, next_seen))
                    elif ctag == "incref":
                        if cv["value"] == boxed:
                            extra_rc += 1
                        stack.append((cv["next"], ptrs, saw_load, saw_store, extra_rc, next_seen))
                    elif ctag in ("decref", "free"):
                        if cv["value"] == boxed:
                            if extra_rc <= 0 and not double_free_found:
                                double_free_found = True
                                findings.append(Finding(
                                    rule="B1-FINAL-PTR",
                                    severity="error",
                                    proc_id=proc_id,
                                    proc_name=pname,
                                    stmt_id=cur,
                                    detail=(
                                        f"{ctag}(l{boxed}) after box_prepare_update(l{boxed}) at s{sid} "
                                        f"without balancing incref"
                                    ),
                                ))
                            extra_rc -= 1
                        stack.append((cv["next"], ptrs, saw_load, saw_store, extra_rc, next_seen))
                    elif ctag == "ret":
                        if not saw_store and not uninit_ret_found:
                            uninit_ret_found = True
                            findings.append(Finding(
                                rule="B1-FINAL-PTR",
                                severity="error",
                                proc_id=proc_id,
                                proc_name=pname,
                                stmt_id=cur,
                                detail=(
                                    f"ret at s{cur} reachable from box_prepare_update at s{sid} "
                                    f"without ptr_store to box payload"
                                ),
                            ))
                    elif ctag == "jump":
                        jbody = joins.get(cv["target"])
                        if jbody is not None:
                            stack.append((jbody, ptrs, saw_load, saw_store, extra_rc, next_seen))
                    elif ctag == "join":
                        # Control flows into remainder (body is reached via jump)
                        stack.append((cv["remainder"], ptrs, saw_load, saw_store, extra_rc, next_seen))
                    else:
                        for nxt in stmt_successors(cst):
                            stack.append((nxt, ptrs, saw_load, saw_store, extra_rc, next_seen))

                if not saw_cast_any:
                    findings.append(Finding(
                        rule="B1-FINAL-PTR",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"box_prepare_update(l{boxed}) -> l{result_box} has no paired ptr_cast(l{result_box})",
                    ))
                if not saw_load_any:
                    findings.append(Finding(
                        rule="B1-FINAL-PTR",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"box_prepare_update(l{boxed}) -> l{result_box} has no paired ptr_load",
                    ))
                if not saw_store_any:
                    findings.append(Finding(
                        rule="B1-FINAL-PTR",
                        severity="error",
                        proc_id=proc_id,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=f"box_prepare_update(l{boxed}) -> l{result_box} has no paired ptr_store",
                    ))


# ---------------------------------------------------------------------------
# Stream-level entry point
# ---------------------------------------------------------------------------

def audit_stream(stream: structural.ObservationStream) -> tuple[list[Finding], AuditStats]:
    """Audit all pipeline executions in a decoded `ObservationStream`."""
    findings: list[Finding] = []
    stats = AuditStats()

    # Segment records into pipeline executions (each starts at `lowered` or new `run`).
    executions: list[list[structural.Observation]] = []
    cur: list[structural.Observation] = []
    for rec in stream.records:
        if rec.point not in ("lir.checkpoint", "lir.final"):
            continue
        lbl = rec.data.get("label") if isinstance(rec.data, dict) else ""
        if rec.point == "lir.checkpoint" and lbl == "lowered" and cur:
            executions.append(cur)
            cur = []
        cur.append(rec)
        if rec.point == "lir.final":
            executions.append(cur)
            cur = []
    if cur:
        executions.append(cur)

    for exe in executions:
        stats.executions += 1
        # Find `after_box_reuse` and its immediately preceding checkpoint
        for idx, rec in enumerate(exe):
            if rec.point == "lir.checkpoint" and rec.data.get("label") == "after_box_reuse":
                stats.box_reuse_checkpoints += 1
                if idx > 0 and exe[idx - 1].point == "lir.checkpoint":
                    pre_view = SnapshotView(exe[idx - 1].data)
                    post_view = SnapshotView(rec.data)
                    _audit_box_reuse_pair(pre_view, post_view, findings, stats)
            elif rec.point == "lir.final":
                stats.final_records += 1
                final_view = SnapshotView(rec.data)
                _audit_final_snapshot(final_view, findings, stats)

    return findings, stats


def audit_obs_file(obs_path: str) -> tuple[list[Finding], AuditStats]:
    stream = structural.load_stream(obs_path)
    return audit_stream(stream)


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="White-box ROC_OBSERVE auditor for src/lir/box_reuse.zig")
    ap.add_argument("files", nargs="+", help=".obs files captured with ROC_OBSERVE=lir.checkpoint,lir.final")
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args(argv[1:])

    rc = 0
    for path in args.files:
        findings, stats = audit_obs_file(path)
        errs = [f for f in findings if f.severity == "error"]
        status = "OK" if not errs else "FAIL"
        print(f"{status} {path}: {stats.summary()} findings={len(findings)} (errors={len(errs)})")
        if args.verbose or errs:
            for f in findings:
                print("  " + f.format_line())
        if errs:
            rc = 1
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv))
