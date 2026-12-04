"""Independent white-box ARC & .boxy ownership verifier and symbolic heap machine.

Consumes `ROC_OBSERVE="lir.final@..."` streams decoded by `transport/structural.py`
and checks both concrete and `.boxy` dynamic LIR (`--specialize=no`) against two
independent judgments:

1. Abstract Ownership & Structural Certifier (`verify_program`):
   - ABI & erased-callable contracts (`B-ABI-*`)
   - Dynamic descriptor, storage, and `frame_alloc` discipline (`B-Dyn-*`)
   - Frame-callable non-escape & RC-elision invariants (`B-FrameFn-*`)
   - Erased-callable transparent reuse-source provenance (`B-Erased-*`)
   - Recursion-box take stamps & `residual_shell_absent_fields` (`B-Take-*`, `B-Shell-*`)
   - Path-sensitive abstract ownership, liveness, dismantling, conditional
     initialization, outcome restitution, and join-fixpoint balance (`B-Own-*`,
     `B-Cond-*`, `B-Outcome-*`, `B-Join-*`)

2. Symbolic Refcounted Heap Machine (`simulate_roots`):
   - Runs parameterless root procedures on a symbolic refcounted heap covering
     concrete values, `.boxy` dynamic records/tags/lists/boxes/closures/views/
     updates/adapts, erased-callable dispatch, per-statement `RcEffect` rows,
     field takes, residual shells, and in-place reuse checks (`B-Heap-*`).
"""

from __future__ import annotations

from dataclasses import dataclass, field
import os
import sys
from typing import Any

_HERE = os.path.dirname(os.path.abspath(__file__))
_TRANSPORT = os.path.abspath(os.path.join(_HERE, "..", "..", "transport"))
if _TRANSPORT not in sys.path:
    sys.path.insert(0, _TRANSPORT)

import structural  # noqa: E402


# ---------------------------------------------------------------------------
# Diagnostics & Results
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Finding:
    """One ownership, structural, or heap violation."""

    rule: str
    proc_id: int | None
    proc_name: str | None
    stmt_id: int | None
    message: str

    def format(self) -> str:
        loc_parts: list[str] = []
        if self.proc_id is not None:
            pname = f" ({self.proc_name})" if self.proc_name else ""
            loc_parts.append(f"p{self.proc_id}{pname}")
        if self.stmt_id is not None:
            loc_parts.append(f"s{self.stmt_id}")
        loc = " ".join(loc_parts)
        prefix = f"[{self.rule}]"
        return f"{prefix} {loc}: {self.message}" if loc else f"{prefix} {self.message}"


@dataclass
class ProgramStats:
    procs_total: int = 0
    procs_checked: int = 0
    procs_skipped_static_init: int = 0
    procs_external: int = 0
    dyn_stmts: int = 0
    erased_calls: int = 0
    packed_fns: int = 0
    frame_callables: int = 0
    takes: int = 0
    recursion_box_releases: int = 0
    residual_shells: int = 0
    comptime_guard_crashes: int = 0
    heap_roots_run: int = 0
    heap_paths_completed: int = 0
    heap_paths_truncated: int = 0


@dataclass
class CheckResult:
    findings: list[Finding] = field(default_factory=list)
    stats: ProgramStats = field(default_factory=ProgramStats)

    @property
    def ok(self) -> bool:
        return len(self.findings) == 0


# ---------------------------------------------------------------------------
# Decoded LIR Program Wrapper
# ---------------------------------------------------------------------------

DEAD_LENDER_OPS = frozenset({"box_unbox", "erased_capture_load"})
REPRESENTATION_ONLY_ARG0_OPS = frozenset({"list_len", "list_capacity", "list_prefetch"})
UNIQUE_QUERY_OPS = frozenset({"list_owned_unique", "list_slack_unique", "list_map_can_reuse"})
IN_PLACE_UNCHECKED_OPS = frozenset({"list_set_in_place_unsafe", "list_map_write_unsafe"})


class LirProgram:
    """Ergonomic indexed view of one `lir.final` `ProgramSnapshot`."""

    def __init__(self, data: dict[str, Any]):
        self.label: str = data["label"]
        self.root_procs: list[int] = list(data["root_procs"])
        self.exported_procs: list[int] = list(data.get("exported_procs", []))
        self.layouts: dict[int, dict[str, Any]] = {e["id"]: e for e in data["layouts"]}
        self.locals: dict[int, dict[str, Any]] = {e["id"]: e["local"] for e in data["locals"]}
        self.static_data: dict[int, dict[str, Any]] = {e["slot"]: e for e in data.get("static_data", [])}
        self.procs: dict[int, dict[str, Any]] = {}
        self.proc_stmts: dict[int, dict[int, structural.Tagged]] = {}
        for p in data["procedures"]:
            pid = p["id"]
            self.procs[pid] = p
            self.proc_stmts[pid] = {se["id"]: se["stmt"] for se in p["stmts"]}

        self._slot_count_cache: dict[int, int] = {}
        self._rc_slots_cache: dict[int, frozenset[int] | None] = {}

    def proc_name(self, pid: int) -> str | None:
        p = self.procs.get(pid)
        return p["debug_name"] if p else None

    def layout_of(self, local_id: int) -> dict[str, Any]:
        lay_idx = self.locals[local_id]["layout_idx"]
        return self.layouts[lay_idx]

    def layout_idx(self, local_id: int) -> int:
        return self.locals[local_id]["layout_idx"]

    def layout_tag(self, local_id: int) -> str:
        return self.layout_of(local_id)["tag"]

    def is_rc_layout(self, lay_idx: int) -> bool:
        return bool(self.layouts[lay_idx]["contains_refcounted"])

    def is_rc(self, local_id: int) -> bool:
        if local_id not in self.locals:
            return False
        return self.is_rc_layout(self.locals[local_id]["layout_idx"])

    def is_dynamic(self, local_id: int) -> bool:
        return self.layout_tag(local_id) == "dynamic"

    def local_dyn(self, local_id: int) -> dict[str, Any] | None:
        loc = self.locals.get(local_id)
        return loc["dyn"] if loc else None

    def local_product(self, local_id: int) -> dict[str, Any] | None:
        loc = self.locals.get(local_id)
        return loc["product"] if loc else None

    def is_opaque_ptr(self, local_id: int) -> bool:
        lay = self.layout_of(local_id)
        return lay["tag"] == "scalar" and lay["detail"].tag == "opaque_ptr"

    def is_erased_callable(self, local_id: int) -> bool:
        return self.layout_tag(local_id) == "erased_callable"

    def is_list_repr(self, local_id: int) -> bool:
        return self.layout_tag(local_id) in ("list", "list_of_zst")

    def is_inline_product_repr(self, local_id: int) -> bool:
        loc = self.locals[local_id]
        if self.layouts[loc["layout_idx"]]["tag"] == "struct_":
            return True
        return loc["product"] is not None and loc["dyn"] is not None and loc["dyn"]["storage"] != "view"

    def is_inline_aggregate_repr(self, local_id: int) -> bool:
        return self.is_inline_product_repr(local_id) or self.layout_tag(local_id) == "tag_union"

    def is_shell_layout(self, lay_idx: int) -> bool:
        return self.layouts[lay_idx]["tag"] in ("struct_", "tag_union")

    def ownership_slot_count(self, lay_idx: int) -> int:
        if lay_idx in self._slot_count_cache:
            return self._slot_count_cache[lay_idx]
        lay = self.layouts[lay_idx]
        if lay["tag"] != "struct_" or not lay["contains_refcounted"]:
            self._slot_count_cache[lay_idx] = 1
            return 1
        fields = lay["detail"].value
        end = 0
        extra = 0
        for f in fields:
            end = max(end, f["index"] + 1)
            extra += self.ownership_slot_count(f["layout"]) - 1
        res = max(end + extra, 1)
        self._slot_count_cache[lay_idx] = res
        return res

    def struct_slot_base(self, lay_idx: int, field_index: int) -> int:
        lay = self.layouts[lay_idx]
        if lay["tag"] != "struct_":
            return 0
        fields = lay["detail"].value
        slot_base = field_index
        for f in fields:
            if f["index"] < field_index:
                slot_base += self.ownership_slot_count(f["layout"]) - 1
        return slot_base

    def product_slot_base(self, local_id: int, field_index: int) -> int | None:
        prod = self.local_product(local_id)
        if prod is not None:
            slots = prod["slots"]
            if 0 <= field_index < len(prod["layouts"]):
                return slots[field_index]
            return None
        lay_idx = self.layout_idx(local_id)
        if self.layouts[lay_idx]["tag"] == "struct_":
            return self.struct_slot_base(lay_idx, field_index)
        return None

    def product_field_info(self, local_id: int, field_index: int) -> tuple[int, bool] | None:
        """Return `(field_layout_idx, boxable)` for semantic field `field_index`."""
        prod = self.local_product(local_id)
        if prod is not None:
            lays = prod["layouts"]
            if 0 <= field_index < len(lays):
                boxable_list = prod.get("boxable", [])
                boxable = field_index < len(boxable_list) and boxable_list[field_index] != 0
                return lays[field_index], boxable
            return None
        lay = self.layout_of(local_id)
        if lay["tag"] == "struct_":
            for f in lay["detail"].value:
                if f["index"] == field_index:
                    return f["layout"], False
        return None

    def _collect_struct_rc_slots(self, lay_idx: int, base: int, out: set[int]) -> None:
        lay = self.layouts[lay_idx]
        if lay["tag"] != "struct_" or not lay["contains_refcounted"]:
            return
        for f in lay["detail"].value:
            flay = self.layouts[f["layout"]]
            if not flay["contains_refcounted"]:
                continue
            first = base + self.struct_slot_base(lay_idx, f["index"])
            if flay["tag"] == "struct_":
                self._collect_struct_rc_slots(f["layout"], first, out)
            else:
                out.add(first)

    def required_claims_for_layout(self, lay_idx: int) -> frozenset[int] | None:
        if lay_idx in self._rc_slots_cache:
            return self._rc_slots_cache[lay_idx]
        lay = self.layouts[lay_idx]
        tag = lay["tag"]
        res: frozenset[int] | None
        if tag == "struct_":
            slots: set[int] = set()
            self._collect_struct_rc_slots(lay_idx, 0, slots)
            res = frozenset(slots)
        elif tag == "tag_union":
            res = frozenset({0}) if lay["contains_refcounted"] else frozenset()
        else:
            res = None
        self._rc_slots_cache[lay_idx] = res
        return res

    def required_claims_for_local(self, local_id: int) -> frozenset[int] | None:
        prod = self.local_product(local_id)
        if prod is not None:
            slots: set[int] = set()
            lays = prod["layouts"]
            pslots = prod["slots"]
            for i, flay_idx in enumerate(lays):
                flay = self.layouts[flay_idx]
                if not flay["contains_refcounted"]:
                    continue
                first = pslots[i]
                if flay["tag"] == "struct_":
                    self._collect_struct_rc_slots(flay_idx, first, slots)
                else:
                    slots.add(first)
            return frozenset(slots)
        lay_idx = self.layout_idx(local_id)
        if self.layouts[lay_idx]["tag"] == "dynamic":
            return frozenset({0})
        return self.required_claims_for_layout(lay_idx)

    def projection_owns_all_rc(
        self,
        source: int,
        target: int,
        kind: str,
        index: int,
        variant_index: int,
    ) -> bool:
        src_lay_idx = self.layout_idx(source)
        tgt_lay_idx = self.layout_idx(target)
        src_lay = self.layouts[src_lay_idx]
        if kind == "field":
            prod = self.local_product(source)
            if prod is not None:
                lays = prod["layouts"]
                boxable = prod.get("boxable", [])
                rc_count = 0
                selected = False
                for i, flay_idx in enumerate(lays):
                    if not self.is_rc_layout(flay_idx):
                        continue
                    rc_count += 1
                    is_box = i < len(boxable) and boxable[i] != 0
                    if i == index and flay_idx == tgt_lay_idx and not is_box:
                        selected = True
                return selected and rc_count == 1
            if src_lay["tag"] != "struct_":
                return False
            fields = src_lay["detail"].value
            rc_fields = [f for f in fields if self.is_rc_layout(f["layout"])]
            return len(rc_fields) == 1 and rc_fields[0]["index"] == index and rc_fields[0]["layout"] == tgt_lay_idx
        if kind in ("tag_payload", "tag_payload_struct"):
            if src_lay["tag"] == "dynamic":
                return kind == "tag_payload_struct" and self.is_rc_layout(tgt_lay_idx)
            if src_lay["tag"] != "tag_union":
                return False
            variants = src_lay["detail"].value["variants"]
            if variant_index >= len(variants):
                return False
            play_idx = variants[variant_index]
            play = self.layouts[play_idx]
            if kind == "tag_payload_struct":
                return play_idx == tgt_lay_idx and bool(play["contains_refcounted"])
            if play["tag"] == "struct_":
                rc_fields = [f for f in play["detail"].value if self.is_rc_layout(f["layout"])]
                return len(rc_fields) == 1 and rc_fields[0]["index"] == index and rc_fields[0]["layout"] == tgt_lay_idx
            return index == 0 and play_idx == tgt_lay_idx and bool(play["contains_refcounted"])
        return False

    def is_pointer_width_layout(self, lay_idx: int) -> bool:
        """Approximation of pointer-width layouts for transparent erased-owner chains."""
        lay = self.layouts[lay_idx]
        tag = lay["tag"]
        if tag in ("erased_callable", "box", "box_of_zst", "ptr"):
            return True
        if tag == "scalar":
            dt = lay["detail"]
            if dt.tag == "opaque_ptr":
                return True
            if dt.tag == "int" and dt.value in ("u64", "i64", "u32", "i32"):
                return True
        if tag == "tag_union":
            td = lay["detail"].value
            if td["discriminant_size"] == 0 and len(td["variants"]) == 1:
                return self.is_pointer_width_layout(td["variants"][0])
        if tag == "struct_":
            non_zst = [f for f in lay["detail"].value if self.layouts[f["layout"]]["tag"] != "zst"]
            if len(non_zst) == 1:
                return self.is_pointer_width_layout(non_zst[0]["layout"])
        return False

    def transparent_erased_source(self, op: dict[str, Any], target: int) -> int | None:
        """Mirror of `erased_owner_edge.transparentSource`."""
        kind = op["kind"]
        src = op["source"]
        if kind in ("local", "nominal"):
            cand = src
        elif kind in ("tag_payload", "tag_payload_struct"):
            if op["variant_index"] != 0:
                return None
            slay = self.layout_of(src)
            if slay["tag"] != "tag_union" or slay["detail"].value["discriminant_size"] != 0:
                return None
            cand = src
        else:
            return None
        if self.is_pointer_width_layout(self.layout_idx(cand)) and self.is_pointer_width_layout(self.layout_idx(target)):
            return cand
        return None


# ---------------------------------------------------------------------------
# DynOp Operand & Ownership Helpers (mirroring src/lir/dyn_ops.zig)
# ---------------------------------------------------------------------------


def dyn_op_operands(op: structural.Tagged) -> list[int]:
    """Return every local operand read by `op` in operand order."""
    tag = op.tag
    v = op.value
    out: list[int] = []

    def add_idx(didx: structural.Tagged) -> None:
        if didx.tag == "local":
            out.append(didx.value)

    if tag == "frame_alloc":
        pass
    elif tag == "table_entry":
        out.append(v["table"])
    elif tag == "copy":
        out.extend([v["src"], v["desc"]])
    elif tag == "field_addr":
        out.extend([v["base"], v["desc"]])
        add_idx(v["field_index"])
    elif tag == "list_item_addr":
        out.extend([v["list"], v["elem_desc"], v["index"]])
    elif tag == "box_payload_addr":
        out.extend([v["box"], v["desc"]])
    elif tag == "tag_discriminant":
        out.extend([v["base"], v["desc"]])
    elif tag == "tag_payload_addr":
        out.extend([v["base"], v["desc"]])
    elif tag == "record":
        out.append(v["desc"])
        out.extend(v["fields"])
    elif tag == "slot_alloc":
        out.append(v["desc"])
    elif tag == "slot_store":
        out.extend([v["slot"], v["value"], v["desc"]])
    elif tag == "record_update":
        out.extend([v["base"], v["base_desc"], v["desc"], v["plan"]])
        out.extend(v["values"])
    elif tag == "tag":
        out.append(v["desc"])
        add_idx(v["discriminant"])
        out.extend(v["payloads"])
    elif tag == "list":
        out.append(v["elem_desc"])
        out.extend(v["elems"])
    elif tag == "box":
        out.extend([v["desc"], v["payload"]])
    elif tag == "eq":
        out.extend([v["lhs"], v["rhs"], v["desc"]])
    elif tag == "hash":
        out.extend([v["hasher"], v["value"], v["desc"]])
    elif tag == "inspect":
        out.extend([v["value"], v["desc"], v["names"]])
    elif tag == "call_erased":
        out.append(v["closure"])
        if v["args"] is not None:
            out.append(v["args"])
        if v["reuse_source"] is not None:
            out.append(v["reuse_source"])
    elif tag == "closure":
        out.append(v["capture"])
        if v["reuse"] is not None:
            out.append(v["reuse"])
        if v["frame"] is not None:
            out.append(v["frame"])
    elif tag == "view":
        out.append(v["address"])
        if v["owner"] is not None:
            out.append(v["owner"])
    elif tag == "adapt":
        out.extend([v["src"], v["plan"]])
    else:
        raise ValueError(f"unknown DynOp {tag!r}")
    return out


def dyn_op_ownership(op: structural.Tagged) -> tuple[str, int | None]:
    tag = op.tag
    v = op.value
    if tag == "frame_alloc":
        return ("none", None)
    if tag == "copy":
        return ("alias", v["src"])
    if tag == "field_addr":
        return ("borrow_component", v["base"])
    if tag == "list_item_addr":
        return ("borrow_component", v["list"])
    if tag == "box_payload_addr":
        return ("borrow_component", v["box"])
    if tag == "tag_payload_addr":
        return ("borrow_component", v["base"])
    if tag == "view":
        return ("borrow_component", v["owner"] if v["owner"] is not None else v["address"])
    if tag in ("table_entry", "tag_discriminant", "eq", "hash", "inspect", "adapt"):
        return ("borrow_operands", None)
    if tag in ("record", "record_update", "tag", "list", "box", "slot_alloc", "slot_store", "closure"):
        return ("construct", None)
    if tag == "call_erased":
        return ("call_erased", None)
    raise ValueError(f"unknown DynOp {tag!r}")


def stmt_successors(stmt: structural.Tagged) -> list[int]:
    k = stmt.tag
    s = stmt.value
    if k in (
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
        return [s["next"]]
    if k == "switch_stmt":
        return [b["body"] for b in s["branches"]] + [s["default_branch"]]
    if k == "switch_initialized_payload":
        return [s["initialized_branch"], s["uninitialized_branch"]]
    if k == "str_match":
        return [s["on_match"], s["on_miss"]]
    if k == "str_match_set":
        return [a["on_match"] for a in s["arms"]] + [s["on_miss"]]
    if k == "join":
        return [s["remainder"], s["body"]]
    return []


def stmt_reads_and_defs(stmt: structural.Tagged) -> tuple[list[int], list[int]]:
    """Return `(reads, defs)` of `stmt`."""
    k = stmt.tag
    s = stmt.value
    if k == "init_uninitialized":
        return [], [s["target"]]
    if k == "assign_ref":
        return [s["op"]["source"]], [s["target"]]
    if k == "assign_literal":
        return [], [s["target"]]
    if k == "assign_call":
        return list(s["args"]), [s["target"]]
    if k == "assign_call_erased":
        d = s["data"]
        reads = [d["closure"]] + list(d["args"])
        if d["reuse_source"] is not None:
            reads.append(d["reuse_source"])
        return reads, [s["target"]]
    if k == "assign_packed_erased_fn":
        d = s["data"]
        reads = []
        if d["capture"] is not None:
            reads.append(d["capture"])
        if d["reuse"] is not None:
            reads.append(d["reuse"])
        return reads, [s["target"]]
    if k == "assign_low_level":
        return list(s["args"]), [s["target"]]
    if k == "assign_list":
        return list(s["elems"]), [s["target"]]
    if k == "assign_struct":
        return list(s["fields"]), [s["target"]]
    if k == "assign_tag":
        return ([s["payload"]] if s["payload"] is not None else []), [s["target"]]
    if k == "store_struct":
        return [s["dest"]] + list(s["fields"]), []
    if k == "store_tag":
        reads = [s["dest"]]
        if s["payload"] is not None:
            reads.append(s["payload"])
        return reads, []
    if k == "set_local":
        return [s["value"]], [s["target"]]
    if k == "debug":
        return [s["message"]], []
    if k == "expect":
        return [s["condition"]], []
    if k == "expect_err":
        return [s["message"]], []
    if k == "dyn":
        reads = dyn_op_operands(s["data"])
        defs = [s["target"]] if s["target"] is not None else []
        return reads, defs
    if k in ("incref", "decref", "free"):
        return [s["value"]], []
    if k == "decref_if_initialized":
        return [s["cond"], s["value"]], []
    if k == "switch_stmt":
        return [s["cond"]], []
    if k == "switch_initialized_payload":
        return [s["cond"], s["payload"]], []
    if k == "str_match":
        defs = [st["capture"].value for st in s["data"]["steps"] if st["capture"].tag == "view"]
        return [s["source"]], defs
    if k == "str_match_set":
        defs = []
        for arm in s["arms"]:
            for st in arm["steps"]:
                if st["capture"].tag == "view":
                    defs.append(st["capture"].value)
        return [s["source"]], defs
    if k == "join":
        return [], []
    if k == "jump":
        return [], []
    if k == "ret":
        return [s["value"]], []
    if k == "crash":
        msg = s["msg"]
        return ([msg.value] if msg.tag == "local" else []), []
    if k in ("runtime_error", "comptime_exhaustiveness_failed"):
        return [], []
    raise ValueError(f"unknown stmt {k!r}")


# ---------------------------------------------------------------------------
# Abstract Ownership & Structural Certifier
# ---------------------------------------------------------------------------


@dataclass
class ValueInfo:
    vid: int
    origin: int
    always_live: bool = False
    immortal: bool = False
    is_frame_callable: bool = False
    lenders: tuple[int, ...] = ()
    payload_source: int | None = None
    payload_proj: tuple[str, int, int] | None = None  # (kind, first, second)
    payload_taken: bool = False
    discriminant_only: bool = False
    call_outcomes: tuple[tuple[int, int], ...] = ()  # ((disc, mask), ...)
    call_receipts: tuple[tuple[int | None, tuple[tuple[str, Any], ...]], ...] = ()


@dataclass
class AbsState:
    """Path-local abstract ownership state."""

    env: dict[int, int]  # local_id -> vid (absent => unbound)
    balance: dict[int, int]  # vid -> ownership unit balance
    claims: dict[int, dict[int, int]]  # vid -> {slot -> claim_count}
    holder: dict[int, int]  # vid -> holder vid
    known_variant: dict[int, int]  # vid -> discriminant
    variant_disc_src: dict[int, int]  # disc_local -> container vid
    outcome_disc_src: dict[int, int]  # disc_local -> call_result vid
    cond_of: dict[int, tuple[int, int]]  # vid -> (cond_local, cond_mask)
    maybe_uninit_unresolved: set[int]  # local_ids
    maybe_uninit_released: set[int]  # local_ids
    defined_locals: set[int]  # non-RC and RC locals defined on this path
    frame_allocated: bool = False
    result_discriminant: int | None = None

    def clone(self) -> AbsState:
        return AbsState(
            env=dict(self.env),
            balance=dict(self.balance),
            claims={k: dict(v) for k, v in self.claims.items()},
            holder=dict(self.holder),
            known_variant=dict(self.known_variant),
            variant_disc_src=dict(self.variant_disc_src),
            outcome_disc_src=dict(self.outcome_disc_src),
            cond_of=dict(self.cond_of),
            maybe_uninit_unresolved=set(self.maybe_uninit_unresolved),
            maybe_uninit_released=set(self.maybe_uninit_released),
            defined_locals=set(self.defined_locals),
            frame_allocated=self.frame_allocated,
            result_discriminant=self.result_discriminant,
        )

    def claim_count(self, vid: int, slot: int) -> int:
        c = self.claims.get(vid)
        return c.get(slot, 0) if c else 0

    def has_claims(self, vid: int) -> bool:
        c = self.claims.get(vid)
        return bool(c)

    def claimed_slots(self, vid: int) -> frozenset[int]:
        c = self.claims.get(vid)
        return frozenset(k for k, v in c.items() if v > 0) if c else frozenset()

    def add_claim(self, vid: int, slot: int, delta: int = 1) -> None:
        c = self.claims.setdefault(vid, {})
        nv = c.get(slot, 0) + delta
        if nv <= 0:
            c.pop(slot, None)
            if not c:
                self.claims.pop(vid, None)
        else:
            c[slot] = nv

    def max_claim_depth(self, vid: int) -> int:
        c = self.claims.get(vid)
        return max(c.values(), default=0) if c else 0


class ProcCertifier:
    """Checks one procedure's structural, dynamic, frame-callable, and ownership soundness."""

    MAX_STEPS = 200_000
    MAX_JOIN_STATES = 256
    GROWTH_THRESHOLD = 6

    def __init__(self, prog: LirProgram, pid: int, stats: ProgramStats):
        self.prog = prog
        self.pid = pid
        self.proc = prog.procs[pid]
        self.spec = self.proc["spec"]
        self.name = self.proc["debug_name"]
        self.stmts = prog.proc_stmts[pid]
        self.stats = stats
        self.findings: list[Finding] = []
        self.values: list[ValueInfo] = []
        self._cur_stmt: int | None = None

        # Precompute outcome table for this proc
        raw_out = self.spec.get("rc_outcomes", [])
        self.proc_outcomes: dict[int, int] = {
            raw_out[i]: raw_out[i + 1] for i in range(0, len(raw_out) - 1, 2)
        }
        self.param_vids: list[int | None] = []
        self.current_return_local: int | None = None

    def fail(self, rule: str, msg: str, stmt_id: int | None = None) -> None:
        sid = self._cur_stmt if stmt_id is None else stmt_id
        f = Finding(rule=rule, proc_id=self.pid, proc_name=self.name, stmt_id=sid, message=msg)
        if not any(x.rule == f.rule and x.stmt_id == f.stmt_id and x.message == f.message for x in self.findings):
            self.findings.append(f)

    def new_val(
        self,
        origin: int,
        *,
        always_live: bool = False,
        immortal: bool = False,
        is_frame_callable: bool = False,
        lenders: tuple[int, ...] = (),
        payload_source: int | None = None,
        payload_proj: tuple[str, int, int] | None = None,
        payload_taken: bool = False,
        discriminant_only: bool = False,
    ) -> int:
        vid = len(self.values)
        self.values.append(
            ValueInfo(
                vid=vid,
                origin=origin,
                always_live=always_live or immortal,
                immortal=immortal,
                is_frame_callable=is_frame_callable,
                lenders=lenders,
                payload_source=payload_source,
                payload_proj=payload_proj,
                payload_taken=payload_taken,
                discriminant_only=discriminant_only,
            )
        )
        return vid

    # -- Phase 1: Static ABI, dynamic metadata, erased-owner provenance ------

    def check_abi_and_metadata(self) -> None:
        spec = self.spec
        args: list[int] = list(spec["args"])
        abi: str = spec["abi"]
        reuse_arg = spec["erased_reuse_arg"]
        cap_arg = spec["erased_capture_arg"]
        call_plan = spec["erased_call_args"]

        if reuse_arg is not None:
            if not args or args[-1] != reuse_arg:
                self.fail("B-ABI-ReusePos", f"erased_reuse_arg l{reuse_arg} must name final arg")
            elif not self.prog.is_erased_callable(reuse_arg):
                self.fail("B-ABI-ReuseLayout", f"erased_reuse_arg l{reuse_arg} must have erased_callable layout")

        if abi == "erased_record":
            if not spec["external"]:
                if cap_arg is None:
                    self.fail("B-ABI-ErasedRecord", "erased_record proc missing erased_capture_arg")
                if reuse_arg is None:
                    self.fail("B-ABI-ErasedRecord", "erased_record proc missing erased_reuse_arg")
                if cap_arg is not None and (len(args) < 2 or args[-2] != cap_arg):
                    self.fail("B-ABI-ErasedRecord", "erased_capture_arg must immediately precede erased_reuse_arg")
            explicit = 0
            for a in args:
                if cap_arg is not None and a == cap_arg:
                    if not self.prog.is_opaque_ptr(a):
                        self.fail("B-ABI-CaptureLayout", f"erased_capture_arg l{a} must have opaque_ptr layout")
                    continue
                if reuse_arg is not None and a == reuse_arg:
                    continue
                explicit += 1
            if explicit > 1 or call_plan is not None:
                self.fail("B-ABI-ErasedRecord", f"erased_record proc has {explicit} explicit args or erased_call_args plan")
        elif abi == "erased_callable":
            if len(args) < 2:
                self.fail("B-ABI-ErasedCallable", "erased_callable ABI requires trailing capture and reuse args")
            else:
                if not self.prog.is_opaque_ptr(args[-2]):
                    self.fail("B-ABI-CaptureLayout", f"erased_callable capture arg l{args[-2]} must be opaque_ptr")
                if reuse_arg is None:
                    self.fail("B-ABI-ErasedCallable", "erased_callable proc missing erased_reuse_arg")
                if call_plan is None:
                    self.fail("B-ABI-ErasedCallable", "erased_callable proc missing erased_call_args plan")
        else:
            if call_plan is not None:
                self.fail("B-ABI-RocPlan", "ordinary Roc ABI proc carries erased_call_args plan")

        # Dynamic result consistency
        ret_is_dyn = self.prog.layouts[spec["ret_layout"]]["tag"] == "dynamic"
        dyn_res = spec["dyn_result"]
        if dyn_res is not None:
            if not ret_is_dyn:
                self.fail("B-Dyn-Result", f"dyn_result l{dyn_res} set on non-dynamic ret_layout")
            dinfo = self.prog.local_dyn(dyn_res)
            if dinfo is None or dinfo["storage"] != "result":
                self.fail("B-Dyn-Result", f"dyn_result l{dyn_res} must have dynamic storage 'result'")

        # Check all locals mentioned in this proc for DynLocal consistency
        mentioned: set[int] = set(args) | set(spec.get("frame_locals", []))
        if dyn_res is not None:
            mentioned.add(dyn_res)
        for st in self.stmts.values():
            r, d = stmt_reads_and_defs(st)
            mentioned.update(r)
            mentioned.update(d)

        arg_set = set(args)
        for lid in mentioned:
            if lid not in self.prog.locals:
                self.fail("B-Local-Missing", f"reference to undeclared local l{lid}")
                continue
            is_dyn = self.prog.is_dynamic(lid)
            dinfo = self.prog.local_dyn(lid)
            if is_dyn and dinfo is None:
                self.fail("B-Dyn-Meta", f"dynamic local l{lid} missing DynLocal metadata")
            if not is_dyn and dinfo is not None:
                self.fail("B-Dyn-Meta", f"non-dynamic local l{lid} carries DynLocal metadata")
            if dinfo is not None:
                st_kind = dinfo["storage"]
                desc = dinfo["desc"]
                if desc not in self.prog.locals or not self.prog.is_opaque_ptr(desc):
                    self.fail("B-Dyn-Desc", f"dynamic local l{lid} desc l{desc} is not an opaque_ptr")
                if st_kind == "param" and lid not in arg_set:
                    self.fail("B-Dyn-Storage", f"dynamic local l{lid} has storage 'param' but is not in proc args")
                if st_kind == "result" and lid != dyn_res:
                    self.fail("B-Dyn-Storage", f"dynamic local l{lid} has storage 'result' but proc dyn_result is {dyn_res}")

    def check_erased_owner_provenance_and_capture_reads(self) -> None:
        """Mirror `erased_owner.zig` and `arc_certify.zig` single-capture-take checks."""
        # Build single-def transparent alias table across reachable statements
        owner_state: dict[int, tuple[str, int | None]] = {}

        def note_def(lid: int, transparent_src: int | None) -> None:
            if lid in owner_state:
                owner_state[lid] = ("ambiguous", None)
            elif transparent_src is not None:
                owner_state[lid] = ("alias", transparent_src)
            else:
                owner_state[lid] = ("root", None)

        for a in self.spec["args"]:
            note_def(a, None)

        erased_checks: list[tuple[int, int, int]] = []  # (stmt_id, closure, reuse_source)
        cap_arg = self.spec["erased_capture_arg"]
        cap_reads = 0
        cap_takes: list[int] = []
        ret_locals: set[int] = set()

        for sid, stmt in self.stmts.items():
            k = stmt.tag
            s = stmt.value
            if k == "ret":
                ret_locals.add(s["value"])
            if k == "assign_ref":
                tsrc = self.prog.transparent_erased_source(s["op"], s["target"])
                note_def(s["target"], tsrc)
            else:
                _, defs = stmt_reads_and_defs(stmt)
                for d in defs:
                    note_def(d, None)

            reads, _ = stmt_reads_and_defs(stmt)
            if cap_arg is not None:
                cap_reads += sum(1 for r in reads if r == cap_arg)

            if k == "assign_low_level" and s["op"] == "erased_capture_take":
                cap_takes.append(sid)
            elif k == "assign_call_erased":
                self.stats.erased_calls += 1
                data = s["data"]
                if data["reuse_source"] is not None:
                    erased_checks.append((sid, data["closure"], data["reuse_source"]))
            elif k == "assign_packed_erased_fn":
                self.stats.packed_fns += 1
                if s["data"]["frame"]:
                    self.stats.frame_callables += 1
            elif k == "dyn":
                self.stats.dyn_stmts += 1
                op = s["data"]
                if op.tag == "call_erased":
                    self.stats.erased_calls += 1
                    if op.value["reuse_source"] is not None:
                        erased_checks.append((sid, op.value["closure"], op.value["reuse_source"]))
                elif op.tag == "closure":
                    self.stats.packed_fns += 1
                    if op.value["frame"] is not None:
                        self.stats.frame_callables += 1

        if len(ret_locals) == 1:
            self.current_return_local = next(iter(ret_locals))

        # Check capture take uniqueness
        if len(cap_takes) > 1:
            self.fail("B-Erased-CapTake", "erased captures taken more than once in procedure", cap_takes[1])
        if len(cap_takes) == 1 and cap_reads > 1:
            self.fail(
                "B-Erased-CapTake",
                f"erased_capture_take must be the sole read of capture arg l{cap_arg} (saw {cap_reads} reads)",
                cap_takes[0],
            )

        # Resolve expected reuse_source for each erased call
        def resolve_owner(closure: int) -> int:
            cur = closure
            for _ in range(len(owner_state) + 1):
                st = owner_state.get(cur)
                if st is None or st[0] == "root":
                    return cur if self.prog.is_rc(cur) else closure
                if st[0] == "ambiguous":
                    return closure
                cur = st[1]  # type: ignore[assignment]
            return closure

        for sid, closure, reuse_source in erased_checks:
            expected = resolve_owner(closure)
            if reuse_source != expected:
                self.fail(
                    "B-Erased-ReuseSource",
                    f"erased call closure l{closure} reuse_source l{reuse_source} != resolved owner l{expected}",
                    sid,
                )

    # -- Phase 2: Ownership Helpers ----------------------------------------

    def claims_spend_unit(self, state: AbsState, vid: int) -> bool:
        if not state.has_claims(vid):
            return False
        if state.balance.get(vid, 0) != 1:
            return False
        req = self.prog.required_claims_for_local(self.values[vid].origin)
        if req is None:
            return False
        return state.claimed_slots(vid) == req and state.max_claim_depth(vid) == 1

    def value_is_live(self, state: AbsState, vid: int, seen: set[int] | None = None) -> bool:
        if seen is None:
            seen = set()
        if vid in seen or vid < 0 or vid >= len(self.values):
            return False
        info = self.values[vid]
        if info.always_live or info.immortal:
            return True
        if state.balance.get(vid, 0) > 0 and not self.claims_spend_unit(state, vid):
            return True
        seen.add(vid)
        try:
            holder = state.holder.get(vid)
            if holder is not None and self.value_is_live(state, holder, seen):
                return True
            if info.lenders:
                if all(self.value_is_live(state, l, seen) for l in info.lenders):
                    return True
            return False
        finally:
            seen.remove(vid)

    def require_live(self, state: AbsState, local_id: int) -> int | None:
        if not self.prog.is_rc(local_id):
            return None
        vid = state.env.get(local_id)
        if vid is None:
            self.fail("B-Own-Unbound", f"use of unbound refcounted local l{local_id}")
            return None
        if not self.value_is_live(state, vid):
            self.fail("B-Own-UseAfterDead", f"use of dead refcounted local l{local_id} (v{vid}, origin l{self.values[vid].origin})")
            return vid
        return vid

    def require_list_repr(self, state: AbsState, local_id: int) -> int | None:
        if not self.prog.is_list_repr(local_id):
            self.fail("B-Own-ListRepr", f"list representation read on non-list local l{local_id}")
            return None
        if not self.prog.is_rc(local_id):
            return None
        vid = state.env.get(local_id)
        if vid is None:
            self.fail("B-Own-Unbound", f"use of unbound list representation l{local_id}")
            return None
        return vid

    def require_agg_repr(self, state: AbsState, local_id: int) -> int | None:
        if not self.prog.is_rc(local_id):
            return None
        if not self.prog.is_inline_aggregate_repr(local_id):
            return self.require_live(state, local_id)
        vid = state.env.get(local_id)
        if vid is None:
            self.fail("B-Own-Unbound", f"use of unbound aggregate representation l{local_id}")
            return None
        return vid

    def _view_parent(self, state: AbsState, vid: int, view_tag: str) -> tuple[int, int] | None:
        if state.balance.get(vid, 0) != 0 or vid in state.cond_of or state.has_claims(vid):
            return None
        info = self.values[vid]
        if info.payload_source is None or info.payload_proj is None or info.payload_taken:
            return None
        if info.payload_proj[0] != "field":
            return None
        if self.prog.layout_tag(info.origin) != view_tag:
            return None
        parent_origin = self.values[info.payload_source].origin
        base = self.prog.product_slot_base(parent_origin, info.payload_proj[1])
        if base is None:
            return None
        return info.payload_source, base

    def has_intact_surplus_unit(self, state: AbsState, vid: int) -> bool:
        dismantling = state.max_claim_depth(vid)
        if dismantling == 0:
            return False
        if state.balance.get(vid, 0) <= dismantling:
            return False
        return self.prog.required_claims_for_local(self.values[vid].origin) is not None

    def try_claim(
        self,
        state: AbsState,
        root_vid: int,
        *,
        observe_only: bool = False,
        mutations: list[tuple[str, Any]] | None = None,
    ) -> bool:
        """Walk projection chain up to claim a stored ownership unit from container."""
        seen: set[int] = set()
        pending: list[tuple[int, frozenset[int], bool]] = []  # (container, claim_slots, settles_spent)
        vid = root_vid
        carried: tuple[int, int] | None = None  # (first, count)

        while True:
            if vid in seen or vid < 0 or vid >= len(self.values):
                return False
            seen.add(vid)
            info = self.values[vid]
            if info.immortal:
                return True
            if info.payload_source is None or info.payload_proj is None:
                return False
            container = info.payload_source
            if self.values[container].immortal:
                return True
            c_origin = self.values[container].origin
            c_tag = self.prog.layout_tag(c_origin)
            pkind, pfirst, psecond = info.payload_proj

            if c_tag in ("struct_", "dynamic"):
                sbase = self.prog.product_slot_base(c_origin, pfirst) if pkind == "field" else None
                if sbase is None:
                    if c_tag != "dynamic" or not self.prog.projection_owns_all_rc(
                        c_origin, info.origin, pkind, psecond if pkind == "tag_payload" else pfirst, pfirst
                    ):
                        return False
                    slot_first, slot_count = 0, 1
                else:
                    if carried is not None:
                        slot_first, slot_count = carried
                    else:
                        slot_first = sbase
                        slot_count = self.prog.ownership_slot_count(self.prog.layout_idx(info.origin))
            elif c_tag == "tag_union":
                if not self.prog.projection_owns_all_rc(
                    c_origin, info.origin, pkind, psecond if pkind == "tag_payload" else pfirst, pfirst
                ):
                    return False
                slot_first, slot_count = 0, 1
            else:
                return False

            carried = None
            vp = self._view_parent(state, container, "struct_")
            if vp is not None:
                carried = (vp[1] + slot_first, slot_count)
                vid = container
                continue

            req = self.prog.required_claims_for_local(c_origin)
            if req is None:
                return False
            claim = frozenset(s for s in range(slot_first, slot_first + slot_count) if s in req)
            if not claim:
                return False

            existing = state.claimed_slots(container)
            bal = state.balance.get(container, 0)

            if existing & claim:
                if claim != req:
                    if container in state.cond_of:
                        return False
                    if bal < 2:
                        if existing == req and bal == 1:
                            if not observe_only:
                                pending.append((container, claim, True))
                            vid = container
                            continue
                        return False
                    # Check if another unit still holds every slot in `claim`
                    if any(state.claim_count(container, s) >= bal for s in claim):
                        return False
                    if observe_only:
                        return True
                    # If existing == req and depth >= 1, settle one complete layer first
                    if existing == req and state.max_claim_depth(container) >= 1:
                        self._settle_one_complete_layer(state, container, req, mutations)
                    for s in claim:
                        state.add_claim(container, s, 1)
                        if mutations is not None:
                            mutations.append(("claim", (container, s, 1)))
                    break
                else:
                    # Complete claim repeated: consume intact surplus unit or recurse to parent
                    if self.has_intact_surplus_unit(state, container):
                        if observe_only:
                            return True
                        self._add_balance(state, container, -1, mutations)
                        break
                    vid = container
                    continue

            if bal >= 1:
                if observe_only:
                    return True
                for s in claim:
                    state.add_claim(container, s, 1)
                    if mutations is not None:
                        mutations.append(("claim", (container, s, 1)))
                break

            # Container has no explicit unit: claim container from its own parent first
            if not observe_only:
                pending.append((container, claim, False))
            vid = container

        # Replay pending container claims top-down
        for container, claim, settles_spent in reversed(pending):
            if settles_spent:
                req = self.prog.required_claims_for_local(self.values[container].origin) or frozenset()
                self._settle_one_complete_layer(state, container, req, mutations)
            self._add_balance(state, container, 1, mutations)
            for s in claim:
                state.add_claim(container, s, 1)
                if mutations is not None:
                    mutations.append(("claim", (container, s, 1)))
        return True

    def _add_balance(
        self,
        state: AbsState,
        vid: int,
        delta: int,
        mutations: list[tuple[str, Any]] | None = None,
    ) -> None:
        if self.values[vid].immortal:
            return
        before = state.balance.get(vid, 0)
        after = before + delta
        if after == 0:
            state.balance.pop(vid, None)
        else:
            state.balance[vid] = after
        if mutations is not None:
            mutations.append(("balance", (vid, before, after)))

    def _settle_one_complete_layer(
        self,
        state: AbsState,
        vid: int,
        req: frozenset[int],
        mutations: list[tuple[str, Any]] | None = None,
    ) -> None:
        self._add_balance(state, vid, -1, mutations)
        for s in req:
            state.add_claim(vid, s, -1)
            if mutations is not None:
                mutations.append(("claim", (vid, s, -1)))

    def consume_intact_surplus(
        self,
        state: AbsState,
        vid: int,
        mutations: list[tuple[str, Any]] | None = None,
    ) -> bool:
        if self.has_intact_surplus_unit(state, vid):
            self._add_balance(state, vid, -1, mutations)
            return True
        if state.balance.get(vid, 0) == 1 and vid not in state.cond_of:
            return self.try_claim(state, vid, mutations=mutations)
        return False

    def consume_unit(
        self,
        state: AbsState,
        vid: int | None,
        local_id: int,
        mutations: list[tuple[str, Any]] | None = None,
    ) -> None:
        if vid is None or self.values[vid].immortal:
            return
        if state.has_claims(vid):
            if self.consume_intact_surplus(state, vid, mutations):
                return
            self.fail("B-Own-ConsumeDismantled", f"consumed partially dismantled local l{local_id}")
            return
        if state.balance.get(vid, 0) < 1:
            if self.try_claim(state, vid, mutations=mutations):
                return
            self.fail("B-Own-ConsumeUnowned", f"consumed local l{local_id} without an ownership unit (v{vid})")
            return
        self._add_balance(state, vid, -1, mutations)

    def consume_into_holder(self, state: AbsState, vid: int | None, holder_vid: int | None) -> None:
        if vid is None or self.values[vid].immortal:
            return
        if state.has_claims(vid):
            if not self.consume_intact_surplus(state, vid):
                self.fail(
                    "B-Own-MoveDismantled",
                    f"partially dismantled value (origin l{self.values[vid].origin}) moved into aggregate",
                )
                return
        else:
            self._add_balance(state, vid, -1)
        if holder_vid is not None:
            state.holder[vid] = holder_vid

    def settle_negative_claims(self, state: AbsState) -> None:
        for vid in sorted(list(state.balance.keys())):
            while state.balance.get(vid, 0) < 0:
                if not self.try_claim(state, vid):
                    break
                self._add_balance(state, vid, 1)

    def apply_release(self, state: AbsState, local_id: int) -> None:
        if not self.prog.is_rc(local_id):
            self.fail("B-Own-ReleaseNonRc", f"release of non-refcounted local l{local_id}")
            return
        vid = state.env.get(local_id)
        if vid is None:
            self.fail("B-Own-DoubleFree", f"release of unbound local l{local_id}")
            return
        info = self.values[vid]
        if info.is_frame_callable:
            self.fail("B-FrameFn-Rc", f"frame callable l{local_id} must not be released")
            return
        if info.immortal:
            return
        if state.has_claims(vid):
            if self.consume_intact_surplus(state, vid):
                return
            self.fail("B-Own-ReleaseDismantled", f"whole release of partially dismantled local l{local_id}")
            return
        if state.balance.get(vid, 0) < 1:
            if self.try_claim(state, vid):
                return
            rule = "B-Own-ReleaseBorrowed" if (info.lenders or info.always_live) else "B-Own-DoubleFree"
            self.fail(rule, f"release of local l{local_id} without an ownership unit (v{vid}, balance={state.balance.get(vid, 0)})")
            return
        self._add_balance(state, vid, -1)

    def check_leaks(self, state: AbsState) -> None:
        self.settle_negative_claims(state)
        vids = sorted(set(state.balance.keys()) | set(state.claims.keys()))
        for vid in vids:
            info = self.values[vid]
            if info.immortal:
                continue
            units = state.balance.get(vid, 0)
            if state.has_claims(vid):
                req = self.prog.required_claims_for_local(info.origin)
                depth = state.max_claim_depth(vid)
                # Every claimed layer must cover all required slots and match units
                if req is not None and units == depth and all(state.claim_count(vid, s) == depth for s in req):
                    continue
                self.fail(
                    "B-Own-LeakDismantled",
                    f"dismantled value (origin l{info.origin}, v{vid}) unbalanced at exit (units={units}, claims={state.claims.get(vid)})",
                )
                continue
            if units > 0:
                self.fail("B-Own-Leak", f"leaked {units} ownership unit(s) of value originating at l{info.origin} (v{vid})")
            elif units < 0:
                self.fail("B-Own-OverConsumed", f"negative ownership balance ({units}) for value originating at l{info.origin} (v{vid})")

    # -- Phase 2b: Field takes, recursion-box release, residual shells -----

    def check_box_release_stamp(self, target: int, op: dict[str, Any], extra: dict[str, Any] | None) -> None:
        take_kind = extra["take_kind"] if extra else "none"
        payload_boxable = bool(extra["payload_boxable"]) if extra else False
        rel_box = bool(extra["releases_recursion_box"]) if extra else False
        kind = op["kind"]
        if kind == "field":
            prod = self.prog.local_product(op["source"])
            if prod is not None:
                finfo = self.prog.product_field_info(op["source"], op["index"])
                boxable = bool(finfo and finfo[1])
            else:
                boxable = False
        elif kind == "tag_payload_struct":
            boxable = payload_boxable
        else:
            boxable = False

        if rel_box != (boxable and take_kind == "take"):
            self.fail(
                "B-Take-BoxStamp",
                f"assign_ref {kind} index={op['index']} of l{op['source']}: releases_recursion_box={rel_box} disagrees with boxable={boxable} take={take_kind}",
            )
        if rel_box:
            self.stats.recursion_box_releases += 1
            tdyn = self.prog.local_dyn(target)
            if tdyn is not None and tdyn["storage"] == "view":
                self.fail(
                    "B-Take-BoxView",
                    f"take of boxable slot {op['index']} of l{op['source']} binds dynamic view l{target}",
                )

    def validate_residual_shell(self, state: AbsState, assign: dict[str, Any]) -> None:
        extra = assign["extra"]
        absent: list[int] = list(extra["residual_shell_absent_fields"]) if extra else []
        if absent:
            self.stats.residual_shells += 1
        op = assign["op"]
        kind = op["kind"]
        target = assign["target"]
        source = op["source"]

        if kind == "field":
            if not absent:
                return
            tlay = self.prog.layout_idx(target)
            if not self.prog.is_rc(target) or not self.prog.is_shell_layout(tlay):
                self.fail("B-Shell-Meta", f"residual_shell_absent_fields on non-shell field read l{target}")
                return
            req = self.prog.required_claims_for_layout(tlay) or frozenset()
            seen_s: set[int] = set()
            for sl in absent:
                if sl not in req:
                    self.fail("B-Shell-Meta", f"residual_shell names non-RC/absent slot {sl} on l{target}")
                if sl in seen_s:
                    self.fail("B-Shell-Meta", f"residual_shell repeats slot {sl} on l{target}")
                seen_s.add(sl)
            return

        if kind != "local":
            if absent:
                self.fail("B-Shell-Meta", f"residual_shell_absent_fields attached to {kind} assign_ref")
            return

        slay = self.prog.layout_idx(source)
        tlay = self.prog.layout_idx(target)
        if not self.prog.is_rc(source) or not self.prog.is_rc(target) or tlay != slay or not self.prog.is_shell_layout(slay):
            if absent:
                self.fail("B-Shell-Meta", f"residual_shell attached to layout-changing or non-shell alias l{target}=l{source}")
            return

        if self.prog.layouts[slay]["tag"] == "tag_union":
            if absent and absent != [0]:
                self.fail("B-Shell-Meta", f"tag_union residual_shell names {absent}, expected [0]")
            return

        src_vid = state.env.get(source)
        if src_vid is None:
            if absent:
                self.fail("B-Shell-Meta", f"residual_shell on unbound source l{source}")
            return

        req = self.prog.required_claims_for_local(self.values[src_vid].origin) or frozenset()
        obs: set[int] = set()
        for sl in absent:
            if sl not in req:
                self.fail("B-Shell-Meta", f"residual_shell names non-RC slot {sl} on l{source}")
            if sl in obs:
                self.fail("B-Shell-Meta", f"residual_shell repeats slot {sl} on l{source}")
            obs.add(sl)

        if not self.value_is_live(state, src_vid) and frozenset(obs) != req:
            self.fail("B-Shell-Missing", f"dead struct alias l{source} missing exact residual_shell_absent_fields")

    def require_field_untaken(
        self,
        state: AbsState,
        read_container: int,
        source: int,
        target: int,
        proj: tuple[str, int, int],
        shell: list[int],
    ) -> None:
        self.settle_negative_claims(state)
        container = read_container
        c_origin = self.values[container].origin
        sbase = self.prog.product_slot_base(c_origin, proj[1]) if proj[0] == "field" else None
        if sbase is not None:
            first = sbase
            count = self.prog.ownership_slot_count(self.prog.layout_idx(target))
        else:
            first, count = 0, 1

        steps = 0
        while True:
            vp = self._view_parent(state, container, "struct_") or self._view_parent(state, container, "tag_union")
            if vp is None:
                break
            steps += 1
            if steps > len(self.values) + 1:
                self.fail("B-Shell-Cycle", "struct view chain cycle")
                return
            first += vp[1]
            container = vp[0]

        if not state.has_claims(container):
            return

        c_origin = self.values[container].origin
        c_tag = self.prog.layout_tag(c_origin)
        units = max(state.balance.get(container, 0), 1)
        taken = False
        if c_tag in ("struct_", "dynamic"):
            req = self.prog.required_claims_for_local(c_origin)
            if req is not None:
                shell_set = set(shell)
                for sl in range(first, first + count):
                    if sl not in req:
                        continue
                    if state.claim_count(container, sl) < units:
                        continue
                    if (sl - first) not in shell_set:
                        taken = True
                        break
        elif c_tag == "tag_union":
            taken = state.claim_count(container, 0) >= units

        if not taken:
            return

        # A retained container may still hold another unit in its own parent
        if (
            state.balance.get(container, 0) == 1
            and container not in state.cond_of
            and self.values[container].payload_source is not None
            and self.try_claim(state, container, observe_only=True)
        ):
            return

        self.fail(
            "B-Take-ReadAfterTake",
            f"refcounted read into l{target} through l{source} after field's stored unit was taken",
        )

    def bind_payload_read(
        self,
        state: AbsState,
        target: int,
        source: int,
        proj: tuple[str, int, int],
        take_kind: str,
        tag_disc: int | None,
        shell: list[int],
    ) -> None:
        if take_kind == "take":
            self.stats.takes += 1

        if not self.prog.is_rc(target) and self.prog.is_rc(source):
            if self.prog.is_inline_product_repr(source):
                self.require_agg_repr(state, source)
                return
            if tag_disc is not None and self.prog.layout_tag(source) == "tag_union":
                rep = self.require_agg_repr(state, source)
                if rep is not None:
                    if self.values[rep].discriminant_only:
                        self.fail("B-Shell-DiscOnly", f"payload read through discriminant-only tag shell l{source}")
                        return
                    self._record_variant(state, rep, tag_disc)
                return

        tlay = self.prog.layout_idx(target)
        req_t = self.prog.required_claims_for_layout(tlay)
        if shell and req_t is not None and frozenset(shell) == req_t:
            if take_kind != "none":
                self.fail("B-Shell-TakeFull", f"take_kind={take_kind} on full residual shell read l{target}")
            rep = self.require_agg_repr(state, source)
            if rep is None:
                vid = self.new_val(target, always_live=True, payload_proj=proj, discriminant_only=(self.prog.layouts[tlay]["tag"] == "tag_union"))
            else:
                vid = self.new_val(
                    target,
                    immortal=self.values[rep].immortal,
                    lenders=(rep,),
                    payload_source=rep,
                    payload_proj=proj,
                    discriminant_only=(self.prog.layouts[tlay]["tag"] == "tag_union"),
                )
            state.env[target] = vid
            return

        src_vid = self.require_live(state, source)
        if src_vid is not None and self.values[src_vid].discriminant_only:
            self.fail("B-Shell-DiscOnly", f"refcounted read through discriminant-only tag shell l{source}")
        if tag_disc is not None and src_vid is not None and self.prog.is_rc(source):
            if self.prog.layout_tag(self.values[src_vid].origin) == "tag_union":
                self._record_variant(state, src_vid, tag_disc)
        if not self.prog.is_rc(target):
            return
        if src_vid is not None and take_kind == "none":
            self.require_field_untaken(state, src_vid, source, target, proj, shell)

        if src_vid is None:
            vid = self.new_val(target, always_live=True, payload_proj=proj, payload_taken=(take_kind == "take"))
        else:
            vid = self.new_val(
                target,
                immortal=self.values[src_vid].immortal,
                lenders=(src_vid,),
                payload_source=src_vid,
                payload_proj=proj,
                payload_taken=(take_kind == "take"),
            )
        state.env[target] = vid

    def _record_variant(self, state: AbsState, vid: int, disc: int) -> None:
        known = state.known_variant.get(vid)
        if known is not None and known != disc:
            self.fail("B-Own-VariantMismatch", f"payload read of discriminant {disc} on value proven to hold {known}")
        else:
            state.known_variant[vid] = disc

    # -- Phase 2c: Dynamic RC helper, frame_call, frame_callable checks ----

    def check_dynamic_rc_helper(self, local_id: int, rc_ref: structural.Tagged) -> None:
        loc_dyn = self.prog.is_dynamic(local_id)
        helper_lay = rc_ref.value["layout_idx"]
        helper_dyn = self.prog.layouts[helper_lay]["tag"] == "dynamic"
        if loc_dyn != helper_dyn:
            self.fail(
                "B-Dyn-RcHelper",
                f"RC helper layout {helper_lay} (dynamic={helper_dyn}) mismatches local l{local_id} (dynamic={loc_dyn})",
            )

    def check_frame_call(self, plan: str, callee_id: int, args: list[int]) -> None:
        callee = self.prog.procs[callee_id]["spec"]
        callee_carry = callee["abi"] == "roc" and bool(callee["tail_carry"])
        caller_carry = self.spec["abi"] == "roc" and bool(self.spec["tail_carry"])
        if callee_carry != (plan != "forward") or (plan == "transfer" and not caller_carry):
            self.fail("B-Dyn-FrameCall", f"frame_call '{plan}' disagrees with carry ABI (caller={caller_carry}, callee={callee_carry})")
        if plan == "relocate":
            return
        params = callee["args"]
        for i, p in enumerate(params):
            if self.prog.local_dyn(p) is None:
                continue
            if i >= len(args):
                break
            adyn = self.prog.local_dyn(args[i])
            if adyn is None or adyn["storage"] != "param" or (caller_carry and plan != "transfer"):
                self.fail("B-Dyn-FrameCall", f"frame_call '{plan}' forwards dynamic local l{args[i]} without param storage")

    def check_frame_callable_no_escape(self, state: AbsState, local_id: int, context: str) -> None:
        vid = state.env.get(local_id)
        if vid is not None and self.values[vid].is_frame_callable:
            self.fail("B-FrameFn-Escape", f"frame callable l{local_id} escapes via {context}")

    # -- Phase 2d: Join liveness & canonical summary -----------------------

    def compute_reads_before_rebind(self, join_bodies: dict[int, int]) -> dict[int, frozenset[int]]:
        """For each join id, compute RC locals potentially read before redefinition."""
        result: dict[int, set[int]] = {jid: set() for jid in join_bodies}
        changed = True
        while changed:
            changed = False
            for jid, entry in join_bodies.items():
                # Backward-ish DFS over body tracking definitely-rebound locals along path
                seen_states: set[tuple[int, frozenset[int]]] = set()
                stack: list[tuple[int, frozenset[int]]] = [(entry, frozenset())]
                live: set[int] = set()
                while stack:
                    sid, defined = stack.pop()
                    key = (sid, defined)
                    if key in seen_states:
                        continue
                    seen_states.add(key)
                    stmt = self.stmts.get(sid)
                    if stmt is None:
                        continue
                    if stmt.tag == "jump":
                        tgt = stmt.value["target"]
                        for l in result.get(tgt, ()):
                            if l not in defined:
                                live.add(l)
                        continue
                    reads, defs = stmt_reads_and_defs(stmt)
                    for r in reads:
                        if self.prog.is_rc(r) and r not in defined:
                            live.add(r)
                    # Note: join's remainder runs before jumps; body is only reached via jump
                    if stmt.tag == "join":
                        stack.append((stmt.value["remainder"], defined))
                        continue
                    new_def = defined | frozenset(d for d in defs if self.prog.is_rc(d))
                    for nxt in stmt_successors(stmt):
                        stack.append((nxt, new_def))
                if not live.issubset(result[jid]):
                    result[jid] |= live
                    changed = True
        return {jid: frozenset(s) for jid, s in result.items()}

    def summarize_for_join(
        self,
        state: AbsState,
        relevant_locals: frozenset[int],
    ) -> tuple[Any, Any, tuple[int, ...]]:
        """Project state to `relevant_locals` (and their dependency closure).

        Also checks that all non-reachable values are balanced!
        Returns `(mode_partition_key, balance_vector, ordered_vids)`.
        """
        self.settle_negative_claims(state)
        # Dependency closure of vids reachable from relevant_locals
        keep_vids: set[int] = set()
        queue: list[int] = []
        for l in sorted(relevant_locals):
            v = state.env.get(l)
            if v is not None and v not in keep_vids:
                keep_vids.add(v)
                queue.append(v)
        # Also keep variant_disc_src / outcome_disc_src for relevant non-RC locals if needed
        while queue:
            v = queue.pop()
            info = self.values[v]
            for dep in list(info.lenders) + ([info.payload_source] if info.payload_source is not None else []):
                if dep not in keep_vids:
                    keep_vids.add(dep)
                    queue.append(dep)
            h = state.holder.get(v)
            if h is not None and h not in keep_vids:
                keep_vids.add(h)
                queue.append(h)

        # Any value NOT in keep_vids can never be released after jumping to this join!
        for vid in sorted(set(state.balance.keys()) | set(state.claims.keys())):
            if vid in keep_vids or self.values[vid].immortal:
                continue
            units = state.balance.get(vid, 0)
            if state.has_claims(vid):
                req = self.prog.required_claims_for_local(self.values[vid].origin)
                depth = state.max_claim_depth(vid)
                if req is not None and units == depth and all(state.claim_count(vid, s) == depth for s in req):
                    continue
                self.fail(
                    "B-Join-Leak",
                    f"dismantled value (origin l{self.values[vid].origin}, v{vid}) dropped unbalanced at jump",
                )
            elif units > 0:
                self.fail("B-Join-Leak", f"leaked {units} unit(s) of l{self.values[vid].origin} (v{vid}) across jump")
            elif units < 0:
                self.fail("B-Join-OverConsumed", f"negative balance ({units}) of l{self.values[vid].origin} (v{vid}) at jump")

        # Canonical numbering of kept vids in deterministic local order
        vid_to_canon: dict[int, int] = {}
        ordered_vids: list[int] = []

        def intern(v: int) -> int:
            c = vid_to_canon.get(v)
            if c is None:
                c = len(ordered_vids)
                vid_to_canon[v] = c
                ordered_vids.append(v)
            return c

        local_sig: list[tuple[int, int | None]] = []
        for l in sorted(relevant_locals):
            v = state.env.get(l)
            local_sig.append((l, intern(v) if v is not None else None))

        # Intern transitive dependencies deterministically
        idx = 0
        while idx < len(ordered_vids):
            v = ordered_vids[idx]
            idx += 1
            info = self.values[v]
            for dep in info.lenders:
                intern(dep)
            if info.payload_source is not None:
                intern(info.payload_source)
            h = state.holder.get(v)
            if h is not None:
                intern(h)

        meta_sig: list[Any] = []
        bal_vec: list[int] = []
        for v in ordered_vids:
            info = self.values[v]
            meta_sig.append(
                (
                    info.always_live,
                    info.immortal,
                    info.is_frame_callable,
                    tuple(vid_to_canon[d] for d in info.lenders),
                    vid_to_canon[info.payload_source] if info.payload_source is not None else None,
                    info.payload_proj,
                    info.payload_taken,
                    info.discriminant_only,
                    vid_to_canon[state.holder[v]] if v in state.holder else None,
                    tuple(sorted(state.claims.get(v, {}).items())),
                    state.known_variant.get(v),
                    state.cond_of.get(v),
                )
            )
            bal_vec.append(state.balance.get(v, 0))

        mode_key = (
            tuple(local_sig),
            tuple(meta_sig),
            state.frame_allocated,
            tuple(sorted(l for l in state.maybe_uninit_released if l in relevant_locals)),
            state.result_discriminant,
        )
        return mode_key, tuple(bal_vec), tuple(ordered_vids)

    # -- Phase 3: Main Worklist Execution ----------------------------------

    def verify(self) -> list[Finding]:
        self.check_abi_and_metadata()
        body = self.spec["body"]
        if body is None or self.spec["is_static_initializer"]:
            if self.spec["is_static_initializer"]:
                self.stats.procs_skipped_static_init += 1
            else:
                self.stats.procs_external += 1
            return self.findings

        self.stats.procs_checked += 1
        self.check_erased_owner_provenance_and_capture_reads()

        # Collect all join definitions statically for reads-before-rebind
        join_bodies: dict[int, int] = {}
        join_extra_map: dict[int, dict[str, Any] | None] = {}
        maybe_uninit_cond_map: dict[int, tuple[int, int]] = {}
        has_frame_dyn = any(
            self.prog.local_dyn(lid) is not None and self.prog.local_dyn(lid)["storage"] in ("frame", "frame_callable")
            for lid in self.spec.get("frame_locals", [])
            if lid in self.prog.locals
        )
        frame_dyn_descs: set[int] = {
            self.prog.local_dyn(lid)["desc"]
            for lid in self.spec.get("frame_locals", [])
            if lid in self.prog.locals
            and self.prog.local_dyn(lid) is not None
            and self.prog.local_dyn(lid)["storage"] in ("frame", "frame_callable")
        }

        for sid, st in self.stmts.items():
            if st.tag == "join":
                jid = st.value["id"]
                if jid in join_bodies and join_bodies[jid] != st.value["body"]:
                    self.fail("B-Join-Redef", f"join j{jid} redefined with different body", sid)
                join_bodies[jid] = st.value["body"]
                ex = st.value["extra"]
                join_extra_map[jid] = ex
                if ex is not None:
                    ps = ex["maybe_uninitialized_params"]
                    cs = ex["maybe_uninitialized_conditions"]
                    ms = ex["maybe_uninitialized_condition_masks"]
                    for i, pl in enumerate(ps):
                        if i < len(cs):
                            mask = ms[i] if i < len(ms) else 1
                            maybe_uninit_cond_map[pl] = (cs[i], mask)

        reads_before_rebind = self.compute_reads_before_rebind(join_bodies)

        # Initial entry state
        init_state = AbsState(
            env={},
            balance={},
            claims={},
            holder={},
            known_variant={},
            variant_disc_src={},
            outcome_disc_src={},
            cond_of={},
            maybe_uninit_unresolved=set(),
            maybe_uninit_released=set(),
            defined_locals=set(self.spec["args"]),
            frame_allocated=False,
        )
        borrowed_mask = self.spec["rc_borrowed_params"]
        for i, param in enumerate(self.spec["args"]):
            if not self.prog.is_rc(param):
                self.param_vids.append(None)
                continue
            if (borrowed_mask & (1 << i)) != 0:
                vid = self.new_val(param, always_live=True)
            else:
                vid = self.new_val(param)
                init_state.balance[vid] = 1
            init_state.env[param] = vid
            self.param_vids.append(vid)

        # Worklist: (stmt_id, state, defined_joins)
        work: list[tuple[int, AbsState, frozenset[int]]] = [(body, init_state, frozenset())]
        # Join visited tracking: jid -> {mode_key: list[bal_vec]}
        join_seen: dict[int, dict[Any, list[tuple[int, ...]]]] = {}
        steps = 0

        while work:
            cursor, state, def_joins = work.pop()
            while True:
                steps += 1
                if steps > self.MAX_STEPS:
                    # Safety bound; never silently drop findings already recorded
                    break
                self._cur_stmt = cursor
                stmt = self.stmts.get(cursor)
                if stmt is None:
                    self.fail("B-CFG-Missing", f"missing statement s{cursor}")
                    break

                k = stmt.tag
                s = stmt.value

                # Check frame_alloc ordering for reads/writes of frame dynamic locals
                if k != "dyn" or s["data"].tag != "frame_alloc":
                    reads_all, defs_all = stmt_reads_and_defs(stmt)
                    for lid in reads_all + defs_all:
                        dinfo = self.prog.local_dyn(lid)
                        if dinfo is not None and dinfo["storage"] in ("frame", "frame_callable"):
                            if has_frame_dyn and not state.frame_allocated:
                                self.fail(
                                    "B-Dyn-FrameOrder",
                                    f"dynamic {dinfo['storage']} local l{lid} used before dyn.frame_alloc",
                                )

                # Clear outcome discriminants unless consumed by switch or preserved by RC
                if state.outcome_disc_src:
                    consumes = k == "switch_stmt" and s["cond"] in state.outcome_disc_src
                    preserves = k in ("incref", "decref", "decref_if_initialized", "free")
                    if not consumes and not preserves:
                        state.outcome_disc_src.clear()

                # ---- Statement transfer functions ----
                if k == "init_uninitialized":
                    tgt = s["target"]
                    if self.prog.is_rc(tgt):
                        state.env.pop(tgt, None)
                        state.maybe_uninit_unresolved.discard(tgt)
                        state.maybe_uninit_released.discard(tgt)
                    state.defined_locals.add(tgt)
                    cursor = s["next"]

                elif k == "assign_literal":
                    tgt = s["target"]
                    val_t: structural.Tagged = s["value"]
                    if self.prog.is_rc(tgt):
                        is_immortal = val_t.tag in ("static_data", "bytes_literal", "str_literal")
                        vid = self.new_val(tgt, immortal=is_immortal)
                        if not is_immortal:
                            state.balance[vid] = 1
                        state.env[tgt] = vid
                    state.defined_locals.add(tgt)
                    cursor = s["next"]

                elif k == "assign_ref":
                    self.validate_residual_shell(state, s)
                    tgt = s["target"]
                    op = s["op"]
                    opk = op["kind"]
                    src = op["source"]
                    extra = s["extra"]
                    take_kind = extra["take_kind"] if extra else "none"
                    shell = list(extra["residual_shell_absent_fields"]) if extra else []

                    if opk == "local":
                        if tgt != src:
                            self._bind_local_alias(state, tgt, src)
                    elif opk == "discriminant":
                        src_vid = self.require_agg_repr(state, src)
                        state.outcome_disc_src.pop(tgt, None)
                        if src_vid is not None and self.values[src_vid].call_outcomes:
                            state.outcome_disc_src[tgt] = src_vid
                        if src_vid is not None:
                            state.variant_disc_src[tgt] = src_vid
                    elif opk == "field":
                        self.check_box_release_stamp(tgt, op, extra)
                        self.bind_payload_read(state, tgt, src, ("field", op["index"], 0), take_kind, None, shell)
                    elif opk == "tag_payload":
                        self.bind_payload_read(
                            state,
                            tgt,
                            src,
                            ("tag_payload", op["variant_index"], op["index"]),
                            take_kind,
                            op["tag_discriminant"],
                            shell,
                        )
                    elif opk == "tag_payload_struct":
                        self.check_box_release_stamp(tgt, op, extra)
                        self.bind_payload_read(
                            state,
                            tgt,
                            src,
                            ("tag_payload_struct", op["variant_index"], 0),
                            take_kind,
                            op["tag_discriminant"],
                            shell,
                        )
                    elif opk in ("list_reinterpret", "nominal"):
                        self._bind_same_value(state, tgt, src)
                    else:
                        self.fail("B-Own-UnknownRef", f"unknown RefOp {opk!r}")
                    state.defined_locals.add(tgt)
                    cursor = s["next"]

                elif k == "assign_call":
                    callee_id = s["proc"]
                    extra = s["extra"]
                    fplan = extra["frame_call"] if extra else "ordinary"
                    if fplan != "ordinary":
                        self.check_frame_call(fplan, callee_id, s["args"])
                    self._apply_call(state, s["target"], callee_id, s["args"], fplan != "ordinary")
                    state.defined_locals.add(s["target"])
                    cursor = s["next"]

                elif k == "assign_call_erased":
                    data = s["data"]
                    closure = data["closure"]
                    owner = data["reuse_source"] if data["reuse_source"] is not None else closure
                    c_vid = self.require_live(state, closure)
                    if c_vid is not None and self.values[c_vid].is_frame_callable:
                        if data["deferred"]:
                            self.fail("B-FrameFn-Call", f"frame callable l{closure} called deferred")
                        if data["reuse_closure"]:
                            self.fail("B-FrameFn-Call", f"frame callable l{closure} transferred via reuse_closure")
                    for a in data["args"]:
                        self.check_frame_callable_no_escape(state, a, "erased call arg")
                    pending_borrow = bool(data["deferred"]) and not bool(data["reuse_closure"])
                    owner_vid = None if pending_borrow else self.require_live(state, owner)
                    if pending_borrow:
                        self.consume_unit(state, c_vid, closure)
                    self._apply_erased_call_args(state, s["target"], data["args"])
                    if data["reuse_closure"]:
                        self.consume_unit(state, owner_vid, owner)
                    state.defined_locals.add(s["target"])
                    cursor = s["next"]

                elif k == "assign_packed_erased_fn":
                    data = s["data"]
                    cap = data["capture"]
                    reuse = data["reuse"]
                    is_frame = bool(data["frame"])
                    if cap is not None:
                        self.check_frame_callable_no_escape(state, cap, "closure capture")
                    if reuse is not None:
                        self.check_frame_callable_no_escape(state, reuse, "closure reuse")
                    cap_vid = self.require_live(state, cap) if cap is not None else None
                    reuse_vid = self.require_live(state, reuse) if reuse is not None else None
                    if is_frame:
                        if reuse is not None:
                            self.fail("B-FrameFn-Reuse", "frame assign_packed_erased_fn carries reuse allocation")
                        if self.prog.is_rc(s["target"]):
                            lenders = (cap_vid,) if cap_vid is not None else ()
                            vid = self.new_val(
                                s["target"],
                                always_live=(cap_vid is None),
                                is_frame_callable=True,
                                lenders=lenders,
                            )
                            state.env[s["target"]] = vid
                    else:
                        if self.prog.is_rc(s["target"]):
                            tvid = self.new_val(s["target"])
                            state.balance[tvid] = 1
                            state.env[s["target"]] = tvid
                            if cap is not None:
                                self.consume_into_holder(state, cap_vid, tvid)
                            if reuse is not None:
                                self.consume_unit(state, reuse_vid, reuse)
                        else:
                            if cap is not None:
                                self.consume_into_holder(state, cap_vid, None)
                            if reuse is not None:
                                self.consume_unit(state, reuse_vid, reuse)
                    state.defined_locals.add(s["target"])
                    cursor = s["next"]

                elif k == "assign_low_level":
                    self._apply_low_level(state, s)
                    state.defined_locals.add(s["target"])
                    cursor = s["next"]

                elif k in ("assign_list", "assign_struct", "assign_tag"):
                    if k == "assign_list":
                        ops = list(s["elems"])
                    elif k == "assign_struct":
                        ops = list(s["fields"])
                    else:
                        ops = [s["payload"]] if s["payload"] is not None else []
                    for o in ops:
                        self.check_frame_callable_no_escape(state, o, k)
                    self._apply_aggregate(state, s["target"], ops)
                    if k == "assign_tag" and self.prog.is_rc(s["target"]):
                        tvid = state.env.get(s["target"])
                        if tvid is not None:
                            state.known_variant[tvid] = s["discriminant"]
                            if s["target"] == self.current_return_local:
                                state.result_discriminant = s["discriminant"]
                    state.defined_locals.add(s["target"])
                    cursor = s["next"]

                elif k in ("store_struct", "store_tag"):
                    ops = list(s["fields"]) if k == "store_struct" else ([s["payload"]] if s["payload"] is not None else [])
                    for o in ops:
                        self.check_frame_callable_no_escape(state, o, k)
                    self.require_live(state, s["dest"])
                    op_vids = [self.require_live(state, o) for o in ops]
                    for o, ov in zip(ops, op_vids):
                        if self.prog.is_rc(o):
                            self.consume_into_holder(state, ov, None)
                    cursor = s["next"]

                elif k == "set_local":
                    tgt, val_l, mode = s["target"], s["value"], s["mode"]
                    if tgt != val_l:
                        self.check_frame_callable_no_escape(state, val_l, "set_local")
                        v = self.require_live(state, val_l)
                        if (
                            mode == "initialize_join_param"
                            and v is not None
                            and not self.values[v].immortal
                            and state.balance.get(v, 0) == 0
                            and self.try_claim(state, v)
                        ):
                            self._add_balance(state, v, 1)
                        if self.prog.is_rc(tgt) and v is not None:
                            state.env[tgt] = v
                            if tgt == self.current_return_local and v in state.known_variant:
                                state.result_discriminant = state.known_variant[v]
                    if mode == "initialize_join_param" and tgt in maybe_uninit_cond_map:
                        state.maybe_uninit_unresolved.add(tgt)
                        v = state.env.get(tgt)
                        if v is not None:
                            state.cond_of[v] = maybe_uninit_cond_map[tgt]
                    state.maybe_uninit_released.discard(tgt)
                    state.defined_locals.add(tgt)
                    cursor = s["next"]

                elif k == "debug":
                    self.require_live(state, s["message"])
                    cursor = s["next"]

                elif k == "expect":
                    self.require_live(state, s["condition"])
                    cursor = s["next"]

                elif k == "incref":
                    val_l = s["value"]
                    if not self.prog.is_rc(val_l):
                        self.fail("B-Own-IncrefNonRc", f"incref of non-refcounted local l{val_l}")
                    else:
                        self.check_dynamic_rc_helper(val_l, s["rc"])
                        v = self.require_live(state, val_l)
                        if v is not None:
                            if self.values[v].is_frame_callable:
                                self.fail("B-FrameFn-Rc", f"frame callable l{val_l} must not be incref'd")
                            else:
                                self._add_balance(state, v, s["count"])
                    cursor = s["next"]

                elif k == "decref":
                    self.check_dynamic_rc_helper(s["value"], s["rc"])
                    self.apply_release(state, s["value"])
                    cursor = s["next"]

                elif k == "free":
                    if self.prog.local_dyn(s["value"]) is not None:
                        self.fail("B-Dyn-Free", f"free of dynamic local l{s['value']}")
                    else:
                        v = state.env.get(s["value"])
                        if v is not None and self.values[v].immortal:
                            self.fail("B-Own-FreeImmortal", f"free of static/immortal local l{s['value']}")
                        else:
                            self.apply_release(state, s["value"])
                    cursor = s["next"]

                elif k == "decref_if_initialized":
                    self.require_live(state, s["cond"])
                    val_l = s["value"]
                    if not self.prog.is_rc(val_l):
                        self.fail("B-Own-ReleaseNonRc", f"decref_if_initialized of non-refcounted local l{val_l}")
                    else:
                        if val_l in state.maybe_uninit_released:
                            self.fail("B-Cond-DoubleRelease", f"conditional payload l{val_l} may already have been released")
                        if val_l in state.env:
                            self.apply_release(state, val_l)
                            state.env.pop(val_l, None)
                            state.maybe_uninit_released.add(val_l)
                        state.maybe_uninit_unresolved.discard(val_l)
                    cursor = s["next"]

                elif k == "dyn":
                    self._apply_dyn(state, s["target"], s["data"], frame_dyn_descs)
                    if s["target"] is not None:
                        state.defined_locals.add(s["target"])
                    cursor = s["next"]

                elif k == "switch_stmt":
                    self.require_live(state, s["cond"])
                    v_container = state.variant_disc_src.get(s["cond"])
                    known_v = state.known_variant.get(v_container) if v_container is not None else None
                    out_res = state.outcome_disc_src.get(s["cond"])
                    branches = s["branches"]
                    known_listed = False
                    for br in branches:
                        bval = br["value"]
                        if known_v is not None:
                            if bval != known_v:
                                continue
                            known_listed = True
                        bstate = state.clone()
                        bstate.outcome_disc_src.clear()
                        if v_container is not None and known_v is None:
                            bstate.known_variant[v_container] = bval
                        if out_res is not None:
                            self._replay_call_outcome(bstate, out_res, bval)
                        work.append((br["body"], bstate, def_joins))
                    if not known_listed:
                        dstate = state.clone()
                        dstate.outcome_disc_src.clear()
                        if v_container is not None and known_v is None:
                            sole = self._sole_default_variant(v_container, branches)
                            if sole is not None:
                                dstate.known_variant[v_container] = sole
                        if out_res is not None:
                            self._replay_default_call_outcome(dstate, out_res, branches)
                        work.append((s["default_branch"], dstate, def_joins))
                    break

                elif k == "switch_initialized_payload":
                    self.require_live(state, s["cond"])
                    pl = s["payload"]
                    if self.prog.is_rc(pl):
                        if pl in state.maybe_uninit_released:
                            self.fail("B-Cond-UseAfterRelease", f"switch_initialized_payload reads l{pl} after conditional release")
                        pvid = state.env.get(pl)
                        if pvid is not None and pvid in state.cond_of:
                            expected_cond = state.cond_of[pvid]
                            actual_cond = (s["cond"], s["cond_mask"])
                            if expected_cond != actual_cond:
                                self.fail(
                                    "B-Cond-Mismatch",
                                    f"switch_initialized_payload cond l{actual_cond[0]}/0x{actual_cond[1]:x} != l{expected_cond[0]}/0x{expected_cond[1]:x}",
                                )
                            init_st = state.clone()
                            init_st.cond_of.pop(pvid, None)
                            init_st.maybe_uninit_unresolved.discard(pl)
                            work.append((s["initialized_branch"], init_st, def_joins))

                            uninit_st = state.clone()
                            uninit_st.balance.pop(pvid, None)
                            uninit_st.cond_of.pop(pvid, None)
                            uninit_st.env.pop(pl, None)
                            uninit_st.maybe_uninit_unresolved.discard(pl)
                            work.append((s["uninitialized_branch"], uninit_st, def_joins))
                            break
                        target_br = s["initialized_branch"] if pvid is not None else s["uninitialized_branch"]
                        bstate = state.clone()
                        bstate.maybe_uninit_unresolved.discard(pl)
                        work.append((target_br, bstate, def_joins))
                        break
                    work.append((s["initialized_branch"], state.clone(), def_joins))
                    work.append((s["uninitialized_branch"], state.clone(), def_joins))
                    break

                elif k == "str_match":
                    sv = self.require_live(state, s["source"])
                    mst = state.clone()
                    for stp in s["data"]["steps"]:
                        if stp["capture"].tag == "view":
                            cl = stp["capture"].value
                            if self.prog.is_rc(cl) and sv is not None:
                                mst.env[cl] = sv
                            mst.defined_locals.add(cl)
                    work.append((s["on_match"], mst, def_joins))
                    work.append((s["on_miss"], state.clone(), def_joins))
                    break

                elif k == "str_match_set":
                    sv = self.require_live(state, s["source"])
                    for arm in s["arms"]:
                        mst = state.clone()
                        for stp in arm["steps"]:
                            if stp["capture"].tag == "view":
                                cl = stp["capture"].value
                                if self.prog.is_rc(cl) and sv is not None:
                                    mst.env[cl] = sv
                                mst.defined_locals.add(cl)
                        work.append((arm["on_match"], mst, def_joins))
                    work.append((s["on_miss"], state.clone(), def_joins))
                    break

                elif k == "join":
                    jid = s["id"]
                    ex = s["extra"]
                    if ex is not None:
                        for pl in ex["maybe_uninitialized_params"]:
                            state.maybe_uninit_unresolved.add(pl)
                            state.maybe_uninit_released.discard(pl)
                    def_joins = def_joins | frozenset({jid})
                    cursor = s["remainder"]

                elif k == "jump":
                    jid = s["target"]
                    if jid not in def_joins:
                        self.fail("B-Join-Undef", f"jump to join j{jid} before its definition")
                        break
                    if self.current_return_local is not None:
                        body_stmt = self.stmts.get(join_bodies[jid])
                        if body_stmt is not None and body_stmt.tag == "ret" and body_stmt.value["value"] == self.current_return_local:
                            self._apply_proc_outcome_restitution(state)

                    rel = reads_before_rebind.get(jid, frozenset())
                    mode_key, bal_vec, _ = self.summarize_for_join(state, rel)
                    jtable = join_seen.setdefault(jid, {})
                    prev_bals = jtable.setdefault(mode_key, [])
                    if bal_vec in prev_bals:
                        break
                    # Check Dickson growth (strictly increasing pointwise balance -> leak per iteration)
                    greater_count = sum(
                        1
                        for pb in prev_bals
                        if len(pb) == len(bal_vec)
                        and all(a >= b for a, b in zip(bal_vec, pb))
                        and any(a > b for a, b in zip(bal_vec, pb))
                    )
                    if greater_count >= self.GROWTH_THRESHOLD:
                        self.fail("B-Join-Growth", f"unbounded per-iteration ownership growth at join j{jid}")
                        break
                    if sum(len(v) for v in jtable.values()) >= self.MAX_JOIN_STATES:
                        break
                    prev_bals.append(bal_vec)

                    # Build clean state for join body
                    jstate = state.clone()
                    jex = join_extra_map.get(jid)
                    if jex is not None:
                        for pl in jex["maybe_uninitialized_params"]:
                            jstate.maybe_uninit_unresolved.discard(pl)
                            jstate.maybe_uninit_released.discard(pl)
                    work.append((join_bodies[jid], jstate, def_joins))
                    break

                elif k == "ret":
                    val_l = s["value"]
                    self.check_frame_callable_no_escape(state, val_l, "ret")
                    if self.proc_outcomes:
                        self._apply_proc_outcome_restitution(state)
                    if self.prog.is_rc(val_l):
                        v = self.require_live(state, val_l)
                        if not self.spec["rc_ret_borrowed"]:
                            self.consume_unit(state, v, val_l)
                    self.check_leaks(state)
                    break

                elif k == "crash":
                    ex = s["extra"]
                    if ex is not None and ex["failed_value"] is not None:
                        # Inserted post-ARC by `comptime_value_guards`; does not release live frame locals
                        self.stats.comptime_guard_crashes += 1
                        break
                    msg = s["msg"]
                    if msg.tag == "local" and self.prog.is_rc(msg.value):
                        v = self.require_live(state, msg.value)
                        self.consume_unit(state, v, msg.value)
                    self.check_leaks(state)
                    break

                elif k == "expect_err":
                    msg_l = s["message"]
                    if self.prog.is_rc(msg_l):
                        v = self.require_live(state, msg_l)
                        self.consume_unit(state, v, msg_l)
                    self.check_leaks(state)
                    break

                elif k in ("runtime_error", "comptime_exhaustiveness_failed"):
                    self.check_leaks(state)
                    break

                else:
                    self.fail("B-Own-UnknownStmt", f"unhandled CFStmt {k!r}")
                    break

        return self.findings

    # -- Statement transfer helpers ----------------------------------------

    def _bind_local_alias(self, state: AbsState, tgt: int, src: int) -> None:
        slay = self.prog.layout_idx(src)
        tlay = self.prog.layout_idx(tgt)
        if self.prog.is_rc(src) and tlay == slay and self.prog.is_inline_aggregate_repr(src):
            sv = self.require_agg_repr(state, src)
        elif self.prog.is_list_repr(src) and self.prog.is_list_repr(tgt):
            sv = self.require_list_repr(state, src)
        else:
            sv = self.require_live(state, src)
        if not self.prog.is_rc(tgt):
            return
        if sv is None:
            self.fail("B-Own-AliasNonRc", f"alias into refcounted l{tgt} from non-refcounted/unbound l{src}")
            return
        state.env[tgt] = sv

    def _bind_same_value(self, state: AbsState, tgt: int, src: int) -> None:
        if self.prog.is_list_repr(src) and self.prog.is_list_repr(tgt):
            sv = self.require_list_repr(state, src)
        else:
            sv = self.require_live(state, src)
        if not self.prog.is_rc(tgt):
            return
        if sv is None:
            self.fail("B-Own-AliasNonRc", f"reinterpret into refcounted l{tgt} from non-refcounted/unbound l{src}")
            return
        state.env[tgt] = sv

    def _apply_call(
        self,
        state: AbsState,
        target: int,
        callee_id: int,
        args: list[int],
        replaces_frame: bool,
    ) -> None:
        callee = self.prog.procs[callee_id]["spec"]
        borrowed_mask = callee["rc_borrowed_params"]
        ret_borrowed = bool(callee["rc_ret_borrowed"])
        ret_lenders = callee["rc_ret_lenders"]
        nonesc_mask = callee["nonescaping_fn_params"]
        raw_out = callee.get("rc_outcomes", [])
        outcomes = tuple((raw_out[i], raw_out[i + 1]) for i in range(0, len(raw_out) - 1, 2))
        restitutable_mask = 0
        for _, m in outcomes:
            restitutable_mask |= m

        arg_vids: list[int | None] = []
        for i, a in enumerate(args):
            v = self.require_live(state, a)
            arg_vids.append(v)
            if v is not None and self.values[v].is_frame_callable:
                if replaces_frame:
                    self.fail("B-FrameFn-Escape", f"frame callable l{a} passed to frame-replacing call p{callee_id}")
                elif i >= 64 or (nonesc_mask & (1 << i)) == 0:
                    self.fail("B-FrameFn-Escape", f"frame callable l{a} passed to escaping param {i} of p{callee_id}")

        receipts: list[tuple[int | None, tuple[tuple[str, Any], ...]]] = []
        for i, a in enumerate(args):
            v = arg_vids[i]
            if not self.prog.is_rc(a):
                receipts.append((None, ()))
                continue
            is_borrowed = i < 64 and (borrowed_mask & (1 << i)) != 0
            if is_borrowed or (v is not None and self.values[v].is_frame_callable):
                receipts.append((v, ()))
            else:
                if i < 64 and (restitutable_mask & (1 << i)) != 0:
                    muts: list[tuple[str, Any]] = []
                    self.consume_unit(state, v, a, mutations=muts)
                    receipts.append((v, tuple(muts)))
                else:
                    self.consume_unit(state, v, a)
                    receipts.append((v, ()))

        if self.prog.is_rc(target):
            if ret_borrowed:
                lenders: list[int] = []
                for i, a in enumerate(args):
                    if i < 64 and (ret_lenders & (1 << i)) != 0 and self.prog.is_rc(a):
                        av = arg_vids[i]
                        if av is not None:
                            lenders.append(av)
                tvid = self.new_val(target, lenders=tuple(lenders), always_live=(len(lenders) == 0))
            else:
                tvid = self.new_val(target)
                state.balance[tvid] = 1
            if outcomes:
                self.values[tvid].call_outcomes = outcomes
                self.values[tvid].call_receipts = tuple(receipts)
            state.env[target] = tvid

    def _apply_erased_call_args(self, state: AbsState, target: int, args: list[int]) -> None:
        arg_vids = [self.require_live(state, a) for a in args]
        for a, av in zip(args, arg_vids):
            if self.prog.is_rc(a):
                self.consume_unit(state, av, a)
        if self.prog.is_rc(target):
            tvid = self.new_val(target)
            state.balance[tvid] = 1
            state.env[target] = tvid

    def _apply_low_level(self, state: AbsState, assign: dict[str, Any]) -> None:
        op = assign["op"]
        args: list[int] = list(assign["args"])
        rc_eff: dict[str, Any] = assign["rc_effect"]
        extra = assign["extra"]
        target = assign["target"]

        if op in DEAD_LENDER_OPS:
            self.fail("B-Own-DeadLender", f"post-ARC LIR retained consuming {op}")

        if op == "erased_capture_take":
            if (
                self.spec["abi"] not in ("erased_callable", "erased_record")
                or len(args) != 2
                or self.spec["erased_capture_arg"] != args[0]
                or self.spec["erased_reuse_arg"] != args[1]
                or not self.prog.is_rc(target)
            ):
                self.fail("B-Erased-CapTake", "erased_capture_take violates erased worker capture/reuse ABI")

        # Validate RcEffect bitmasks against arg count
        for mname in (
            "may_runtime_uniqueness_check_args",
            "consume_args",
            "result_aliases_consumed_args",
            "retain_args",
            "result_borrows_args",
            "result_shares_args",
            "args_stored_into",
        ):
            mask = rc_eff[mname]
            if mask != 0 and mask.bit_length() > len(args):
                self.fail("B-Own-MaskBounds", f"low-level {op} RcEffect.{mname}=0x{mask:x} exceeds {len(args)} args")

        if extra is not None and extra["unique_args"] != 0:
            uargs = extra["unique_args"]
            if (uargs & ~rc_eff["may_runtime_uniqueness_check_args"]) != 0:
                self.fail("B-Own-UniqueMask", f"low-level {op} unique_args=0x{uargs:x} outside runtime-checked mask")

        consumes = rc_eff["consume_args"]
        arg_vids: list[int | None] = [None] * len(args)

        # Consumed args settled first
        for i, a in enumerate(args):
            self.check_frame_callable_no_escape(state, a, f"low-level {op}")
            if i < 64 and (consumes & (1 << i)) != 0:
                v = self.require_live(state, a)
                arg_vids[i] = v
                if self.prog.is_rc(a):
                    self.consume_unit(state, v, a)

        for i, a in enumerate(args):
            if i < 64 and (consumes & (1 << i)) != 0:
                continue
            repr_only = (i == 0 and op in REPRESENTATION_ONLY_ARG0_OPS and self.prog.is_list_repr(a))
            arg_vids[i] = self.require_list_repr(state, a) if repr_only else self.require_live(state, a)

        tvid: int | None = None
        if self.prog.is_rc(target):
            if rc_eff["retain_result"]:
                lenders = tuple(
                    arg_vids[i]
                    for i, a in enumerate(args)
                    if self.prog.is_rc(a) and arg_vids[i] is not None
                )
                tvid = self.new_val(target, lenders=lenders, always_live=(len(lenders) == 0))
            else:
                tvid = self.new_val(target)
                state.balance[tvid] = 1
            state.env[target] = tvid

        retains = rc_eff["retain_args"]
        for i, a in enumerate(args):
            if i < 64 and (retains & (1 << i)) != 0 and self.prog.is_rc(a):
                self.consume_into_holder(state, arg_vids[i], tvid)

    def _apply_aggregate(self, state: AbsState, target: int, operands: list[int]) -> None:
        op_vids = [self.require_live(state, o) for o in operands]
        tvid: int | None = None
        if self.prog.is_rc(target):
            tvid = self.new_val(target)
            state.balance[tvid] = 1
            state.env[target] = tvid
        for o, ov in zip(operands, op_vids):
            if self.prog.is_rc(o):
                self.consume_into_holder(state, ov, tvid)

    def _apply_dyn(
        self,
        state: AbsState,
        target: int | None,
        op: structural.Tagged,
        frame_dyn_descs: set[int],
    ) -> None:
        tag = op.tag
        v = op.value
        if target is None and tag != "frame_alloc":
            self.fail("B-Dyn-Target", f"dyn.{tag} has no target")
            return
        if target is not None and tag == "frame_alloc":
            self.fail("B-Dyn-Target", "dyn.frame_alloc must not have a target")
            return

        if tag == "frame_alloc":
            if state.frame_allocated:
                self.fail("B-Dyn-FrameAlloc", "duplicate dyn.frame_alloc on same path")
            for desc in sorted(frame_dyn_descs):
                if desc not in state.defined_locals:
                    self.fail("B-Dyn-DescOrder", f"frame dynamic descriptor l{desc} not defined before dyn.frame_alloc")
            state.frame_allocated = True
            return

        # Storage discipline on view targets
        if target is not None:
            tdyn = self.prog.local_dyn(target)
            if tdyn is not None and tdyn["storage"] == "view":
                if tag not in ("view", "field_addr", "list_item_addr", "box_payload_addr", "tag_payload_addr"):
                    self.fail("B-Dyn-ViewDef", f"view dynamic local l{target} defined by dyn.{tag}")
            if tdyn is not None and tdyn["storage"] == "frame_callable":
                self.fail("B-Dyn-FrameCallable", f"frame_callable storage l{target} cannot be direct target of dyn.{tag}")

        operands = dyn_op_operands(op)
        own_kind, own_local = dyn_op_ownership(op)

        # Frame-callable closure checks
        if tag == "closure" and v["frame"] is not None:
            frame_loc = v["frame"]
            cap_loc = v["capture"]
            if v["reuse"] is not None:
                self.fail("B-FrameFn-Reuse", "frame dyn.closure carries reuse allocation")
            fdyn = self.prog.local_dyn(frame_loc)
            cdyn = self.prog.local_dyn(cap_loc)
            if fdyn is None or fdyn["storage"] != "frame_callable":
                self.fail("B-Dyn-FrameCallable", f"frame dyn.closure storage l{frame_loc} is not frame_callable")
            if cdyn is None or cdyn["storage"] != "frame" or (fdyn is not None and cdyn["desc"] != fdyn["desc"]):
                self.fail("B-Dyn-FrameCallable", f"frame dyn.closure capture l{cap_loc} must be frame dynamic with matching desc")
            self.check_frame_callable_no_escape(state, cap_loc, "dyn.closure capture")
            cap_vid = self.require_live(state, cap_loc)
            if target is not None and self.prog.is_rc(target):
                lenders = (cap_vid,) if cap_vid is not None else ()
                tvid = self.new_val(target, always_live=(cap_vid is None), is_frame_callable=True, lenders=lenders)
                state.env[target] = tvid
            return

        # Check all operands live
        for o in operands:
            self.require_live(state, o)

        if own_kind == "borrow_component":
            assert target is not None and own_local is not None
            if not self.prog.is_rc(target):
                return
            if not self.prog.is_rc(own_local):
                tvid = self.new_val(target, always_live=True)
            else:
                bvid = state.env[own_local]
                tvid = self.new_val(target, immortal=self.values[bvid].immortal, lenders=(bvid,))
            state.env[target] = tvid

        elif own_kind == "alias":
            assert target is not None and own_local is not None
            if target == own_local:
                self.fail("B-Dyn-SelfCopy", f"dyn.copy copies local l{own_local} into itself")
                return
            if not self.prog.is_rc(own_local):
                if self.prog.is_rc(target):
                    tvid = self.new_val(target)
                    state.balance[tvid] = 1
                    state.env[target] = tvid
                return
            self._bind_same_value(state, target, own_local)

        elif own_kind == "construct":
            assert target is not None
            for o in operands:
                self.check_frame_callable_no_escape(state, o, f"dyn.{tag}")
            if tag == "record_update":
                orig = v["base"]
                if self.prog.is_rc(orig):
                    self.consume_unit(state, state.env.get(orig), orig)
                self._apply_aggregate(state, target, operands[1:])
            else:
                self._apply_aggregate(state, target, operands)
            if tag == "tag" and self.prog.is_rc(target) and v["discriminant"].tag == "immediate":
                tvid = state.env.get(target)
                if tvid is not None:
                    disc = v["discriminant"].value
                    state.known_variant[tvid] = disc
                    if target == self.current_return_local:
                        state.result_discriminant = disc

        elif own_kind == "borrow_operands":
            assert target is not None
            if self.prog.is_rc(target):
                is_imm = tag == "table_entry"
                tvid = self.new_val(target, immortal=is_imm)
                if not is_imm:
                    state.balance[tvid] = 1
                state.env[target] = tvid

        elif own_kind == "call_erased":
            assert target is not None
            closure = v["closure"]
            owner = v["reuse_source"] if v["reuse_source"] is not None else closure
            c_vid = state.env.get(closure)
            if c_vid is not None and self.values[c_vid].is_frame_callable:
                if v["deferred"]:
                    self.fail("B-FrameFn-Call", f"frame callable l{closure} called deferred via dyn.call_erased")
                if v["reuse_closure"]:
                    self.fail("B-FrameFn-Call", f"frame callable l{closure} transferred via dyn.call_erased reuse_closure")
            if v["args"] is not None:
                self.check_frame_callable_no_escape(state, v["args"], "dyn.call_erased args")
            if v["reuse_closure"]:
                ov = self.require_live(state, owner)
                if self.prog.is_rc(owner):
                    self.consume_unit(state, ov, owner)
            elif v["deferred"]:
                cv = self.require_live(state, closure)
                if self.prog.is_rc(closure):
                    self.consume_unit(state, cv, closure)
            else:
                self.require_live(state, owner)
            if v["args"] is not None and self.prog.is_rc(v["args"]):
                self.consume_unit(state, state.env.get(v["args"]), v["args"])
            if self.prog.is_rc(target):
                tvid = self.new_val(target)
                state.balance[tvid] = 1
                state.env[target] = tvid

    def _sole_default_variant(self, vid: int, branches: list[dict[str, Any]]) -> int | None:
        lay = self.prog.layout_of(self.values[vid].origin)
        if lay["tag"] != "tag_union":
            return None
        n = len(lay["detail"].value["variants"])
        if n == 0 or len(branches) != n - 1:
            return None
        seen = {b["value"] for b in branches}
        rem = [i for i in range(n) if i not in seen]
        return rem[0] if len(rem) == 1 else None

    def _replay_call_outcome(self, state: AbsState, result_vid: int, disc: int) -> None:
        info = self.values[result_vid]
        for od, mask in info.call_outcomes:
            if od == disc:
                self._undo_restituted(state, info, mask)
                return

    def _replay_default_call_outcome(self, state: AbsState, result_vid: int, branches: list[dict[str, Any]]) -> None:
        info = self.values[result_vid]
        listed = {b["value"] for b in branches}
        rem = [mask for od, mask in info.call_outcomes if od not in listed]
        if len(rem) == 1:
            self._undo_restituted(state, info, rem[0])

    def _undo_restituted(self, state: AbsState, info: ValueInfo, mask: int) -> None:
        for pos in range(len(info.call_receipts)):
            if (mask & (1 << pos)) == 0:
                continue
            _, muts = info.call_receipts[pos]
            for mkind, payload in reversed(muts):
                if mkind == "balance":
                    vid, before, after = payload
                    self._add_balance(state, vid, before - after)
                elif mkind == "claim":
                    vid, slot, delta = payload
                    state.add_claim(vid, slot, -delta)

    def _apply_proc_outcome_restitution(self, state: AbsState) -> None:
        if not self.proc_outcomes or state.result_discriminant is None:
            return
        mask = self.proc_outcomes.get(state.result_discriminant, 0)
        for pos, pvid in enumerate(self.param_vids):
            if pvid is not None and (mask & (1 << pos)) != 0:
                # Restituted parameter returns its owned unit to the caller
                if state.balance.get(pvid, 0) < 1:
                    self.fail("B-Outcome-Restitute", f"restituted param {pos} lacks owned unit at return")
                else:
                    self._add_balance(state, pvid, -1)


# ---------------------------------------------------------------------------
# Symbolic Refcounted Heap Machine (for root procedures)
# ---------------------------------------------------------------------------


@dataclass
class HeapCell:
    cid: int
    kind: str  # "str", "list", "box", "closure", "dyn_box", "dyn_list"
    rc: int  # 0 => static/immortal, >0 => live heap, -1 => freed, -2 => moved/reused
    payload: Any  # tuple/list of HVal, or ("closure", proc_id, capture_val, frame_bool)
    forwarded_to: int | None = None


@dataclass(frozen=True)
class HVal:
    kind: str  # "scalar", "cell", "struct", "tag", "dyn_record", "dyn_tag", "uninit", "ptr", "frame_closure"
    val: Any = None


class HeapState:
    def __init__(self, cells: dict[int, HeapCell] | None = None, next_cid: int = 1):
        self.cells: dict[int, HeapCell] = cells if cells is not None else {}
        self.next_cid = next_cid
        self.reuse_moved: set[int] = set()

    def clone(self) -> HeapState:
        cloned = {
            cid: HeapCell(c.cid, c.kind, c.rc, c.payload, c.forwarded_to)
            for cid, c in self.cells.items()
        }
        hs = HeapState(cloned, self.next_cid)
        hs.reuse_moved = set(self.reuse_moved)
        return hs

    def alloc(self, kind: str, payload: Any, *, static: bool = False) -> HVal:
        cid = self.next_cid
        self.next_cid += 1
        self.cells[cid] = HeapCell(cid=cid, kind=kind, rc=(0 if static else 1), payload=payload)
        return HVal("cell", cid)


class HeapMachine:
    """Symbolic refcounted heap simulator for root procedures (concrete + .boxy)."""

    MAX_STEPS_PER_PATH = 20_000
    MAX_PATHS_PER_ROOT = 12

    def __init__(self, prog: LirProgram, stats: ProgramStats):
        self.prog = prog
        self.stats = stats
        self.findings: list[Finding] = []

    def fail(self, rule: str, pid: int, sid: int | None, msg: str) -> None:
        f = Finding(rule=rule, proc_id=pid, proc_name=self.prog.proc_name(pid), stmt_id=sid, message=msg)
        if not any(x.rule == f.rule and x.proc_id == f.proc_id and x.stmt_id == f.stmt_id and x.message == f.message for x in self.findings):
            self.findings.append(f)

    def _walk_top_cells(self, hv: HVal, out: list[int]) -> None:
        if hv.kind == "cell":
            out.append(hv.val)
        elif hv.kind in ("struct", "dyn_record"):
            fields, absent = hv.val
            for idx, fv in fields.items():
                if idx not in absent:
                    self._walk_top_cells(fv, out)
        elif hv.kind in ("tag", "dyn_tag"):
            _, payload = hv.val
            if payload is not None:
                if isinstance(payload, tuple):
                    for pv in payload:
                        self._walk_top_cells(pv, out)
                else:
                    self._walk_top_cells(payload, out)

    def _incref(self, heap: HeapState, hv: HVal, count: int, pid: int, sid: int) -> bool:
        cids: list[int] = []
        self._walk_top_cells(hv, cids)
        for cid in cids:
            cell = heap.cells.get(cid)
            if cell is None:
                continue
            if cell.rc == 0:
                continue  # static
            if cell.rc == -2:
                self.fail("B-Heap-StaleReuse", pid, sid, f"incref on cell c{cid} after in-place reuse")
                return False
            if cell.rc < 0:
                self.fail("B-Heap-UseAfterFree", pid, sid, f"incref on freed cell c{cid}")
                return False
            cell.rc += count
        return True

    def _decref(self, heap: HeapState, hv: HVal, pid: int, sid: int, *, free_only: bool = False) -> bool:
        cids: list[int] = []
        self._walk_top_cells(hv, cids)
        work = list(cids)
        while work:
            cid = work.pop()
            cell = heap.cells.get(cid)
            if cell is None or cell.rc == 0:
                continue
            if cell.rc == -2:
                self.fail("B-Heap-StaleReuse", pid, sid, f"decref on cell c{cid} after in-place reuse")
                return False
            if cell.rc < 0:
                self.fail("B-Heap-DoubleFree", pid, sid, f"double-free of cell c{cid}")
                return False
            cell.rc -= 1
            if cell.rc == 0:
                cell.rc = -1
                if not free_only:
                    self._collect_children(cell, work)
        return True

    def _collect_children(self, cell: HeapCell, out: list[int]) -> None:
        if cell.kind in ("list", "dyn_list") and isinstance(cell.payload, list):
            for el in cell.payload:
                if isinstance(el, HVal):
                    self._walk_top_cells(el, out)
        elif cell.kind in ("box", "dyn_box") and isinstance(cell.payload, HVal):
            self._walk_top_cells(cell.payload, out)
        elif cell.kind == "closure" and isinstance(cell.payload, tuple):
            _, cap_val = cell.payload
            if isinstance(cap_val, HVal):
                self._walk_top_cells(cap_val, out)

    def _read_live(self, heap: HeapState, hv: HVal, pid: int, sid: int) -> bool:
        cids: list[int] = []
        self._walk_top_cells(hv, cids)
        for cid in cids:
            cell = heap.cells.get(cid)
            if cell is None or cell.rc == 0:
                continue
            if cell.rc == -2:
                self.fail("B-Heap-StaleReuse", pid, sid, f"read of cell c{cid} after in-place reuse")
                return False
            if cell.rc < 0:
                self.fail("B-Heap-UseAfterFree", pid, sid, f"use-after-free of cell c{cid}")
                return False
        return True

    def _reachable_cells(self, heap: HeapState, hv: HVal) -> set[int]:
        seen: set[int] = set()
        stack: list[int] = []
        self._walk_top_cells(hv, stack)
        while stack:
            cid = stack.pop()
            if cid in seen:
                continue
            seen.add(cid)
            cell = heap.cells.get(cid)
            if cell is not None and cell.rc > 0:
                self._collect_children(cell, stack)
        return seen

    def _static_val(self, heap: HeapState, slot: int) -> HVal:
        sd = self.prog.static_data.get(slot)
        if sd is None:
            return heap.alloc("str", None, static=True)
        lay = self.prog.layouts[sd["layout_idx"]]
        tag = lay["tag"]
        kind = sd["kind"]
        if kind.tag == "callable":
            return heap.alloc("closure", (kind.value, HVal("scalar", None)), static=True)
        if kind.tag == "parts":
            pk = kind.value["kind"]
            children = kind.value["children"]
            if pk.tag == "word":
                return HVal("scalar", pk.value)
            if pk.tag == "callable":
                cap = self._static_val(heap, children[0]) if children else HVal("scalar", None)
                return heap.alloc("closure", (pk.value, cap), static=True)
            if pk.tag == "product":
                return HVal("struct", ({i: self._static_val(heap, c) for i, c in enumerate(children)}, frozenset()))
            if pk.tag == "tag":
                pl = self._static_val(heap, children[0]) if children else None
                return HVal("tag", (pk.value, pl))
            if pk.tag == "list":
                return heap.alloc("list", [self._static_val(heap, c) for c in children], static=True)
            if pk.tag == "box":
                pl = self._static_val(heap, children[0]) if children else HVal("scalar", None)
                return heap.alloc("box", pl, static=True)
        if tag in ("zst", "box_of_zst"):
            return HVal("zst")
        if tag in ("list", "list_of_zst"):
            return heap.alloc("list", [], static=True)
        if tag == "box":
            return heap.alloc("box", HVal("scalar", None), static=True)
        if tag == "erased_callable":
            return heap.alloc("closure", (None, HVal("scalar", None)), static=True)
        if tag == "scalar" and lay["detail"].tag == "str":
            return heap.alloc("str", None, static=True)
        return HVal("scalar", None)

    def run_root(self, root_pid: int) -> None:
        proc = self.prog.procs.get(root_pid)
        if proc is None or proc["spec"]["body"] is None or proc["spec"]["is_static_initializer"]:
            return
        if proc["spec"]["args"]:
            return  # Only parameterless roots
        self.stats.heap_roots_run += 1
        heap = HeapState()
        frames: list[tuple[int, int, dict[int, HVal], dict[int, int], int | None, int]] = [
            (root_pid, proc["spec"]["body"], {}, {}, None, 0)
        ]
        # Explore up to MAX_PATHS_PER_ROOT paths via DFS stack of (heap, call_stack, steps)
        paths_done = 0
        work: list[tuple[HeapState, list[Any], int]] = [(heap, frames, 0)]
        while work and paths_done < self.MAX_PATHS_PER_ROOT:
            cur_heap, stack, steps = work.pop()
            finished = False
            while stack and steps < self.MAX_STEPS_PER_PATH:
                steps += 1
                pid, sid, env, joins, ret_target, ret_next = stack[-1]
                stmts = self.prog.proc_stmts[pid]
                stmt = stmts.get(sid)
                if stmt is None:
                    break
                k = stmt.tag
                s = stmt.value

                def advance(nxt: int) -> None:
                    stack[-1] = (pid, nxt, env, joins, ret_target, ret_next)

                if k == "init_uninitialized":
                    env[s["target"]] = HVal("uninit")
                    advance(s["next"])
                elif k == "assign_literal":
                    tv: structural.Tagged = s["value"]
                    if tv.tag in ("i64_literal", "i128_literal"):
                        env[s["target"]] = HVal("scalar", tv.value["value"])
                    elif tv.tag == "str_literal":
                        env[s["target"]] = cur_heap.alloc("str", tv.value, static=True)
                    elif tv.tag == "bytes_literal":
                        env[s["target"]] = cur_heap.alloc("list", [], static=True)
                    elif tv.tag == "static_data":
                        env[s["target"]] = self._static_val(cur_heap, tv.value["id"])
                    else:
                        env[s["target"]] = HVal("scalar", None)
                    advance(s["next"])
                elif k == "assign_ref":
                    op = s["op"]
                    opk = op["kind"]
                    src_v = env.get(op["source"], HVal("scalar", None))
                    ex = s["extra"]
                    absent = frozenset(ex["residual_shell_absent_fields"]) if ex else frozenset()
                    if opk in ("local", "nominal", "list_reinterpret"):
                        if absent and src_v.kind in ("struct", "dyn_record"):
                            fields, old_abs = src_v.val
                            env[s["target"]] = HVal(src_v.kind, (fields, old_abs | absent))
                        else:
                            env[s["target"]] = src_v
                    elif opk == "discriminant":
                        if src_v.kind in ("tag", "dyn_tag"):
                            env[s["target"]] = HVal("scalar", src_v.val[0])
                        else:
                            env[s["target"]] = HVal("scalar", None)
                    elif opk == "field":
                        if src_v.kind in ("struct", "dyn_record"):
                            fields, old_abs = src_v.val
                            if op["index"] in old_abs:
                                self.fail("B-Heap-ReadAbsentField", pid, sid, f"read absent field {op['index']} from residual shell l{op['source']}")
                                break
                            fv = fields.get(op["index"], HVal("scalar", None))
                            if absent and fv.kind in ("struct", "dyn_record"):
                                f2, a2 = fv.val
                                env[s["target"]] = HVal(fv.kind, (f2, a2 | absent))
                            else:
                                env[s["target"]] = fv
                        else:
                            env[s["target"]] = HVal("scalar", None)
                    elif opk in ("tag_payload", "tag_payload_struct"):
                        if src_v.kind in ("tag", "dyn_tag"):
                            pl = src_v.val[1]
                            if opk == "tag_payload" and isinstance(pl, tuple):
                                env[s["target"]] = pl[op["index"]] if op["index"] < len(pl) else HVal("scalar", None)
                            elif opk == "tag_payload" and pl is not None and pl.kind in ("struct", "dyn_record"):
                                env[s["target"]] = pl.val[0].get(op["index"], HVal("scalar", None))
                            else:
                                env[s["target"]] = pl if isinstance(pl, HVal) else HVal("scalar", None)
                        else:
                            env[s["target"]] = HVal("scalar", None)
                    advance(s["next"])
                elif k == "assign_list":
                    els = [env.get(l, HVal("scalar", None)) for l in s["elems"]]
                    env[s["target"]] = cur_heap.alloc("list", els) if self.prog.is_rc(s["target"]) else HVal("scalar", None)
                    advance(s["next"])
                elif k == "assign_struct":
                    if self.prog.layout_tag(s["target"]) == "zst":
                        env[s["target"]] = HVal("zst")
                    else:
                        fields = {i: env.get(l, HVal("scalar", None)) for i, l in enumerate(s["fields"])}
                        env[s["target"]] = HVal("struct", (fields, frozenset()))
                    advance(s["next"])
                elif k == "assign_tag":
                    pl = env.get(s["payload"], HVal("scalar", None)) if s["payload"] is not None else None
                    env[s["target"]] = HVal("tag", (s["discriminant"], pl))
                    advance(s["next"])
                elif k in ("store_struct", "store_tag"):
                    # In-place store into caller slot (return_slot)
                    advance(s["next"])
                elif k == "set_local":
                    env[s["target"]] = env.get(s["value"], HVal("scalar", None))
                    advance(s["next"])
                elif k == "incref":
                    if not self._incref(cur_heap, env.get(s["value"], HVal("scalar", None)), s["count"], pid, sid):
                        break
                    advance(s["next"])
                elif k == "decref":
                    if not self._decref(cur_heap, env.get(s["value"], HVal("scalar", None)), pid, sid):
                        break
                    advance(s["next"])
                elif k == "free":
                    if not self._decref(cur_heap, env.get(s["value"], HVal("scalar", None)), pid, sid, free_only=True):
                        break
                    advance(s["next"])
                elif k == "decref_if_initialized":
                    hv = env.get(s["value"], HVal("uninit"))
                    if hv.kind != "uninit":
                        if not self._decref(cur_heap, hv, pid, sid):
                            break
                        env[s["value"]] = HVal("uninit")
                    advance(s["next"])
                elif k == "assign_packed_erased_fn":
                    d = s["data"]
                    cap = env.get(d["capture"], HVal("scalar", None)) if d["capture"] is not None else HVal("scalar", None)
                    if d["reuse"] is not None:
                        if not self._decref(cur_heap, env.get(d["reuse"], HVal("scalar", None)), pid, sid):
                            break
                    if d["frame"]:
                        env[s["target"]] = HVal("frame_closure", (d["proc"], cap))
                    else:
                        env[s["target"]] = cur_heap.alloc("closure", (d["proc"], cap))
                    advance(s["next"])
                elif k == "assign_call":
                    callee_id = s["proc"]
                    callee = self.prog.procs[callee_id]
                    if callee["spec"]["body"] is None:
                        # External/hosted: produce fresh cell if RC
                        env[s["target"]] = cur_heap.alloc("str", None) if self.prog.is_rc(s["target"]) else HVal("scalar", None)
                        advance(s["next"])
                    else:
                        new_env: dict[int, HVal] = {}
                        for p_l, a_l in zip(callee["spec"]["args"], s["args"]):
                            new_env[p_l] = env.get(a_l, HVal("scalar", None))
                        advance(s["next"])
                        stack.append((callee_id, callee["spec"]["body"], new_env, {}, s["target"], s["next"]))
                elif k == "assign_call_erased":
                    d = s["data"]
                    if not self._dispatch_erased(cur_heap, stack, pid, sid, env, s["target"], s["next"], d["closure"], d["args"], d["reuse_closure"], d["reuse_source"], is_dyn=False):
                        break
                elif k == "assign_low_level":
                    if not self._step_low_level(cur_heap, pid, sid, env, s):
                        break
                    advance(s["next"])
                elif k == "dyn":
                    if not self._step_dyn(cur_heap, stack, pid, sid, env, s):
                        break
                elif k in ("debug", "expect"):
                    advance(s["next"])
                elif k == "join":
                    joins[s["id"]] = s["body"]
                    advance(s["remainder"])
                elif k == "jump":
                    advance(joins[s["target"]])
                elif k == "switch_stmt":
                    cv = env.get(s["cond"], HVal("scalar", None))
                    branches = s["branches"]
                    if cv.kind == "scalar" and isinstance(cv.val, int):
                        picked = s["default_branch"]
                        for b in branches:
                            if b["value"] == cv.val:
                                picked = b["body"]
                                break
                        advance(picked)
                    else:
                        # Fork branches (bounded)
                        targets = [b["body"] for b in branches] + [s["default_branch"]]
                        for tgt in targets[1:]:
                            if len(work) + paths_done < self.MAX_PATHS_PER_ROOT:
                                ns = [(p, st, dict(e), dict(j), rt, rn) for (p, st, e, j, rt, rn) in stack]
                                ns[-1] = (pid, tgt, ns[-1][2], ns[-1][3], ret_target, ret_next)
                                work.append((cur_heap.clone(), ns, steps))
                        advance(targets[0])
                elif k == "switch_initialized_payload":
                    hv = env.get(s["payload"], HVal("uninit"))
                    advance(s["initialized_branch"] if hv.kind != "uninit" else s["uninitialized_branch"])
                elif k in ("str_match", "str_match_set"):
                    advance(s["on_miss"])
                elif k == "ret":
                    ret_val = env.get(s["value"], HVal("scalar", None))
                    stack.pop()
                    if not stack:
                        # Root returned: check for leaks!
                        reach = self._reachable_cells(cur_heap, ret_val)
                        for cid, cell in cur_heap.cells.items():
                            if cell.rc > 0 and cid not in reach:
                                self.fail("B-Heap-Leak", root_pid, sid, f"leaked live {cell.kind} cell c{cid} (rc={cell.rc}) at root return")
                        finished = True
                        break
                    else:
                        # Store return value into caller's target
                        cpid, csid, cenv, cjoins, crt, crn = stack[-1]
                        if ret_target is not None:
                            cenv[ret_target] = ret_val
                elif k in ("crash", "expect_err", "runtime_error", "comptime_exhaustiveness_failed"):
                    finished = True
                    break
                else:
                    break

            paths_done += 1
            if finished:
                self.stats.heap_paths_completed += 1
            else:
                self.stats.heap_paths_truncated += 1

    def _dispatch_erased(
        self,
        heap: HeapState,
        stack: list[Any],
        pid: int,
        sid: int,
        env: dict[int, HVal],
        target: int,
        nxt: int,
        closure_l: int,
        args_list: list[int],
        reuse_closure: bool,
        reuse_source: int | None,
        *,
        is_dyn: bool,
    ) -> bool:
        cv = env.get(closure_l, HVal("scalar", None))
        if not self._read_live(heap, cv, pid, sid):
            return False
        callee_pid: int | None = None
        cap_val = HVal("scalar", None)
        if cv.kind == "frame_closure":
            callee_pid, cap_val = cv.val
        elif cv.kind == "cell":
            cell = heap.cells.get(cv.val)
            if cell is not None and cell.kind == "closure" and isinstance(cell.payload, tuple):
                callee_pid, cap_val = cell.payload

        owner_l = reuse_source if reuse_source is not None else closure_l
        reuse_val = env.get(owner_l, HVal("scalar", None)) if reuse_closure else HVal("scalar", None)

        if callee_pid is None or callee_pid not in self.prog.procs or self.prog.procs[callee_pid]["spec"]["body"] is None:
            # Unknown/external callee: consume args and reuse_val
            for a in args_list:
                self._decref(heap, env.get(a, HVal("scalar", None)), pid, sid)
            if reuse_closure:
                self._decref(heap, reuse_val, pid, sid)
            env[target] = heap.alloc("str", None) if self.prog.is_rc(target) else HVal("scalar", None)
            stack[-1] = (pid, nxt, env, stack[-1][3], stack[-1][4], stack[-1][5])
            return True

        callee = self.prog.procs[callee_pid]
        cspec = callee["spec"]
        cargs = cspec["args"]
        new_env: dict[int, HVal] = {}
        cap_arg = cspec["erased_capture_arg"]
        reuse_arg = cspec["erased_reuse_arg"]
        explicit_params = [a for a in cargs if a != cap_arg and a != reuse_arg]

        if is_dyn and len(explicit_params) == 1 and len(args_list) == 1:
            new_env[explicit_params[0]] = env.get(args_list[0], HVal("scalar", None))
        else:
            for ep, al in zip(explicit_params, args_list):
                new_env[ep] = env.get(al, HVal("scalar", None))
        if cap_arg is not None:
            new_env[cap_arg] = HVal("ptr", cap_val)
        if reuse_arg is not None:
            new_env[reuse_arg] = reuse_val

        stack[-1] = (pid, nxt, env, stack[-1][3], stack[-1][4], stack[-1][5])
        stack.append((callee_pid, cspec["body"], new_env, {}, target, nxt))
        return True

    def _step_low_level(
        self,
        heap: HeapState,
        pid: int,
        sid: int,
        env: dict[int, HVal],
        assign: dict[str, Any],
    ) -> bool:
        op = assign["op"]
        args = assign["args"]
        rc_eff = assign["rc_effect"]
        extra = assign["extra"]
        target = assign["target"]
        unique_args = extra["unique_args"] if extra else 0

        # Check liveness on non-representation args
        for i, a in enumerate(args):
            if i == 0 and op in REPRESENTATION_ONLY_ARG0_OPS and self.prog.is_list_repr(a):
                continue
            if not self._read_live(heap, env.get(a, HVal("scalar", None)), pid, sid):
                return False

        # Check stamped uniqueness / unchecked in-place ops
        if unique_args != 0 or op in IN_PLACE_UNCHECKED_OPS:
            check_mask = unique_args if unique_args != 0 else 1
            for i, a in enumerate(args):
                if (check_mask & (1 << i)) == 0:
                    continue
                hv = env.get(a, HVal("scalar", None))
                if hv.kind == "cell":
                    cell = heap.cells.get(hv.val)
                    if cell is not None and cell.rc != 1:
                        self.fail(
                            "B-Heap-SharedMutation",
                            pid,
                            sid,
                            f"{op} stamped unique / in-place on cell c{cell.cid} with rc={cell.rc}",
                        )
                        return False

        if op == "erased_capture_load_borrowed":
            pv = env.get(args[0], HVal("scalar", None))
            cap = pv.val if pv.kind == "ptr" and isinstance(pv.val, HVal) else HVal("scalar", None)
            env[target] = cap
            return True

        if op == "erased_capture_take":
            pv = env.get(args[0], HVal("scalar", None))
            cap = pv.val if pv.kind == "ptr" and isinstance(pv.val, HVal) else HVal("scalar", None)
            rv = env.get(args[1], HVal("scalar", None)) if len(args) >= 2 else HVal("scalar", None)
            moved = False
            if rv.kind == "cell" and rv.val in heap.cells:
                rcell = heap.cells[rv.val]
                if rcell.kind == "closure" and rcell.rc == 1 and isinstance(rcell.payload, tuple):
                    # Unique closure: take capture out and clear on_drop so later decref frees shell only
                    rcell.payload = (rcell.payload[0], HVal("scalar", None))
                    moved = True
            if not moved:
                # Null, static, or shared closure: retain capture for caller's owned copy
                if not self._incref(heap, cap, 1, pid, sid):
                    return False
            env[target] = cap
            return True

        if op == "box_box":
            if self.prog.is_rc(target):
                env[target] = heap.alloc("box", env.get(args[0], HVal("scalar", None)))
            else:
                env[target] = HVal("zst")
            return True
        if op == "box_unbox_borrowed":
            bv = env.get(args[0], HVal("scalar", None))
            if bv.kind == "zst":
                env[target] = HVal("zst")
            elif bv.kind == "cell" and bv.val in heap.cells and isinstance(heap.cells[bv.val].payload, HVal):
                env[target] = heap.cells[bv.val].payload
            else:
                env[target] = HVal("zst") if self.prog.layout_tag(target) == "zst" else HVal("scalar", None)
            return True
        if op == "list_len":
            lv = env.get(args[0], HVal("scalar", None))
            if lv.kind == "cell" and lv.val in heap.cells and isinstance(heap.cells[lv.val].payload, list):
                env[target] = HVal("scalar", len(heap.cells[lv.val].payload))
            else:
                env[target] = HVal("scalar", None)
            return True
        if op == "list_get_unsafe":
            lv = env.get(args[0], HVal("scalar", None))
            iv = env.get(args[1], HVal("scalar", None))
            if lv.kind == "cell" and lv.val in heap.cells and isinstance(heap.cells[lv.val].payload, list):
                els = heap.cells[lv.val].payload
                idx = iv.val if (iv.kind == "scalar" and isinstance(iv.val, int) and 0 <= iv.val < len(els)) else 0
                env[target] = els[idx] if els else HVal("scalar", None)
            else:
                env[target] = HVal("scalar", None)
            return True
        if op in UNIQUE_QUERY_OPS:
            lv = env.get(args[0], HVal("scalar", None))
            if lv.kind == "cell" and lv.val in heap.cells:
                env[target] = HVal("scalar", 1 if heap.cells[lv.val].rc == 1 else 0)
            else:
                env[target] = HVal("scalar", 0)
            return True

        # Generic RcEffect-driven handling
        consumes = rc_eff["consume_args"]
        alias_c = rc_eff["result_aliases_consumed_args"]
        retains = rc_eff["retain_args"]
        retained_vals = [
            env.get(a, HVal("scalar", None))
            for i, a in enumerate(args)
            if i < 64 and (retains & (1 << i)) != 0
        ]
        if consumes and alias_c:
            # In-place or copy on first consumed aliased arg
            first_i = (alias_c & -alias_c).bit_length() - 1
            av = env.get(args[first_i], HVal("scalar", None))
            if av.kind == "cell" and av.val in heap.cells:
                old_cell = heap.cells[av.val]
                new_payload = (
                    list(old_cell.payload) + retained_vals
                    if isinstance(old_cell.payload, list) and retained_vals
                    else old_cell.payload
                )
                if old_cell.rc == 1:
                    # R-Reuse: move cell to fresh cid so stale aliases get caught!
                    new_hv = heap.alloc(old_cell.kind, new_payload)
                    old_cell.rc = -2
                    old_cell.forwarded_to = new_hv.val
                    env[target] = new_hv
                else:
                    # Shared: decref old and allocate fresh copy
                    if not self._decref(heap, av, pid, sid):
                        return False
                    env[target] = heap.alloc(old_cell.kind, new_payload)
                return True

        if consumes:
            for i, a in enumerate(args):
                if (consumes & (1 << i)) != 0:
                    if not self._decref(heap, env.get(a, HVal("scalar", None)), pid, sid):
                        return False

        if self.prog.is_rc(target):
            if rc_eff["result_borrows_args"]:
                first_i = (rc_eff["result_borrows_args"] & -rc_eff["result_borrows_args"]).bit_length() - 1
                env[target] = env.get(args[first_i], HVal("scalar", None))
            elif rc_eff["result_shares_args"]:
                first_i = (rc_eff["result_shares_args"] & -rc_eff["result_shares_args"]).bit_length() - 1
                hv = env.get(args[first_i], HVal("scalar", None))
                if not retains and not consumes:
                    self._incref(heap, hv, 1, pid, sid)
                env[target] = hv
            else:
                kind = "list" if self.prog.layout_tag(target) in ("list", "list_of_zst") else "str"
                env[target] = heap.alloc(kind, list(retained_vals) if kind == "list" else None)
        else:
            env[target] = HVal("scalar", None)
        return True

    def _step_dyn(
        self,
        heap: HeapState,
        stack: list[Any],
        pid: int,
        sid: int,
        env: dict[int, HVal],
        dyn_stmt: dict[str, Any],
    ) -> bool:
        target = dyn_stmt["target"]
        op: structural.Tagged = dyn_stmt["data"]
        nxt = dyn_stmt["next"]
        tag = op.tag
        v = op.value

        def adv() -> None:
            stack[-1] = (pid, nxt, env, stack[-1][3], stack[-1][4], stack[-1][5])

        for o in dyn_op_operands(op):
            if not self._read_live(heap, env.get(o, HVal("scalar", None)), pid, sid):
                return False

        if tag == "frame_alloc":
            adv()
            return True
        if tag == "table_entry":
            env[target] = heap.alloc("str", None, static=True) if self.prog.is_rc(target) else HVal("scalar", None)
            adv()
            return True
        if tag == "copy":
            env[target] = env.get(v["src"], HVal("scalar", None))
            adv()
            return True
        if tag == "field_addr":
            bv = env.get(v["base"], HVal("scalar", None))
            fi = v["field_index"].value if v["field_index"].tag == "immediate" else 0
            if bv.kind in ("struct", "dyn_record"):
                fields, abs_s = bv.val
                if fi in abs_s:
                    self.fail("B-Heap-ReadAbsentField", pid, sid, f"dyn.field_addr read absent field {fi}")
                    return False
                env[target] = fields.get(fi, HVal("scalar", None))
            else:
                env[target] = HVal("scalar", None)
            adv()
            return True
        if tag == "list_item_addr":
            lv = env.get(v["list"], HVal("scalar", None))
            if lv.kind == "cell" and lv.val in heap.cells and isinstance(heap.cells[lv.val].payload, list) and heap.cells[lv.val].payload:
                env[target] = heap.cells[lv.val].payload[0]
            else:
                env[target] = HVal("scalar", None)
            adv()
            return True
        if tag == "box_payload_addr":
            bv = env.get(v["box"], HVal("scalar", None))
            if bv.kind == "zst":
                env[target] = HVal("zst")
            elif bv.kind == "cell" and bv.val in heap.cells and isinstance(heap.cells[bv.val].payload, HVal):
                env[target] = heap.cells[bv.val].payload
            else:
                env[target] = HVal("scalar", None)
            adv()
            return True
        if tag == "tag_discriminant":
            bv = env.get(v["base"], HVal("scalar", None))
            env[target] = HVal("scalar", bv.val[0]) if bv.kind in ("tag", "dyn_tag") else HVal("scalar", None)
            adv()
            return True
        if tag == "tag_payload_addr":
            bv = env.get(v["base"], HVal("scalar", None))
            if bv.kind in ("tag", "dyn_tag"):
                pl = bv.val[1]
                if isinstance(pl, tuple):
                    idx = v["payload_index"]
                    env[target] = pl[idx] if idx < len(pl) else HVal("scalar", None)
                else:
                    env[target] = pl if isinstance(pl, HVal) else HVal("scalar", None)
            else:
                env[target] = HVal("scalar", None)
            adv()
            return True
        if tag == "record":
            fields = {i: env.get(l, HVal("scalar", None)) for i, l in enumerate(v["fields"])}
            env[target] = HVal("dyn_record", (fields, frozenset()))
            adv()
            return True
        if tag == "record_update":
            # Moves untouched fields from base into result, releases replaced fields of base,
            # and moves replacement `values` into their updated slots.
            base_v = env.get(v["base"], HVal("scalar", None))
            repls = [env.get(l, HVal("scalar", None)) for l in v["values"]]
            if base_v.kind in ("struct", "dyn_record"):
                old_fields, old_abs = base_v.val
                new_fields = dict(old_fields)
                used_slots: set[int] = set()

                def _hval_shape(hv: HVal) -> tuple[str, str | None]:
                    if hv.kind == "cell" and hv.val in heap.cells:
                        return ("cell", heap.cells[hv.val].kind)
                    return (hv.kind, None)

                for rv in repls:
                    rshape = _hval_shape(rv)
                    slot: int | None = None
                    for idx in sorted(new_fields.keys()):
                        if idx not in used_slots and _hval_shape(new_fields[idx]) == rshape:
                            slot = idx
                            break
                    if slot is None:
                        for idx in sorted(new_fields.keys()):
                            if idx not in used_slots:
                                slot = idx
                                break
                    if slot is None:
                        slot = len(new_fields)
                    else:
                        if not self._decref(heap, new_fields[slot], pid, sid):
                            return False
                    new_fields[slot] = rv
                    used_slots.add(slot)
                env[target] = HVal("dyn_record", (new_fields, old_abs - used_slots))
            else:
                if not self._decref(heap, base_v, pid, sid):
                    return False
                env[target] = HVal("dyn_record", ({i: rv for i, rv in enumerate(repls)}, frozenset()))
            adv()
            return True
        if tag == "tag":
            disc = v["discriminant"].value if v["discriminant"].tag == "immediate" else None
            pls = tuple(env.get(l, HVal("scalar", None)) for l in v["payloads"])
            pl: Any = pls[0] if len(pls) == 1 else (pls if pls else None)
            env[target] = HVal("dyn_tag", (disc, pl))
            adv()
            return True
        if tag == "list":
            els = [env.get(l, HVal("scalar", None)) for l in v["elems"]]
            env[target] = heap.alloc("dyn_list", els)
            adv()
            return True
        if tag == "box":
            pl_v = env.get(v["payload"], HVal("scalar", None))
            if pl_v.kind == "zst":
                # compiled.buildBox: desc.size == 0 => dst = 0 (no heap allocation)
                env[target] = HVal("zst")
            elif pl_v.kind == "cell" and pl_v.val in heap.cells and heap.cells[pl_v.val].kind == "closure":
                # compiled.buildBox: box of erased callable is the callable itself
                env[target] = pl_v
            else:
                env[target] = heap.alloc("dyn_box", pl_v)
            adv()
            return True
        if tag == "slot_alloc":
            env[target] = heap.alloc("dyn_box", HVal("uninit"))
            adv()
            return True
        if tag == "slot_store":
            sv = env.get(v["slot"], HVal("scalar", None))
            if sv.kind == "cell" and sv.val in heap.cells:
                heap.cells[sv.val].payload = env.get(v["value"], HVal("scalar", None))
            env[target] = sv
            adv()
            return True
        if tag in ("eq", "hash"):
            env[target] = HVal("scalar", None)
            adv()
            return True
        if tag == "inspect":
            env[target] = heap.alloc("str", None)
            adv()
            return True
        if tag == "view":
            av = env.get(v["address"], HVal("scalar", None))
            env[target] = av.val if (av.kind == "ptr" and isinstance(av.val, HVal)) else av
            adv()
            return True
        if tag == "adapt":
            # Rebuilds borrowed src as a fresh owned value
            src_v = env.get(v["src"], HVal("scalar", None))
            self._incref(heap, src_v, 1, pid, sid)
            env[target] = src_v
            adv()
            return True
        if tag == "closure":
            cap = env.get(v["capture"], HVal("scalar", None))
            if v["reuse"] is not None:
                if not self._decref(heap, env.get(v["reuse"], HVal("scalar", None)), pid, sid):
                    return False
            if v["frame"] is not None:
                env[target] = HVal("frame_closure", (v["proc"], cap))
            else:
                env[target] = heap.alloc("closure", (v["proc"], cap))
            adv()
            return True
        if tag == "call_erased":
            args_l = [v["args"]] if v["args"] is not None else []
            return self._dispatch_erased(
                heap,
                stack,
                pid,
                sid,
                env,
                target,
                nxt,
                v["closure"],
                args_l,
                v["reuse_closure"],
                v["reuse_source"],
                is_dyn=True,
            )
        adv()
        return True


# ---------------------------------------------------------------------------
# Top-level Entry Points
# ---------------------------------------------------------------------------


def verify_program(data: dict[str, Any], *, run_heap: bool = True) -> CheckResult:
    """Verify one `lir.final` `ProgramSnapshot` dict."""
    prog = LirProgram(data)
    stats = ProgramStats(procs_total=len(prog.procs))
    findings: list[Finding] = []

    for pid in sorted(prog.procs.keys()):
        cert = ProcCertifier(prog, pid, stats)
        findings.extend(cert.verify())

    if run_heap:
        hm = HeapMachine(prog, stats)
        for root_pid in prog.root_procs:
            hm.run_root(root_pid)
        findings.extend(hm.findings)

    return CheckResult(findings=findings, stats=stats)


def verify_stream(stream: structural.ObservationStream, *, run_heap: bool = True) -> CheckResult:
    """Verify every `lir.final` observation record in `stream`."""
    all_findings: list[Finding] = []
    agg = ProgramStats()
    recs = stream.by_point("lir.final")
    if not recs:
        all_findings.append(
            Finding(
                rule="B-Obs-Empty",
                proc_id=None,
                proc_name=None,
                stmt_id=None,
                message="observation stream contains no `lir.final` records",
            )
        )
        return CheckResult(findings=all_findings, stats=agg)

    for rec in recs:
        res = verify_program(rec.data, run_heap=run_heap)
        all_findings.extend(res.findings)
        for f_name in agg.__dataclass_fields__:
            setattr(agg, f_name, getattr(agg, f_name) + getattr(res.stats, f_name))

    return CheckResult(findings=all_findings, stats=agg)


def verify_obs_file(path: str, *, run_heap: bool = True) -> CheckResult:
    """Load, schema-validate, and verify a `.obs` file."""
    stream = structural.load_stream(path)
    return verify_stream(stream, run_heap=run_heap)


def main(argv: list[str]) -> int:
    run_heap = True
    files: list[str] = []
    for arg in argv[1:]:
        if arg == "--no-heap":
            run_heap = False
        else:
            files.append(arg)
    if not files:
        print("usage: checker.py [--no-heap] <file.obs>...", file=sys.stderr)
        return 2

    rc = 0
    for path in files:
        res = verify_obs_file(path, run_heap=run_heap)
        st = res.stats
        if res.ok:
            print(
                f"OK {path}: procs={st.procs_checked}/{st.procs_total} dyn={st.dyn_stmts} "
                f"erased_calls={st.erased_calls} packed_fns={st.packed_fns} frame_fns={st.frame_callables} "
                f"takes={st.takes} box_rel={st.recursion_box_releases} shells={st.residual_shells} "
                f"heap_roots={st.heap_roots_run} heap_paths={st.heap_paths_completed}"
            )
        else:
            rc = 1
            print(f"FAIL {path}: {len(res.findings)} finding(s)")
            for f in res.findings:
                print(f"  {f.format()}")
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv))
