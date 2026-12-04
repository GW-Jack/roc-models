"""White-box LIR FBIP / uniqueness-preservation analyzer on `ROC_OBSERVE` streams.

Consumes `lir.final` records emitted by `ROC_OBSERVE="lir.final@..."` and
strictly decoded via `../../transport/structural.py`.

Checks both:
1. Interprocedural symbolic refcount / ownership-unit execution over `lir.final`
   (`U-UNSOUND-UNIQUE-STAMP`, `U-SHARED-MUT`, `U-UNPROVEN-UNIQUE-SPEED`).
2. Path-sensitive structural auditing of dying aggregates, `Ok(record)`/`match`
   unpacks, and borrowed-parameter call sites (`U-NO-DISMANTLE`,
   `U-REDUNDANT-RC-UNPACK`, `U-BORROW-BLOCKS-MUT`, `U-SPURIOUS-INCREF`).

Usage:
    python3 -I analyze.py [--opt dev|speed] [--linear] [--strict-rc]
                          [--strict-speed-proofs] [--include-builtins]
                          [--verbose] FILE.obs...
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import os
import sys
from typing import Any

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "transport")))
import structural  # noqa: E402


# Ops that implicitly require or query runtime uniqueness on arg 0 in addition
# to `rc_effect.may_runtime_uniqueness_check_args`.
EXTRA_UNIQUENESS_OPS: dict[str, int] = {
    "list_map_prepare_reuse": 0b1,
    "list_owned_unique": 0b1,
    "list_set_in_place_unsafe": 0b1,
    "list_map_write_unsafe": 0b1,
}

# Pure same-value alias RefOp kinds (copy handle / view without changing count).
PURE_ALIAS_REF_KINDS = frozenset({"local", "nominal", "list_reinterpret"})

# Projection RefOp kinds that select a field or tag payload.
FIELD_REF_KINDS = frozenset({"field", "tag_payload", "tag_payload_struct"})

# Bounds to keep path exploration deterministic and fast on cyclic CFGs.
MAX_CALL_DEPTH = 6
MAX_JOIN_VISITS = 2
MAX_PATHS_PER_ROOT = 48
MAX_STEPS_PER_PATH = 4000
MAX_AUDIT_PATHS = 64
MAX_AUDIT_STEPS = 2000


@dataclass(frozen=True)
class Finding:
    rule: str
    severity: str  # "error" | "warn" | "info"
    scope: str  # "user" | "builtin"
    proc_id: int
    proc_name: str
    stmt_id: int
    detail: str
    cause_sites: tuple[str, ...] = ()

    def format_line(self) -> str:
        causes = f" causes=[{', '.join(self.cause_sites)}]" if self.cause_sites else ""
        return (
            f"FINDING [{self.rule}] ({self.severity}, {self.scope}) "
            f"proc={self.proc_name}(p{self.proc_id}) s{self.stmt_id}: "
            f"{self.detail}{causes}"
        )


@dataclass
class Stats:
    records: int = 0
    procs: int = 0
    user_procs: int = 0
    builtin_procs: int = 0
    mut_ops_checked: int = 0
    mut_ops_unique_runtime: int = 0
    mut_ops_unique_stamped: int = 0
    mut_ops_static: int = 0
    mut_ops_shared_semantic: int = 0
    mut_ops_shared_spurious: int = 0
    takes_observed: int = 0
    increfs_total: int = 0
    decrefs_total: int = 0
    unproven_speed_ops: int = 0

    def format_line(self, findings: list[Finding]) -> str:
        errs = sum(1 for f in findings if f.severity == "error")
        warns = sum(1 for f in findings if f.severity == "warn")
        infos = sum(1 for f in findings if f.severity == "info")
        user_errs = sum(1 for f in findings if f.severity == "error" and f.scope == "user")
        return (
            f"STATS records={self.records} procs={self.procs} "
            f"(user={self.user_procs} builtin={self.builtin_procs}) "
            f"mut_checked={self.mut_ops_checked} mut_uniq_rt={self.mut_ops_unique_runtime} "
            f"mut_stamped={self.mut_ops_unique_stamped} mut_static={self.mut_ops_static} "
            f"mut_shared_sem={self.mut_ops_shared_semantic} "
            f"mut_shared_spur={self.mut_ops_shared_spurious} "
            f"takes={self.takes_observed} inc={self.increfs_total} dec={self.decrefs_total} "
            f"unproven_speed={self.unproven_speed_ops} "
            f"findings={len(findings)} (errors={errs} user_errors={user_errs} "
            f"warns={warns} info={infos})"
        )


def classify_proc_scope(debug_name: str | None) -> str:
    if not debug_name:
        return "user"
    builtin_prefixes = (
        "Builtin.",
        "dict_",
        "hasher_",
        "list_",
        "str_",
        "set_",
        "num_",
        "boxy.inline_literal",
    )
    if debug_name.startswith(builtin_prefixes):
        return "builtin"
    return "user"


def proc_label(ps: dict[str, Any]) -> str:
    name = ps.get("debug_name")
    return name if name else f"proc_{ps['id']}"


class ProgramView:
    """Indexed view of one decoded `lir.final` ProgramSnapshot."""

    def __init__(self, data: dict[str, Any]) -> None:
        self.label: str = data["label"]
        self.layouts: dict[int, dict[str, Any]] = {e["id"]: e for e in data["layouts"]}
        self.locals: dict[int, dict[str, Any]] = {e["id"]: e["local"] for e in data["locals"]}
        self.procs: dict[int, dict[str, Any]] = {p["id"]: p for p in data["procedures"]}
        self.proc_stmts: dict[int, dict[int, structural.Tagged]] = {
            p["id"]: {se["id"]: se["stmt"] for se in p["stmts"]}
            for p in data["procedures"]
        }
        self.static_data: dict[int, dict[str, Any]] = {e["slot"]: e for e in data["static_data"]}
        self.root_procs: list[int] = list(data["root_procs"])
        self.exported_procs: list[int] = list(data["exported_procs"])
        self._future_uses_cache: dict[int, dict[int, set[int]]] = {}
        self._future_field_uses_cache: dict[int, dict[int, set[tuple[int, int]]]] = {}

    def layout_of(self, local_id: int) -> dict[str, Any] | None:
        loc = self.locals.get(local_id)
        if loc is None:
            return None
        return self.layouts.get(loc["layout_idx"])

    def layout_tag(self, local_id: int) -> str:
        lay = self.layout_of(local_id)
        return lay["tag"] if lay is not None else "unknown"

    def contains_refcounted(self, local_id: int) -> bool:
        lay = self.layout_of(local_id)
        if lay is None:
            return False
        if lay["tag"] == "dynamic":
            return True
        return bool(lay["contains_refcounted"])

    def layout_contains_refcounted(self, layout_idx: int) -> bool:
        lay = self.layouts.get(layout_idx)
        if lay is None:
            return False
        if lay["tag"] == "dynamic":
            return True
        return bool(lay["contains_refcounted"])

    def is_heap_cell_layout(self, layout_idx: int) -> bool:
        lay = self.layouts.get(layout_idx)
        if lay is None:
            return False
        tag = lay["tag"]
        if tag in ("list", "box", "erased_callable", "dynamic"):
            return True
        if tag == "scalar" and lay["detail"].tag == "str":
            return True
        return False

    def is_aggregate_layout(self, local_id: int) -> bool:
        lay = self.layout_of(local_id)
        if lay is None:
            return False
        return lay["tag"] in ("struct_", "tag_union")

    def compute_future_uses(self, proc_id: int) -> tuple[dict[int, set[int]], dict[int, set[tuple[int, int]]]]:
        """Backward dataflow computing locals semantically used strictly after each stmt."""
        if proc_id in self._future_uses_cache:
            return self._future_uses_cache[proc_id], self._future_field_uses_cache[proc_id]

        stmts = self.proc_stmts.get(proc_id, {})
        joins: dict[int, tuple[list[int], int]] = {}
        for st in stmts.values():
            if st.tag == "join":
                v = st.value
                joins[v["id"]] = (list(v["params"]), v["body"])

        succs: dict[int, list[int]] = {}
        for sid, st in stmts.items():
            succs[sid] = _stmt_successors(st, joins)

        # For each statement, compute:
        #   whole_read(sid): locals read as whole semantic values
        #   field_read(sid): (local, field_idx) read as field projections
        #   alias_copy(sid): (target, source) for pure same-value aliases
        #   defined(sid): locals overwritten/defined by sid
        whole_read: dict[int, set[int]] = {}
        field_read: dict[int, set[tuple[int, int]]] = {}
        alias_copy: dict[int, tuple[int, int] | None] = {}
        defined: dict[int, set[int]] = {}
        for sid, st in stmts.items():
            wr, fr, ac, df = _stmt_semantic_rw(st)
            whole_read[sid] = wr
            field_read[sid] = fr
            alias_copy[sid] = ac
            defined[sid] = df

        live_out_whole: dict[int, set[int]] = {sid: set() for sid in stmts}
        live_out_field: dict[int, set[tuple[int, int]]] = {sid: set() for sid in stmts}
        changed = True
        while changed:
            changed = False
            for sid in stmts:
                new_w: set[int] = set()
                new_f: set[tuple[int, int]] = set()
                for nxt in succs.get(sid, ()):
                    if nxt not in stmts:
                        continue
                    nxt_defs = defined[nxt]
                    nxt_w_out = live_out_whole[nxt]
                    nxt_f_out = live_out_field[nxt]
                    nxt_in_w = (nxt_w_out - nxt_defs) | whole_read[nxt]
                    nxt_in_f = {
                        pair for pair in nxt_f_out if pair[0] not in nxt_defs
                    } | field_read[nxt]
                    ac = alias_copy[nxt]
                    if ac is not None:
                        tgt_l, src_l = ac
                        if tgt_l in nxt_w_out:
                            nxt_in_w.add(src_l)
                        for flid, fidx in nxt_f_out:
                            if flid == tgt_l:
                                nxt_in_f.add((src_l, fidx))
                    new_w.update(nxt_in_w)
                    new_f.update(nxt_in_f)
                if new_w != live_out_whole[sid] or new_f != live_out_field[sid]:
                    live_out_whole[sid] = new_w
                    live_out_field[sid] = new_f
                    changed = True

        self._future_uses_cache[proc_id] = live_out_whole
        self._future_field_uses_cache[proc_id] = live_out_field
        return live_out_whole, live_out_field


def _stmt_successors(st: structural.Tagged, joins: dict[int, tuple[list[int], int]]) -> list[int]:
    k = st.tag
    v = st.value
    if k in (
        "init_uninitialized", "assign_ref", "assign_literal", "assign_call",
        "assign_call_erased", "assign_packed_erased_fn", "assign_low_level",
        "assign_list", "assign_struct", "assign_tag", "store_struct", "store_tag",
        "set_local", "debug", "expect", "dyn", "incref", "decref",
        "decref_if_initialized", "free",
    ):
        return [v["next"]]
    if k == "switch_stmt":
        out = [v["default_branch"]]
        for b in v["branches"]:
            out.append(b["body"])
        return out
    if k == "switch_initialized_payload":
        return [v["initialized_branch"], v["uninitialized_branch"]]
    if k == "str_match":
        return [v["on_match"], v["on_miss"]]
    if k == "str_match_set":
        return [v["on_miss"]] + [a["on_match"] for a in v["arms"]]
    if k == "join":
        return [v["remainder"]]
    if k == "jump":
        jid = v["target"]
        if jid in joins:
            return [joins[jid][1]]
        return []
    return []


def _stmt_semantic_rw(
    st: structural.Tagged,
) -> tuple[set[int], set[tuple[int, int]], tuple[int, int] | None, set[int]]:
    """Return `(whole_reads, field_reads, alias_copy, defs)` for semantic (non-RC) uses."""
    k = st.tag
    v = st.value
    wr: set[int] = set()
    fr: set[tuple[int, int]] = set()
    ac: tuple[int, int] | None = None
    df: set[int] = set()

    if k in ("incref", "decref", "decref_if_initialized", "free"):
        return wr, fr, ac, df
    if k == "init_uninitialized":
        df.add(v["target"])
        return wr, fr, ac, df
    if k == "assign_literal":
        df.add(v["target"])
        return wr, fr, ac, df
    if k == "assign_ref":
        df.add(v["target"])
        op = v["op"]
        ok = op["kind"]
        src = op["source"]
        if ok == "discriminant":
            # Inline tag discriminant read never reads refcounted payload cells.
            return wr, fr, ac, df
        if ok == "field":
            fr.add((src, op["index"]))
        elif ok in ("tag_payload", "tag_payload_struct"):
            fr.add((src, -1))
        elif ok in PURE_ALIAS_REF_KINDS:
            ac = (v["target"], src)
        else:
            wr.add(src)
        return wr, fr, ac, df
    if k == "assign_call":
        df.add(v["target"])
        wr.update(v["args"])
        return wr, fr, ac, df
    if k == "assign_call_erased":
        df.add(v["target"])
        data = v["data"]
        if data:
            wr.add(data["closure"])
            wr.update(data["args"])
        return wr, fr, ac, df
    if k == "assign_packed_erased_fn":
        df.add(v["target"])
        data = v["data"]
        if data and data.get("capture") is not None:
            wr.add(data["capture"])
        return wr, fr, ac, df
    if k == "assign_low_level":
        df.add(v["target"])
        wr.update(v["args"])
        return wr, fr, ac, df
    if k == "assign_list":
        df.add(v["target"])
        wr.update(v["elems"])
        return wr, fr, ac, df
    if k == "assign_struct":
        df.add(v["target"])
        wr.update(v["fields"])
        return wr, fr, ac, df
    if k == "assign_tag":
        df.add(v["target"])
        if v["payload"] is not None:
            wr.add(v["payload"])
        return wr, fr, ac, df
    if k == "store_struct":
        df.add(v["dest"])
        wr.update(v["fields"])
        return wr, fr, ac, df
    if k == "store_tag":
        df.add(v["dest"])
        if v["payload"] is not None:
            wr.add(v["payload"])
        return wr, fr, ac, df
    if k == "set_local":
        df.add(v["target"])
        ac = (v["target"], v["value"])
        return wr, fr, ac, df
    if k == "dyn":
        if v["target"] is not None:
            df.add(v["target"])
        op: structural.Tagged = v["data"]
        dk = op.tag
        dv = op.value
        if dk == "copy":
            if v["target"] is not None:
                ac = (v["target"], dv["src"])
            else:
                wr.add(dv["src"])
        elif dk == "field_addr":
            fi = dv["field_index"]
            if isinstance(fi, structural.Tagged) and fi.tag == "immediate":
                fr.add((dv["base"], fi.value))
            else:
                wr.add(dv["base"])
        elif dk == "tag_payload_addr":
            fr.add((dv["base"], -1))
        elif dk == "tag_discriminant":
            pass
        elif dk == "list_item_addr":
            wr.add(dv["list"])
            wr.add(dv["index"])
        elif dk == "box_payload_addr":
            wr.add(dv["base"])
        elif dk == "record":
            wr.update(dv["fields"])
        elif dk == "tag":
            wr.update(dv["payloads"])
        return wr, fr, ac, df
    if k == "debug":
        wr.add(v["message"])
    elif k == "expect":
        wr.add(v["condition"])
    elif k == "expect_err":
        wr.add(v["message"])
    elif k == "switch_stmt":
        wr.add(v["cond"])
    elif k == "switch_initialized_payload":
        wr.add(v["cond"])
    elif k in ("str_match", "str_match_set"):
        wr.add(v["source"])
    elif k == "ret":
        wr.add(v["value"])
    elif k == "crash":
        msg: structural.Tagged = v["msg"]
        if msg.tag == "local":
            wr.add(msg.value)
    return wr, fr, ac, df


# ---------------------------------------------------------------------------
# Abstract ownership / refcount heap simulator
# ---------------------------------------------------------------------------

@dataclass
class Cell:
    cid: int
    static: bool
    count: int
    born_unique: bool
    origin: str
    incref_sites: list[tuple[str, int, int]] = field(default_factory=list)

    def copy(self) -> Cell:
        return Cell(
            cid=self.cid,
            static=self.static,
            count=self.count,
            born_unique=self.born_unique,
            origin=self.origin,
            incref_sites=list(self.incref_sites),
        )


@dataclass
class ScalarVal:
    pass


@dataclass
class CellVal:
    cid: int


@dataclass
class StructVal:
    owner_id: int
    fields: dict[int, Any]
    taken: set[int] = field(default_factory=set)

    def clone(self) -> StructVal:
        return StructVal(
            owner_id=self.owner_id,
            fields={k: _clone_val(v) for k, v in self.fields.items()},
            taken=set(self.taken),
        )


@dataclass
class TagVal:
    owner_id: int
    variant: int | None
    payload: Any | None
    taken: bool = False

    def clone(self) -> TagVal:
        return TagVal(
            owner_id=self.owner_id,
            variant=self.variant,
            payload=_clone_val(self.payload) if self.payload is not None else None,
            taken=self.taken,
        )


@dataclass
class DynVal:
    owner_id: int
    cid: int
    fields: dict[int, Any] = field(default_factory=dict)
    payload: Any | None = None
    taken_fields: set[int] = field(default_factory=set)
    taken_payload: bool = False

    def clone(self) -> DynVal:
        return DynVal(
            owner_id=self.owner_id,
            cid=self.cid,
            fields={k: _clone_val(v) for k, v in self.fields.items()},
            payload=_clone_val(self.payload) if self.payload is not None else None,
            taken_fields=set(self.taken_fields),
            taken_payload=self.taken_payload,
        )


Val = ScalarVal | CellVal | StructVal | TagVal | DynVal


def _clone_val(v: Val) -> Val:
    if isinstance(v, (ScalarVal, CellVal)):
        return v
    return v.clone()


def _reachable_cids(val: Val, include_taken: bool = False) -> list[int]:
    """Return every live (untaken) cell id owned directly inside `val`."""
    out: list[int] = []
    if isinstance(val, CellVal):
        out.append(val.cid)
    elif isinstance(val, StructVal):
        for idx, fv in val.fields.items():
            if not include_taken and idx in val.taken:
                continue
            out.extend(_reachable_cids(fv, include_taken=include_taken))
    elif isinstance(val, TagVal):
        if val.payload is not None and (include_taken or not val.taken):
            out.extend(_reachable_cids(val.payload, include_taken=include_taken))
    elif isinstance(val, DynVal):
        if val.fields or val.payload is not None:
            for idx, fv in val.fields.items():
                if not include_taken and idx in val.taken_fields:
                    continue
                out.extend(_reachable_cids(fv, include_taken=include_taken))
            if val.payload is not None and (include_taken or not val.taken_payload):
                out.extend(_reachable_cids(val.payload, include_taken=include_taken))
        else:
            out.append(val.cid)
    return out


def _outer_cid(val: Val) -> int | None:
    if isinstance(val, CellVal):
        return val.cid
    if isinstance(val, DynVal):
        return val.cid
    return None


def _val_contains_cid_for_field(val: Val, cid: int, field_idx: int) -> bool:
    """Check if accessing `field_idx` (or `-1` for tag payload) on `val` reaches `cid`."""
    if isinstance(val, StructVal):
        if field_idx == -1:
            return cid in _reachable_cids(val, include_taken=False)
        if field_idx in val.taken or field_idx not in val.fields:
            return False
        return cid in _reachable_cids(val.fields[field_idx], include_taken=False)
    if isinstance(val, TagVal):
        if val.taken or val.payload is None:
            return False
        return cid in _reachable_cids(val.payload, include_taken=False)
    if isinstance(val, DynVal):
        if val.cid == cid:
            return True
        if field_idx == -1:
            if val.taken_payload or val.payload is None:
                return False
            return cid in _reachable_cids(val.payload, include_taken=False)
        if field_idx in val.taken_fields:
            return False
        if field_idx in val.fields:
            return cid in _reachable_cids(val.fields[field_idx], include_taken=False)
        return False
    return False


class HeapEnv:
    def __init__(self) -> None:
        self.cells: dict[int, Cell] = {}
        self.next_cid: int = 1
        self.next_oid: int = 1

    def clone(self) -> HeapEnv:
        h = HeapEnv()
        h.cells = {cid: c.copy() for cid, c in self.cells.items()}
        h.next_cid = self.next_cid
        h.next_oid = self.next_oid
        return h

    def fresh_cell(self, origin: str, *, static: bool = False, born_unique: bool = True) -> CellVal:
        cid = self.next_cid
        self.next_cid += 1
        self.cells[cid] = Cell(
            cid=cid,
            static=static,
            count=0 if static else 1,
            born_unique=False if static else born_unique,
            origin=origin,
        )
        return CellVal(cid)

    def fresh_oid(self) -> int:
        oid = self.next_oid
        self.next_oid += 1
        return oid

    def synth_for_layout(
        self,
        prog: ProgramView,
        layout_idx: int,
        origin: str,
        *,
        static: bool = False,
        born_unique: bool = True,
        unique_fields_mask: int = 0,
        depth: int = 0,
    ) -> Val:
        if depth > 4:
            return ScalarVal()
        lay = prog.layouts.get(layout_idx)
        if lay is None:
            return ScalarVal()
        tag = lay["tag"]
        detail: structural.Tagged = lay["detail"]
        if tag == "dynamic":
            cv = self.fresh_cell(origin, static=static, born_unique=born_unique)
            return DynVal(owner_id=self.fresh_oid(), cid=cv.cid)
        if not lay["contains_refcounted"]:
            return ScalarVal()
        if prog.is_heap_cell_layout(layout_idx):
            return self.fresh_cell(origin, static=static, born_unique=born_unique)
        if tag == "struct_":
            fields: dict[int, Val] = {}
            for f in detail.value:
                fidx = f["index"]
                flay = f["layout"]
                fu = born_unique or bool((unique_fields_mask >> fidx) & 1)
                fields[fidx] = self.synth_for_layout(
                    prog, flay, f"{origin}.f{fidx}", static=static, born_unique=fu, depth=depth + 1
                )
            return StructVal(owner_id=self.fresh_oid(), fields=fields)
        if tag == "tag_union":
            variants = detail.value["variants"]
            # Pick the first refcounted variant payload so downstream payload reads have cells.
            for vidx, vlay in enumerate(variants):
                if prog.layout_contains_refcounted(vlay):
                    payload = self.synth_for_layout(
                        prog, vlay, f"{origin}.v{vidx}", static=static, born_unique=born_unique,
                        unique_fields_mask=unique_fields_mask, depth=depth + 1,
                    )
                    return TagVal(owner_id=self.fresh_oid(), variant=vidx, payload=payload)
            return TagVal(owner_id=self.fresh_oid(), variant=0, payload=None)
        return ScalarVal()

    def incref(self, val: Val, count: int, site: tuple[str, int, int]) -> None:
        seen: set[int] = set()
        for cid in _reachable_cids(val, include_taken=False):
            if cid in seen:
                continue
            seen.add(cid)
            cell = self.cells.get(cid)
            if cell is None or cell.static:
                continue
            cell.count += count
            cell.born_unique = False
            if cell.count > 1:
                cell.incref_sites.append(site)

    def decref(self, val: Val) -> None:
        seen: set[int] = set()
        for cid in _reachable_cids(val, include_taken=False):
            if cid in seen:
                continue
            seen.add(cid)
            cell = self.cells.get(cid)
            if cell is None or cell.static:
                continue
            if cell.count > 0:
                cell.count -= 1


@dataclass
class Frame:
    proc_id: int
    proc_name: str
    locals_val: dict[int, Val]
    joins: dict[int, tuple[list[int], int]] = field(default_factory=dict)
    join_visits: dict[int, int] = field(default_factory=dict)
    ret_stmt_id: int | None = None  # continuation stmt in caller if called

    def clone(self) -> Frame:
        return Frame(
            proc_id=self.proc_id,
            proc_name=self.proc_name,
            locals_val={k: _clone_val(v) for k, v in self.locals_val.items()},
            joins=dict(self.joins),
            join_visits=dict(self.join_visits),
            ret_stmt_id=self.ret_stmt_id,
        )


def _has_other_semantic_holder(
    prog: ProgramView,
    frames: list[Frame],
    cur_sid: int,
    cid: int,
) -> bool:
    """Return True iff some live local (including `consumed_local` if used again
    strictly after `cur_sid`) will semantically read `cid` after `cur_sid`."""
    for fi, frame in enumerate(frames):
        stmt_after = cur_sid if fi == len(frames) - 1 else frame.ret_stmt_id
        if stmt_after is None:
            continue
        live_whole, live_field = prog.compute_future_uses(frame.proc_id)
        fut_w = live_whole.get(stmt_after, set())
        fut_f = live_field.get(stmt_after, set())

        for lid in fut_w:
            val = frame.locals_val.get(lid)
            if val is None:
                continue
            if cid in _reachable_cids(val, include_taken=False):
                return True
        for lid, fidx in fut_f:
            val = frame.locals_val.get(lid)
            if val is None:
                continue
            if _val_contains_cid_for_field(val, cid, fidx):
                return True
    return False


def _mark_taken_in_frame(frame: Frame, src_val: Val, slot: int | str) -> None:
    """Mark a slot taken on all local bindings sharing `src_val`'s aggregate `owner_id`."""
    if isinstance(src_val, StructVal):
        oid = src_val.owner_id
        src_val.taken.add(int(slot))
        for v in frame.locals_val.values():
            if isinstance(v, StructVal) and v.owner_id == oid:
                v.taken.add(int(slot))
    elif isinstance(src_val, TagVal):
        oid = src_val.owner_id
        src_val.taken = True
        for v in frame.locals_val.values():
            if isinstance(v, TagVal) and v.owner_id == oid:
                v.taken = True
    elif isinstance(src_val, DynVal):
        oid = src_val.owner_id
        if slot == "payload":
            src_val.taken_payload = True
            for v in frame.locals_val.values():
                if isinstance(v, DynVal) and v.owner_id == oid:
                    v.taken_payload = True
        else:
            src_val.taken_fields.add(int(slot))
            for v in frame.locals_val.values():
                if isinstance(v, DynVal) and v.owner_id == oid:
                    v.taken_fields.add(int(slot))


class Analyzer:
    def __init__(
        self,
        prog: ProgramView,
        *,
        opt: str = "dev",
        linear: bool = False,
        strict_rc: bool = False,
        strict_speed_proofs: bool = False,
    ) -> None:
        self.prog = prog
        self.opt = opt
        self.linear = linear
        self.strict_rc = strict_rc
        self.strict_speed_proofs = strict_speed_proofs
        self.findings: list[Finding] = []
        self._seen_findings: set[tuple[str, int, int, str]] = set()
        self.stats = Stats()
        self._borrow_mut_params: dict[int, set[int]] = {}

    def _add_finding(self, f: Finding) -> None:
        key = (f.rule, f.proc_id, f.stmt_id, f.cause_sites if f.rule == "U-SHARED-MUT" else f.detail)
        if key in self._seen_findings:
            return
        self._seen_findings.add(key)
        self.findings.append(f)

    def run(self) -> tuple[list[Finding], Stats]:
        self.stats.records = 1
        self.stats.procs = len(self.prog.procs)
        for ps in self.prog.procs.values():
            scope = classify_proc_scope(ps.get("debug_name"))
            if scope == "user":
                self.stats.user_procs += 1
            else:
                self.stats.builtin_procs += 1
            for se in ps["stmts"]:
                k = se["stmt"].tag
                if k == "incref":
                    self.stats.increfs_total += 1
                elif k in ("decref", "decref_if_initialized", "free"):
                    self.stats.decrefs_total += 1
                elif k == "assign_ref":
                    ex = se["stmt"].value["extra"]
                    if ex is not None and ex["take_kind"] == "take":
                        self.stats.takes_observed += 1

        # 1. Precompute borrowed-parameter mutation sites per procedure.
        for pid, ps in self.prog.procs.items():
            self._borrow_mut_params[pid] = self._find_borrowed_mut_params(ps)

        # 2. Structural per-procedure audits (dismantle, unpack RC, borrowed-call).
        for pid, ps in self.prog.procs.items():
            if ps["spec"]["body"] is None or not ps["stmts"]:
                continue
            self._audit_proc_structure(ps)
            self._audit_borrow_calls(ps)
            self._audit_static_unique_stamps(ps)

        # 3. Interprocedural symbolic refcount simulation from roots + unreached user procs.
        visited_procs: set[int] = set()
        entry_procs: list[int] = list(self.prog.root_procs)
        for pid in self.prog.exported_procs:
            if pid not in entry_procs:
                entry_procs.append(pid)

        for pid in entry_procs:
            ps = self.prog.procs.get(pid)
            if ps is None or ps["spec"]["body"] is None or not ps["stmts"]:
                continue
            self._simulate_entry(ps, visited_procs)

        # Also simulate any user procedure not reached from roots with fresh unique owned args.
        for pid, ps in self.prog.procs.items():
            if pid in visited_procs:
                continue
            if ps["spec"]["body"] is None or not ps["stmts"]:
                continue
            if classify_proc_scope(ps.get("debug_name")) != "user":
                continue
            self._simulate_entry(ps, visited_procs)

        return self.findings, self.stats

    # ------------------------------------------------------------------
    # Static check: `unique_args` stamped on obvious static literal
    # ------------------------------------------------------------------
    def _audit_static_unique_stamps(self, ps: dict[str, Any]) -> None:
        pid = ps["id"]
        pname = proc_label(ps)
        scope = classify_proc_scope(ps.get("debug_name"))
        static_locals: set[int] = set()
        for se in ps["stmts"]:
            st = se["stmt"]
            if st.tag == "assign_literal":
                vk = st.value["value"].tag
                if vk in ("str_literal", "bytes_literal", "static_data"):
                    static_locals.add(st.value["target"])
            elif st.tag == "assign_ref" and st.value["op"]["kind"] in PURE_ALIAS_REF_KINDS:
                if st.value["op"]["source"] in static_locals:
                    static_locals.add(st.value["target"])

        for se in ps["stmts"]:
            st = se["stmt"]
            if st.tag != "assign_low_level":
                continue
            v = st.value
            extra = v["extra"]
            ua = extra["unique_args"] if extra else 0
            if not ua:
                continue
            for idx, arg_lid in enumerate(v["args"]):
                if ((ua >> idx) & 1) and arg_lid in static_locals:
                    self._add_finding(Finding(
                        rule="U-UNSOUND-UNIQUE-STAMP",
                        severity="error",
                        scope=scope,
                        proc_id=pid,
                        proc_name=pname,
                        stmt_id=se["id"],
                        detail=(
                            f"op {v['op']} has unique_args bit {idx} stamped on "
                            f"static local l{arg_lid}"
                        ),
                    ))

    # ------------------------------------------------------------------
    # Borrowed-parameter mutation analysis (`U-BORROW-BLOCKS-MUT`)
    # ------------------------------------------------------------------
    def _find_borrowed_mut_params(self, ps: dict[str, Any]) -> set[int]:
        """Return parameter indices `i` that are marked borrowed in `rc_borrowed_params`
        yet whose value (or a field of it) is `incref`'d to feed a mutating op or
        consuming call inside `ps`."""
        borrowed_mask = ps["spec"]["rc_borrowed_params"]
        if not borrowed_mask or not ps["stmts"]:
            return set()
        args = list(ps["spec"]["args"])
        origin_param: dict[int, int] = {}
        for i, lid in enumerate(args):
            if (borrowed_mask >> i) & 1:
                origin_param[lid] = i

        # Propagate param origin through pure aliases and projections.
        changed = True
        while changed:
            changed = False
            for se in ps["stmts"]:
                st = se["stmt"]
                if st.tag == "assign_ref":
                    src = st.value["op"]["source"]
                    tgt = st.value["target"]
                    if src in origin_param and tgt not in origin_param:
                        origin_param[tgt] = origin_param[src]
                        changed = True
                elif st.tag == "set_local":
                    src = st.value["value"]
                    tgt = st.value["target"]
                    if src in origin_param and tgt not in origin_param:
                        origin_param[tgt] = origin_param[src]
                        changed = True

        increfd: set[int] = set()
        for se in ps["stmts"]:
            if se["stmt"].tag == "incref":
                increfd.add(se["stmt"].value["value"])

        # Track locals derived from incref'd borrowed params that reach a mutating op or owned call.
        result: set[int] = set()
        for se in ps["stmts"]:
            st = se["stmt"]
            if st.tag == "assign_low_level":
                v = st.value
                rce = v["rc_effect"]
                ucheck = (rce["may_runtime_uniqueness_check_args"] if rce else 0) | EXTRA_UNIQUENESS_OPS.get(v["op"], 0)
                if not ucheck:
                    continue
                for idx, alid in enumerate(v["args"]):
                    if ((ucheck >> idx) & 1) and alid in origin_param and alid in increfd:
                        result.add(origin_param[alid])
            elif st.tag == "assign_call":
                v = st.value
                callee = self.prog.procs.get(v["proc"])
                cb = callee["spec"]["rc_borrowed_params"] if callee else 0
                for idx, alid in enumerate(v["args"]):
                    if ((cb >> idx) & 1) == 0 and alid in origin_param and alid in increfd:
                        # Passed owned after incref of a borrowed param to a mutating callee.
                        if callee and self._proc_mutates_param(callee, idx):
                            result.add(origin_param[alid])
        return result

    def _proc_mutates_param(self, ps: dict[str, Any], param_idx: int) -> bool:
        args = list(ps["spec"]["args"])
        if param_idx >= len(args):
            return False
        tracked = {args[param_idx]}
        changed = True
        while changed:
            changed = False
            for se in ps["stmts"]:
                st = se["stmt"]
                if st.tag == "assign_ref" and st.value["op"]["source"] in tracked:
                    if st.value["target"] not in tracked:
                        tracked.add(st.value["target"])
                        changed = True
        for se in ps["stmts"]:
            st = se["stmt"]
            if st.tag == "assign_low_level":
                v = st.value
                rce = v["rc_effect"]
                ucheck = (rce["may_runtime_uniqueness_check_args"] if rce else 0) | EXTRA_UNIQUENESS_OPS.get(v["op"], 0)
                for idx, alid in enumerate(v["args"]):
                    if ((ucheck >> idx) & 1) and alid in tracked:
                        return True
        return False

    def _audit_borrow_calls(self, ps: dict[str, Any]) -> None:
        pid = ps["id"]
        pname = proc_label(ps)
        scope = classify_proc_scope(ps.get("debug_name"))
        live_w, live_f = self.prog.compute_future_uses(pid)
        for se in ps["stmts"]:
            st = se["stmt"]
            if st.tag != "assign_call":
                continue
            v = st.value
            callee_id = v["proc"]
            bad_params = self._borrow_mut_params.get(callee_id)
            if not bad_params:
                continue
            callee = self.prog.procs.get(callee_id)
            cname = proc_label(callee) if callee else f"p{callee_id}"
            sid = se["id"]
            fut_w = live_w.get(sid, set())
            fut_f_locals = {lid for lid, _ in live_f.get(sid, set())}
            for idx, alid in enumerate(v["args"]):
                if idx not in bad_params:
                    continue
                if alid not in fut_w and alid not in fut_f_locals:
                    self._add_finding(Finding(
                        rule="U-BORROW-BLOCKS-MUT",
                        severity="error",
                        scope=scope,
                        proc_id=pid,
                        proc_name=pname,
                        stmt_id=sid,
                        detail=(
                            f"dying arg l{alid} passed to borrowed param {idx} of "
                            f"{cname}(p{callee_id}) which increfs+mutates it"
                        ),
                    ))

    # ------------------------------------------------------------------
    # Structural per-procedure dismantle & unpack-RC audit
    # ------------------------------------------------------------------
    def _audit_proc_structure(self, ps: dict[str, Any]) -> None:
        pid = ps["id"]
        pname = proc_label(ps)
        scope = classify_proc_scope(ps.get("debug_name"))
        stmts = self.prog.proc_stmts[pid]
        body = ps["spec"]["body"]
        if body is None or body not in stmts:
            return
        borrowed_mask = ps["spec"]["rc_borrowed_params"]
        owned_params = {
            lid for i, lid in enumerate(ps["spec"]["args"])
            if ((borrowed_mask >> i) & 1) == 0 and self.prog.contains_refcounted(lid)
        }
        live_w, live_f = self.prog.compute_future_uses(pid)

        # Path state for structural audit:
        #   owned_aggs: set of local ids that are owned aggregate containers
        #   alias_root: local -> root local for pure aliases
        #   proj_of: local -> (agg_root, slot_key, is_unpack, take_kind)
        #   agg_slot_increfs: agg_root -> list of (slot_key, target_lid, inc_sid, is_unpack, mutated_before_dec)
        #   agg_whole_escaped: set of agg_roots used whole (not merely projected/decref'd)
        #   mutated_locals: set of locals passed to a mutating op or consuming call
        @dataclass
        class AState:
            sid: int
            owned_aggs: set[int]
            alias_root: dict[int, int]
            proj_of: dict[int, tuple[int, tuple[Any, ...], bool, str]]
            agg_slot_increfs: dict[int, list[list[Any]]]
            agg_whole_escaped: set[int]
            non_mut_increfs: dict[int, tuple[int, bool]]  # lid -> (inc_sid, used_in_mut_or_escape)
            joins: dict[int, int]
            join_visits: dict[int, int]
            steps: int = 0

            def clone(self, next_sid: int) -> AState:
                return AState(
                    sid=next_sid,
                    owned_aggs=set(self.owned_aggs),
                    alias_root=dict(self.alias_root),
                    proj_of=dict(self.proj_of),
                    agg_slot_increfs={
                        k: [list(item) for item in vs] for k, vs in self.agg_slot_increfs.items()
                    },
                    agg_whole_escaped=set(self.agg_whole_escaped),
                    non_mut_increfs=dict(self.non_mut_increfs),
                    joins=dict(self.joins),
                    join_visits=dict(self.join_visits),
                    steps=self.steps,
                )

        def root_of(st_state: AState, lid: int) -> int:
            seen: set[int] = set()
            cur = lid
            while cur in st_state.alias_root and cur not in seen:
                seen.add(cur)
                cur = st_state.alias_root[cur]
            return cur

        init = AState(
            sid=body,
            owned_aggs=set(owned_params),
            alias_root={},
            proj_of={},
            agg_slot_increfs={},
            agg_whole_escaped=set(),
            non_mut_increfs={},
            joins={},
            join_visits={},
        )
        worklist: list[AState] = [init]
        paths_done = 0

        while worklist and paths_done < MAX_AUDIT_PATHS:
            state = worklist.pop()
            while state.steps < MAX_AUDIT_STEPS:
                state.steps += 1
                sid = state.sid
                stmt = stmts.get(sid)
                if stmt is None:
                    break
                k = stmt.tag
                v = stmt.value

                if k == "join":
                    state.joins[v["id"]] = v["body"]
                    state.sid = v["remainder"]
                    continue
                if k == "jump":
                    jid = v["target"]
                    cnt = state.join_visits.get(jid, 0)
                    if cnt >= MAX_JOIN_VISITS or jid not in state.joins:
                        break
                    state.join_visits[jid] = cnt + 1
                    state.sid = state.joins[jid]
                    continue
                if k in ("ret", "crash", "expect_err", "runtime_error", "comptime_exhaustiveness_failed"):
                    if k == "ret":
                        r = root_of(state, v["value"])
                        state.agg_whole_escaped.add(r)
                        if v["value"] in state.non_mut_increfs:
                            inc_s, _ = state.non_mut_increfs[v["value"]]
                            state.non_mut_increfs[v["value"]] = (inc_s, True)
                    break

                if k == "switch_stmt":
                    targets = [b["body"] for b in v["branches"]] + [v["default_branch"]]
                    for t in targets[1:]:
                        if len(worklist) < MAX_AUDIT_PATHS:
                            worklist.append(state.clone(t))
                    state.sid = targets[0]
                    continue
                if k == "switch_initialized_payload":
                    if len(worklist) < MAX_AUDIT_PATHS:
                        worklist.append(state.clone(v["uninitialized_branch"]))
                    state.sid = v["initialized_branch"]
                    continue
                if k == "str_match":
                    if len(worklist) < MAX_AUDIT_PATHS:
                        worklist.append(state.clone(v["on_miss"]))
                    state.sid = v["on_match"]
                    continue
                if k == "str_match_set":
                    for arm in v["arms"]:
                        if len(worklist) < MAX_AUDIT_PATHS:
                            worklist.append(state.clone(arm["on_match"]))
                    state.sid = v["on_miss"]
                    continue

                if k in ("assign_struct", "assign_tag", "assign_call", "assign_low_level", "assign_list"):
                    tgt = v["target"]
                    # Mark operand escapes / consuming uses.
                    consumed_ops: list[int] = []
                    mutated_ops: list[int] = []
                    if k == "assign_struct":
                        consumed_ops = list(v["fields"])
                    elif k == "assign_tag":
                        if v["payload"] is not None:
                            consumed_ops = [v["payload"]]
                    elif k == "assign_list":
                        consumed_ops = list(v["elems"])
                    elif k == "assign_call":
                        callee = self.prog.procs.get(v["proc"])
                        cb = callee["spec"]["rc_borrowed_params"] if callee else 0
                        for idx, alid in enumerate(v["args"]):
                            if ((cb >> idx) & 1) == 0:
                                consumed_ops.append(alid)
                                if callee and self._proc_mutates_param(callee, idx):
                                    mutated_ops.append(alid)
                    elif k == "assign_low_level":
                        rce = v["rc_effect"]
                        cons = rce["consume_args"] if rce else 0
                        ret_m = rce["retain_args"] if rce else 0
                        ucheck = (rce["may_runtime_uniqueness_check_args"] if rce else 0) | EXTRA_UNIQUENESS_OPS.get(v["op"], 0)
                        for idx, alid in enumerate(v["args"]):
                            if ((cons | ret_m) >> idx) & 1:
                                consumed_ops.append(alid)
                            if (ucheck >> idx) & 1:
                                mutated_ops.append(alid)

                    for lid in consumed_ops:
                        r = root_of(state, lid)
                        state.agg_whole_escaped.add(r)
                        if lid in state.non_mut_increfs:
                            inc_s, _ = state.non_mut_increfs[lid]
                            state.non_mut_increfs[lid] = (inc_s, True)
                        for items in state.agg_slot_increfs.values():
                            for item in items:
                                if item[1] == lid or root_of(state, item[1]) == r:
                                    if lid in mutated_ops:
                                        item[4] = True

                    if self.prog.is_aggregate_layout(tgt) and self.prog.contains_refcounted(tgt):
                        state.owned_aggs.add(tgt)
                        state.agg_whole_escaped.discard(tgt)
                        state.agg_slot_increfs.pop(tgt, None)

                    state.sid = v["next"]
                    continue

                if k == "set_local":
                    tgt = v["target"]
                    src = v["value"]
                    r = root_of(state, src)
                    state.agg_whole_escaped.add(r)
                    if src in state.non_mut_increfs:
                        inc_s, _ = state.non_mut_increfs[src]
                        state.non_mut_increfs[src] = (inc_s, True)
                    if self.prog.is_aggregate_layout(tgt) and self.prog.contains_refcounted(tgt):
                        state.owned_aggs.add(tgt)
                        state.agg_whole_escaped.discard(tgt)
                        state.agg_slot_increfs.pop(tgt, None)
                    state.sid = v["next"]
                    continue

                if k == "assign_ref":
                    tgt = v["target"]
                    op = v["op"]
                    ok = op["kind"]
                    src = op["source"]
                    ex = v["extra"]
                    tk = ex["take_kind"] if ex else "none"
                    if ok in PURE_ALIAS_REF_KINDS:
                        if src in state.proj_of:
                            state.proj_of[tgt] = state.proj_of[src]
                        else:
                            state.alias_root[tgt] = root_of(state, src)
                    elif ok in FIELD_REF_KINDS:
                        is_unpack = ok in ("tag_payload", "tag_payload_struct")
                        if src in state.proj_of:
                            p_agg, p_slot, p_unp, p_tk = state.proj_of[src]
                            if p_tk == "none":
                                slot_key = p_slot + ((ok, op["index"]),)
                                state.proj_of[tgt] = (p_agg, slot_key, p_unp or is_unpack, tk)
                                # If this same slot was already incref'd earlier on `p_agg`,
                                # this later projection proves the slot is genuinely read twice.
                                for item in state.agg_slot_increfs.get(p_agg, ()):
                                    if item[0] == slot_key:
                                        item[5] = True
                            else:
                                # Parent projection took ownership, so `src` is its own owned container.
                                state.owned_aggs.add(src)
                                slot_key = ((ok, op["index"]),)
                                state.proj_of[tgt] = (src, slot_key, is_unpack, tk)
                                for item in state.agg_slot_increfs.get(src, ()):
                                    if item[0] == slot_key:
                                        item[5] = True
                        else:
                            agg = root_of(state, src)
                            slot_key = ((ok, op["index"]),)
                            state.proj_of[tgt] = (agg, slot_key, is_unpack, tk)
                            for item in state.agg_slot_increfs.get(agg, ()):
                                if item[0] == slot_key:
                                    item[5] = True
                            if tk == "take" and self.prog.is_aggregate_layout(tgt):
                                state.owned_aggs.add(tgt)
                    state.sid = v["next"]
                    continue

                if k == "incref":
                    lid = v["value"]
                    if lid in state.proj_of:
                        agg, slot_key, is_unpack, tk = state.proj_of[lid]
                        if agg in state.owned_aggs and tk == "none":
                            # [slot_key, target_lid, inc_sid, is_unpack, mutated_before_dec, read_again_after]
                            state.agg_slot_increfs.setdefault(agg, []).append(
                                [slot_key, lid, sid, is_unpack, False, False]
                            )
                    else:
                        state.non_mut_increfs[lid] = (sid, False)
                    state.sid = v["next"]
                    continue

                if k in ("decref", "decref_if_initialized", "free"):
                    lid = v["value"]
                    r = root_of(state, lid)
                    # If a previously incref'd projected field itself is decref'd, drop it
                    # from live slot increfs on its parent aggregate.
                    if lid in state.proj_of:
                        p_agg = state.proj_of[lid][0]
                        if p_agg in state.agg_slot_increfs:
                            state.agg_slot_increfs[p_agg] = [
                                it for it in state.agg_slot_increfs[p_agg] if it[1] != lid
                            ]
                    if r in state.agg_slot_increfs and r not in state.agg_whole_escaped:
                        # Dying owned aggregate released AFTER one or more `take=none`
                        # projected fields were `incref`'d!
                        fut_w = live_w.get(sid, set())
                        fut_f = live_f.get(sid, set())
                        seen_slots: set[tuple[Any, ...]] = set()
                        for slot_key, proj_lid, inc_sid, is_unpack, mutated_before, read_again in state.agg_slot_increfs[r]:
                            # If the slot was genuinely read again through `r` after the incref,
                            # the container needed to retain its unit for that second read.
                            if read_again:
                                continue
                            # Verify the same slot isn't read again through `r` after decref.
                            if r in fut_w:
                                continue
                            # Check if slot was incref'd twice (legitimate duplication of one field).
                            dup_count = sum(1 for it in state.agg_slot_increfs[r] if it[0] == slot_key)
                            if dup_count > 1:
                                continue
                            if slot_key in seen_slots:
                                continue
                            seen_slots.add(slot_key)
                            phase = "after-mutate (forces runtime copy)" if mutated_before else "before-mutate (redundant RC, breaks static unique_args)"
                            rule = "U-REDUNDANT-RC-UNPACK" if (is_unpack or self.prog.layout_tag(r) == "tag_union") else "U-NO-DISMANTLE"
                            self._add_finding(Finding(
                                rule=rule,
                                severity="error",
                                scope=scope,
                                proc_id=pid,
                                proc_name=pname,
                                stmt_id=inc_sid,
                                detail=(
                                    f"dying owned aggregate l{r} ({self.prog.layout_tag(r)}) "
                                    f"projected slot {slot_key} into l{proj_lid} with take=none + "
                                    f"incref at s{inc_sid}, then decref l{r} at s{sid} [{phase}]"
                                ),
                                cause_sites=(f"{pname}:s{inc_sid}", f"{pname}:s{sid}"),
                            ))
                        state.agg_slot_increfs.pop(r, None)

                    if lid in state.non_mut_increfs:
                        inc_s, escaped = state.non_mut_increfs.pop(lid)
                        if not escaped:
                            sev = "error" if self.strict_rc else "warn"
                            self._add_finding(Finding(
                                rule="U-SPURIOUS-INCREF",
                                severity=sev,
                                scope=scope,
                                proc_id=pid,
                                proc_name=pname,
                                stmt_id=inc_s,
                                detail=(
                                    f"local l{lid} incref'd at s{inc_s} and decref'd at s{sid} "
                                    f"without escaping or being consumed"
                                ),
                                cause_sites=(f"{pname}:s{inc_s}", f"{pname}:s{sid}"),
                            ))

                    state.sid = v["next"]
                    continue

                if k == "dyn":
                    op = v["data"]
                    if op.tag == "record":
                        for flid in op.value["fields"]:
                            state.agg_whole_escaped.add(root_of(state, flid))
                    elif op.tag == "tag":
                        for plid in op.value["payloads"]:
                            state.agg_whole_escaped.add(root_of(state, plid))
                    elif op.tag == "copy":
                        state.agg_whole_escaped.add(root_of(state, op.value["src"]))
                    state.sid = v["next"]
                    continue

                # Any other sequential statement
                nxt = v.get("next") if isinstance(v, dict) else None
                if nxt is None:
                    break
                state.sid = nxt

            paths_done += 1

    # ------------------------------------------------------------------
    # Interprocedural symbolic refcount heap simulation
    # ------------------------------------------------------------------
    def _simulate_entry(self, ps: dict[str, Any], visited_procs: set[int]) -> None:
        pid = ps["id"]
        pname = proc_label(ps)
        body = ps["spec"]["body"]
        if body is None:
            return
        heap = HeapEnv()
        init_locals: dict[int, Val] = {}
        borrowed_mask = ps["spec"]["rc_borrowed_params"]
        for i, lid in enumerate(ps["spec"]["args"]):
            loc = self.prog.locals.get(lid)
            if loc is None:
                init_locals[lid] = ScalarVal()
                continue
            is_borrowed = bool((borrowed_mask >> i) & 1)
            init_locals[lid] = heap.synth_for_layout(
                self.prog,
                loc["layout_idx"],
                f"{pname}:arg{i}",
                static=False,
                born_unique=not is_borrowed,
            )
        frame = Frame(proc_id=pid, proc_name=pname, locals_val=init_locals)
        self._run_sim(heap, [frame], body, visited_procs)

    def _run_sim(
        self,
        init_heap: HeapEnv,
        init_frames: list[Frame],
        init_sid: int,
        visited_procs: set[int],
    ) -> None:
        @dataclass
        class SimPath:
            heap: HeapEnv
            frames: list[Frame]
            sid: int
            steps: int = 0

            def clone(self, next_sid: int) -> SimPath:
                return SimPath(
                    heap=self.heap.clone(),
                    frames=[f.clone() for f in self.frames],
                    sid=next_sid,
                    steps=self.steps,
                )

        worklist: list[SimPath] = [SimPath(heap=init_heap, frames=init_frames, sid=init_sid)]
        paths_done = 0

        while worklist and paths_done < MAX_PATHS_PER_ROOT:
            path = worklist.pop()
            while path.steps < MAX_STEPS_PER_PATH and path.frames:
                path.steps += 1
                frame = path.frames[-1]
                visited_procs.add(frame.proc_id)
                stmts = self.prog.proc_stmts.get(frame.proc_id, {})
                stmt = stmts.get(path.sid)
                if stmt is None:
                    break
                k = stmt.tag
                v = stmt.value
                cur_sid = path.sid

                if k == "join":
                    frame.joins[v["id"]] = (list(v["params"]), v["body"])
                    path.sid = v["remainder"]
                    continue

                if k == "jump":
                    jid = v["target"]
                    cnt = frame.join_visits.get(jid, 0)
                    if cnt >= MAX_JOIN_VISITS or jid not in frame.joins:
                        break
                    frame.join_visits[jid] = cnt + 1
                    path.sid = frame.joins[jid][1]
                    continue

                if k == "ret":
                    ret_val = frame.locals_val.get(v["value"], ScalarVal())
                    path.frames.pop()
                    if not path.frames:
                        break
                    caller = path.frames[-1]
                    assert caller.ret_stmt_id is not None
                    call_stmt = self.prog.proc_stmts[caller.proc_id][caller.ret_stmt_id]
                    caller.locals_val[call_stmt.value["target"]] = ret_val
                    path.sid = call_stmt.value["next"]
                    caller.ret_stmt_id = None
                    continue

                if k in ("crash", "expect_err", "runtime_error", "comptime_exhaustiveness_failed"):
                    break

                if k == "switch_stmt":
                    targets = [b["body"] for b in v["branches"]] + [v["default_branch"]]
                    for t in targets[1:]:
                        if len(worklist) < MAX_PATHS_PER_ROOT:
                            worklist.append(path.clone(t))
                    path.sid = targets[0]
                    continue

                if k == "switch_initialized_payload":
                    if len(worklist) < MAX_PATHS_PER_ROOT:
                        worklist.append(path.clone(v["uninitialized_branch"]))
                    path.sid = v["initialized_branch"]
                    continue

                if k == "str_match":
                    if len(worklist) < MAX_PATHS_PER_ROOT:
                        worklist.append(path.clone(v["on_miss"]))
                    path.sid = v["on_match"]
                    continue

                if k == "str_match_set":
                    for arm in v["arms"]:
                        if len(worklist) < MAX_PATHS_PER_ROOT:
                            worklist.append(path.clone(arm["on_match"]))
                    path.sid = v["on_miss"]
                    continue

                if k == "init_uninitialized":
                    frame.locals_val[v["target"]] = ScalarVal()
                    path.sid = v["next"]
                    continue

                if k == "assign_literal":
                    tgt = v["target"]
                    lv: structural.Tagged = v["value"]
                    if lv.tag in ("str_literal", "bytes_literal", "static_data"):
                        loc = self.prog.locals.get(tgt)
                        lidx = loc["layout_idx"] if loc else -1
                        frame.locals_val[tgt] = path.heap.synth_for_layout(
                            self.prog, lidx, f"{frame.proc_name}:lit@s{cur_sid}",
                            static=True, born_unique=False,
                        )
                    else:
                        frame.locals_val[tgt] = ScalarVal()
                    path.sid = v["next"]
                    continue

                if k == "assign_list":
                    frame.locals_val[v["target"]] = path.heap.fresh_cell(
                        f"{frame.proc_name}:list@s{cur_sid}", static=False, born_unique=True
                    )
                    path.sid = v["next"]
                    continue

                if k == "assign_struct":
                    fields = {
                        i: frame.locals_val.get(flid, ScalarVal())
                        for i, flid in enumerate(v["fields"])
                    }
                    frame.locals_val[v["target"]] = StructVal(owner_id=path.heap.fresh_oid(), fields=fields)
                    path.sid = v["next"]
                    continue

                if k == "store_struct":
                    fields = {
                        i: frame.locals_val.get(flid, ScalarVal())
                        for i, flid in enumerate(v["fields"])
                    }
                    frame.locals_val[v["dest"]] = StructVal(owner_id=path.heap.fresh_oid(), fields=fields)
                    path.sid = v["next"]
                    continue

                if k == "assign_tag":
                    plid = v["payload"]
                    pval = frame.locals_val.get(plid, ScalarVal()) if plid is not None else None
                    frame.locals_val[v["target"]] = TagVal(
                        owner_id=path.heap.fresh_oid(), variant=v["variant_index"], payload=pval
                    )
                    path.sid = v["next"]
                    continue

                if k == "store_tag":
                    plid = v["payload"]
                    pval = frame.locals_val.get(plid, ScalarVal()) if plid is not None else None
                    frame.locals_val[v["dest"]] = TagVal(
                        owner_id=path.heap.fresh_oid(), variant=v["variant_index"], payload=pval
                    )
                    path.sid = v["next"]
                    continue

                if k == "set_local":
                    frame.locals_val[v["target"]] = frame.locals_val.get(v["value"], ScalarVal())
                    path.sid = v["next"]
                    continue

                if k == "assign_ref":
                    tgt = v["target"]
                    op = v["op"]
                    ok = op["kind"]
                    src = op["source"]
                    src_val = frame.locals_val.get(src, ScalarVal())
                    ex = v["extra"]
                    tk = ex["take_kind"] if ex else "none"

                    if ok in PURE_ALIAS_REF_KINDS:
                        frame.locals_val[tgt] = src_val
                    elif ok == "discriminant":
                        frame.locals_val[tgt] = ScalarVal()
                    elif ok == "field":
                        fidx = op["index"]
                        if isinstance(src_val, StructVal) and fidx in src_val.fields:
                            frame.locals_val[tgt] = src_val.fields[fidx]
                            if tk == "take":
                                _mark_taken_in_frame(frame, src_val, fidx)
                        elif isinstance(src_val, DynVal):
                            if fidx not in src_val.fields:
                                loc = self.prog.locals.get(tgt)
                                lidx = loc["layout_idx"] if loc else -1
                                src_cell = path.heap.cells.get(src_val.cid)
                                fv = path.heap.synth_for_layout(
                                    self.prog, lidx, f"{frame.proc_name}:dynf{fidx}@s{cur_sid}",
                                    static=bool(src_cell and src_cell.static),
                                    born_unique=bool(src_cell and src_cell.born_unique),
                                )
                                if src_cell and not src_cell.static and src_cell.count > 1:
                                    for c_id in _reachable_cids(fv, include_taken=True):
                                        c = path.heap.cells[c_id]
                                        c.count = src_cell.count
                                        c.incref_sites.extend(src_cell.incref_sites)
                                src_val.fields[fidx] = fv
                            frame.locals_val[tgt] = src_val.fields[fidx]
                            if tk == "take":
                                _mark_taken_in_frame(frame, src_val, fidx)
                        else:
                            loc = self.prog.locals.get(tgt)
                            lidx = loc["layout_idx"] if loc else -1
                            frame.locals_val[tgt] = path.heap.synth_for_layout(
                                self.prog, lidx, f"{frame.proc_name}:f{fidx}@s{cur_sid}",
                                born_unique=False,
                            )
                    elif ok in ("tag_payload", "tag_payload_struct"):
                        if isinstance(src_val, TagVal) and src_val.payload is not None:
                            frame.locals_val[tgt] = src_val.payload
                            if tk == "take":
                                _mark_taken_in_frame(frame, src_val, "payload")
                        elif isinstance(src_val, DynVal):
                            if src_val.payload is None:
                                loc = self.prog.locals.get(tgt)
                                lidx = loc["layout_idx"] if loc else -1
                                src_cell = path.heap.cells.get(src_val.cid)
                                pv = path.heap.synth_for_layout(
                                    self.prog, lidx, f"{frame.proc_name}:dynp@s{cur_sid}",
                                    static=bool(src_cell and src_cell.static),
                                    born_unique=bool(src_cell and src_cell.born_unique),
                                )
                                if src_cell and not src_cell.static and src_cell.count > 1:
                                    for c_id in _reachable_cids(pv, include_taken=True):
                                        c = path.heap.cells[c_id]
                                        c.count = src_cell.count
                                        c.incref_sites.extend(src_cell.incref_sites)
                                src_val.payload = pv
                            frame.locals_val[tgt] = src_val.payload
                            if tk == "take":
                                _mark_taken_in_frame(frame, src_val, "payload")
                        else:
                            loc = self.prog.locals.get(tgt)
                            lidx = loc["layout_idx"] if loc else -1
                            frame.locals_val[tgt] = path.heap.synth_for_layout(
                                self.prog, lidx, f"{frame.proc_name}:tp@s{cur_sid}",
                                born_unique=False,
                            )
                    path.sid = v["next"]
                    continue

                if k == "incref":
                    lid = v["value"]
                    cnt = v.get("count") or 1
                    val = frame.locals_val.get(lid)
                    if val is not None:
                        path.heap.incref(val, int(cnt), (frame.proc_name, cur_sid, lid))
                    path.sid = v["next"]
                    continue

                if k in ("decref", "decref_if_initialized", "free"):
                    lid = v["value"]
                    val = frame.locals_val.get(lid)
                    if val is not None:
                        path.heap.decref(val)
                    path.sid = v["next"]
                    continue

                if k == "assign_low_level":
                    self._handle_low_level(path, frame, cur_sid, v)
                    path.sid = v["next"]
                    continue

                if k == "assign_call":
                    callee_id = v["proc"]
                    callee = self.prog.procs.get(callee_id)
                    if (
                        callee is not None
                        and callee["spec"]["body"] is not None
                        and callee["stmts"]
                        and len(path.frames) < MAX_CALL_DEPTH
                    ):
                        cargs = list(callee["spec"]["args"])
                        callee_locals: dict[int, Val] = {}
                        for formal, actual in zip(cargs, v["args"]):
                            callee_locals[formal] = frame.locals_val.get(actual, ScalarVal())
                        frame.ret_stmt_id = cur_sid
                        path.frames.append(
                            Frame(proc_id=callee_id, proc_name=proc_label(callee), locals_val=callee_locals)
                        )
                        path.sid = callee["spec"]["body"]
                    else:
                        tgt = v["target"]
                        loc = self.prog.locals.get(tgt)
                        lidx = loc["layout_idx"] if loc else -1
                        ret_uniq = bool(callee["spec"]["rc_ret_unique"]) if callee else False
                        ret_uf = int(callee["spec"]["rc_ret_unique_fields"]) if callee else 0
                        frame.locals_val[tgt] = path.heap.synth_for_layout(
                            self.prog, lidx, f"{frame.proc_name}:call@s{cur_sid}",
                            born_unique=ret_uniq, unique_fields_mask=ret_uf,
                        )
                        path.sid = v["next"]
                    continue

                if k == "dyn":
                    tgt = v["target"]
                    op: structural.Tagged = v["data"]
                    dk = op.tag
                    dv = op.value
                    if tgt is not None:
                        if dk == "copy":
                            frame.locals_val[tgt] = frame.locals_val.get(dv["src"], ScalarVal())
                        elif dk == "record":
                            fields = {
                                i: frame.locals_val.get(flid, ScalarVal())
                                for i, flid in enumerate(dv["fields"])
                            }
                            frame.locals_val[tgt] = StructVal(owner_id=path.heap.fresh_oid(), fields=fields)
                        elif dk == "tag":
                            pl = dv["payloads"]
                            pval = frame.locals_val.get(pl[0], ScalarVal()) if len(pl) == 1 else (
                                StructVal(
                                    owner_id=path.heap.fresh_oid(),
                                    fields={i: frame.locals_val.get(p, ScalarVal()) for i, p in enumerate(pl)},
                                ) if pl else None
                            )
                            frame.locals_val[tgt] = TagVal(owner_id=path.heap.fresh_oid(), variant=None, payload=pval)
                        elif dk == "field_addr":
                            base_val = frame.locals_val.get(dv["base"], ScalarVal())
                            fi = dv["field_index"]
                            if isinstance(fi, structural.Tagged) and fi.tag == "immediate" and isinstance(base_val, StructVal):
                                frame.locals_val[tgt] = base_val.fields.get(fi.value, ScalarVal())
                            else:
                                loc = self.prog.locals.get(tgt)
                                lidx = loc["layout_idx"] if loc else -1
                                frame.locals_val[tgt] = path.heap.synth_for_layout(
                                    self.prog, lidx, f"{frame.proc_name}:dynfa@s{cur_sid}", born_unique=False
                                )
                        elif dk == "tag_payload_addr":
                            base_val = frame.locals_val.get(dv["base"], ScalarVal())
                            if isinstance(base_val, TagVal) and base_val.payload is not None:
                                frame.locals_val[tgt] = base_val.payload
                            else:
                                loc = self.prog.locals.get(tgt)
                                lidx = loc["layout_idx"] if loc else -1
                                frame.locals_val[tgt] = path.heap.synth_for_layout(
                                    self.prog, lidx, f"{frame.proc_name}:dyntpa@s{cur_sid}", born_unique=False
                                )
                        elif dk in ("table_entry", "tag_discriminant"):
                            frame.locals_val[tgt] = ScalarVal()
                        else:
                            loc = self.prog.locals.get(tgt)
                            lidx = loc["layout_idx"] if loc else -1
                            frame.locals_val[tgt] = path.heap.synth_for_layout(
                                self.prog, lidx, f"{frame.proc_name}:dyn_{dk}@s{cur_sid}", born_unique=False
                            )
                    path.sid = v["next"]
                    continue

                if k in ("assign_call_erased", "assign_packed_erased_fn"):
                    tgt = v["target"]
                    loc = self.prog.locals.get(tgt)
                    lidx = loc["layout_idx"] if loc else -1
                    frame.locals_val[tgt] = path.heap.synth_for_layout(
                        self.prog, lidx, f"{frame.proc_name}:{k}@s{cur_sid}",
                        born_unique=(k == "assign_packed_erased_fn"),
                    )
                    path.sid = v["next"]
                    continue

                nxt = v.get("next") if isinstance(v, dict) else None
                if nxt is None:
                    break
                path.sid = nxt

            paths_done += 1

    def _handle_low_level(self, path: Any, frame: Frame, cur_sid: int, v: dict[str, Any]) -> None:
        op = v["op"]
        args = list(v["args"])
        rce = v["rc_effect"]
        extra = v["extra"]
        ua = extra["unique_args"] if extra else 0
        ucheck = (rce["may_runtime_uniqueness_check_args"] if rce else 0) | EXTRA_UNIQUENESS_OPS.get(op, 0)
        consume = rce["consume_args"] if rce else 0
        res_uniq = bool(rce["result_unique"]) if rce else False
        res_aliases = rce["result_aliases_consumed_args"] if rce else 0
        res_borrows = rce["result_borrows_args"] if rce else 0
        res_shares = rce["result_shares_args"] if rce else 0
        may_alloc = bool(rce["may_allocate"]) if rce else False

        for idx, alid in enumerate(args):
            if not ((ucheck >> idx) & 1) and not ((ua >> idx) & 1):
                continue
            val = frame.locals_val.get(alid)
            cid = _outer_cid(val) if val is not None else None
            if cid is None:
                continue
            cell = path.heap.cells.get(cid)
            if cell is None:
                continue

            self.stats.mut_ops_checked += 1
            stamped = bool((ua >> idx) & 1)
            if stamped:
                self.stats.mut_ops_unique_stamped += 1

            # 1. Soundness check: unique_args stamped on static or count != 1 cell!
            if stamped and (cell.static or cell.count != 1):
                scope = classify_proc_scope(self.prog.procs[frame.proc_id].get("debug_name"))
                causes = tuple(f"{p}:s{s}(l{l})" for p, s, l in cell.incref_sites)
                self._add_finding(Finding(
                    rule="U-UNSOUND-UNIQUE-STAMP",
                    severity="error",
                    scope=scope,
                    proc_id=frame.proc_id,
                    proc_name=frame.proc_name,
                    stmt_id=cur_sid,
                    detail=(
                        f"op {op} arg {idx} (l{alid}) has unique_args stamped, "
                        f"but cell #{cid} ({cell.origin}) has static={cell.static} count={cell.count}"
                    ),
                    cause_sites=causes,
                ))
                continue

            if cell.static:
                self.stats.mut_ops_static += 1
                continue

            if cell.count == 1:
                self.stats.mut_ops_unique_runtime += 1
                if self.opt == "speed" and cell.born_unique and not stamped and ((ucheck >> idx) & 1):
                    self.stats.unproven_speed_ops += 1
                    if self.strict_speed_proofs:
                        scope = classify_proc_scope(self.prog.procs[frame.proc_id].get("debug_name"))
                        self._add_finding(Finding(
                            rule="U-UNPROVEN-UNIQUE-SPEED",
                            severity="info",
                            scope=scope,
                            proc_id=frame.proc_id,
                            proc_name=frame.proc_name,
                            stmt_id=cur_sid,
                            detail=(
                                f"op {op} arg {idx} (l{alid}) is born-unique with count=1 "
                                f"at --opt=speed, yet unique_args bit {idx} is 0"
                            ),
                        ))
            elif cell.count > 1:
                other_live = _has_other_semantic_holder(self.prog, path.frames, cur_sid, cid)
                if other_live and not self.linear:
                    self.stats.mut_ops_shared_semantic += 1
                else:
                    self.stats.mut_ops_shared_spurious += 1
                    # Attribute scope to the offending incref site(s) if any are user code.
                    cause_procs = [p for p, _, _ in cell.incref_sites]
                    if any(classify_proc_scope(p) == "user" for p in cause_procs):
                        scope = "user"
                    else:
                        scope = classify_proc_scope(self.prog.procs[frame.proc_id].get("debug_name"))
                    causes = tuple(f"{p}:s{s}(l{l})" for p, s, l in cell.incref_sites)
                    reason = "dead-holder incref" if not other_live else "shared in linear pipeline"
                    self._add_finding(Finding(
                        rule="U-SHARED-MUT",
                        severity="error",
                        scope=scope,
                        proc_id=frame.proc_id,
                        proc_name=frame.proc_name,
                        stmt_id=cur_sid,
                        detail=(
                            f"op {op} arg {idx} (l{alid}) receives shared cell #{cid} "
                            f"({cell.origin}) with count={cell.count} ({reason}) -> forces runtime copy"
                        ),
                        cause_sites=causes,
                    ))

        # Produce the result value of the low-level op.
        tgt = v["target"]
        loc = self.prog.locals.get(tgt)
        lidx = loc["layout_idx"] if loc else -1

        # Consumed arguments that are NOT aliased into the result drop 1 unit.
        for idx, alid in enumerate(args):
            if ((consume >> idx) & 1) and not ((res_aliases >> idx) & 1):
                val = frame.locals_val.get(alid)
                if val is not None:
                    path.heap.decref(val)

        if res_aliases:
            for idx, alid in enumerate(args):
                if (res_aliases >> idx) & 1:
                    in_val = frame.locals_val.get(alid)
                    in_cid = _outer_cid(in_val) if in_val is not None else None
                    if in_cid is not None:
                        in_cell = path.heap.cells.get(in_cid)
                        if in_cell is not None and not in_cell.static and in_cell.count == 1:
                            # Mutated in place: fresh unique cell (old handle moved).
                            frame.locals_val[tgt] = path.heap.fresh_cell(
                                f"{frame.proc_name}:{op}@s{cur_sid}", static=False, born_unique=True
                            )
                            in_cell.count = 0
                            break
                        else:
                            # Runtime copy path: old cell loses 1 unit, result is a fresh count-1 copy.
                            if in_cell is not None and not in_cell.static and in_cell.count > 0:
                                in_cell.count -= 1
                            frame.locals_val[tgt] = path.heap.fresh_cell(
                                f"{frame.proc_name}:{op}_copy@s{cur_sid}", static=False, born_unique=True
                            )
                            break
            else:
                frame.locals_val[tgt] = path.heap.synth_for_layout(
                    self.prog, lidx, f"{frame.proc_name}:{op}@s{cur_sid}", born_unique=res_uniq
                )
        elif res_uniq or may_alloc:
            frame.locals_val[tgt] = path.heap.synth_for_layout(
                self.prog, lidx, f"{frame.proc_name}:{op}@s{cur_sid}", born_unique=res_uniq or may_alloc
            )
        elif res_borrows or res_shares:
            mask = res_borrows | res_shares
            chosen: Val | None = None
            for idx, alid in enumerate(args):
                if (mask >> idx) & 1:
                    chosen = frame.locals_val.get(alid)
                    break
            if chosen is not None and self.prog.is_heap_cell_layout(lidx):
                frame.locals_val[tgt] = chosen
            else:
                frame.locals_val[tgt] = path.heap.synth_for_layout(
                    self.prog, lidx, f"{frame.proc_name}:{op}@s{cur_sid}", born_unique=False
                )
        else:
            frame.locals_val[tgt] = path.heap.synth_for_layout(
                self.prog, lidx, f"{frame.proc_name}:{op}@s{cur_sid}", born_unique=False
            )


def analyze_obs_file(
    path: str,
    *,
    opt: str = "dev",
    linear: bool = False,
    strict_rc: bool = False,
    strict_speed_proofs: bool = False,
    include_builtins: bool = False,
) -> tuple[list[Finding], Stats]:
    stream = structural.load_stream(path)
    records = stream.by_point("lir.final")
    all_findings: list[Finding] = []
    total_stats = Stats()
    seen: set[tuple[str, str, int, str]] = set()

    for rec in records:
        pv = ProgramView(rec.data)
        analyzer = Analyzer(
            pv,
            opt=opt,
            linear=linear,
            strict_rc=strict_rc,
            strict_speed_proofs=strict_speed_proofs,
        )
        findings, st = analyzer.run()
        total_stats.records += st.records
        total_stats.procs += st.procs
        total_stats.user_procs += st.user_procs
        total_stats.builtin_procs += st.builtin_procs
        total_stats.mut_ops_checked += st.mut_ops_checked
        total_stats.mut_ops_unique_runtime += st.mut_ops_unique_runtime
        total_stats.mut_ops_unique_stamped += st.mut_ops_unique_stamped
        total_stats.mut_ops_static += st.mut_ops_static
        total_stats.mut_ops_shared_semantic += st.mut_ops_shared_semantic
        total_stats.mut_ops_shared_spurious += st.mut_ops_shared_spurious
        total_stats.takes_observed += st.takes_observed
        total_stats.increfs_total += st.increfs_total
        total_stats.decrefs_total += st.decrefs_total
        total_stats.unproven_speed_ops += st.unproven_speed_ops

        for f in findings:
            if not include_builtins and f.scope == "builtin":
                continue
            key = (f.rule, f.proc_name, f.stmt_id, f.detail)
            if key not in seen:
                seen.add(key)
                all_findings.append(f)

    return all_findings, total_stats


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Analyze lir.final .obs streams for FBIP / uniqueness preservation.")
    ap.add_argument("files", nargs="+", help=".obs files produced by ROC_OBSERVE=lir.final@...")
    ap.add_argument("--opt", choices=("dev", "speed"), default="dev", help="Optimization mode used to produce the .obs")
    ap.add_argument("--linear", action="store_true", help="Treat the input program as strictly linear (no intentional container aliasing)")
    ap.add_argument("--strict-rc", action="store_true", help="Promote U-SPURIOUS-INCREF warnings to errors")
    ap.add_argument("--strict-speed-proofs", action="store_true", help="Report U-UNPROVEN-UNIQUE-SPEED diagnostics at --opt=speed")
    ap.add_argument("--include-builtins", action="store_true", help="Include findings attributed solely to Builtin.*/dict_* procedures")
    ap.add_argument("--verbose", action="store_true", help="Print all findings including warnings and info")
    args = ap.parse_args(argv)

    had_error = False
    for path in args.files:
        findings, stats = analyze_obs_file(
            path,
            opt=args.opt,
            linear=args.linear,
            strict_rc=args.strict_rc,
            strict_speed_proofs=args.strict_speed_proofs,
            include_builtins=args.include_builtins,
        )
        for f in findings:
            if f.severity == "error" or args.verbose:
                print(f.format_line())
        print(stats.format_line(findings))
        if any(f.severity == "error" for f in findings):
            had_error = True
    return 1 if had_error else 0


if __name__ == "__main__":
    sys.exit(main())
