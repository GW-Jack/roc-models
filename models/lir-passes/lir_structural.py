"""Adapter from `ROC_OBSERVE` structural LIR streams to `lir.Block` / `lir.Proc`.

Consumes `lir.checkpoint` and `lir.pass` records decoded by
`transport/structural.py` and produces the exact `lir.Block`, `lir.Proc`,
layout, static-data, and statement tuples expected by `lir.py` and `check.py`
with zero reliance on `ROC_LIR_PASS_DUMP`.
"""

from __future__ import annotations

import os
import sys
from typing import Any

import lir

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "transport")))
import structural  # noqa: E402


def _raw_bytes(text: str) -> bytes:
    return text.encode("utf-8", errors="surrogateescape")


def _convert_layout(entry: dict[str, Any]) -> tuple[Any, ...]:
    detail: structural.Tagged = entry["detail"]
    tag = detail.tag
    v = detail.value
    if tag in ("int", "frac", "vector"):
        return (tag, v)
    if tag in ("box", "list", "ptr", "closure"):
        return (tag, v)
    if tag == "struct_":
        fields = sorted((f["index"], f["layout"]) for f in v)
        return ("struct", tuple(lay for _, lay in fields), tuple(idx for idx, _ in fields))
    if tag == "tag_union":
        return ("tag_union", tuple(v["variants"]))
    return (tag,)


def _convert_layouts(entries: list[dict[str, Any]]) -> dict[int, tuple[Any, ...]]:
    return {e["id"]: _convert_layout(e) for e in entries}


def _convert_statics(entries: list[dict[str, Any]]) -> dict[int, tuple[Any, ...]]:
    out: dict[int, tuple[Any, ...]] = {}
    for e in entries:
        slot = e["slot"]
        lay = e["layout_idx"]
        kind: structural.Tagged = e["kind"]
        if kind.tag == "parts":
            pk: structural.Tagged = kind.value["kind"]
            children = list(kind.value["children"])
            if pk.tag == "word":
                out[slot] = ("parts", lay, "word", pk.value, children)
            elif pk.tag == "product":
                out[slot] = ("parts", lay, "product", 0, children)
            elif pk.tag == "list":
                out[slot] = ("parts", lay, "list", pk.value, children)
            elif pk.tag == "box":
                out[slot] = ("parts", lay, "box", 0, children)
            elif pk.tag == "tag":
                out[slot] = ("parts", lay, "tag", pk.value, children)
            elif pk.tag == "callable":
                out[slot] = ("parts", lay, "callable", pk.value, children)
            else:
                raise ValueError(f"unknown static parts kind {pk.tag!r}")
        elif kind.tag == "initializer":
            out[slot] = ("init", lay, kind.value)
        elif kind.tag == "callable":
            out[slot] = ("callable", lay, kind.value)
        else:
            out[slot] = ("opaque", lay)
    return out


def _convert_arm(prefix: str, end: str, steps: list[dict[str, Any]]) -> tuple[bytes, str, list[tuple[int | None, bytes]]]:
    out_steps: list[tuple[int | None, bytes]] = []
    for st in steps:
        cap: structural.Tagged = st["capture"]
        cap_id = None if cap.tag == "discard" else cap.value
        out_steps.append((cap_id, _raw_bytes(st["delimiter"])))
    return (_raw_bytes(prefix), end, out_steps)


def _convert_stmt(stmt: structural.Tagged) -> tuple[Any, ...]:
    k = stmt.tag
    s = stmt.value
    if k == "assign_ref":
        op = s["op"]
        return ("ref", s["target"], op["kind"], op["source"], op["index"], op["variant_index"], op["tag_discriminant"], s["next"])
    if k == "assign_literal":
        t = s["target"]
        nxt = s["next"]
        val: structural.Tagged = s["value"]
        vk = val.tag
        vv = val.value
        if vk == "i64_literal":
            return ("lit", t, "int", vv["value"], nxt)
        if vk == "i128_literal":
            return ("lit", t, "int", vv["value"], nxt)
        if vk == "dec_literal":
            return ("lit", t, "dec", vv, nxt)
        if vk == "f64_literal":
            return ("lit", t, "f64", vv.to_float(), nxt)
        if vk == "f32_literal":
            return ("lit", t, "f32", vv.to_float(), nxt)
        if vk == "str_literal":
            return ("lit", t, "str", _raw_bytes(vv), nxt)
        if vk == "bytes_literal":
            return ("lit", t, "bytes", (vv["len"], _raw_bytes(vv["bytes"])), nxt)
        if vk == "static_data":
            return ("lit", t, "static", vv["id"], nxt)
        if vk == "proc_ref":
            return ("lit", t, "proc_ref", vv, nxt)
        raise ValueError(f"unknown literal kind {vk!r}")
    if k == "init_uninitialized":
        return ("uninit", s["target"], s["next"])
    if k == "assign_call":
        tc: structural.Tagged = s["tail_call"]
        return ("call", s["target"], s["proc"], list(s["args"]), s["next"], tc.tag != "none")
    if k == "assign_call_erased":
        data = s["data"]
        return ("call_erased", s["target"], data["closure"], list(data["args"]), s["next"])
    if k == "assign_packed_erased_fn":
        data = s["data"]
        return ("packed_fn", s["target"], data["proc"], data["capture"], s["next"])
    if k == "assign_low_level":
        extra = s["extra"]
        dyn_elem_desc = bool(extra is not None and extra["dyn_elem_desc"])
        return ("ll", s["target"], s["op"], list(s["args"]), s["next"], dyn_elem_desc)
    if k == "assign_list":
        return ("list", s["target"], list(s["elems"]), s["next"])
    if k == "assign_struct":
        return ("struct", s["target"], list(s["fields"]), s["next"])
    if k == "assign_tag":
        return ("tag", s["target"], s["variant_index"], s["discriminant"], s["payload"], s["next"])
    if k == "store_struct":
        return ("store_struct", s["dest"], s["struct_layout"], list(s["fields"]), s["next"])
    if k == "store_tag":
        return ("store_tag", s["dest"], s["tag_layout"], s["variant_index"], s["discriminant"], s["payload"], s["next"])
    if k == "set_local":
        return ("set", s["target"], s["value"], s["mode"], s["next"])
    if k == "debug":
        return ("debug", s["message"], s["next"])
    if k == "expect":
        return ("expect", s["condition"], s["next"])
    if k == "expect_err":
        return ("expect_err", s["message"])
    if k == "dyn":
        op: structural.Tagged = s["data"]
        tgt = "-" if s["target"] is None else str(s["target"])
        return ("dyn", tgt, op.tag, s["next"])
    if k in ("runtime_error", "comptime_exhaustiveness_failed"):
        return (k,)
    if k in ("incref", "decref", "decref_if_initialized", "free"):
        return ("rc", k, s["value"], s["next"])
    if k == "switch_stmt":
        branches = [(b["value"], b["body"]) for b in s["branches"]]
        return ("switch", s["cond"], s["default_branch"], s["continuation"], branches)
    if k == "switch_initialized_payload":
        return ("sip", s["cond"], s["cond_mask"], s["payload"], s["initialized_branch"], s["uninitialized_branch"])
    if k == "str_match":
        row = s["data"]
        return ("str_match_set", s["source"], s["on_miss"], [(s["on_match"],) + _convert_arm(row["prefix"], row["end"], row["steps"])])
    if k == "str_match_set":
        arms = [(a["on_match"],) + _convert_arm(a["prefix"], a["end"], a["steps"]) for a in s["arms"]]
        return ("str_match_set", s["source"], s["on_miss"], arms)
    if k == "join":
        return ("join", s["id"], list(s["params"]), s["body"], s["remainder"])
    if k == "jump":
        return ("jump", s["target"])
    if k == "ret":
        return ("ret", s["value"])
    if k == "crash":
        msg: structural.Tagged = s["msg"]
        if msg.tag == "literal":
            return ("crash", "lit", _raw_bytes(msg.value))
        return ("crash", "local", msg.value)
    raise ValueError(f"unknown structural CFStmt {k!r}")


def _build_proc(
    proc_id: int,
    debug_name: str | None,
    spec: dict[str, Any],
    stmt_entries: list[dict[str, Any]],
    local_map: dict[int, tuple[int, bool]],
    body_override: int | None = None,
) -> lir.Proc:
    p = lir.Proc()
    p.id = proc_id
    raw_name = debug_name if debug_name else "-"
    p.name = raw_name.replace(" ", "_").replace("\n", "_")
    p.args = list(spec["args"])
    p.ret = spec["ret_layout"]
    p.body = body_override if body_override is not None else spec["body"]
    p.abi = spec["abi"]
    p.hosted = spec["hosted"] is not None
    p.static_init = bool(spec["is_static_initializer"])
    p.transform = spec["tail_transform"]
    p.erased_capture = spec["erased_capture_arg"] is not None
    p.dyn_result = spec["dyn_result"] is not None

    for entry in stmt_entries:
        p.stmts[entry["id"]] = _convert_stmt(entry["stmt"])

    for lid, (lay, is_dyn) in local_map.items():
        p.locals[lid] = lay
        if is_dyn:
            p.dyn.add(lid)

    p.text = [p.name, p.args, p.ret, p.body, sorted(p.stmts.items())]
    return p


def _local_map(entries: list[dict[str, Any]]) -> dict[int, tuple[int, bool]]:
    return {e["id"]: (e["local"]["layout_idx"], e["local"]["dyn"] is not None) for e in entries}


def parse_stream(text: str) -> list[lir.Block]:
    """Parse a `ROC_OBSERVE` stream into `lir.Block`s for `check.py`."""
    stream = structural.parse_stream(text)
    blocks: list[lir.Block] = []
    for rec in stream.records:
        d = rec.data
        if rec.point == "lir.checkpoint":
            b = lir.Block("program", rec.run, rec.stage, d["label"], "*")
            b.layouts = _convert_layouts(d["layouts"])
            b.statics = _convert_statics(d["static_data"])
            lmap = _local_map(d["locals"])
            b.procs = {}
            for ps in d["procedures"]:
                proc = _build_proc(ps["id"], ps["debug_name"], ps["spec"], ps["stmts"], lmap)
                b.procs[proc.id] = proc
            blocks.append(b)
        elif rec.point == "lir.pass":
            before = d["before"]
            after = d["after"]
            b = lir.Block("phase", rec.run, rec.stage, d["pass_name"], str(before["id"]))
            b.layouts = _convert_layouts(d["layouts"])
            lmap = _local_map(d["locals"])
            b.pre = _build_proc(before["id"], before["debug_name"], before["spec"], before["stmts"], lmap)
            b.post = _build_proc(after["id"], after["debug_name"], after["spec"], after["stmts"], lmap)
            blocks.append(b)
    return blocks
