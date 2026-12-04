"""Adapter from `ROC_OBSERVE` `range.round` streams to `rpv.Block`.

Consumes `range.round` records decoded by `transport/structural.py` and builds
the exact `rpv.Block` / `rpv.Stmt` structures expected by `rpv.py`'s Z3
translation validator — with zero reliance on `ROC_RANGE_PROVE_DUMP`.
"""

from __future__ import annotations

import os
import sys
from typing import Any

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "transport")))
import structural  # noqa: E402


def _layout_cls(lay_idx: int, layouts: dict[int, dict[str, Any]]) -> str:
    if lay_idx == 0:
        return "bool"
    entry = layouts.get(lay_idx)
    if entry is None:
        return "other"
    detail: structural.Tagged = entry["detail"]
    tag = detail.tag
    if tag == "int":
        return detail.value
    if tag == "str":
        return "str"
    if tag == "zst":
        return "zst"
    if tag in ("list", "list_of_zst"):
        return "list"
    return "other"


def _convert_stmt(
    sid: int,
    stmt: structural.Tagged,
    lcls: dict[int, str],
) -> tuple[str, list[str]]:
    def loc(lid: int) -> str:
        return f"l{lid}:{lcls.get(lid, 'other')}"

    k = stmt.tag
    s = stmt.value
    if k == "assign_literal":
        nxt = str(s["next"])
        tgt = loc(s["target"])
        val: structural.Tagged = s["value"]
        if val.tag == "i64_literal":
            vtok = str(val.value["value"])
        elif val.tag == "i128_literal":
            vtok = str(val.value["value"])
        elif val.tag == "bytes_literal":
            vtok = f"len={val.value['len']}"
        else:
            vtok = "x"
        return "lit", [nxt, tgt, vtok]
    if k == "assign_ref":
        op = s["op"]
        return "ref", [str(s["next"]), loc(s["target"]), op["kind"], f"l{op['source']}", str(op["index"]), str(op["variant_index"])]
    if k == "assign_low_level":
        extra = s["extra"]
        desc = "1" if (extra is not None and extra["dyn_elem_desc"]) else "0"
        return "ll", [str(s["next"]), loc(s["target"]), s["op"], desc] + [loc(a) for a in s["args"]]
    if k == "assign_struct":
        return "struct", [str(s["next"]), loc(s["target"])] + [loc(f) for f in s["fields"]]
    if k == "assign_list":
        return "list", [str(s["next"]), loc(s["target"])] + [loc(e) for e in s["elems"]]
    if k == "assign_tag":
        toks = [str(s["next"]), loc(s["target"]), str(s["variant_index"]), str(s["discriminant"])]
        if s["payload"] is not None:
            toks.append(loc(s["payload"]))
        return "tag", toks
    if k == "set_local":
        return "set", [str(s["next"]), loc(s["target"]), loc(s["value"])]
    if k in ("assign_call", "assign_call_erased", "assign_packed_erased_fn", "init_uninitialized"):
        return "havoc", [str(s["next"]), loc(s["target"])]
    if k == "dyn":
        toks = [str(s["next"])]
        if s["target"] is not None:
            toks.append(loc(s["target"]))
        return "havoc", toks
    if k in ("store_struct", "store_tag"):
        return "havoc", [str(s["next"])]
    if k in ("debug", "expect", "incref", "decref", "decref_if_initialized", "free"):
        return "nop", [str(s["next"])]
    if k == "switch_stmt":
        toks = [f"l{s['cond']}", str(s["default_branch"])]
        for br in s["branches"]:
            toks.append(f"{br['value']}:{br['body']}")
        return "switch", toks
    if k == "switch_initialized_payload":
        return "branch", [str(s["initialized_branch"]), str(s["uninitialized_branch"])]
    if k == "str_match":
        return "branch", [str(s["on_match"]), str(s["on_miss"])]
    if k == "str_match_set":
        return "branch", [str(s["on_miss"])] + [str(a["on_match"]) for a in s["arms"]]
    if k == "join":
        return "join", [f"j{s['id']}", str(s["body"]), str(s["remainder"])] + [loc(p) for p in s["params"]]
    if k == "jump":
        return "jump", [f"j{s['target']}"]
    if k == "ret":
        return "ret", [loc(s["value"])]
    if k == "crash":
        return "crash", []
    if k in ("runtime_error", "expect_err", "comptime_exhaustiveness_failed"):
        return "stop", []
    raise ValueError(f"unknown structural CFStmt {k!r} at s{sid}")


def _convert_event(ev: structural.Tagged) -> tuple[str, int, int, int]:
    k = ev.tag
    v = ev.value
    if k == "cmp":
        return ("cmp", v["stmt"], v["truth"], 0)
    if k == "ovf":
        return ("ovf", v["stmt"], v["truth"], 0)
    if k == "proven":
        return ("proven", v["stmt"], 0, 0)
    if k == "div":
        return ("div", v["stmt"], 0, 0)
    if k == "switch_fold":
        return ("switch", v["stmt"], v["value"], 0)
    if k == "crash":
        return ("crash", v["stmt"], 0, 0)
    if k == "chain":
        return ("chain", v["stmt"], v["inner"], v["literal"])
    if k == "simd":
        return ("simd", v["stmt"], v["count"], 0)
    raise ValueError(f"unknown RangeRewrite event {k!r}")


def parse_stream(path: str, text: str) -> list[Any]:
    """Parse a `ROC_OBSERVE` stream containing `range.round` events into `rpv.Block`s."""
    import rpv

    stream = structural.parse_stream(text)
    blocks: list[rpv.Block] = []
    for rec in stream.records:
        if rec.point != "range.round":
            continue
        d = rec.data
        layouts = {e["id"]: e for e in d["layouts"]}
        lcls = {e["id"]: _layout_cls(e["local"]["layout_idx"], layouts) for e in d["locals"]}

        blk = rpv.Block(path, d["proc_id"], d["round"])
        blk.args = [(lid, lcls.get(lid, "other")) for lid in d["args"]]
        blk.body = d["body"]
        blk.cls = dict(lcls)

        for entry in d["before"]:
            sid = entry["id"]
            kind, toks = _convert_stmt(sid, entry["stmt"], lcls)
            blk.stmts[sid] = rpv.Stmt(sid, kind, toks)

        for ev in d["events"]:
            blk.events.append(_convert_event(ev))

        blocks.append(blk)
    return blocks
