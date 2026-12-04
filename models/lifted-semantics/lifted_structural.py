"""Adapter from `ROC_OBSERVE` structural snapshots to `lifted.Program`.

Consumes `lifted.after_lift`, `lifted.after_spec_constr`, and
`lambda_sets.solved` decoded by `transport/structural.py` and produces the
exact `lifted.Program` and lambda-set site maps expected by `interp.py`,
`check.py`, and `lsets.py` — with zero hand-written compiler IR export code.
"""

from __future__ import annotations

import os
import sys
from typing import Any

import lifted

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "transport")))
import structural  # noqa: E402


def _slice(table: list[Any], span: dict[str, int]) -> list[Any]:
    start = span["start"]
    return table[start : start + span["len"]]


def _raw_bytes(text: str) -> bytes:
    return text.encode("utf-8", errors="surrogateescape")


def _decode_int_value(iv: dict[str, Any]) -> int:
    return int.from_bytes(iv["bytes"], "little", signed=(iv["kind"] == "i128"))


def _convert_type(content: structural.Tagged, tt: dict[str, Any]) -> tuple[Any, ...]:
    type_ids = tt["type_ids"]
    fields = tt["fields"]
    tags = tt["tags"]
    tag = content.tag
    v = content.value
    if tag == "primitive":
        return ("prim", v)
    if tag in ("zst", "hole"):
        return (tag,)
    if tag == "erased":
        return ("erased",)
    if tag in ("list", "box"):
        return (tag, v)
    if tag == "tuple":
        return ("tuple", _slice(type_ids, v))
    if tag == "func":
        return ("func", _slice(type_ids, v["args"]), v["ret"])
    if tag == "record":
        return ("record", [(f["name"], f["ty"]) for f in _slice(fields, v)])
    if tag == "tag_union":
        return ("tags", [(t["name"], _slice(type_ids, t["payloads"])) for t in _slice(tags, v)])
    if tag == "named":
        d = v["def"]
        mod_hex = d["module"][:8].hex()
        decl = "-" if d["source_decl"] is None else str(d["source_decl"])
        backing = None if v["backing"] is None else v["backing"]["ty"]
        return ("named", v["kind"], f"{mod_hex}:{decl}", d["type_name"], _slice(type_ids, v["args"]), backing)
    raise lifted.FormatError(f"unknown structural type content {tag!r}")


def _convert_expr(data: structural.Tagged, snap: dict[str, Any]) -> tuple[str, tuple[Any, ...]]:
    expr_ids = snap["expr_ids"]
    stmt_ids = snap["stmt_ids"]
    typed_locals = snap["typed_locals"]
    field_exprs = snap["field_exprs"]
    field_segs = snap["field_access_segments"]
    cap_ops = snap["capture_operands"]
    branches = snap["branches"]
    if_branches = snap["if_branches"]

    def tl_span(sp: dict[str, int]) -> list[tuple[int, int]]:
        return [(x["local"], x["ty"]) for x in _slice(typed_locals, sp)]

    def cap_span(sp: dict[str, int]) -> list[tuple[int, int]]:
        return [(c["id"], c["value"]) for c in _slice(cap_ops, sp)]

    k = data.tag
    v = data.value

    if k in ("unit", "unreachable", "uninitialized"):
        return k, ()
    if k == "comptime_exhaustiveness_failed":
        return k, ()
    if k in ("crash", "checked_error", "str_lit"):
        return k, (_raw_bytes(v),)
    if k == "int_lit":
        return k, (_decode_int_value(v),)
    if k in ("frac_f32_lit", "frac_f64_lit"):
        return k, (v.bits,)
    if k == "dec_lit":
        return k, (v["num"],)
    if k == "bytes_lit":
        return k, (_raw_bytes(v["literal"]), v["len"], v["element"], v["product_width"])
    if k == "local":
        return k, (v,)
    if k == "uninitialized_payload":
        return k, (v["condition"], v["mask"])
    if k == "static_data_candidate":
        sv = v["value"]
        return k, (sv.value if sv.tag == "runtime" else None,)
    if k == "comptime_value":
        return k, (v["initializer"],)
    if k in ("typed_boundary", "row_widen"):
        return k, (v["value"],)
    if k in ("nominal", "dbg", "expect"):
        return k, (v,)
    if k in ("expect_err", "literal_rejected"):
        return k, (v["msg"],)
    if k in ("list", "tuple"):
        return k, (_slice(expr_ids, v),)
    if k == "record":
        return k, ([(fe["name"], fe["value"]) for fe in _slice(field_exprs, v)],)
    if k == "record_update":
        return k, (v["base"], [(fe["name"], fe["value"]) for fe in _slice(field_exprs, v["fields"])])
    if k == "tag":
        return k, (v["name"], _slice(expr_ids, v["payloads"]))
    if k == "fn_ref":
        return k, (v["fn_id"], cap_span(v["captures"]))
    if k == "call_value":
        return k, (v["callee"], _slice(expr_ids, v["args"]))
    if k == "call_proc":
        callee = v["callee"]
        fid = callee.value if callee.tag == "lifted" else None
        return k, (fid, bool(v["demand_shaped"]), _slice(expr_ids, v["args"]), cap_span(v["captures"]))
    if k == "low_level":
        return k, (v["op"], _slice(expr_ids, v["args"]))
    if k == "field_access":
        return k, (v["receiver"], [seg["field"] for seg in _slice(field_segs, v["segments"])])
    if k == "tuple_access":
        return k, (v["tuple"], v["elem_index"])
    if k == "structural_eq":
        return k, (v["lhs"], v["rhs"], bool(v["negated"]))
    if k == "structural_hash":
        return k, (v["value"], v["hasher"])
    if k == "match_":
        out_branches = []
        for br in _slice(branches, v["branches"]):
            out_branches.append((br["pat"], _slice(stmt_ids, br["bindings"]), br["guard"], br["body"]))
        return k, (v["scrutinee"], out_branches)
    if k == "if_":
        out_if = [(ib["cond"], ib["body"]) for ib in _slice(if_branches, v["branches"])]
        return k, (out_if, v["final_else"])
    if k == "if_initialized_payload":
        return k, (v["cond"], v["cond_mask"], v["payload"], v["initialized"], v["uninitialized"])
    if k == "try_sequence":
        return k, (v["try_expr"], v["ok_local"], v["err_target"], v["ok_body"])
    if k == "try_record_sequence":
        return k, (
            v["try_expr"],
            v["value_local"],
            v["value_field"],
            v["rest_local"],
            v["rest_field"],
            v["err_target"],
            v["ok_body"],
        )
    if k == "block":
        return k, (_slice(stmt_ids, v["statements"]), v["final_expr"])
    if k == "loop_":
        return k, (tl_span(v["params"]), _slice(expr_ids, v["initial_values"]), v["body"])
    if k == "break_":
        return k, (v,)
    if k == "continue_":
        return k, (_slice(expr_ids, v["values"]),)
    if k == "join_point":
        return k, (v["id"], tl_span(v["params"]), v["body"], v["remainder"])
    if k == "jump":
        return k, (v["target"], _slice(expr_ids, v["args"]), tl_span(v["loop_params"]), _slice(expr_ids, v["loop_values"]))
    if k == "return_":
        return k, (v["value"], v["target"])
    if k == "let_":
        return k, (v["bind"], v["value"], v["rest"])
    if k in ("lambda", "def_ref", "fn_def"):
        # Unreachable pre-lift arena entries may remain in the flat exprs table;
        # keep them as opaque markers so dead slots do not fail decoding.
        return k, ()
    raise lifted.FormatError(f"unknown structural expression kind {k!r}")


def _convert_pat(data: structural.Tagged, snap: dict[str, Any]) -> tuple[str, tuple[Any, ...]]:
    pat_ids = snap["pat_ids"]
    rec_destructs = snap["record_destructs"]
    str_steps = snap["str_pattern_steps"]

    k = data.tag
    v = data.value
    if k == "wildcard":
        return k, ()
    if k == "int_lit":
        return k, (_decode_int_value(v),)
    if k == "dec_lit":
        return k, (v["num"],)
    if k in ("frac_f32_lit", "frac_f64_lit"):
        return k, (v.bits,)
    if k == "str_lit":
        return k, (_raw_bytes(v),)
    if k == "bind":
        return k, (v,)
    if k == "as":
        return k, (v["pattern"], v["local"])
    if k == "record":
        return k, ([(rd["name"], rd["pattern"]) for rd in _slice(rec_destructs, v)],)
    if k == "tuple":
        return k, (_slice(pat_ids, v),)
    if k == "list":
        rest = v["rest"]
        return k, (_slice(pat_ids, v["patterns"]), None if rest is None else rest["index"], None if rest is None else rest["pattern"])
    if k == "tag":
        return k, (v["name"], _slice(pat_ids, v["payloads"]))
    if k == "nominal":
        return k, (v,)
    if k == "str_pattern":
        steps = [(st["capture"], _raw_bytes(st["delimiter"])) for st in _slice(str_steps, v["steps"])]
        return k, (_raw_bytes(v["prefix"]), steps, v["end"])
    raise lifted.FormatError(f"unknown structural pattern kind {k!r}")


def _convert_stmt(stmt: structural.Tagged) -> tuple[str, tuple[Any, ...]]:
    k = stmt.tag
    v = stmt.value
    if k == "uninitialized":
        return k, (v,)
    if k == "let_":
        return k, (v["pat"], v["value"], bool(v["recursive"]))
    if k in ("expr", "expect", "dbg"):
        return k, (v,)
    if k == "return_":
        return k, (v["value"], v["target"])
    if k in ("crash", "checked_error"):
        return k, (_raw_bytes(v),)
    raise lifted.FormatError(f"unknown structural statement kind {k!r}")


def program_from_snapshot(snap: dict[str, Any]) -> lifted.Program:
    """Convert a decoded `LiftedProgramSnapshot` dict into a `lifted.Program`."""
    p = lifted.Program()
    p.stage = snap["stage"]

    tt = snap["types"]
    for idx, content in enumerate(tt["types"]):
        p.types[idx] = _convert_type(content, tt)

    for loc in snap["locals"]:
        p.locals[loc["id"]] = (loc["ty"], loc["identity"]["capture"])

    typed_locals = snap["typed_locals"]
    for fn in snap["fns"]:
        args = [(x["local"], x["ty"]) for x in _slice(typed_locals, fn["args"])]
        caps = [(x["local"], x["ty"]) for x in _slice(typed_locals, fn["captures"])]
        body = fn["body"]
        body_id = body.value if body.tag == "roc" else None
        p.fns.append((args, caps, fn["ret"], body_id))

    for idx, expr in enumerate(snap["exprs"]):
        k, ops = _convert_expr(expr["data"], snap)
        p.exprs[idx] = (expr["ty"], k, ops)

    for idx, pat in enumerate(snap["pats"]):
        k, ops = _convert_pat(pat["data"], snap)
        p.pats[idx] = (pat["ty"], k, ops)

    for idx, stmt in enumerate(snap["stmts"]):
        p.stmts[idx] = _convert_stmt(stmt)

    for root in snap["roots"]:
        p.roots.append((root["fn_id"], root["request"]["kind"], root["request"]["order"]))

    return p


def load_spec_constr_pairs(obs_path: str) -> list[tuple[int, lifted.Program, lifted.Program]]:
    """Extract correlated `(run, after_lift, after_spec_constr)` pairs from a `.obs` stream."""
    stream = structural.load_stream(obs_path)
    by_run: dict[int, dict[str, lifted.Program]] = {}
    for rec in stream.records:
        if rec.point == "lifted.after_lift":
            by_run.setdefault(rec.run, {})["after_lift"] = program_from_snapshot(rec.data)
        elif rec.point == "lifted.after_spec_constr":
            by_run.setdefault(rec.run, {})["after_spec_constr"] = program_from_snapshot(rec.data)
    return [
        (run, pair["after_lift"], pair["after_spec_constr"])
        for run, pair in sorted(by_run.items())
        if "after_lift" in pair and "after_spec_constr" in pair
    ]


def load_lambda_sets(obs_path: str) -> list[tuple[int, lifted.Program, dict[int, set[int] | None]]]:
    """Extract `(run, program, sites)` records for `lambda_sets.solved` from a `.obs` stream."""
    stream = structural.load_stream(obs_path)
    out: list[tuple[int, lifted.Program, dict[int, set[int] | None]]] = []
    for rec in stream.records:
        if rec.point != "lambda_sets.solved":
            continue
        prog = program_from_snapshot(rec.data["program"])
        sites: dict[int, set[int] | None] = {}
        for vc in rec.data["value_calls"]:
            callee = vc["callee"]
            target = vc["target"]
            if target.tag == "erased":
                sites[callee] = None
            elif target.tag == "finite":
                if callee in sites and sites[callee] is None:
                    continue
                sites.setdefault(callee, set()).update(target.value)
            else:
                raise lifted.FormatError(f"unknown ValueCallTarget tag {target.tag!r}")
        out.append((rec.run, prog, sites))
    return out
