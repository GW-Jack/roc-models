"""Formal model checker for `glue-layout`.

Implements the judgments documented in `RULES.md`:
  - W1 (ZIG-COMPILE):  Zig syntax + 64-bit & 32-bit semantic/comptime ABI check
  - W2 (C-COMPILE):    C syntax + 64-bit & 32-bit _Static_assert ABI check
  - W3 (RUST-COMPILE): Rust syntax/types + `const _: () = assert!(...)` ABI check
  - S1 (SHAPE-FAITHFUL):
      (a) Dual-width AbiLayout self-consistency against Roc's shape.zig /
          field_order.zig equations
      (b) Coinductive structural faithfulness of `roc glue`'s TypeTable against
          the source Roc type AST under true simultaneous generic substitution
  - S2 (ALIAS-FAITHFUL):
      Generated Zig/C/Rust extern signatures and top-level type aliases faithfully
      reflect container wrappers (e.g. a 1-tag union wrapping `List(T)` or
      `Box(T)` must not emit an alias collapsing to `T`)
  - A1 (ABI-LSS) & A2 (ABI-BOXY):
      Coinductive bisimulation and exact 64-bit size/alignment/offset agreement
      between `roc glue`'s TypeTable + AbiLayout and the compiler's own
      `lir.final` layouts observed via `ROC_OBSERVE` under `--specialize=yes`
      (LSS) and `--specialize=no` (Boxy).
"""

from __future__ import annotations

from dataclasses import dataclass
import functools
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
from typing import Any

# Ensure transport/ is importable even when checker.py is imported directly.
_TRANSPORT_DIR = str(Path(__file__).resolve().parents[2] / "transport")
if _TRANSPORT_DIR not in sys.path:
    sys.path.insert(0, _TRANSPORT_DIR)

import structural  # noqa: E402
import gen  # noqa: E402


@dataclass(frozen=True)
class Violation:
    rule: str
    path: str
    detail: str

    def format(self) -> str:
        return f"[{self.rule}] {self.path}: {self.detail}"


# ---------------------------------------------------------------------------
# Glue dump data structures (parsed from InspectGlue.roc's glue_dump.sexp)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class GlueRecordField:
    name: str
    type_id: int
    is_padding: bool


@dataclass(frozen=True)
class GlueTagVariant:
    name: str
    payload: tuple[int, ...]


@dataclass(frozen=True)
class GlueAbiField:
    name: str
    original_index: int
    type_id: int
    is_padding: bool
    offset32: int
    size32: int
    align32: int
    offset64: int
    size64: int
    align64: int


@dataclass(frozen=True)
class GlueAbiTag:
    name: str
    discriminant: int
    payload: tuple[int, ...]
    payload_size32: int
    payload_align32: int
    payload_size64: int
    payload_align64: int
    payload_fields: tuple[GlueAbiField, ...]


@dataclass(frozen=True)
class GlueAbiTagUnion:
    discriminant_size: int
    discriminant_offset32: int
    discriminant_offset64: int
    has_payload: bool
    tags: tuple[GlueAbiTag, ...]


@dataclass(frozen=True)
class GlueLayout:
    size32: int
    align32: int
    size64: int
    align64: int
    contains_refcounted: bool
    details_kind: str  # "builtin", "record", "tag_union"
    record_fields: tuple[GlueAbiField, ...] = ()
    tag_union: GlueAbiTagUnion | None = None


@dataclass(frozen=True)
class GlueRepr:
    kind: str  # "bool", "u8", ..., "str", "unit", "unknown", "box", "list", "record", "tag_union", "erased_callable"
    child_id: int | None = None
    name: str = ""
    anonymous: bool = False
    record_fields: tuple[GlueRecordField, ...] = ()
    tags: tuple[GlueTagVariant, ...] = ()


@dataclass(frozen=True)
class GlueType:
    id: int
    shape_id: int
    rc: str  # "noop", "refcounted", "roc_released"
    repr: GlueRepr
    layout: GlueLayout


@dataclass(frozen=True)
class GlueProvides:
    name: str
    ffi_symbol: str
    kind: str  # "procedure" or "data"
    args: tuple[int, ...]
    ret: int


@dataclass(frozen=True)
class GlueHosted:
    index: int
    name: str
    ffi_symbol: str
    args: tuple[int, ...]
    ret: int
    type_str: str


@dataclass(frozen=True)
class GlueDump:
    provides: tuple[GlueProvides, ...]
    hosted: tuple[GlueHosted, ...]
    types: dict[int, GlueType]


# ---------------------------------------------------------------------------
# S-expr parser for glue_dump.sexp
# ---------------------------------------------------------------------------

def _atom(node: Any) -> str:
    if isinstance(node, structural.Atom):
        return node.text
    raise ValueError(f"expected Atom, got {node!r}")


def _str(node: Any) -> str:
    if isinstance(node, structural.StrLit):
        return node.text
    raise ValueError(f"expected StrLit, got {node!r}")


def _int(node: Any) -> int:
    return int(_atom(node))


def _bool(node: Any) -> bool:
    a = _atom(node)
    if a == "true":
        return True
    if a == "false":
        return False
    raise ValueError(f"expected bool atom, got {a!r}")


def _kv(items: list[Any]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for item in items:
        if not isinstance(item, list) or len(item) < 2:
            raise ValueError(f"expected (key val) pair, got {item!r}")
        k = _atom(item[0])
        out[k] = item[1] if len(item) == 2 else item[1:]
    return out


def _int_list(node: Any) -> tuple[int, ...]:
    if not isinstance(node, list):
        raise ValueError(f"expected list of ints, got {node!r}")
    return tuple(_int(x) for x in node)


def _parse_abi_field(node: Any) -> GlueAbiField:
    if not isinstance(node, list) or _atom(node[0]) != "abi_field":
        raise ValueError(f"expected (abi_field ...), got {node!r}")
    kv = _kv(node[1:])
    return GlueAbiField(
        name=_str(kv["name"]),
        original_index=_int(kv["original_index"]),
        type_id=_int(kv["type_id"]),
        is_padding=_bool(kv["is_padding"]),
        offset32=_int(kv["offset32"]),
        size32=_int(kv["size32"]),
        align32=_int(kv["align32"]),
        offset64=_int(kv["offset64"]),
        size64=_int(kv["size64"]),
        align64=_int(kv["align64"]),
    )


def _parse_repr(node: Any) -> GlueRepr:
    if not isinstance(node, list) or not node:
        raise ValueError(f"expected repr list, got {node!r}")
    kind = _atom(node[0])
    if kind in ("box", "list"):
        return GlueRepr(kind=kind, child_id=_int(node[1]))
    if kind == "unknown":
        return GlueRepr(kind=kind, name=_str(node[1]))
    if kind == "erased_callable":
        return GlueRepr(kind=kind)
    if kind == "record":
        kv = _kv(node[1:])
        rfields = []
        for fnode in kv["fields"]:
            fkv = _kv(fnode[1:])
            rfields.append(
                GlueRecordField(
                    name=_str(fkv["name"]),
                    type_id=_int(fkv["type_id"]),
                    is_padding=_bool(fkv["is_padding"]),
                )
            )
        return GlueRepr(
            kind="record",
            name=_str(kv["name"]),
            anonymous=_bool(kv["anonymous"]),
            record_fields=tuple(rfields),
        )
    if kind == "tag_union":
        kv = _kv(node[1:])
        tags = []
        for tnode in kv["tags"]:
            tkv = _kv(tnode[1:])
            tags.append(
                GlueTagVariant(
                    name=_str(tkv["name"]),
                    payload=_int_list(tkv["payload"]),
                )
            )
        return GlueRepr(
            kind="tag_union",
            name=_str(kv["name"]),
            tags=tuple(tags),
        )
    return GlueRepr(kind=kind)


def _parse_layout(node: Any) -> GlueLayout:
    if not isinstance(node, list) or _atom(node[0]) != "layout":
        raise ValueError(f"expected (layout ...), got {node!r}")
    kv = _kv(node[1:])
    details = kv["details"]
    dkind = _atom(details[0])
    rfields: tuple[GlueAbiField, ...] = ()
    tu_info: GlueAbiTagUnion | None = None
    if dkind == "record":
        rfields = tuple(_parse_abi_field(f) for f in details[1])
    elif dkind == "tag_union":
        tkv = _kv(details[1:])
        atags = []
        for tnode in tkv["tags"]:
            akv = _kv(tnode[1:])
            atags.append(
                GlueAbiTag(
                    name=_str(akv["name"]),
                    discriminant=_int(akv["discriminant"]),
                    payload=_int_list(akv["payload"]),
                    payload_size32=_int(akv["payload_size32"]),
                    payload_align32=_int(akv["payload_align32"]),
                    payload_size64=_int(akv["payload_size64"]),
                    payload_align64=_int(akv["payload_align64"]),
                    payload_fields=tuple(
                        _parse_abi_field(pf) for pf in akv["payload_fields"]
                    ),
                )
            )
        tu_info = GlueAbiTagUnion(
            discriminant_size=_int(tkv["discriminant_size"]),
            discriminant_offset32=_int(tkv["discriminant_offset32"]),
            discriminant_offset64=_int(tkv["discriminant_offset64"]),
            has_payload=_bool(tkv["has_payload"]),
            tags=tuple(atags),
        )
    return GlueLayout(
        size32=_int(kv["size32"]),
        align32=_int(kv["align32"]),
        size64=_int(kv["size64"]),
        align64=_int(kv["align64"]),
        contains_refcounted=_bool(kv["contains_refcounted"]),
        details_kind=dkind,
        record_fields=rfields,
        tag_union=tu_info,
    )


def parse_glue_dump(text: str) -> GlueDump:
    forms = structural.parse_sexpr(text)
    if len(forms) != 1 or not isinstance(forms[0], list):
        raise ValueError("glue_dump.sexp must contain a single top-level S-expr")
    root = forms[0]
    if _atom(root[0]) != "glue-dump" or _int(root[1]) != 1:
        raise ValueError(f"unsupported glue-dump header: {root[:2]!r}")
    sections: dict[str, list[Any]] = {}
    for sec in root[2:]:
        sections[_atom(sec[0])] = sec[1:]

    provides: list[GlueProvides] = []
    for pnode in sections.get("provides", []):
        pkv = _kv(pnode[1:])
        exp = pkv["exported"]
        ekind = _atom(exp[0])
        if ekind == "procedure":
            ekv = _kv(exp[1:])
            provides.append(
                GlueProvides(
                    name=_str(pkv["name"]),
                    ffi_symbol=_str(pkv["ffi_symbol"]),
                    kind="procedure",
                    args=_int_list(ekv["args"]),
                    ret=_int(ekv["ret"]),
                )
            )
        elif ekind == "data":
            provides.append(
                GlueProvides(
                    name=_str(pkv["name"]),
                    ffi_symbol=_str(pkv["ffi_symbol"]),
                    kind="data",
                    args=(),
                    ret=_int(exp[1]),
                )
            )

    hosted: list[GlueHosted] = []
    for hnode in sections.get("hosted", []):
        hkv = _kv(hnode[1:])
        hosted.append(
            GlueHosted(
                index=_int(hkv["index"]),
                name=_str(hkv["name"]),
                ffi_symbol=_str(hkv["ffi_symbol"]),
                args=_int_list(hkv["args"]),
                ret=_int(hkv["ret"]),
                type_str=_str(hkv["type_str"]),
            )
        )

    types: dict[int, GlueType] = {}
    for tnode in sections.get("types", []):
        # (type (id ...) (shape_id ...) (rc ...) (repr ...) (layout ...))
        tkv: dict[str, Any] = {}
        layout_node: Any = None
        for child in tnode[1:]:
            head = _atom(child[0])
            if head == "layout":
                layout_node = child
            else:
                tkv[head] = child[1]
        tid = _int(tkv["id"])
        types[tid] = GlueType(
            id=tid,
            shape_id=_int(tkv["shape_id"]),
            rc=_atom(tkv["rc"]),
            repr=_parse_repr(tkv["repr"]),
            layout=_parse_layout(layout_node),
        )

    return GlueDump(provides=tuple(provides), hosted=tuple(hosted), types=types)


# ---------------------------------------------------------------------------
# Roc layout arithmetic (exact equations from src/layout/shape.zig & field_order.zig)
# ---------------------------------------------------------------------------

def align_forward(value: int, align: int) -> int:
    if align <= 1:
        return value
    rem = value % align
    return value if rem == 0 else value + (align - rem)


def is_pow2(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def expected_disc_size(n_variants: int) -> int:
    if n_variants <= 1:
        return 0
    if n_variants <= 256:
        return 1
    if n_variants <= 65536:
        return 2
    return 4


def measure_struct(fields: list[tuple[int, int, bool]]) -> tuple[int, int, list[int]]:
    """Measure `(size, align, is_padding)` fields in memory order.

    Returns `(total_size, max_align, offsets)` matching `shape.StructMeasure`.
    """
    end = 0
    max_align = 1
    offsets: list[int] = []
    for sz, al, is_pad in fields:
        fal = 1 if is_pad else al
        if fal > max_align:
            max_align = fal
        off = align_forward(end, fal)
        offsets.append(off)
        end = off + sz
    total = align_forward(end, max_align)
    return total, max_align, offsets


def measure_tag_union(
    disc_size: int, payloads: list[tuple[int, int]]
) -> tuple[int, int, int]:
    """Measure a tag union matching `shape.TagUnionMeasure`.

    Returns `(total_size, alignment, disc_offset)`.
    """
    max_psz = 0
    max_pal = 1
    for psz, pal in payloads:
        if psz > max_psz:
            max_psz = psz
        if pal > max_pal:
            max_pal = pal
    disc_align = 1 if disc_size == 0 else disc_size
    disc_offset = align_forward(max_psz, disc_align)
    alignment = max(max_pal, disc_align)
    total_size = align_forward(disc_offset + disc_size, alignment)
    return total_size, alignment, disc_offset


# Expected (size32, align32, size64, align64, contains_rc) for fixed primitives/containers
_FIXED_ABI: dict[str, tuple[int, int, int, int, bool | None]] = {
    "unit": (0, 1, 0, 1, False),
    "bool": (1, 1, 1, 1, False),
    "u8": (1, 1, 1, 1, False),
    "i8": (1, 1, 1, 1, False),
    "u16": (2, 2, 2, 2, False),
    "i16": (2, 2, 2, 2, False),
    "u32": (4, 4, 4, 4, False),
    "i32": (4, 4, 4, 4, False),
    "f32": (4, 4, 4, 4, False),
    "u64": (8, 8, 8, 8, False),
    "i64": (8, 8, 8, 8, False),
    "f64": (8, 8, 8, 8, False),
    "u128": (16, 16, 16, 16, False),
    "i128": (16, 16, 16, 16, False),
    "dec": (16, 16, 16, 16, False),
    "u8x16": (16, 16, 16, 16, False),
    "i8x16": (16, 16, 16, 16, False),
    "u16x8": (16, 16, 16, 16, False),
    "i16x8": (16, 16, 16, 16, False),
    "u32x4": (16, 16, 16, 16, False),
    "i32x4": (16, 16, 16, 16, False),
    "u64x2": (16, 16, 16, 16, False),
    "i64x2": (16, 16, 16, 16, False),
    "str": (12, 4, 24, 8, True),
    "list": (12, 4, 24, 8, True),
    "box": (4, 4, 8, 8, None),  # True except box_of_zst (see store.zig:3075)
    "erased_callable": (4, 4, 8, 8, True),
}

# SortKey rank matching src/layout/shape.zig SortKey
_SORT_KEY_FOR_KIND: dict[str, int] = {
    "unit": 0,
    "bool": 0,
    "u8": 0,
    "i8": 0,
    "u16": 1,
    "i16": 1,
    "u32": 2,
    "i32": 2,
    "f32": 2,
    "str": 3,
    "list": 3,
    "box": 3,
    "erased_callable": 3,
    "u64": 4,
    "i64": 4,
    "f64": 4,
    "u128": 5,
    "i128": 5,
    "dec": 5,
    "u8x16": 5,
    "i8x16": 5,
    "u16x8": 5,
    "i16x8": 5,
    "u32x4": 5,
    "i32x4": 5,
    "u64x2": 5,
    "i64x2": 5,
}


def _glue_sort_key(tid: int, dump: GlueDump, seen: frozenset[int] = frozenset()) -> int:
    gt = dump.types[tid]
    k = gt.repr.kind
    if k in _SORT_KEY_FOR_KIND:
        return _SORT_KEY_FOR_KIND[k]
    if k == "unknown":
        return 0
    if tid in seen:
        return 0
    next_seen = seen | {tid}
    if k == "record":
        best = 0
        for f in gt.repr.record_fields:
            if not f.is_padding:
                best = max(best, _glue_sort_key(f.type_id, dump, next_seen))
        return best
    if k == "tag_union":
        tu = gt.layout.tag_union
        best = 0
        if tu is not None:
            ds = tu.discriminant_size
            best = {0: 0, 1: 0, 2: 1, 4: 2, 8: 4}.get(ds, 0)
        for t in gt.repr.tags:
            for pid in t.payload:
                best = max(best, _glue_sort_key(pid, dump, next_seen))
        return best
    return 0


# ---------------------------------------------------------------------------
# S1 Part A: AbiLayout dual-width self-consistency
# ---------------------------------------------------------------------------

def check_s1_abi_self_consistency(dump: GlueDump) -> list[Violation]:
    out: list[Violation] = []

    # Check shape_id invariants first.
    by_shape: dict[int, GlueType] = {}
    for tid, gt in dump.types.items():
        if gt.shape_id not in dump.types or gt.shape_id > tid:
            out.append(
                Violation(
                    "S1",
                    f"type[{tid}]",
                    f"invalid shape_id {gt.shape_id} (must be <= {tid} and present in table)",
                )
            )
        else:
            rep = by_shape.setdefault(gt.shape_id, gt)
            if (
                rep.repr.kind != gt.repr.kind
                or rep.layout.size32 != gt.layout.size32
                or rep.layout.size64 != gt.layout.size64
                or rep.layout.align32 != gt.layout.align32
                or rep.layout.align64 != gt.layout.align64
                or rep.rc != gt.rc
            ):
                out.append(
                    Violation(
                        "S1",
                        f"type[{tid}]",
                        f"shares shape_id={gt.shape_id} with type[{rep.id}] but disagrees on repr/size/align/rc",
                    )
                )

    for tid, gt in dump.types.items():
        loc = f"type[{tid}]({gt.repr.name or gt.repr.kind})"
        lay = gt.layout
        if not is_pow2(lay.align32) or not is_pow2(lay.align64):
            out.append(
                Violation(
                    "S1",
                    loc,
                    f"non-power-of-two alignment: align32={lay.align32}, align64={lay.align64}",
                )
            )
            continue
        if lay.size32 % lay.align32 != 0 or lay.size64 % lay.align64 != 0:
            out.append(
                Violation(
                    "S1",
                    loc,
                    f"size not multiple of alignment: 32b=({lay.size32},{lay.align32}), 64b=({lay.size64},{lay.align64})",
                )
            )

        if gt.repr.kind in _FIXED_ABI:
            s32, a32, s64, a64, rc = _FIXED_ABI[gt.repr.kind]
            if (lay.size32, lay.align32, lay.size64, lay.align64) != (s32, a32, s64, a64):
                out.append(
                    Violation(
                        "S1",
                        loc,
                        f"fixed ABI mismatch: got 32b=({lay.size32},{lay.align32}) 64b=({lay.size64},{lay.align64}), "
                        f"expected 32b=({s32},{a32}) 64b=({s64},{a64})",
                    )
                )
            if rc is not None and lay.contains_refcounted != rc:
                out.append(
                    Violation(
                        "S1",
                        loc,
                        f"contains_refcounted={lay.contains_refcounted}, expected {rc}",
                    )
                )
            if gt.repr.kind == "box" and gt.repr.child_id is not None and gt.repr.child_id in dump.types:
                child = dump.types[gt.repr.child_id]
                is_box_of_zst = (
                    child.repr.kind != "unknown"
                    and child.layout.size32 == 0
                    and child.layout.size64 == 0
                )
                exp_box_rc = not is_box_of_zst
                if lay.contains_refcounted != exp_box_rc:
                    out.append(
                        Violation(
                            "S1",
                            loc,
                            f"box contains_refcounted={lay.contains_refcounted}, expected {exp_box_rc} (is_box_of_zst={is_box_of_zst})",
                        )
                    )

        elif gt.repr.kind == "record":
            if lay.details_kind != "record":
                out.append(
                    Violation("S1", loc, f"record repr has details_kind={lay.details_kind}")
                )
                continue
            afields = lay.record_fields
            if lay.size64 == 0 and lay.size32 == 0:
                if lay.align32 != 1 or lay.align64 != 1:
                    out.append(
                        Violation("S1", loc, f"ZST record has align ({lay.align32},{lay.align64})")
                    )
            else:
                has_padding = any(f.is_padding for f in afields)
                f32 = [(f.size32, f.align32, f.is_padding) for f in afields]
                f64 = [(f.size64, f.align64, f.is_padding) for f in afields]
                exp_s32, exp_a32, offs32 = measure_struct(f32)
                exp_s64, exp_a64, offs64 = measure_struct(f64)
                if (lay.size32, lay.align32) != (exp_s32, exp_a32):
                    out.append(
                        Violation(
                            "S1",
                            loc,
                            f"32-bit record size/align ({lay.size32},{lay.align32}) != measured ({exp_s32},{exp_a32})",
                        )
                    )
                if (lay.size64, lay.align64) != (exp_s64, exp_a64):
                    out.append(
                        Violation(
                            "S1",
                            loc,
                            f"64-bit record size/align ({lay.size64},{lay.align64}) != measured ({exp_s64},{exp_a64})",
                        )
                    )
                for f, o32, o64 in zip(afields, offs32, offs64):
                    if f.offset32 != o32 or f.offset64 != o64:
                        out.append(
                            Violation(
                                "S1",
                                f"{loc}.{f.name}",
                                f"field offset ({f.offset32},{f.offset64}) != measured ({o32},{o64})",
                            )
                        )
                    if not f.is_padding and f.type_id in dump.types:
                        fl = dump.types[f.type_id].layout
                        if (f.size32, f.align32, f.size64, f.align64) != (
                            fl.size32,
                            fl.align32,
                            fl.size64,
                            fl.align64,
                        ):
                            out.append(
                                Violation(
                                    "S1",
                                    f"{loc}.{f.name}",
                                    f"field size/align disagrees with child type[{f.type_id}]",
                                )
                            )
                # Structural records (no padding spacers) must obey field_order.zig.
                if not has_padding:
                    keys = [
                        (-_glue_sort_key(f.type_id, dump), f.original_index)
                        for f in afields
                    ]
                    if keys != sorted(keys):
                        out.append(
                            Violation(
                                "S1",
                                loc,
                                f"structural record field order violates field_order.zig: {[(f.name, f.original_index, -k[0]) for f, k in zip(afields, keys)]}",
                            )
                        )

        elif gt.repr.kind == "tag_union":
            if lay.details_kind != "tag_union" or lay.tag_union is None:
                out.append(
                    Violation("S1", loc, f"tag_union repr has details_kind={lay.details_kind}")
                )
                continue
            tu = lay.tag_union
            n_tags = len(tu.tags)
            exp_disc = expected_disc_size(n_tags)
            if lay.size64 == 0 and lay.size32 == 0:
                if exp_disc != 0:
                    out.append(
                        Violation("S1", loc, f"ZST tag_union has {n_tags} tags (expected disc {exp_disc})")
                    )
            else:
                if tu.discriminant_size != exp_disc:
                    out.append(
                        Violation(
                            "S1",
                            loc,
                            f"discriminant_size={tu.discriminant_size} for {n_tags} tags, expected {exp_disc}",
                        )
                    )
            # Tag names must be sorted alphabetically with sequential discriminants.
            names = [t.name for t in tu.tags]
            if names != sorted(names):
                out.append(Violation("S1", loc, f"tag names not sorted: {names[:8]}"))
            for i, t in enumerate(tu.tags):
                if t.discriminant != i:
                    out.append(
                        Violation(
                            "S1",
                            f"{loc}.{t.name}",
                            f"discriminant={t.discriminant}, expected {i}",
                        )
                    )
                if len(t.payload) == 0:
                    if (t.payload_size32, t.payload_size64) != (0, 0):
                        out.append(
                            Violation("S1", f"{loc}.{t.name}", "0-payload tag has nonzero payload size")
                        )
                elif len(t.payload) == 1:
                    pl = dump.types[t.payload[0]].layout
                    if (
                        t.payload_size32,
                        t.payload_align32,
                        t.payload_size64,
                        t.payload_align64,
                    ) != (pl.size32, pl.align32, pl.size64, pl.align64):
                        out.append(
                            Violation(
                                "S1",
                                f"{loc}.{t.name}",
                                f"1-payload tag size/align disagrees with child type[{t.payload[0]}]",
                            )
                        )
                else:
                    if t.payload_size64 > 0 or t.payload_size32 > 0:
                        pf32 = [(f.size32, f.align32, f.is_padding) for f in t.payload_fields]
                        pf64 = [(f.size64, f.align64, f.is_padding) for f in t.payload_fields]
                        ps32, pa32, po32 = measure_struct(pf32)
                        ps64, pa64, po64 = measure_struct(pf64)
                        if (t.payload_size32, t.payload_align32) != (ps32, pa32) or (
                            t.payload_size64,
                            t.payload_align64,
                        ) != (ps64, pa64):
                            out.append(
                                Violation(
                                    "S1",
                                    f"{loc}.{t.name}",
                                    f"multi-payload size/align disagrees with measured payload_fields",
                                )
                            )
                        for f, o32, o64 in zip(t.payload_fields, po32, po64):
                            if f.offset32 != o32 or f.offset64 != o64:
                                out.append(
                                    Violation(
                                        "S1",
                                        f"{loc}.{t.name}.{f.name}",
                                        f"payload field offset ({f.offset32},{f.offset64}) != ({o32},{o64})",
                                    )
                                )
            exp_has_payload = any(
                t.payload_size32 > 0 or t.payload_size64 > 0 for t in tu.tags
            )
            if tu.has_payload != exp_has_payload:
                out.append(
                    Violation(
                        "S1",
                        loc,
                        f"has_payload={tu.has_payload}, expected {exp_has_payload}",
                    )
                )
            if lay.size64 > 0 or lay.size32 > 0:
                s32, a32, do32 = measure_tag_union(
                    tu.discriminant_size,
                    [(t.payload_size32, t.payload_align32) for t in tu.tags],
                )
                s64, a64, do64 = measure_tag_union(
                    tu.discriminant_size,
                    [(t.payload_size64, t.payload_align64) for t in tu.tags],
                )
                if (lay.size32, lay.align32, tu.discriminant_offset32) != (s32, a32, do32):
                    out.append(
                        Violation(
                            "S1",
                            loc,
                            f"32-bit tag_union ({lay.size32},{lay.align32},disc@{tu.discriminant_offset32}) "
                            f"!= measured ({s32},{a32},disc@{do32})",
                        )
                    )
                if (lay.size64, lay.align64, tu.discriminant_offset64) != (s64, a64, do64):
                    out.append(
                        Violation(
                            "S1",
                            loc,
                            f"64-bit tag_union ({lay.size64},{lay.align64},disc@{tu.discriminant_offset64}) "
                            f"!= measured ({s64},{a64},disc@{do64})",
                        )
                    )

    return out


# ---------------------------------------------------------------------------
# S1 Part B: Structural faithfulness against source Prog (simultaneous subst)
# ---------------------------------------------------------------------------

_PRIM_TO_GLUE: dict[str, str] = {
    "Bool": "bool",
    "U8": "u8",
    "I8": "i8",
    "U16": "u16",
    "I16": "i16",
    "U32": "u32",
    "I32": "i32",
    "U64": "u64",
    "I64": "i64",
    "U128": "u128",
    "I128": "i128",
    "F32": "f32",
    "F64": "f64",
    "Dec": "dec",
    "Str": "str",
    "Unit": "unit",
}


def _find_recursive_nominals(nom_map: dict[str, gen.NominalDecl]) -> set[str]:
    """Return the set of nominal names that participate in any dependency cycle."""
    edges: dict[str, set[str]] = {nm: set() for nm in nom_map}

    def collect(ty: gen.TypeExpr, dst: set[str]) -> None:
        if isinstance(ty, gen.NomApp):
            dst.add(ty.name)
            for a in ty.args:
                collect(a, dst)
        elif isinstance(ty, gen.ListT):
            collect(ty.elem, dst)
        elif isinstance(ty, gen.BoxT):
            collect(ty.inner, dst)
        elif isinstance(ty, gen.TupleT):
            for e in ty.elems:
                collect(e, dst)
        elif isinstance(ty, gen.RecordT):
            for _, v in ty.fields:
                collect(v, dst)
        elif isinstance(ty, gen.TagUnionT):
            for t in ty.tags:
                for p in t.payloads:
                    collect(p, dst)
        elif isinstance(ty, gen.TryT):
            collect(ty.ok, dst)
            collect(ty.err, dst)

    for nm, decl in nom_map.items():
        collect(decl.backing, edges[nm])

    rec: set[str] = set()
    for start in nom_map:
        seen: set[str] = set()
        stack = list(edges[start])
        while stack:
            cur = stack.pop()
            if cur == start:
                rec.add(start)
                break
            if cur not in seen:
                seen.add(cur)
                stack.extend(edges.get(cur, ()))
    return rec


def check_s1_source_faithfulness(prog: gen.Prog, dump: GlueDump) -> list[Violation]:
    out: list[Violation] = []
    nom_map = prog.nominal_map()
    rec_noms = _find_recursive_nominals(nom_map)
    prov_by_sym = {p.ffi_symbol: p for p in dump.provides}
    host_by_sym = {h.ffi_symbol: h for h in dump.hosted}

    def contains_rec_by_value(ty: gen.TypeExpr, active: frozenset[str] = frozenset()) -> bool:
        """True iff `ty` holds a by-value (not behind Box/List) reference to a recursive nominal."""
        if isinstance(ty, gen.NomApp):
            if ty.name in rec_noms:
                return True
            if ty.name in active or ty.name not in nom_map:
                return False
            decl = nom_map[ty.name]
            env = dict(zip(decl.params, ty.args))
            return contains_rec_by_value(gen.subst_type(decl.backing, env), active | {ty.name})
        if isinstance(ty, (gen.Prim, gen.VarT, gen.BoxT, gen.ListT)):
            return False
        if isinstance(ty, gen.TryT):
            return contains_rec_by_value(ty.ok, active) or contains_rec_by_value(ty.err, active)
        if isinstance(ty, gen.TupleT):
            return any(contains_rec_by_value(e, active) for e in ty.elems)
        if isinstance(ty, gen.RecordT):
            return any(contains_rec_by_value(ft, active) for _, ft in ty.fields)
        if isinstance(ty, gen.TagUnionT):
            return any(
                contains_rec_by_value(pt, active)
                for tag in ty.tags
                for pt in tag.payloads
            )
        return False

    def check_ty(
        src: gen.TypeExpr,
        gid: int,
        path: str,
        visited: set[tuple[gen.TypeExpr, int]],
        *,
        allow_autobox: bool = False,
    ) -> None:
        if gid not in dump.types:
            out.append(Violation("S1", path, f"dangling glue type_id {gid}"))
            return
        key = (src, gid)
        if key in visited:
            return
        visited.add(key)
        gt = dump.types[gid]

        # Auto-boxing of a recursive slot is allowed ONLY when the slot's type
        # directly or transitively holds a by-value reference to a recursive
        # nominal (not an explicit Box) and we're inside an aggregate slot.
        if (
            allow_autobox
            and gt.repr.kind == "box"
            and not isinstance(src, gen.BoxT)
            and contains_rec_by_value(src)
        ):
            assert gt.repr.child_id is not None
            check_ty(src, gt.repr.child_id, f"{path}[autobox]", visited, allow_autobox=False)
            return

        # Unfold NomApp via TRUE simultaneous substitution.
        if isinstance(src, gen.NomApp):
            decl = nom_map[src.name]
            env = dict(zip(decl.params, src.args))
            unfolded = gen.subst_type(decl.backing, env)
            check_ty(
                unfolded,
                gid,
                path,
                visited,
                allow_autobox=allow_autobox or (src.name in rec_noms),
            )
            return

        if isinstance(src, gen.TryT):
            as_tu = gen.TagUnionT(
                (gen.TagVariant("Err", (src.err,)), gen.TagVariant("Ok", (src.ok,)))
            )
            check_ty(as_tu, gid, path, visited, allow_autobox=allow_autobox)
            return

        if isinstance(src, gen.Prim):
            exp = _PRIM_TO_GLUE[src.name]
            if gt.repr.kind != exp:
                # Empty record {} is represented as unit or 0-field record.
                if exp == "unit" and gt.repr.kind == "record" and len(gt.repr.record_fields) == 0:
                    return
                out.append(
                    Violation(
                        "S1",
                        path,
                        f"source primitive {src.name} mapped to glue repr {gt.repr.kind} (type[{gid}])",
                    )
                )
            return

        if isinstance(src, gen.ListT):
            if gt.repr.kind != "list" or gt.repr.child_id is None:
                out.append(
                    Violation(
                        "S1",
                        path,
                        f"source List(...) mapped to glue repr {gt.repr.kind} (type[{gid}])",
                    )
                )
                return
            check_ty(src.elem, gt.repr.child_id, f"{path}.elem", visited, allow_autobox=True)
            return

        if isinstance(src, gen.BoxT):
            if gt.repr.kind != "box" or gt.repr.child_id is None:
                out.append(
                    Violation(
                        "S1",
                        path,
                        f"source Box(...) mapped to glue repr {gt.repr.kind} (type[{gid}])",
                    )
                )
                return
            check_ty(src.inner, gt.repr.child_id, f"{path}.box", visited, allow_autobox=True)
            return

        if isinstance(src, gen.TupleT):
            if gt.repr.kind != "record":
                out.append(
                    Violation(
                        "S1",
                        path,
                        f"source Tuple(len={len(src.elems)}) mapped to glue repr {gt.repr.kind}",
                    )
                )
                return
            gfields = {f.name: f.type_id for f in gt.repr.record_fields if not f.is_padding}
            exp_names = {f"_{i}" for i in range(len(src.elems))}
            if set(gfields.keys()) != exp_names:
                out.append(
                    Violation(
                        "S1",
                        path,
                        f"tuple fields {sorted(gfields.keys())} != expected {sorted(exp_names)}",
                    )
                )
                return
            for i, elem in enumerate(src.elems):
                check_ty(elem, gfields[f"_{i}"], f"{path}._{i}", visited, allow_autobox=True)
            return

        if isinstance(src, gen.RecordT):
            if len(src.fields) == 0:
                if gt.repr.kind == "unit" or (
                    gt.repr.kind == "record" and len(gt.repr.record_fields) == 0
                ):
                    return
                out.append(
                    Violation("S1", path, f"empty record mapped to glue repr {gt.repr.kind}")
                )
                return
            if gt.repr.kind != "record":
                out.append(
                    Violation(
                        "S1",
                        path,
                        f"source Record({[k for k, _ in src.fields]}) mapped to glue repr {gt.repr.kind}",
                    )
                )
                return
            gfields = {f.name: f.type_id for f in gt.repr.record_fields if not f.is_padding}
            sfields = dict(src.fields)
            if set(gfields.keys()) != set(sfields.keys()):
                out.append(
                    Violation(
                        "S1",
                        path,
                        f"record fields {sorted(gfields.keys())} != source {sorted(sfields.keys())}",
                    )
                )
                return
            for fname, fty in sfields.items():
                check_ty(fty, gfields[fname], f"{path}.{fname}", visited, allow_autobox=True)
            return

        if isinstance(src, gen.TagUnionT):
            if gt.repr.kind != "tag_union":
                out.append(
                    Violation(
                        "S1",
                        path,
                        f"source TagUnion(n={len(src.tags)}) mapped to glue repr {gt.repr.kind}",
                    )
                )
                return
            stags = sorted(src.tags, key=lambda t: t.name)
            gtags = list(gt.repr.tags)
            if [t.name for t in stags] != [t.name for t in gtags]:
                out.append(
                    Violation(
                        "S1",
                        path,
                        f"tag names {[t.name for t in gtags][:8]} != source {[t.name for t in stags][:8]}",
                    )
                )
                return
            for st, gt_var in zip(stags, gtags):
                if len(st.payloads) != len(gt_var.payload):
                    out.append(
                        Violation(
                            "S1",
                            f"{path}.{st.name}",
                            f"payload arity {len(gt_var.payload)} != source {len(st.payloads)}",
                        )
                    )
                    continue
                for pi, (sp, gp) in enumerate(zip(st.payloads, gt_var.payload)):
                    check_ty(sp, gp, f"{path}.{st.name}[{pi}]", visited, allow_autobox=True)
            return

    visited: set[tuple[gen.TypeExpr, int]] = set()
    for p in prog.provides:
        gp = prov_by_sym.get(p.ffi_symbol)
        if gp is None:
            out.append(Violation("S1", f"provides:{p.ffi_symbol}", "missing from glue dump"))
            continue
        exp_args = p.args if p.args else (gen.Prim("Unit"),)
        if len(gp.args) != len(exp_args):
            out.append(
                Violation(
                    "S1",
                    f"provides:{p.ffi_symbol}",
                    f"arg count {len(gp.args)} != expected {len(exp_args)}",
                )
            )
        else:
            for i, (sa, ga) in enumerate(zip(exp_args, gp.args)):
                check_ty(sa, ga, f"provides:{p.ffi_symbol}:arg{i}", visited)
        check_ty(p.ret, gp.ret, f"provides:{p.ffi_symbol}:ret", visited)

    for h in prog.hosted:
        gh = host_by_sym.get(h.ffi_symbol)
        if gh is None:
            out.append(Violation("S1", f"hosted:{h.ffi_symbol}", "missing from glue dump"))
            continue
        exp_args = h.args if h.args else (gen.Prim("Unit"),)
        if len(gh.args) != len(exp_args):
            out.append(
                Violation(
                    "S1",
                    f"hosted:{h.ffi_symbol}",
                    f"arg count {len(gh.args)} != expected {len(exp_args)}",
                )
            )
        else:
            for i, (sa, ga) in enumerate(zip(exp_args, gh.args)):
                check_ty(sa, ga, f"hosted:{h.ffi_symbol}:arg{i}", visited)
        check_ty(h.ret, gh.ret, f"hosted:{h.ffi_symbol}:ret", visited)

    return out


# ---------------------------------------------------------------------------
# S2: Generated Zig & C signature and alias faithfulness (catches #13569, #13653)
# ---------------------------------------------------------------------------

def _roc_name_to_pascal(roc_name: str) -> str:
    """Convert a Roc qualified type name like `Types.WrapList` to `TypesWrapList`."""
    parts = re.split(r"[._]+", roc_name)
    return "".join((p[0].upper() + p[1:]) if p else "" for p in parts)


def _unwrap_single_payload(tid: int, dump: GlueDump) -> tuple[int, bool]:
    """Unwrap 1-tag single-payload unions; returns `(inner_id, unwrapped_any)`."""
    seen: set[int] = set()
    unwrapped = False
    cur = tid
    while cur not in seen:
        seen.add(cur)
        gt = dump.types[cur]
        if (
            gt.repr.kind == "tag_union"
            and len(gt.repr.tags) == 1
            and len(gt.repr.tags[0].payload) == 1
        ):
            cur = gt.repr.tags[0].payload[0]
            unwrapped = True
            continue
        break
    return cur, unwrapped


def check_s2_generated_aliases(
    dump: GlueDump,
    zig_src: str | None,
    c_src: str | None,
    rust_src: str | None = None,
) -> list[Violation]:
    out: list[Violation] = []

    zig_aliases: dict[str, str] = {}
    zig_externs: dict[str, str] = {}
    if zig_src is not None:
        for m in re.finditer(r"^pub const ([A-Za-z_][A-Za-z0-9_]*) = ([A-Za-z_][A-Za-z0-9_]*);$", zig_src, re.M):
            zig_aliases[m.group(1)] = m.group(2)
        for m in re.finditer(
            r"^pub extern fn ([A-Za-z_][A-Za-z0-9_]*)\(.*\) callconv\(\.c\) ([^;]+);$",
            zig_src,
            re.M,
        ):
            zig_externs[m.group(1)] = m.group(2).strip()

    c_typedefs: dict[str, str] = {}
    if c_src is not None:
        for m in re.finditer(r"^typedef ([A-Za-z_][A-Za-z0-9_* ]*?) ([A-Za-z_][A-Za-z0-9_]*);$", c_src, re.M):
            c_typedefs[m.group(2)] = m.group(1).strip()

    rust_aliases: dict[str, str] = {}
    if rust_src is not None:
        for m in re.finditer(r"^pub type ([A-Za-z_][A-Za-z0-9_]*) = ([A-Za-z_][A-Za-z0-9_]*);$", rust_src, re.M):
            rust_aliases[m.group(1)] = m.group(2)

    # 1. Check 1-tag unions wrapping List(T) or Box(T): an emitted alias named
    # after the 1-tag union must NEVER collapse directly to the element type T (#13569).
    for tid, gt in dump.types.items():
        if (
            gt.repr.kind == "tag_union"
            and gt.repr.name
            and len(gt.repr.tags) == 1
            and len(gt.repr.tags[0].payload) == 1
        ):
            payload_id = gt.repr.tags[0].payload[0]
            pt = dump.types[payload_id]
            if pt.repr.kind in ("list", "box") and pt.repr.child_id is not None:
                elem = dump.types[pt.repr.child_id]
                if elem.repr.name:
                    tu_ident = _roc_name_to_pascal(gt.repr.name)
                    elem_ident = _roc_name_to_pascal(elem.repr.name)
                    # Check Zig alias
                    target = zig_aliases.get(tu_ident)
                    if target is not None and (
                        target == elem_ident or target.startswith(f"{elem_ident}Type")
                    ):
                        out.append(
                            Violation(
                                "S2",
                                f"zig:{tu_ident}",
                                f"1-tag union {gt.repr.name} wraps {pt.repr.kind}({elem.repr.name}), "
                                f"but ZigGlue emitted `pub const {tu_ident} = {target};` collapsing container to element",
                            )
                        )
                    # Check C typedef
                    ctarget = c_typedefs.get(tu_ident)
                    if ctarget is not None and (
                        ctarget == elem_ident or ctarget.startswith(f"{elem_ident}Type")
                    ):
                        out.append(
                            Violation(
                                "S2",
                                f"c:{tu_ident}",
                                f"1-tag union {gt.repr.name} wraps {pt.repr.kind}({elem.repr.name}), "
                                f"but CGlue emitted `typedef {ctarget} {tu_ident};` collapsing container to element",
                            )
                        )
                    # Check Rust type alias
                    rtarget = rust_aliases.get(tu_ident)
                    if rtarget is not None and (
                        rtarget == elem_ident or rtarget.startswith(f"{elem_ident}Type")
                    ):
                        out.append(
                            Violation(
                                "S2",
                                f"rust:{tu_ident}",
                                f"1-tag union {gt.repr.name} wraps {pt.repr.kind}({elem.repr.name}), "
                                f"but RustGlue emitted `pub type {tu_ident} = {rtarget};` collapsing container to element",
                            )
                        )

    # 2. Check every provides entrypoint's Zig extern return signature matches ABI shape.
    if zig_src is not None:
        for p in dump.provides:
            if p.kind != "procedure":
                continue
            zret = zig_externs.get(p.ffi_symbol)
            if zret is None:
                out.append(
                    Violation(
                        "S2",
                        f"zig:provides:{p.ffi_symbol}",
                        "extern fn declaration missing from roc_platform_abi.zig",
                    )
                )
                continue
            ret_gt = dump.types[p.ret]
            unwrapped_id, _ = _unwrap_single_payload(p.ret, dump)
            u_gt = dump.types[unwrapped_id]
            if ret_gt.layout.size64 == 0 and ret_gt.layout.size32 == 0:
                if zret != "void":
                    out.append(
                        Violation(
                            "S2",
                            f"zig:provides:{p.ffi_symbol}",
                            f"ZST return emitted as `{zret}` instead of `void`",
                        )
                    )
            elif u_gt.repr.kind == "list":
                if not (
                    zret.startswith("RocList")
                    or zret.startswith("RocOpaqueList")
                    or zret.startswith("RocHeldList")
                ):
                    out.append(
                        Violation(
                            "S2",
                            f"zig:provides:{p.ffi_symbol}",
                            f"List return emitted as `{zret}` (expected RocList*)",
                        )
                    )
            elif u_gt.repr.kind == "box":
                if not (zret.startswith("*") or zret == "RocBox"):
                    out.append(
                        Violation(
                            "S2",
                            f"zig:provides:{p.ffi_symbol}",
                            f"Box return emitted as `{zret}` (expected pointer or RocBox)",
                        )
                    )

    return out


# ---------------------------------------------------------------------------
# W1, W2 & W3: Host compiler verification (Zig, C, and Rust)
# ---------------------------------------------------------------------------

def _zig_env(work_dir: str) -> dict[str, str]:
    env = dict(os.environ)
    env["ZIG_LOCAL_CACHE_DIR"] = os.path.join(work_dir, ".zig-local-cache")
    env["ZIG_GLOBAL_CACHE_DIR"] = os.path.join(work_dir, ".zig-global-cache")
    return env


def run_zig_compile_checks(
    zig_file: str,
    work_dir: str,
    *,
    timeout: int = 60,
) -> list[Violation]:
    out: list[Violation] = []
    env = _zig_env(work_dir)
    zig_path = Path(zig_file)
    if not zig_path.is_file():
        return [Violation("W1", zig_file, "generated roc_platform_abi.zig missing")]

    # 1. zig ast-check
    try:
        r = subprocess.run(
            ["zig", "ast-check", str(zig_path)],
            capture_output=True,
            text=True,
            timeout=timeout,
            env=env,
        )
    except subprocess.TimeoutExpired:
        return [Violation("W1", "zig-ast-check", "timed out")]
    if r.returncode != 0:
        out.append(Violation("W1", "zig-ast-check", (r.stderr or r.stdout).strip()[:500]))
        return out

    # 2. Force full semantic + comptime assertion evaluation via std.testing.refAllDecls
    harness = zig_path.parent / "_check_all_decls.zig"
    harness.write_text(
        'const abi = @import("roc_platform_abi.zig");\n'
        'comptime {\n'
        '    @import("std").testing.refAllDecls(abi);\n'
        '}\n',
        encoding="utf-8",
    )

    for label, extra in [("native-64", []), ("wasm32-32", ["-target", "wasm32-freestanding"])]:
        try:
            r = subprocess.run(
                ["zig", "build-obj", "-fno-emit-bin", *extra, str(harness)],
                capture_output=True,
                text=True,
                timeout=timeout,
                env=env,
            )
        except subprocess.TimeoutExpired:
            out.append(Violation("W1", f"zig-build-obj:{label}", "timed out"))
            continue
        if r.returncode != 0:
            msg = (r.stderr or r.stdout).strip()
            out.append(Violation("W1", f"zig-build-obj:{label}", msg[:600]))

    return out


def run_c_compile_checks(
    c_header: str,
    work_dir: str,
    *,
    timeout: int = 60,
) -> list[Violation]:
    out: list[Violation] = []
    env = _zig_env(work_dir)
    hdr_path = Path(c_header)
    if not hdr_path.is_file():
        return [Violation("W2", c_header, "generated roc_platform_abi.h missing")]

    stub = hdr_path.parent / "_check_c_header.c"
    stub.write_text(
        '#include "roc_platform_abi.h"\n'
        "int glue_layout_c_stub(void) { return 0; }\n",
        encoding="utf-8",
    )

    for label, extra in [("native-64", []), ("wasm32-32", ["-target", "wasm32-freestanding"])]:
        obj = hdr_path.parent / f"_check_c_{label}.o"
        try:
            r = subprocess.run(
                ["zig", "cc", *extra, "-c", str(stub), "-o", str(obj)],
                capture_output=True,
                text=True,
                timeout=timeout,
                env=env,
            )
        except subprocess.TimeoutExpired:
            out.append(Violation("W2", f"zig-cc:{label}", "timed out"))
            continue
        if r.returncode != 0:
            msg = (r.stderr or r.stdout).strip()
            out.append(Violation("W2", f"zig-cc:{label}", msg[:600]))

    return out


@functools.lru_cache(maxsize=1)
def resolve_rustc() -> str | None:
    """Resolve `rustc` on PATH, or None if not installed."""
    return shutil.which("rustc")


@functools.lru_cache(maxsize=4)
def has_rust_wasm32_target(rustc: str) -> bool:
    """Return True if the installed `rustc` sysroot includes `wasm32-unknown-unknown`."""
    try:
        r = subprocess.run(
            [rustc, "--print", "sysroot"],
            capture_output=True,
            text=True,
            timeout=10,
        )
    except (OSError, subprocess.TimeoutExpired):
        return False
    if r.returncode != 0:
        return False
    sysroot = r.stdout.strip()
    if not sysroot:
        return False
    return (Path(sysroot) / "lib" / "rustlib" / "wasm32-unknown-unknown" / "lib").is_dir()


def run_rust_compile_checks(
    rust_out_dir: str,
    work_dir: str,
    *,
    rustc: str | None = None,
    timeout: int = 60,
) -> list[Violation]:
    out: list[Violation] = []
    rustc_bin = rustc or resolve_rustc()
    if rustc_bin is None:
        return out

    out_path = Path(rust_out_dir)
    rs_files = sorted(p for p in out_path.glob("*.rs") if p.is_file())
    if not rs_files or not (out_path / "roc_platform_abi.rs").is_file():
        return [Violation("W3", str(out_path / "roc_platform_abi.rs"), "generated roc_platform_abi.rs missing")]

    native_bits = 8 * struct.calcsize("P")
    targets: list[tuple[str, list[str]]] = [(f"native-{native_bits}", [])]
    if has_rust_wasm32_target(rustc_bin):
        targets.append(
            (
                "wasm32-32",
                [
                    "--cfg",
                    "no_roc_std_helpers",
                    "--target",
                    "wasm32-unknown-unknown",
                    "-C",
                    "target-feature=+simd128",
                ],
            )
        )

    for rs_file in rs_files:
        for label, extra in targets:
            meta_out = out_path / f"_check_{rs_file.stem}_{label}.rmeta"
            loc = f"rustc:{label}" if rs_file.name == "roc_platform_abi.rs" else f"rustc:{label}:{rs_file.name}"
            cmd = [
                rustc_bin,
                "--crate-type",
                "lib",
                "--edition",
                "2021",
                "--emit=metadata",
                *extra,
                str(rs_file),
                "-o",
                str(meta_out),
            ]
            try:
                r = subprocess.run(
                    cmd,
                    capture_output=True,
                    text=True,
                    timeout=timeout,
                    cwd=work_dir,
                )
            except subprocess.TimeoutExpired:
                out.append(Violation("W3", loc, "timed out"))
                continue
            if r.returncode != 0:
                msg = (r.stderr or r.stdout).strip()
                out.append(Violation("W3", loc, msg[:800]))

    return out


# ---------------------------------------------------------------------------
# A1 (ABI-LSS) & A2 (ABI-BOXY): Bisimulation & layout agreement vs ROC_OBSERVE
# ---------------------------------------------------------------------------

_LIR_INT_64: dict[str, tuple[int, int]] = {
    "u8": (1, 1),
    "i8": (1, 1),
    "u16": (2, 2),
    "i16": (2, 2),
    "u32": (4, 4),
    "i32": (4, 4),
    "u64": (8, 8),
    "i64": (8, 8),
    "u128": (16, 16),
    "i128": (16, 16),
}

_LIR_FRAC_64: dict[str, tuple[int, int]] = {
    "f32": (4, 4),
    "f64": (8, 8),
    "dec": (16, 16),
}


def _lir_size_align_64(
    lid: int,
    layouts: dict[int, dict[str, Any]],
    cache: dict[int, tuple[int, int]],
) -> tuple[int, int]:
    """Compute exact 64-bit `(size, align)` of an LIR `LayoutEntry` using shape.zig rules."""
    if lid in cache:
        return cache[lid]
    entry = layouts[lid]
    det = entry["detail"]
    dtag = det.tag
    dval = det.value

    if dtag == "zst":
        res = (0, 1)
    elif dtag == "str":
        res = (24, 8)
    elif dtag == "int":
        res = _LIR_INT_64[dval]
    elif dtag == "frac":
        res = _LIR_FRAC_64[dval]
    elif dtag == "vector":
        res = (16, 16)
    elif dtag in ("box", "box_of_zst", "ptr", "opaque_ptr", "erased_callable", "dynamic"):
        res = (8, 8)
    elif dtag == "hole":
        res = (0, 1)
    elif dtag in ("list", "list_of_zst"):
        res = (24, 8)
    elif dtag == "struct_":
        fshapes = []
        for f in dval:
            fsz, fal = _lir_size_align_64(f["layout"], layouts, cache)
            fshapes.append((fsz, fal, False))
        tot, al, _ = measure_struct(fshapes)
        res = (0, 1) if tot == 0 else (tot, al)
    elif dtag == "tag_union":
        disc_sz = dval["discriminant_size"]
        pshapes = [_lir_size_align_64(vid, layouts, cache) for vid in dval["variants"]]
        tot, al, _ = measure_tag_union(disc_sz, pshapes)
        res = (0, 1) if tot == 0 else (tot, al)
    else:
        raise ValueError(f"unsupported LIR layout detail: {det!r}")

    cache[lid] = res
    return res


def _is_lir_bool(entry: dict[str, Any], layouts: dict[int, dict[str, Any]]) -> bool:
    det = entry["detail"]
    if det.tag != "tag_union":
        return False
    vs = det.value["variants"]
    return (
        det.value["discriminant_size"] == 1
        and len(vs) == 2
        and layouts[vs[0]]["detail"].tag == "zst"
        and layouts[vs[1]]["detail"].tag == "zst"
    )


def _lir_kind_label(entry: dict[str, Any]) -> str:
    det = entry["detail"]
    if det.tag in ("int", "frac", "vector"):
        return str(det.value)
    return det.tag


def check_abi_vs_lir(
    rule: str,
    prog: gen.Prog,
    probe_map: dict[str, tuple[str, gen.TypeExpr]],
    dump: GlueDump,
    obs_path: str,
) -> list[Violation]:
    out: list[Violation] = []
    stream = structural.load_stream(obs_path)
    frames = stream.by_point("lir.final")
    if not frames:
        return [Violation(rule, obs_path, "no lir.final frame in observation stream")]
    snap = frames[-1].data
    layouts: dict[int, dict[str, Any]] = {l["id"]: l for l in snap["layouts"]}
    proc_ret: dict[str, int] = {}
    for proc in snap["procedures"]:
        dn = proc["debug_name"]
        if dn is not None:
            proc_ret[dn] = proc["spec"]["ret_layout"]

    # Map role_label ("provides:sym:ret", "provides:sym:arg0", ...) -> glue type_id
    glue_by_role: dict[str, int] = {}
    for p in dump.provides:
        glue_by_role[f"provides:{p.ffi_symbol}:ret"] = p.ret
        for i, aid in enumerate(p.args):
            glue_by_role[f"provides:{p.ffi_symbol}:arg{i}"] = aid
    for h in dump.hosted:
        glue_by_role[f"hosted:{h.ffi_symbol}:ret"] = h.ret
        for i, aid in enumerate(h.args):
            glue_by_role[f"hosted:{h.ffi_symbol}:arg{i}"] = aid

    size_cache: dict[int, tuple[int, int]] = {}
    visited: set[tuple[int, int]] = set()

    def compare(gid: int, lid: int, path: str) -> None:
        pair = (gid, lid)
        if pair in visited:
            return
        visited.add(pair)

        gt = dump.types[gid]
        le = layouts[lid]
        gl = gt.layout
        lsz, lal = _lir_size_align_64(lid, layouts, size_cache)

        # 1. Size, alignment, and refcountedness MUST match!
        if (gl.size64, gl.align64) != (lsz, lal):
            out.append(
                Violation(
                    rule,
                    path,
                    f"64-bit size/align mismatch: glue=({gl.size64},{gl.align64},kind={gt.repr.kind}) "
                    f"vs lir=({lsz},{lal},kind={_lir_kind_label(le)})",
                )
            )
            return
        if gl.contains_refcounted != le["contains_refcounted"]:
            out.append(
                Violation(
                    rule,
                    path,
                    f"contains_refcounted mismatch: glue={gl.contains_refcounted} vs lir={le['contains_refcounted']}",
                )
            )

        # ZSTs are layout-identical regardless of empty record vs 1-tag empty union.
        if gl.size64 == 0 and lsz == 0:
            if le["detail"].tag != "zst":
                out.append(
                    Violation(
                        rule,
                        path,
                        f"glue is ZST but LIR detail is {le['detail'].tag}",
                    )
                )
            return

        det = le["detail"]
        dtag = det.tag
        dval = det.value
        gk = gt.repr.kind

        if gk == "bool":
            if not _is_lir_bool(le, layouts):
                out.append(
                    Violation(rule, path, f"glue=bool vs lir={_lir_kind_label(le)}")
                )
            return

        if gk in _LIR_INT_64:
            if dtag != "int" or dval != gk:
                out.append(Violation(rule, path, f"glue={gk} vs lir={_lir_kind_label(le)}"))
            return

        if gk in _LIR_FRAC_64:
            if dtag != "frac" or dval != gk:
                out.append(Violation(rule, path, f"glue={gk} vs lir={_lir_kind_label(le)}"))
            return

        if gk == "str":
            if dtag != "str":
                out.append(Violation(rule, path, f"glue=str vs lir={_lir_kind_label(le)}"))
            return

        if gk == "box":
            assert gt.repr.child_id is not None
            child_gl = dump.types[gt.repr.child_id].layout
            if child_gl.size64 == 0:
                if dtag != "box_of_zst":
                    out.append(
                        Violation(rule, path, f"glue=box(zst) vs lir={_lir_kind_label(le)}")
                    )
                return
            if dtag != "box":
                out.append(
                    Violation(
                        rule,
                        path,
                        f"glue=box(type[{gt.repr.child_id}]) vs lir={_lir_kind_label(le)}",
                    )
                )
                return
            compare(gt.repr.child_id, dval, f"{path}.box")
            return

        if gk == "list":
            assert gt.repr.child_id is not None
            child_gl = dump.types[gt.repr.child_id].layout
            if child_gl.size64 == 0:
                if dtag != "list_of_zst":
                    out.append(
                        Violation(rule, path, f"glue=list(zst) vs lir={_lir_kind_label(le)}")
                    )
                return
            if dtag != "list":
                out.append(
                    Violation(
                        rule,
                        path,
                        f"glue=list(type[{gt.repr.child_id}]) vs lir={_lir_kind_label(le)}",
                    )
                )
                return
            compare(gt.repr.child_id, dval, f"{path}.elem")
            return

        if gk == "record":
            if dtag != "struct_":
                out.append(
                    Violation(
                        rule,
                        path,
                        f"glue=record({gt.repr.name}) vs lir={_lir_kind_label(le)}",
                    )
                )
                return
            gfields = [f for f in gl.record_fields if not f.is_padding]
            lfields = list(dval)
            if len(gfields) != len(lfields):
                out.append(
                    Violation(
                        rule,
                        path,
                        f"record field count mismatch: glue={len(gfields)} vs lir={len(lfields)}",
                    )
                )
                return
            for idx, (gf, lf) in enumerate(zip(gfields, lfields)):
                if gf.original_index != lf["index"]:
                    out.append(
                        Violation(
                            rule,
                            f"{path}.slot[{idx}]",
                            f"committed field order mismatch: glue original_index={gf.original_index} ({gf.name}) "
                            f"vs lir index={lf['index']}",
                        )
                    )
                    continue
                compare(gf.type_id, lf["layout"], f"{path}.{gf.name}")
            return

        if gk == "tag_union":
            assert gl.tag_union is not None
            tu = gl.tag_union
            if dtag != "tag_union":
                out.append(
                    Violation(
                        rule,
                        path,
                        f"glue=tag_union({gt.repr.name}) vs lir={_lir_kind_label(le)}",
                    )
                )
                return
            ldisc = dval["discriminant_size"]
            lvars = dval["variants"]
            if tu.discriminant_size != ldisc:
                out.append(
                    Violation(
                        rule,
                        path,
                        f"discriminant_size mismatch: glue={tu.discriminant_size} vs lir={ldisc}",
                    )
                )
            if len(tu.tags) != len(lvars):
                out.append(
                    Violation(
                        rule,
                        path,
                        f"variant count mismatch: glue={len(tu.tags)} vs lir={len(lvars)}",
                    )
                )
                return
            for gtag, lvar_id in zip(tu.tags, lvars):
                vpath = f"{path}.{gtag.name}"
                lvar_e = layouts[lvar_id]
                lpsz, lpal = _lir_size_align_64(lvar_id, layouts, size_cache)
                if (gtag.payload_size64, gtag.payload_align64) != (lpsz, lpal):
                    out.append(
                        Violation(
                            rule,
                            vpath,
                            f"variant payload 64-bit size/align mismatch: "
                            f"glue=({gtag.payload_size64},{gtag.payload_align64}) vs "
                            f"lir=({lpsz},{lpal},kind={_lir_kind_label(lvar_e)})",
                        )
                    )
                    continue
                if len(gtag.payload) == 0:
                    if lvar_e["detail"].tag != "zst":
                        out.append(
                            Violation(
                                rule,
                                vpath,
                                f"0-payload tag has LIR payload {_lir_kind_label(lvar_e)}",
                            )
                        )
                elif len(gtag.payload) == 1:
                    compare(gtag.payload[0], lvar_id, vpath)
                else:
                    if gtag.payload_size64 == 0:
                        if lvar_e["detail"].tag != "zst":
                            out.append(
                                Violation(rule, vpath, f"ZST multi-payload vs LIR {_lir_kind_label(lvar_e)}")
                            )
                    elif lvar_e["detail"].tag != "struct_":
                        out.append(
                            Violation(
                                rule,
                                vpath,
                                f"multi-payload tag expected LIR struct_, got {_lir_kind_label(lvar_e)}",
                            )
                        )
                    else:
                        gpf = [f for f in gtag.payload_fields if not f.is_padding]
                        lpf = list(lvar_e["detail"].value)
                        if len(gpf) != len(lpf):
                            out.append(
                                Violation(
                                    rule,
                                    vpath,
                                    f"multi-payload field count glue={len(gpf)} vs lir={len(lpf)}",
                                )
                            )
                        else:
                            for gf, lf in zip(gpf, lpf):
                                if gf.original_index != lf["index"]:
                                    out.append(
                                        Violation(
                                            rule,
                                            f"{vpath}.{gf.name}",
                                            f"multi-payload field order glue={gf.original_index} vs lir={lf['index']}",
                                        )
                                    )
                                    continue
                                compare(gf.type_id, lf["layout"], f"{vpath}.{gf.name}")
            return

    for proc_name, (role_label, _ty) in probe_map.items():
        if proc_name not in proc_ret:
            out.append(
                Violation(rule, role_label, f"probe procedure `{proc_name}` missing from LIR snapshot")
            )
            continue
        if role_label not in glue_by_role:
            out.append(
                Violation(rule, role_label, "role missing from glue dump")
            )
            continue
        compare(glue_by_role[role_label], proc_ret[proc_name], role_label)

    return out
