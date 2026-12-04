"""Generic decoder and strict schema validator for `ROC_OBSERVE` S-expr streams.

Supports both wire forms emitted by `base.structural_observe`:
- Deduplicated streams (`ROC_OBSERVE` / `Stream`):
    (roc-schema 1 (hash "...") (schema (type ...) ... (root ...)))
    (roc-obs 1 (point "...") (meta (run N) (stage M)) (schema "...") (data ...))
- Standalone frames (`emitFrame`):
    (roc-observe 1 (point "...") (schema-hash "...") (schema ...) (data ...))

Zero external dependencies, zero JSON. Every `(data ...)` node is validated
strictly against its declared schema before being decoded into ergonomic Python
values (`dict` for structs, `Tagged(tag, value)` for tagged unions, `list` for
lists/arrays, `str` for strings/enums, `bytes` for byte blobs, `int`/`bool`/
`FloatBits` for scalars, `None` for `void` and `none`).
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import struct
import sys
from typing import Any


@dataclass(frozen=True)
class Atom:
    text: str


@dataclass(frozen=True)
class StrLit:
    text: str


@dataclass(frozen=True)
class BytesLit:
    data: bytes


SExpr = Atom | StrLit | BytesLit | list["SExpr"]


@dataclass(frozen=True)
class Tagged:
    """Decoded value of a schema `(union (case ...))`."""

    tag: str
    value: Any = None


@dataclass(frozen=True)
class FloatBits:
    """Exact IEEE-754 bit pattern for an `f32` or `f64` scalar."""

    width: int
    bits: int

    def to_float(self) -> float:
        if self.width == 32:
            return struct.unpack("<f", struct.pack("<I", self.bits))[0]
        if self.width == 64:
            return struct.unpack("<d", struct.pack("<Q", self.bits))[0]
        raise ValueError(f"unsupported float width {self.width}")


@dataclass(frozen=True)
class Schema:
    """Parsed `(schema ...)` definition indexed by its canonical SHA-256 hash."""

    schema_hash: str
    types: dict[str, SExpr]
    root: SExpr


@dataclass(frozen=True)
class Observation:
    """One decoded and schema-validated observation record."""

    point: str
    run: int
    stage: int
    schema_hash: str
    schema: Schema
    data: Any
    checked_nodes: int


@dataclass(frozen=True)
class ObservationStream:
    """All schemas and observation records parsed from a `.obs` file or buffer."""

    schemas: dict[str, Schema]
    records: list[Observation]

    def by_point(self, point: str) -> list[Observation]:
        return [r for r in self.records if r.point == point]

    def points(self) -> list[str]:
        seen: list[str] = []
        for r in self.records:
            if r.point not in seen:
                seen.append(r.point)
        return seen


def parse_sexpr(src: str) -> list[SExpr]:
    """Parse one or more S-expressions from `src`."""
    n = len(src)
    i = 0
    stack: list[list[SExpr]] = [[]]

    while i < n:
        c = src[i]
        if c in " \t\r\n":
            i += 1
        elif c == "(":
            lst: list[SExpr] = []
            stack[-1].append(lst)
            stack.append(lst)
            i += 1
        elif c == ")":
            if len(stack) == 1:
                raise ValueError(f"unexpected ')' at offset {i}")
            stack.pop()
            i += 1
        elif c == '"':
            i += 1
            out = bytearray()
            while i < n and src[i] != '"':
                if src[i] == "\\":
                    i += 1
                    esc = src[i]
                    if esc == '"':
                        out.append(ord('"'))
                        i += 1
                    elif esc == "\\":
                        out.append(ord("\\"))
                        i += 1
                    elif esc == "n":
                        out.append(ord("\n"))
                        i += 1
                    elif esc == "r":
                        out.append(ord("\r"))
                        i += 1
                    elif esc == "t":
                        out.append(ord("\t"))
                        i += 1
                    elif esc == "x":
                        out.append(int(src[i + 1 : i + 3], 16))
                        i += 3
                    else:
                        raise ValueError(f"unknown escape \\{esc} at offset {i}")
                else:
                    # Fast-scan ordinary unescaped ASCII/UTF-8 chunks
                    start = i
                    while i < n and src[i] not in '"\\':
                        i += 1
                    out.extend(src[start:i].encode("utf-8"))
            if i >= n:
                raise ValueError("unterminated string literal")
            i += 1
            stack[-1].append(StrLit(out.decode("utf-8", errors="surrogateescape")))
        elif c == "#" and src[i : i + 3] == '#x"':
            i += 3
            end = src.index('"', i)
            stack[-1].append(BytesLit(bytes.fromhex(src[i:end])))
            i = end + 1
        else:
            start = i
            while i < n and src[i] not in ' \t\r\n()"':
                i += 1
            stack[-1].append(Atom(src[start:i]))

    if len(stack) != 1:
        raise ValueError("unclosed '(' in S-expression stream")
    return stack[0]


def _expect_atom(node: SExpr, ctx: str) -> str:
    if not isinstance(node, Atom):
        raise TypeError(f"{ctx}: expected atom, got {node!r}")
    return node.text


def _expect_str(node: SExpr, ctx: str) -> str:
    if not isinstance(node, StrLit):
        raise TypeError(f"{ctx}: expected string literal, got {node!r}")
    return node.text


def _parse_schema_body(schema_hash: str, items: list[SExpr]) -> Schema:
    types: dict[str, SExpr] = {}
    root: SExpr | None = None
    for item in items:
        if not (isinstance(item, list) and item and isinstance(item[0], Atom)):
            raise ValueError(f"malformed schema entry: {item!r}")
        head = item[0].text
        if head == "type":
            if len(item) != 3:
                raise ValueError(f"malformed (type ...) entry: {item!r}")
            types[_expect_str(item[1], "type name")] = item[2]
        elif head == "root":
            if len(item) != 2:
                raise ValueError(f"malformed (root ...) entry: {item!r}")
            root = item[1]
        else:
            raise ValueError(f"unknown schema entry {head!r}")
    if root is None:
        raise ValueError(f"schema {schema_hash} missing (root ...)")
    return Schema(schema_hash=schema_hash, types=types, root=root)


def decode_value(val: SExpr, ty: SExpr, types: dict[str, SExpr], path: str = "$") -> tuple[Any, int]:
    """Strictly validate `val` against schema `ty` and return `(decoded, checked_nodes)`."""
    if isinstance(ty, Atom):
        k = ty.text
        if k == "void":
            if val != []:
                raise TypeError(f"{path}: expected void (), got {val!r}")
            return None, 1
        if k == "bool":
            if isinstance(val, Atom) and val.text == "true":
                return True, 1
            if isinstance(val, Atom) and val.text == "false":
                return False, 1
            raise TypeError(f"{path}: expected bool, got {val!r}")
        if k == "str":
            if not isinstance(val, StrLit):
                raise TypeError(f"{path}: expected str, got {val!r}")
            return val.text, 1
        if k == "bytes":
            if not isinstance(val, BytesLit):
                raise TypeError(f"{path}: expected bytes, got {val!r}")
            return val.data, 1
        if len(k) >= 2 and k[0] in ("u", "i") and k[1:].isdigit():
            if not isinstance(val, Atom):
                raise TypeError(f"{path}: expected {k}, got {val!r}")
            return int(val.text, 10), 1
        if k in ("f32", "f64"):
            if not (isinstance(val, Atom) and val.text.startswith("0x")):
                raise TypeError(f"{path}: expected {k} hex bits, got {val!r}")
            return FloatBits(width=int(k[1:]), bits=int(val.text, 16)), 1
        raise TypeError(f"{path}: unknown primitive schema {k!r}")

    if not (isinstance(ty, list) and ty and isinstance(ty[0], Atom)):
        raise TypeError(f"{path}: malformed schema type {ty!r}")
    head = ty[0].text

    if head == "ref":
        name = _expect_str(ty[1], f"{path}.ref")
        if name not in types:
            raise KeyError(f"{path}: unknown schema type ref {name!r}")
        return decode_value(val, types[name], types, path)

    if head == "id":
        return decode_value(val, ty[1], types, path)

    if head == "enum":
        allowed = {_expect_str(t, f"{path}.enum") for t in ty[1:]}
        if not (isinstance(val, Atom) and val.text in allowed):
            raise TypeError(f"{path}: expected enum in {sorted(allowed)[:5]}..., got {val!r}")
        return val.text, 1

    if head == "opt":
        if isinstance(val, Atom) and val.text == "none":
            return None, 1
        if isinstance(val, list) and len(val) == 2 and val[0] == Atom("some"):
            inner, count = decode_value(val[1], ty[1], types, f"{path}?")
            return inner, 1 + count
        raise TypeError(f"{path}: expected none or (some ...), got {val!r}")

    if head == "list":
        if not isinstance(val, list):
            raise TypeError(f"{path}: expected list, got {val!r}")
        out_list: list[Any] = []
        total = 1
        elem_ty = ty[1]
        for idx, el in enumerate(val):
            dec, c = decode_value(el, elem_ty, types, f"{path}[{idx}]")
            out_list.append(dec)
            total += c
        return out_list, total

    if head == "array":
        expected_len = int(_expect_atom(ty[1], f"{path}.array"))
        if not (isinstance(val, list) and len(val) == expected_len):
            raise TypeError(f"{path}: expected array of len {expected_len}, got {val!r}")
        out_arr: list[Any] = []
        total = 1
        elem_ty = ty[2]
        for idx, el in enumerate(val):
            dec, c = decode_value(el, elem_ty, types, f"{path}[{idx}]")
            out_arr.append(dec)
            total += c
        return out_arr, total

    if head == "bytes":
        expected_len = int(_expect_atom(ty[1], f"{path}.bytes"))
        if not (isinstance(val, BytesLit) and len(val.data) == expected_len):
            raise TypeError(f"{path}: expected {expected_len} bytes, got {val!r}")
        return val.data, 1

    if head == "struct":
        fields = [(_expect_str(f[1], f"{path}.field"), f[2]) for f in ty[1:]]
        if not (isinstance(val, list) and len(val) == len(fields)):
            raise TypeError(
                f"{path}: expected struct with {len(fields)} fields, "
                f"got {len(val) if isinstance(val, list) else val!r}"
            )
        out_dict: dict[str, Any] = {}
        total = 1
        for (fname, fty), entry in zip(fields, val):
            if not (isinstance(entry, list) and len(entry) == 2 and entry[0] == Atom(fname)):
                raise TypeError(f"{path}.{fname}: malformed field entry {entry!r}")
            dec, c = decode_value(entry[1], fty, types, f"{path}.{fname}")
            out_dict[fname] = dec
            total += c
        return out_dict, total

    if head == "union":
        cases = {_expect_str(c[1], f"{path}.case"): c[2] for c in ty[1:]}
        if not (isinstance(val, list) and len(val) in (1, 2) and isinstance(val[0], Atom)):
            raise TypeError(f"{path}: expected tagged union, got {val!r}")
        tag = val[0].text
        if tag not in cases:
            raise TypeError(f"{path}: unknown union tag {tag!r}")
        payload_ty = cases[tag]
        if payload_ty == Atom("void"):
            if len(val) != 1:
                raise TypeError(f"{path}.{tag}: expected void payload, got {val!r}")
            return Tagged(tag, None), 1
        if len(val) != 2:
            raise TypeError(f"{path}.{tag}: missing payload")
        dec, c = decode_value(val[1], payload_ty, types, f"{path}.{tag}")
        return Tagged(tag, dec), 1 + c

    raise TypeError(f"{path}: unknown schema form {head!r}")


def _parse_meta(items: list[SExpr]) -> tuple[int, int]:
    run_id = 0
    stage_id = 0
    for item in items:
        if not (isinstance(item, list) and len(item) == 2 and isinstance(item[0], Atom)):
            raise ValueError(f"malformed meta entry: {item!r}")
        key = item[0].text
        val = int(_expect_atom(item[1], f"meta.{key}"), 10)
        if key == "run":
            run_id = val
        elif key == "stage":
            stage_id = val
        else:
            raise ValueError(f"unknown meta field {key!r}")
    return run_id, stage_id


def parse_stream(src: str) -> ObservationStream:
    """Parse and strictly validate all records in an observation stream or standalone frame."""
    forms = parse_sexpr(src)
    schemas: dict[str, Schema] = {}
    records: list[Observation] = []

    for form in forms:
        if not (isinstance(form, list) and len(form) >= 2 and isinstance(form[0], Atom)):
            raise ValueError(f"malformed top-level form: {form!r}")
        kind = form[0].text
        version = _expect_atom(form[1], f"{kind} version")
        if version != "1":
            raise ValueError(f"unsupported {kind} version {version!r}")

        sections = {_expect_atom(sec[0], f"{kind} section"): sec[1:] for sec in form[2:] if isinstance(sec, list) and sec}

        if kind == "roc-schema":
            schema_hash = _expect_str(sections["hash"][0], "roc-schema.hash")
            schema_items = [
                sec
                for sec in form[2:]
                if isinstance(sec, list) and sec and isinstance(sec[0], Atom) and sec[0].text in ("type", "root")
            ]
            schema = _parse_schema_body(schema_hash, schema_items)
            schemas[schema_hash] = schema
        elif kind == "roc-obs":
            point = _expect_str(sections["point"][0], "roc-obs.point")
            run_id, stage_id = _parse_meta(sections.get("meta", []))
            schema_hash = _expect_str(sections["schema"][0], "roc-obs.schema")
            if schema_hash not in schemas:
                raise KeyError(f"roc-obs at {point!r} references unknown schema {schema_hash!r}")
            schema = schemas[schema_hash]
            data, checked = decode_value(sections["data"][0], schema.root, schema.types)
            records.append(
                Observation(
                    point=point,
                    run=run_id,
                    stage=stage_id,
                    schema_hash=schema_hash,
                    schema=schema,
                    data=data,
                    checked_nodes=checked,
                )
            )
        elif kind == "roc-observe":
            point = _expect_str(sections["point"][0], "roc-observe.point")
            schema_hash = _expect_str(sections["schema-hash"][0], "roc-observe.schema-hash")
            schema = _parse_schema_body(schema_hash, sections["schema"])
            schemas[schema_hash] = schema
            data, checked = decode_value(sections["data"][0], schema.root, schema.types)
            records.append(
                Observation(
                    point=point,
                    run=0,
                    stage=0,
                    schema_hash=schema_hash,
                    schema=schema,
                    data=data,
                    checked_nodes=checked,
                )
            )
        else:
            raise ValueError(f"unknown top-level record kind {kind!r}")

    return ObservationStream(schemas=schemas, records=records)


def load_stream(path: str | Path) -> ObservationStream:
    """Read, parse, and strictly validate a `.obs` file."""
    return parse_stream(Path(path).read_text(encoding="utf-8"))


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print("usage: structural.py <file.obs>...", file=sys.stderr)
        return 2
    for arg in argv[1:]:
        stream = load_stream(arg)
        bad_names = [
            name
            for schema in stream.schemas.values()
            for name in schema.types
            if "__struct_" in name or "__union_" in name or "__enum_" in name
        ]
        if bad_names:
            raise AssertionError(f"{arg}: unstable anonymous names in schema: {bad_names[:5]}")
        by_pt: dict[str, list[Observation]] = {}
        for rec in stream.records:
            by_pt.setdefault(rec.point, []).append(rec)
        total_nodes = sum(r.checked_nodes for r in stream.records)
        summary = ", ".join(f"{pt}={len(rs)}" for pt, rs in by_pt.items())
        print(
            f"OK {arg}: schemas={len(stream.schemas)} records={len(stream.records)} "
            f"checked_nodes={total_nodes} points=[{summary}]"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
