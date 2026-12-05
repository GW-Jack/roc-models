"""Pure Python reference model and IR dataclasses for str-iter-contract.

Models:
1. Roc's `Str` builtin operations under pure UTF-8 value semantics (zero aliasing
   side effects), matching exact Roc whitespace (`str.zig:isWhitespace`),
   exact UTF-8 validation problem precedence (`utf8.zig:validate`), exact lossy
   UTF-8 replacement (`str.zig:fromUtf8Lossy`), exact empty-delimiter split and
   replace behavior (`Builtin.roc` / `str.zig`), exact byte-boundary slicing
   (`drop_first_bytes` / `drop_last_bytes`), string interpolation, and exact
   non-backtracking string pattern matching (`LIR.zig:strMatchStep`).
2. Roc's `Iter` combinator pipelines (`List.iter`, `List.iter_rev`,
   `Str.iter_utf8`, `Dict.iter`, `Dict.iter_rev`, `Set.iter`, `Set.iter_rev`,
   `Iter.single`, `Iter.custom`, `Range.iter`, `Range.iter_rev`) with lazy
   adapters (`map`, `keep_if`, `drop_if`, `keep_oks`, `keep_errs`, `take_first`,
   `drop_first`, `step_by`, `with_index`, `prepended`, `append`, `concat`,
   `iter`) and consumers (`List.from_iter`, `Iter.collect`, `Dict.from_iter`,
   `Set.from_iter`, `Iter.fold`, `Iter.first`, `Iter.next`, `Iter.sum`,
   `Iter.product`, `Iter.min`, `Iter.max`, `Iter.len_if_known`, and
   short-circuiting `for` loops), tracking both yielded sequences and exact
   `len_if_known` contracts under multi-use/branching DAGs and heap captures.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any


# --------------------------------------------------------------------------------------------- Exact Str reference semantics

def is_roc_whitespace(cp: int) -> bool:
    """Exact match for `src/builtins/str.zig:isWhitespace`."""
    if 0x0009 <= cp <= 0x000D:
        return True
    if cp in (0x0020, 0x0085, 0x00A0, 0x1680, 0x200E, 0x200F, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000):
        return True
    if 0x2000 <= cp <= 0x200A:
        return True
    return False


def roc_trim_start(s: str) -> str:
    i = 0
    n = len(s)
    while i < n and is_roc_whitespace(ord(s[i])):
        i += 1
    return s[i:]


def roc_trim_end(s: str) -> str:
    j = len(s)
    while j > 0 and is_roc_whitespace(ord(s[j - 1])):
        j -= 1
    return s[:j]


def roc_trim(s: str) -> str:
    return roc_trim_end(roc_trim_start(s))


def roc_ascii_lower(s: str) -> str:
    out = []
    for ch in s:
        o = ord(ch)
        if 65 <= o <= 90:
            out.append(chr(o + 32))
        else:
            out.append(ch)
    return "".join(out)


def roc_ascii_upper(s: str) -> str:
    out = []
    for ch in s:
        o = ord(ch)
        if 97 <= o <= 122:
            out.append(chr(o - 32))
        else:
            out.append(ch)
    return "".join(out)


def roc_caseless_ascii_eq(a: str, b: str) -> bool:
    return roc_ascii_lower(a) == roc_ascii_lower(b)


def roc_drop_prefix(s: str, prefix: str) -> str:
    if s.startswith(prefix):
        return s[len(prefix):]
    return s


def roc_drop_suffix(s: str, suffix: str) -> str:
    if suffix == "":
        return s
    if s.endswith(suffix):
        return s[:-len(suffix)]
    return s


def roc_drop_prefix_caseless_ascii(s: str, prefix: str) -> tuple[bool, str]:
    sb = s.encode("utf-8")
    pb = prefix.encode("utf-8")
    if len(pb) > len(sb):
        return (False, "")
    for a, b in zip(sb[: len(pb)], pb):
        la = a + 32 if 65 <= a <= 90 else a
        lb = b + 32 if 65 <= b <= 90 else b
        if la != lb:
            return (False, "")
    return (True, sb[len(pb):].decode("utf-8"))


def roc_split_on(s: str, delim: str) -> list[str]:
    if delim == "":
        return [s]
    return s.split(delim)


def roc_split_first(s: str, delim: str) -> tuple[bool, str, str]:
    if delim == "":
        return (True, "", s)
    idx = s.find(delim)
    if idx == -1:
        return (False, "", "")
    return (True, s[:idx], s[idx + len(delim):])


def roc_split_last(s: str, delim: str) -> tuple[bool, str, str]:
    if delim == "":
        return (True, s, "")
    idx = s.rfind(delim)
    if idx == -1:
        return (False, "", "")
    return (True, s[:idx], s[idx + len(delim):])


def roc_replace_each(s: str, delim: str, repl: str) -> str:
    return repl.join(roc_split_on(s, delim))


def roc_replace_first(s: str, delim: str, repl: str) -> str:
    if delim == "":
        return s
    found, before, after = roc_split_first(s, delim)
    if not found:
        return s
    return before + repl + after


def roc_replace_last(s: str, delim: str, repl: str) -> str:
    if delim == "":
        return s
    found, before, after = roc_split_last(s, delim)
    if not found:
        return s
    return before + repl + after


def roc_drop_first_bytes(s: str, count: int) -> tuple[bool, str]:
    bs = s.encode("utf-8")
    if count >= len(bs):
        return (True, "")
    if 128 <= bs[count] < 192:
        return (False, "")
    return (True, bs[count:].decode("utf-8"))


def roc_drop_last_bytes(s: str, count: int) -> tuple[bool, str]:
    if count == 0:
        return (True, s)
    bs = s.encode("utf-8")
    if count >= len(bs):
        return (True, "")
    end = len(bs) - count
    if 128 <= bs[end] < 192:
        return (False, "")
    return (True, bs[:end].decode("utf-8"))


def validate_utf8(bs: list[int]) -> tuple[str, int] | None:
    """Exact match for `src/builtins/utf8.zig:validate`.

    Returns `None` for valid UTF-8, else `(problem_name, byte_index)`.
    """
    n = len(bs)
    i = 0
    while i < n:
        lead = bs[i]
        if lead < 0x80:
            i += 1
            continue
        if lead < 0xC0 or lead > 0xF7:
            return ("InvalidStartByte", i)
        if lead <= 0xDF:
            seq_len = 2
        elif lead <= 0xEF:
            seq_len = 3
        else:
            seq_len = 4
        if i + seq_len > n:
            return ("UnexpectedEndOfSequence", i)
        for k in range(1, seq_len):
            if not (0x80 <= bs[i + k] <= 0xBF):
                return ("ExpectedContinuation", i)
        b1 = bs[i + 1]
        if lead in (0xC0, 0xC1) or (lead == 0xE0 and b1 < 0xA0) or (lead == 0xF0 and b1 < 0x90):
            return ("OverlongEncoding", i)
        if lead == 0xED and b1 >= 0xA0:
            return ("EncodesSurrogateHalf", i)
        if (lead == 0xF4 and b1 >= 0x90) or lead >= 0xF5:
            return ("CodepointTooLarge", i)
        i += seq_len
    return None


def _is_utf8_cont(b: int) -> bool:
    return (b & 0xC0) == 0x80


def _is_utf8_invalid_lead(b: int) -> bool:
    return (0x80 <= b <= 0xBF) or b >= 0xF8


def _lossy_replaced_len(bs: list[int], start: int) -> int:
    lead = bs[start]
    if 0xC0 <= lead <= 0xDF:
        announced = 2
    elif 0xE0 <= lead <= 0xEF:
        announced = 3
    elif 0xF0 <= lead <= 0xF7:
        announced = 4
    else:
        end = start + 1
        while end < len(bs) and _is_utf8_invalid_lead(bs[end]):
            end += 1
        return end - start
    for k in range(1, announced):
        if start + k == len(bs) or not _is_utf8_cont(bs[start + k]):
            return k
    return announced


def roc_from_utf8_lossy(bs: list[int]) -> str:
    """Exact match for `src/builtins/str.zig:fromUtf8Lossy`."""
    if not bs:
        return ""
    first_err = validate_utf8(bs)
    if first_err is None:
        return bytes(bs).decode("utf-8")
    out = bytearray()
    first_idx = first_err[1]
    out.extend(bs[:first_idx])
    i = first_idx
    rep = "\uFFFD".encode("utf-8")
    while i < len(bs):
        i += _lossy_replaced_len(bs, i)
        out.extend(rep)
        rest = bs[i:]
        nxt = validate_utf8(rest)
        valid_len = nxt[1] if nxt is not None else len(rest)
        out.extend(rest[:valid_len])
        i += valid_len
    return bytes(out).decode("utf-8")


# --------------------------------------------------------------------------------------------- String pattern IR & semantics

@dataclass
class StrPatArm:
    """One arm of a Roc string `match` expression.

    - kind == "exact": literal arm `"<prefix>" => "<tag>"`
    - kind == "interp": interpolation arm `"<prefix>${c0}<d0>${c1}<d1>..."`
      where `capture_mask[j]` is True to bind `c{j}` and False for `${_}`.
      `end` is `"tail"` when the pattern ends with a capture (`delims[-1] == ""`)
      or `"exact"` when it ends with literal text (`delims[-1] != ""`).
    """
    kind: str  # "exact" | "interp"
    prefix: str
    delims: list[str]
    capture_mask: list[bool]
    end: str  # "exact" | "tail"
    tag: str


def eval_str_pat_arm(source: str, arm: StrPatArm) -> str | None:
    """Exact match for `LIR.zig:strMatchPrefixMatches`/`strMatchStep`/`strMatchEndMatches`."""
    sb = source.encode("utf-8")
    pb = arm.prefix.encode("utf-8")
    if arm.kind == "exact":
        return arm.tag if sb == pb else None
    if not sb.startswith(pb):
        return None
    cursor = len(pb)
    captured: list[str] = []
    n_steps = len(arm.delims)
    for idx, (keep, delim) in enumerate(zip(arm.capture_mask, arm.delims)):
        is_final_tail = arm.end == "tail" and idx == n_steps - 1 and delim == ""
        if is_final_tail:
            cap = sb[cursor:]
            cursor = len(sb)
        else:
            db = delim.encode("utf-8")
            found = sb.find(db, cursor)
            if found == -1:
                return None
            cap = sb[cursor:found]
            cursor = found + len(db)
        if keep:
            captured.append(cap.decode("utf-8"))
    if arm.end == "exact" and cursor != len(sb):
        return None
    if not captured:
        return arm.tag
    return arm.tag + ":" + "|".join(captured)


def eval_str_pattern_match(source: str, arms: list[StrPatArm], default_val: str) -> str:
    for arm in arms:
        r = eval_str_pat_arm(source, arm)
        if r is not None:
            return r
    return default_val


# --------------------------------------------------------------------------------------------- Canonical formatting

def esc_str(s: str) -> str:
    out = ['"']
    for ch in s:
        o = ord(ch)
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif o < 0x20 or o == 0x7F:
            out.append(f"\\x{o:02x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def fmt_bool(b: bool) -> str:
    return "T" if b else "F"


def fmt_val(ty: str, v: Any) -> str:
    if ty == "U64":
        return str(v)
    if ty == "U8":
        return str(v)
    if ty == "Str":
        return esc_str(v)
    if ty == "PairU64Str":
        return f"({v[0]},{esc_str(v[1])})"
    if ty == "PairStrU64":
        return f"({esc_str(v[0])},{v[1]})"
    if ty == "PairU64U64":
        return f"({v[0]},{v[1]})"
    if ty == "ListU64":
        return "[" + ",".join(str(x) for x in v) + "]"
    raise ValueError(f"unknown type: {ty}")


def sort_utf8(xs: list[str]) -> list[str]:
    return sorted(xs, key=lambda s: s.encode("utf-8"))


# --------------------------------------------------------------------------------------------- IR dataclasses

@dataclass
class StaticStr:
    name: str
    value: str


@dataclass
class StrStep:
    out_var: str
    op: str
    args: tuple[Any, ...]


@dataclass
class StrCase:
    steps: list[StrStep]
    watch_vars: list[str]
    static_refs: list[str] = field(default_factory=list)
    pred_probes: list[tuple[str, str, str]] = field(default_factory=list)  # (op, var, probe_str)
    eq_pairs: list[tuple[str, str]] = field(default_factory=list)


@dataclass
class IterSource:
    name: str
    kind: str  # "list" | "str" | "dict" | "set"
    elem_ty: str  # elem type for list/set, "U8" for str, "PairU64Str" for dict
    value: Any  # list, str, list[(k,v)], list[item]


@dataclass
class IterStep:
    out_var: str
    elem_ty: str
    op: str
    args: tuple[Any, ...]


@dataclass
class IterConsumer:
    kind: str
    it_var: str
    args: tuple[Any, ...] = ()


@dataclass
class IterCase:
    cap_str: str
    cap_list: list[int]
    cap_prefix: str
    sources: list[IterSource]
    steps: list[IterStep]
    consumers: list[IterConsumer]


@dataclass
class Prog:
    static_strs: list[StaticStr] = field(default_factory=list)
    str_cases: list[StrCase] = field(default_factory=list)
    iter_cases: list[IterCase] = field(default_factory=list)


# --------------------------------------------------------------------------------------------- Str DAG evaluation

def eval_str_step(
    env: dict[str, str],
    statics: dict[str, str],
    step: StrStep,
) -> tuple[str, str | None]:
    """Evaluate one StrStep, returning `(value, optional_note)`."""
    op = step.op
    a = step.args

    if op == "static":
        return statics[a[0]], None
    if op == "runtime":
        return a[0], None
    if op == "with_capacity":
        _cap, init_s = a
        return init_s, None
    if op == "from_utf8_lossy":
        bs = a[0]
        return roc_from_utf8_lossy(bs), None
    if op == "from_utf8":
        bs, fallback = a
        err = validate_utf8(bs)
        if err is None:
            s = bytes(bs).decode("utf-8")
            return s, f"utf8({step.out_var})=Ok({len(bs)})"
        prob, idx = err
        return fallback, f"utf8({step.out_var})=Err({prob}@{idx})"
    if op == "concat":
        return env[a[0]] + env[a[1]], None
    if op == "concat_lit":
        return env[a[0]] + a[1], None
    if op == "with_prefix":
        return a[1] + env[a[0]], None
    if op == "repeat":
        return env[a[0]] * a[1], None
    if op == "trim":
        return roc_trim(env[a[0]]), None
    if op == "trim_start":
        return roc_trim_start(env[a[0]]), None
    if op == "trim_end":
        return roc_trim_end(env[a[0]]), None
    if op == "drop_prefix":
        return roc_drop_prefix(env[a[0]], a[1]), None
    if op == "drop_suffix":
        return roc_drop_suffix(env[a[0]], a[1]), None
    if op == "drop_prefix_caseless":
        src_v, prefix, fallback = a
        ok, rest = roc_drop_prefix_caseless_ascii(env[src_v], prefix)
        if ok:
            return rest, f"dpc({step.out_var})=Ok({len(rest.encode('utf-8'))})"
        return fallback, f"dpc({step.out_var})=NF"
    if op == "drop_first_bytes":
        src_v, count, fallback = a
        ok, res = roc_drop_first_bytes(env[src_v], count)
        if ok:
            return res, f"dfb({step.out_var})=Ok({len(res.encode('utf-8'))})"
        return fallback, f"dfb({step.out_var})=BadUtf8"
    if op == "drop_last_bytes":
        src_v, count, fallback = a
        ok, res = roc_drop_last_bytes(env[src_v], count)
        if ok:
            return res, f"dlb({step.out_var})=Ok({len(res.encode('utf-8'))})"
        return fallback, f"dlb({step.out_var})=BadUtf8"
    if op == "split_join":
        src_v, delim, join_sep = a
        parts = roc_split_on(env[src_v], delim)
        return join_sep.join(parts), f"sp({step.out_var})={len(parts)}"
    if op == "split_first":
        src_v, delim, pick_after, fallback = a
        ok, before, after = roc_split_first(env[src_v], delim)
        if not ok:
            return fallback, f"sf({step.out_var})=NF"
        chosen = after if pick_after else before
        return chosen, f"sf({step.out_var})=Ok({len(before.encode('utf-8'))},{len(after.encode('utf-8'))})"
    if op == "split_last":
        src_v, delim, pick_after, fallback = a
        ok, before, after = roc_split_last(env[src_v], delim)
        if not ok:
            return fallback, f"sl({step.out_var})=NF"
        chosen = after if pick_after else before
        return chosen, f"sl({step.out_var})=Ok({len(before.encode('utf-8'))},{len(after.encode('utf-8'))})"
    if op == "replace_each":
        return roc_replace_each(env[a[0]], a[1], a[2]), None
    if op == "replace_first":
        return roc_replace_first(env[a[0]], a[1], a[2]), None
    if op == "replace_last":
        return roc_replace_last(env[a[0]], a[1], a[2]), None
    if op == "ascii_lower":
        return roc_ascii_lower(env[a[0]]), None
    if op == "ascii_upper":
        return roc_ascii_upper(env[a[0]]), None
    if op == "reserve":
        return env[a[0]], None
    if op == "release_excess_capacity":
        return env[a[0]], None
    if op == "utf8_roundtrip":
        bs = list(env[a[0]].encode("utf-8"))
        return roc_from_utf8_lossy(bs), None
    if op == "interpolate":
        segs, var_names = a  # len(segs) == len(var_names) + 1
        out = [segs[0]]
        for vname, seg in zip(var_names, segs[1:]):
            out.append(env[vname])
            out.append(seg)
        return "".join(out), None
    if op == "pattern_match":
        src_v, arms, default_val = a
        return eval_str_pattern_match(env[src_v], arms, default_val), None
    if op == "unique_chain":
        # A multi-op chain executed on a freshly reserved/copied string so intermediates are unique.
        src_v, chain_ops = a
        cur = env[src_v]
        for cop, cargs in chain_ops:
            if cop == "reserve":
                pass
            elif cop == "concat_lit":
                cur = cur + cargs[0]
            elif cop == "trim":
                cur = roc_trim(cur)
            elif cop == "trim_start":
                cur = roc_trim_start(cur)
            elif cop == "trim_end":
                cur = roc_trim_end(cur)
            elif cop == "ascii_lower":
                cur = roc_ascii_lower(cur)
            elif cop == "ascii_upper":
                cur = roc_ascii_upper(cur)
            elif cop == "drop_prefix":
                cur = roc_drop_prefix(cur, cargs[0])
            elif cop == "drop_suffix":
                cur = roc_drop_suffix(cur, cargs[0])
            elif cop == "release_excess_capacity":
                pass
            else:
                raise ValueError(f"unknown unique_chain op: {cop}")
        return cur, None

    raise ValueError(f"unknown StrStep op: {op}")


def eval_str_case(case: StrCase, idx: int, statics: dict[str, str]) -> str:
    env: dict[str, str] = dict(statics)
    notes: list[str] = []
    for st in case.steps:
        val, note = eval_str_step(env, statics, st)
        env[st.out_var] = val
        if note is not None:
            notes.append(note)

    parts: list[str] = [f"s{idx}"]
    parts.append("notes=" + (",".join(notes) if notes else "-"))

    observed = list(case.watch_vars) + [s for s in case.static_refs if s not in case.watch_vars]
    for w in observed:
        val = env[w]
        blen = len(val.encode("utf-8"))
        # Invariants: count_utf8_bytes == len(to_utf8), is_empty == (blen == 0),
        # from_utf8(to_utf8(w)) == Ok(w), from_utf8_lossy(to_utf8(w)) == w
        parts.append(
            f"{w}=len:{blen}/emp:{fmt_bool(blen == 0)}/inv:T/val:{esc_str(val)}"
        )

    for pop, vname, probe in case.pred_probes:
        sval = env[vname]
        if pop == "starts_with":
            res = sval.startswith(probe)
            tag = "sw"
        elif pop == "ends_with":
            res = sval.endswith(probe)
            tag = "ew"
        elif pop == "contains":
            res = probe in sval
            tag = "ct"
        elif pop == "caseless_eq":
            res = roc_caseless_ascii_eq(sval, probe)
            tag = "ce"
        else:
            raise ValueError(f"unknown pred_probe op: {pop}")
        parts.append(f"{tag}({vname})={fmt_bool(res)}")

    for a, b in case.eq_pairs:
        parts.append(f"eq({a},{b})={fmt_bool(env[a] == env[b])}")

    return " ".join(parts)


# --------------------------------------------------------------------------------------------- Iter DAG evaluation

@dataclass
class IterVal:
    elem_ty: str
    items: list[Any]
    known_len: int | None


def _apply_iter_map_fn(fn_kind: str, in_ty: str, item: Any, cap_str: str, cap_list: list[int], cap_prefix: str) -> Any:
    cap_len = len(cap_str.encode("utf-8"))
    list_len = len(cap_list)
    if fn_kind == "u8_to_u64":
        return item + cap_len
    if fn_kind == "u8_inc_u8":
        return (item + 1) & 0xFF
    if fn_kind == "u8_to_str":
        return f"{cap_prefix}{item}"
    if fn_kind == "u64_add_cap":
        return item + cap_len + list_len
    if fn_kind == "u64_mul2_add1":
        return item * 2 + 1
    if fn_kind == "u64_to_str":
        return f"{cap_prefix}:{item}:{roc_ascii_lower(cap_str)}"
    if fn_kind == "u64_to_pair":
        return (item + list_len, f"{cap_prefix}{item}")
    if fn_kind == "str_append_cap":
        return item + "|" + cap_str
    if fn_kind == "str_prefix_cap":
        return cap_prefix + item
    if fn_kind == "str_len_u64":
        return len(item.encode("utf-8")) + list_len
    if fn_kind == "str_to_pair":
        return (item, len(item.encode("utf-8")) + cap_len)
    if fn_kind == "str_trim_upper":
        return roc_ascii_upper(roc_trim(item))
    if fn_kind == "pair_u64_str_to_str":
        return f"{item[0]}={item[1]}|{cap_prefix}"
    if fn_kind == "pair_u64_str_to_u64":
        return item[0] + len(item[1].encode("utf-8")) + list_len
    if fn_kind == "pair_u64_str_swap":
        return (item[1], item[0] + cap_len)
    if fn_kind == "pair_str_u64_to_str":
        return f"{item[0]}:{item[1]}:{cap_prefix}"
    if fn_kind == "pair_str_u64_to_u64":
        return item[1] + len(item[0].encode("utf-8"))
    if fn_kind == "pair_u64_u64_sum":
        return item[0] + item[1] + list_len
    if fn_kind == "pair_u64_u64_to_str":
        return f"{cap_prefix}{item[0]}+{item[1]}"
    if fn_kind == "list_u64_len":
        return len(item) + cap_len
    if fn_kind == "list_u64_sum":
        return sum(item) + list_len
    if fn_kind == "list_u64_to_str":
        return f"{cap_prefix}#" + str(len(item)) + ":" + roc_trim(cap_str)
    raise ValueError(f"unknown map fn_kind: {fn_kind} for {in_ty}")


def _apply_iter_pred(pred_kind: str, ty: str, item: Any, cap_str: str, cap_list: list[int], cap_prefix: str) -> bool:
    cap_len = len(cap_str.encode("utf-8"))
    list_len = len(cap_list)
    if pred_kind == "u8_ascii":
        return item < 128
    if pred_kind == "u8_even":
        return (item % 2) == 0
    if pred_kind == "u8_ge_65":
        return item >= 65
    if pred_kind == "u64_even":
        return (item % 2) == 0
    if pred_kind == "u64_gt_cap":
        return item > (list_len % 4)
    if pred_kind == "u64_mod3_nz":
        return (item % 3) != 0
    if pred_kind == "str_nonempty":
        return len(item.encode("utf-8")) > 0
    if pred_kind == "str_contains_pre":
        return cap_prefix in item
    if pred_kind == "str_len_le_cap":
        return len(item.encode("utf-8")) <= cap_len
    if pred_kind == "str_len_odd":
        return (len(item.encode("utf-8")) % 2) == 1
    if pred_kind == "pair_u64_str_even":
        return (item[0] % 2) == 0
    if pred_kind == "pair_u64_str_nonempty":
        return len(item[1].encode("utf-8")) > 0
    if pred_kind == "pair_str_u64_even":
        return (item[1] % 2) == 0
    if pred_kind == "pair_u64_u64_lt":
        return item[0] < item[1]
    if pred_kind == "list_u64_nonempty":
        return len(item) > 0
    raise ValueError(f"unknown pred_kind: {pred_kind} for {ty}")


def _apply_iter_try_fn(fn_kind: str, ty: str, item: Any, cap_str: str, cap_list: list[int], cap_prefix: str) -> tuple[bool, Any]:
    """Returns `(is_ok, payload)`."""
    cap_len = len(cap_str.encode("utf-8"))
    list_len = len(cap_list)
    if fn_kind == "u8_try_u64":
        if item < 128:
            return (True, item + list_len)
        return (False, item)
    if fn_kind == "u64_try_str":
        if item % 2 == 0:
            return (True, f"{cap_prefix}{item}")
        return (False, item + cap_len)
    if fn_kind == "u64_try_u64":
        if item >= 2:
            return (True, item - 2)
        return (False, item + 10)
    if fn_kind == "str_try_u64":
        bl = len(item.encode("utf-8"))
        if bl > 0:
            return (True, bl + list_len)
        return (False, cap_str)
    if fn_kind == "str_try_str":
        if cap_prefix in item:
            return (True, item + "!" + cap_prefix)
        return (False, cap_prefix + "?" + item)
    if fn_kind == "pair_u64_str_try_str":
        if item[0] % 2 == 0:
            return (True, f"{item[1]}:{item[0]}")
        return (False, item[0] + cap_len)
    if fn_kind == "pair_u64_u64_try_u64":
        if item[0] <= item[1]:
            return (True, item[1] - item[0])
        return (False, item[0] + item[1])
    if fn_kind == "list_u64_try_u64":
        if len(item) > 0:
            return (True, sum(item))
        return (False, cap_len)
    raise ValueError(f"unknown try fn_kind: {fn_kind} for {ty}")


def _eval_dict_order(pairs: list[tuple[Any, Any]]) -> list[tuple[Any, Any]]:
    """Exact insertion-order semantics of `Dict.from_list` (without removes):
    first insertion appends; duplicate key overwrites value at the existing slot."""
    d: dict[Any, Any] = {}
    for k, v in pairs:
        d[k] = v
    return list(d.items())


def _eval_set_order(items: list[Any]) -> list[Any]:
    """Exact first-seen order of `Set.from_list`."""
    seen: dict[Any, None] = {}
    for x in items:
        seen[x] = None
    return list(seen.keys())


def eval_iter_step(
    env: dict[str, IterVal],
    sources: dict[str, IterSource],
    case: IterCase,
    step: IterStep,
) -> IterVal:
    op = step.op
    a = step.args

    if op == "list_iter":
        src = sources[a[0]]
        return IterVal(step.elem_ty, list(src.value), len(src.value))
    if op == "list_iter_rev":
        src = sources[a[0]]
        return IterVal(step.elem_ty, list(reversed(src.value)), len(src.value))
    if op == "str_iter_utf8":
        src = sources[a[0]]
        bs = list(src.value.encode("utf-8"))
        return IterVal("U8", bs, len(bs))
    if op == "str_slice_iter_utf8":
        src = sources[a[0]]
        trimmed = roc_trim(src.value)
        bs = list(trimmed.encode("utf-8"))
        return IterVal("U8", bs, len(bs))
    if op == "dict_iter":
        src = sources[a[0]]
        items = _eval_dict_order(src.value)
        return IterVal(step.elem_ty, items, len(items))
    if op == "dict_iter_rev":
        src = sources[a[0]]
        items = list(reversed(_eval_dict_order(src.value)))
        return IterVal(step.elem_ty, items, len(items))
    if op == "set_iter":
        src = sources[a[0]]
        items = _eval_set_order(src.value)
        return IterVal(step.elem_ty, items, len(items))
    if op == "set_iter_rev":
        src = sources[a[0]]
        items = list(reversed(_eval_set_order(src.value)))
        return IterVal(step.elem_ty, items, len(items))
    if op == "iter_single":
        return IterVal(step.elem_ty, [a[0]], 1)
    if op == "iter_custom":
        src_name, announce_len = a
        src = sources[src_name]
        items = list(src.value)
        return IterVal(step.elem_ty, items, len(items) if announce_len else None)
    if op == "range_iter":
        lo, hi, inclusive, rev, stride = a
        if stride == 0 or lo > hi or (lo == hi and not inclusive):
            items = []
        else:
            end = hi + 1 if inclusive else hi
            items = list(range(lo, end, stride))
            if rev:
                items.reverse()
        return IterVal("U64", items, len(items))

    # Adapters
    if op == "iter_id":
        iv = env[a[0]]
        return IterVal(iv.elem_ty, list(iv.items), iv.known_len)
    if op == "map":
        src_v, fn_kind = a
        iv = env[src_v]
        out = [
            _apply_iter_map_fn(fn_kind, iv.elem_ty, x, case.cap_str, case.cap_list, case.cap_prefix)
            for x in iv.items
        ]
        return IterVal(step.elem_ty, out, iv.known_len)
    if op == "keep_if":
        src_v, pred_kind = a
        iv = env[src_v]
        out = [
            x
            for x in iv.items
            if _apply_iter_pred(pred_kind, iv.elem_ty, x, case.cap_str, case.cap_list, case.cap_prefix)
        ]
        return IterVal(iv.elem_ty, out, None)
    if op == "drop_if":
        src_v, pred_kind = a
        iv = env[src_v]
        out = [
            x
            for x in iv.items
            if not _apply_iter_pred(pred_kind, iv.elem_ty, x, case.cap_str, case.cap_list, case.cap_prefix)
        ]
        return IterVal(iv.elem_ty, out, None)
    if op == "keep_oks":
        src_v, fn_kind = a
        iv = env[src_v]
        out = []
        for x in iv.items:
            ok, payload = _apply_iter_try_fn(fn_kind, iv.elem_ty, x, case.cap_str, case.cap_list, case.cap_prefix)
            if ok:
                out.append(payload)
        return IterVal(step.elem_ty, out, None)
    if op == "keep_errs":
        src_v, fn_kind = a
        iv = env[src_v]
        out = []
        for x in iv.items:
            ok, payload = _apply_iter_try_fn(fn_kind, iv.elem_ty, x, case.cap_str, case.cap_list, case.cap_prefix)
            if not ok:
                out.append(payload)
        return IterVal(step.elem_ty, out, None)
    if op == "take_first":
        src_v, n = a
        iv = env[src_v]
        if iv.known_len is not None:
            klen: int | None = min(iv.known_len, n)
        else:
            klen = 0 if n == 0 else None
        return IterVal(iv.elem_ty, iv.items[:n], klen)
    if op == "drop_first":
        src_v, n = a
        iv = env[src_v]
        klen = max(0, iv.known_len - n) if iv.known_len is not None else None
        return IterVal(iv.elem_ty, iv.items[n:], klen)
    if op == "step_by":
        src_v, stride = a
        iv = env[src_v]
        if stride == 0:
            return IterVal(iv.elem_ty, [], 0)
        if iv.known_len is None:
            klen = None
        elif iv.known_len == 0:
            klen = 0
        else:
            klen = (iv.known_len - 1) // stride + 1
        return IterVal(iv.elem_ty, iv.items[::stride], klen)
    if op == "with_index":
        src_v = a[0]
        iv = env[src_v]
        out = [(i, x) for i, x in enumerate(iv.items)]
        return IterVal(step.elem_ty, out, iv.known_len)
    if op == "prepended":
        src_v, item = a
        iv = env[src_v]
        klen = iv.known_len + 1 if iv.known_len is not None else None
        return IterVal(iv.elem_ty, [item] + list(iv.items), klen)
    if op == "append":
        src_v, item = a
        iv = env[src_v]
        klen = iv.known_len + 1 if iv.known_len is not None else None
        return IterVal(iv.elem_ty, list(iv.items) + [item], klen)
    if op == "concat":
        s1, s2 = a
        iv1, iv2 = env[s1], env[s2]
        klen = (iv1.known_len + iv2.known_len) if (iv1.known_len is not None and iv2.known_len is not None) else None
        return IterVal(iv1.elem_ty, list(iv1.items) + list(iv2.items), klen)

    raise ValueError(f"unknown IterStep op: {op}")


def _fmt_list(ty: str, xs: list[Any]) -> str:
    return "[" + ",".join(fmt_val(ty, x) for x in xs) + "]"


def _fmt_dict_sorted(k_ty: str, v_ty: str, pairs: list[tuple[Any, Any]]) -> str:
    d: dict[Any, Any] = {}
    for k, v in pairs:
        d[k] = v
    rendered = sort_utf8([f"{fmt_val(k_ty, k)}=>{fmt_val(v_ty, v)}" for k, v in d.items()])
    return "{" + ",".join(rendered) + "}"


def _fmt_set_sorted(ty: str, items: list[Any]) -> str:
    rendered = sort_utf8([fmt_val(ty, x) for x in set(items)])
    return "{" + ",".join(rendered) + "}"


def eval_iter_consumer(env: dict[str, IterVal], case: IterCase, cons: IterConsumer) -> str:
    iv = env[cons.it_var]
    k = cons.kind
    ty = iv.elem_ty
    xs = iv.items

    if k == "len_if_known":
        s = f"Ok({iv.known_len})" if iv.known_len is not None else "Unk"
        return f"lik({cons.it_var})={s}"
    if k == "list_from_iter":
        return f"lfi({cons.it_var})={_fmt_list(ty, xs)}"
    if k == "iter_collect_list":
        return f"cll({cons.it_var})={_fmt_list(ty, xs)}"
    if k == "dict_from_iter":
        if ty == "PairU64Str":
            return f"dfi({cons.it_var})={_fmt_dict_sorted('U64', 'Str', xs)}"
        if ty == "PairStrU64":
            return f"dfi({cons.it_var})={_fmt_dict_sorted('Str', 'U64', xs)}"
        if ty == "PairU64U64":
            return f"dfi({cons.it_var})={_fmt_dict_sorted('U64', 'U64', xs)}"
        raise ValueError(f"dict_from_iter bad ty {ty}")
    if k == "set_from_iter":
        return f"sfi({cons.it_var})={_fmt_set_sorted(ty, xs)}"
    if k == "u8_from_utf8_lossy":
        return f"u8s({cons.it_var})={esc_str(roc_from_utf8_lossy(xs))}"
    if k == "iter_fold_str":
        acc = case.cap_prefix
        for x in xs:
            acc = acc + "|" + fmt_val(ty, x)
        return f"fld({cons.it_var})={esc_str(acc)}"
    if k == "iter_first":
        res = f"Ok({fmt_val(ty, xs[0])})" if xs else "Empty"
        return f"fst({cons.it_var})={res}"
    if k == "iter_next_peek":
        if not xs:
            return f"nxt({cons.it_var})=Done|[]"
        return f"nxt({cons.it_var})=One({fmt_val(ty, xs[0])})|{_fmt_list(ty, xs[1:])}"
    if k == "iter_sum":
        return f"sum({cons.it_var})={sum(xs)}"
    if k == "iter_product":
        if not xs:
            return f"prd({cons.it_var})=Empty"
        prod = 1
        for x in xs:
            prod *= (x % 5) + 1
        return f"prd({cons.it_var})=Ok({prod})"
    if k == "iter_min":
        res = f"Ok({min(xs)})" if xs else "Empty"
        return f"min({cons.it_var})={res}"
    if k == "iter_max":
        res = f"Ok({max(xs)})" if xs else "Empty"
        return f"max({cons.it_var})={res}"
    if k == "for_find_first":
        pred_kind = cons.args[0]
        found = None
        for x in xs:
            if _apply_iter_pred(pred_kind, ty, x, case.cap_str, case.cap_list, case.cap_prefix):
                found = x
                break
        res = f"Ok({fmt_val(ty, found)})" if found is not None else "NF"
        return f"fnd({cons.it_var})={res}"
    if k == "for_fold_until":
        limit = cons.args[0]
        acc = []
        for x in xs:
            if len(acc) >= limit:
                break
            acc.append(x)
        return f"fdu({cons.it_var})={_fmt_list(ty, acc)}"
    if k == "for_any":
        pred_kind = cons.args[0]
        res = any(_apply_iter_pred(pred_kind, ty, x, case.cap_str, case.cap_list, case.cap_prefix) for x in xs)
        return f"any({cons.it_var})={fmt_bool(res)}"
    if k == "for_all":
        pred_kind = cons.args[0]
        res = all(_apply_iter_pred(pred_kind, ty, x, case.cap_str, case.cap_list, case.cap_prefix) for x in xs)
        return f"all({cons.it_var})={fmt_bool(res)}"
    if k == "for_count":
        return f"cnt({cons.it_var})={len(xs)}"

    raise ValueError(f"unknown IterConsumer kind: {k}")


def eval_iter_case(case: IterCase, idx: int) -> str:
    src_map = {s.name: s for s in case.sources}
    env: dict[str, IterVal] = {}
    for st in case.steps:
        env[st.out_var] = eval_iter_step(env, src_map, case, st)

    parts = [f"i{idx}"]
    for cons in case.consumers:
        parts.append(eval_iter_consumer(env, case, cons))

    # Post-pipeline integrity check on captures and backing sources.
    parts.append(f"cap={esc_str(case.cap_str)}|{_fmt_list('U64', case.cap_list)}")
    for src in case.sources:
        if src.kind == "list":
            parts.append(f"{src.name}={_fmt_list(src.elem_ty, src.value)}")
        elif src.kind == "str":
            parts.append(f"{src.name}={esc_str(src.value)}")
        elif src.kind == "dict":
            parts.append(f"{src.name}={_fmt_dict_sorted('U64', 'Str', src.value)}")
        elif src.kind == "set":
            parts.append(f"{src.name}={_fmt_set_sorted(src.elem_ty, src.value)}")
    return " ".join(parts)


# --------------------------------------------------------------------------------------------- Program evaluation

def expected_lines(prog: Prog) -> list[str]:
    statics = {ss.name: ss.value for ss in prog.static_strs}
    out: list[str] = []
    for i, c in enumerate(prog.str_cases):
        out.append(eval_str_case(c, i, statics))
    for i, c in enumerate(prog.iter_cases):
        out.append(eval_iter_case(c, i))
    return out
