"""Pure Python reference semantics and evaluator for the builtins-contract model.

Covers two independent contracts:
  1. List / Str value semantics, aliasing / `result_unique` safety, and capacity lower bounds.
  2. Dec exact fixed-point rational arithmetic at 18 decimal places (scaled by 10^18).

No hardcoded paths and no external dependencies (Python 3.10+ stdlib only).
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import math
import re
from typing import Any

# --------------------------------------------------------------------------------------------- Dec constants

DEC_PLACES = 18
DEC_SCALE = 10 ** DEC_PLACES
DEC_MIN = -(1 << 127)
DEC_MAX = (1 << 127) - 1


class DecCrash(Exception):
    """Raised when a non-saturated Dec operation overflows or divides by zero."""


# --------------------------------------------------------------------------------------------- Dec reference ops

def _check_dec_range(attos: int) -> int:
    if attos < DEC_MIN or attos > DEC_MAX:
        raise DecCrash(f"Dec overflow: {attos}")
    return attos


def dec_clamp(attos: int) -> int:
    if attos < DEC_MIN:
        return DEC_MIN
    if attos > DEC_MAX:
        return DEC_MAX
    return attos


def dec_plus(a: int, b: int) -> int:
    return _check_dec_range(a + b)


def dec_plus_try(a: int, b: int) -> int | None:
    r = a + b
    return r if DEC_MIN <= r <= DEC_MAX else None


def dec_plus_saturated(a: int, b: int) -> int:
    return dec_clamp(a + b)


def dec_minus(a: int, b: int) -> int:
    return _check_dec_range(a - b)


def dec_minus_try(a: int, b: int) -> int | None:
    r = a - b
    return r if DEC_MIN <= r <= DEC_MAX else None


def dec_minus_saturated(a: int, b: int) -> int:
    return dec_clamp(a - b)


def dec_times_exact_attos(a: int, b: int) -> int:
    """Exact product rescaled to 10^18 attos, truncated toward zero (unbounded)."""
    neg = (a < 0) != (b < 0)
    mag = (abs(a) * abs(b)) // DEC_SCALE
    return -mag if neg else mag


def dec_times(a: int, b: int) -> int:
    return _check_dec_range(dec_times_exact_attos(a, b))


def dec_times_saturated(a: int, b: int) -> int:
    return dec_clamp(dec_times_exact_attos(a, b))


def dec_div_by(a: int, b: int) -> int:
    if b == 0:
        raise DecCrash("Dec division by zero")
    if a == 0:
        return 0
    neg = (a < 0) != (b < 0)
    mag = (abs(a) * DEC_SCALE) // abs(b)
    return _check_dec_range(-mag if neg else mag)


def dec_div_trunc_by(a: int, b: int) -> int:
    if b == 0:
        raise DecCrash("Dec division by zero")
    # Exact rational quotient truncated toward zero, scaled to attos.
    q = Fraction(a, b)
    whole = int(q)  # int(Fraction) truncates toward zero
    return _check_dec_range(whole * DEC_SCALE)


def dec_div_floor_by(a: int, b: int) -> int:
    """Exact rational specification: floor(a / b) as a whole-number Dec."""
    if b == 0:
        raise DecCrash("Dec division by zero")
    q = Fraction(a, b)
    whole = math.floor(q)
    return _check_dec_range(whole * DEC_SCALE)


def dec_div_floor_by_buggy_13689(a: int, b: int) -> int:
    """Current Roc implementation (issue #13689): floor(Dec.div_by(a, b))."""
    d = dec_div_by(a, b)
    return dec_floor(d)


def dec_rem_by(a: int, b: int) -> int:
    if b == 0:
        raise DecCrash("Dec remainder by zero")
    mag = abs(a) % abs(b)
    return -mag if a < 0 else mag


def dec_abs_diff(a: int, b: int) -> int:
    return _check_dec_range(abs(a - b))


def dec_negate(a: int) -> int:
    return _check_dec_range(-a)


def dec_abs(a: int) -> int:
    return _check_dec_range(abs(a))


def dec_trunc(a: int) -> int:
    mag = (abs(a) // DEC_SCALE) * DEC_SCALE
    return -mag if a < 0 else mag


def dec_floor(a: int) -> int:
    return _check_dec_range((a // DEC_SCALE) * DEC_SCALE)


def dec_floor_try(a: int) -> int | None:
    r = (a // DEC_SCALE) * DEC_SCALE
    return r if DEC_MIN <= r <= DEC_MAX else None


def dec_ceiling(a: int) -> int:
    return _check_dec_range(-((-a) // DEC_SCALE) * DEC_SCALE)


def dec_ceiling_try(a: int) -> int | None:
    r = -((-a) // DEC_SCALE) * DEC_SCALE
    return r if DEC_MIN <= r <= DEC_MAX else None


def dec_round(a: int) -> int:
    abs_a = abs(a)
    whole = abs_a // DEC_SCALE
    rem = abs_a % DEC_SCALE
    if rem >= DEC_SCALE // 2:
        whole += 1
    r = (-whole if a < 0 else whole) * DEC_SCALE
    return _check_dec_range(r)


def dec_round_try(a: int) -> int | None:
    abs_a = abs(a)
    whole = abs_a // DEC_SCALE
    rem = abs_a % DEC_SCALE
    if rem >= DEC_SCALE // 2:
        whole += 1
    r = (-whole if a < 0 else whole) * DEC_SCALE
    return r if DEC_MIN <= r <= DEC_MAX else None


def dec_to_str(a: int) -> str:
    """Matches RocDec.format_to_buf in src/builtins/dec.zig."""
    if a == 0:
        return "0.0"
    sign = "-" if a < 0 else ""
    whole, frac = divmod(abs(a), DEC_SCALE)
    if frac == 0:
        return f"{sign}{whole}.0"
    return f"{sign}{whole}.{frac:018d}".rstrip("0")


_DEC_RE = re.compile(
    r"^(?P<sign>[+-])?"
    r"(?:(?P<i1>[0-9](?:_?[0-9])*)(?:\.(?P<f1>[0-9](?:_?[0-9])*)?)?|\.(?P<f2>[0-9](?:_?[0-9])*))"
    r"(?:[eE](?P<esign>[+-])?(?P<exp>[0-9](?:_?[0-9])*))?$"
)


def dec_from_str(s: str) -> int | None:
    """Exact specification of Dec.from_str matching src/builtins/decimal_parse.zig.

    Grammar: sign? (D+ | D+ . D* | . D+) ([eE] sign? D+)? with single `_` strictly between digits.
    No hex, inf, nan, or whitespace. Accepted iff exact at 18 decimal places and in [DEC_MIN, DEC_MAX].
    """
    if not s or not s.isascii():
        return None
    m = _DEC_RE.match(s)
    if not m:
        return None
    neg = m.group("sign") == "-"
    int_digits = (m.group("i1") or "").replace("_", "")
    frac_digits = (m.group("f1") or m.group("f2") or "").replace("_", "")
    all_digits = int_digits + frac_digits
    if all(ch == "0" for ch in all_digits):
        return 0
    exp_str = m.group("exp")
    if exp_str is not None:
        exp_val = int(exp_str.replace("_", ""))
        if exp_val >= (1 << 64):
            return None
        if m.group("esign") == "-":
            exp_val = -exp_val
    else:
        exp_val = 0

    coeff = int(all_digits)
    scale = exp_val - len(frac_digits) + DEC_PLACES
    limit = (1 << 127) if neg else ((1 << 127) - 1)
    if scale >= 0:
        if scale > 38:
            return None
        mag = coeff * (10 ** scale)
        if mag > limit:
            return None
    else:
        drop = -scale
        # Exact only if all dropped digits are trailing zeros.
        stripped = all_digits.rstrip("0")
        trailing_zeros = len(all_digits) - len(stripped)
        if drop > trailing_zeros:
            return None
        kept = all_digits[: len(all_digits) - drop]
        mag = int(kept) if kept else 0
        if mag > limit:
            return None

    return -mag if neg else mag


# --------------------------------------------------------------------------------------------- Str & List reference ops

def is_roc_whitespace(ch: str) -> bool:
    """Exact match for isWhitespace in src/builtins/str.zig."""
    cp = ord(ch)
    if 0x0009 <= cp <= 0x000D or cp == 0x0020:
        return True
    if cp in (0x0085, 0x00A0, 0x1680, 0x200E, 0x200F, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000):
        return True
    if 0x2000 <= cp <= 0x200A:
        return True
    return False


def str_trim_start(s: str) -> str:
    i = 0
    n = len(s)
    while i < n and is_roc_whitespace(s[i]):
        i += 1
    return s[i:]


def str_trim_end(s: str) -> str:
    i = len(s)
    while i > 0 and is_roc_whitespace(s[i - 1]):
        i -= 1
    return s[:i]


def str_trim(s: str) -> str:
    return str_trim_end(str_trim_start(s))


def str_with_ascii_lowercased(s: str) -> str:
    return "".join(chr(ord(c) + 32) if "A" <= c <= "Z" else c for c in s)


def str_with_ascii_uppercased(s: str) -> str:
    return "".join(chr(ord(c) - 32) if "a" <= c <= "z" else c for c in s)


def str_drop_prefix(s: str, prefix: str) -> str:
    if prefix and s.startswith(prefix):
        return s[len(prefix):]
    return s


def str_drop_suffix(s: str, suffix: str) -> str:
    if suffix and s.endswith(suffix):
        return s[: len(s) - len(suffix)]
    return s


def str_replace_each(s: str, delim: str, repl: str) -> str:
    if not delim:
        return s
    return s.replace(delim, repl)


def str_replace_first(s: str, delim: str, repl: str) -> str:
    if not delim:
        return s
    return s.replace(delim, repl, 1)


def str_replace_last(s: str, delim: str, repl: str) -> str:
    if not delim:
        return s
    idx = s.rfind(delim)
    if idx < 0:
        return s
    return s[:idx] + repl + s[idx + len(delim):]


def list_sublist(xs: list, start: int, length: int) -> list:
    n = len(xs)
    if start >= n or length == 0:
        return []
    end = min(n, start + length)
    return list(xs[start:end])


def list_drop_at(xs: list, idx: int) -> list:
    if 0 <= idx < len(xs):
        return xs[:idx] + xs[idx + 1:]
    return list(xs)


def list_drop_swap(xs: list, idx: int) -> list:
    if 0 <= idx < len(xs):
        out = list(xs)
        out[idx], out[-1] = out[-1], out[idx]
        out.pop()
        return out
    return list(xs)


def list_append_range_within(xs: list, start: int, count: int) -> tuple[bool, list]:
    if count == 0:
        return True, list(xs)
    if start >= len(xs):
        return False, list(xs)
    out = list(xs)
    for k in range(count):
        out.append(out[start + k])
    return True, out


def list_copy_range_within(xs: list, dest: int, src: int, count: int) -> tuple[bool, list]:
    n = len(xs)
    if count == 0:
        return True, list(xs)
    if count > n or dest > n - count or src > n - count:
        return False, list(xs)
    out = list(xs)
    chunk = list(xs[src: src + count])
    out[dest: dest + count] = chunk
    return True, out


def list_append_sublist(xs: list, src: list, start: int, length: int) -> list:
    return list(xs) + list_sublist(src, start, length)


# --------------------------------------------------------------------------------------------- AST / IR data structures

@dataclass
class AliasStep:
    """One typed SSA binding step in an AliasCase.

    Produces binding `out_var` of `ty`, optionally recording a status string in `notes`
    (for Try results, replaced prev element, or capacity lower-bound checks).
    """
    out_var: str
    op: str
    args: tuple[Any, ...]


@dataclass
class AliasCase:
    """One container aliasing & value-semantics test case.

    ty is one of: "Str", "List(U64)", "List(Str)", "List(List(U64))".
    ownership is one of: "immortal", "unique", "shared", "pre_reserved", "self_aliased".
    """
    ty: str
    ownership: str
    init_val: Any
    immortal_name: str | None
    pre_reserve: int
    steps: list[AliasStep]
    probe_steps: list[AliasStep]
    watch_vars: list[str]  # variables inspected AFTER all probe mutations


@dataclass
class DecExpr:
    """Recursive typed expression node for the Dec arithmetic suite."""
    kind: str  # "lit", "unop", "binop", "try_binop", "try_unop", "cmp", "order", "pred", "from_str", "str_rt", "attos_rt"
    op: str
    args: tuple[Any, ...]
    ty: str = "Dec"  # "Dec", "Bool", "TryDec", "Order", "Str"
    runtime_offset: bool = True


@dataclass
class DecCase:
    """One Dec arithmetic / parsing / formatting test case."""
    expr: DecExpr


@dataclass
class Prog:
    """A full generated test program combining optional immortals, alias cases, and dec cases."""
    immortals: list[tuple[str, str, Any]] = field(default_factory=list)  # (name, ty, value)
    alias_cases: list[AliasCase] = field(default_factory=list)
    dec_cases: list[DecCase] = field(default_factory=list)


# --------------------------------------------------------------------------------------------- Canonical formatting

def escape_str(s: str) -> str:
    """Canonical unambiguous ASCII-safe representation for printed test output.

    Uses byte hex for non-printable/control/special chars so Roc and Python format identically.
    Wait: we keep Roc formatting trivial by avoiding control chars in output strings or escaping
    only backslash, newline, tab, quote in a small Roc helper, OR outputting hex-encoded UTF-8
    for Str? Even simpler: Roc prints `s` with a tiny deterministic `esc_str` helper that escapes
    `\\`, `\\n`, `\\r`, `\\t`, `|`, `[`, `]`, `,` — or we format strings with length + escaped text.
    """
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif ch == '"':
            out.append('\\"')
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def fmt_val(ty: str, val: Any) -> str:
    if ty == "U64":
        return str(val)
    if ty == "Str":
        return escape_str(val)
    if ty == "List(U64)":
        return "[" + ",".join(str(x) for x in val) + "]"
    if ty == "List(Str)":
        return "[" + ",".join(escape_str(x) for x in val) + "]"
    if ty == "List(List(U64))":
        return "[" + ",".join(fmt_val("List(U64)", x) for x in val) + "]"
    raise ValueError(f"unknown type: {ty}")


# --------------------------------------------------------------------------------------------- Alias evaluator

def _eval_pred(elem_ty: str, pred_kind: str, x: Any) -> bool:
    if pred_kind == "all_true":
        return True
    if pred_kind == "all_false":
        return False
    if elem_ty == "U64":
        if pred_kind == "even":
            return (x % 2) == 0
        if pred_kind == "gt5":
            return x > 5
    elif elem_ty == "Str":
        if pred_kind == "nonempty":
            return len(x.encode("utf-8")) > 0
        if pred_kind == "long":
            return len(x.encode("utf-8")) > 4
    elif elem_ty == "List(U64)":
        if pred_kind == "nonempty":
            return len(x) > 0
        if pred_kind == "len_gt1":
            return len(x) > 1
    raise ValueError(f"unknown predicate {pred_kind} for {elem_ty}")


def _eval_transform(elem_ty: str, fn_kind: str, x: Any) -> Any:
    if elem_ty == "U64":
        if fn_kind == "inc":
            return x + 1
        if fn_kind == "double":
            return x * 2
        if fn_kind == "add7":
            return x + 7
    elif elem_ty == "Str":
        if fn_kind == "bang":
            return x + "!"
        if fn_kind == "upper":
            return str_with_ascii_uppercased(x)
        if fn_kind == "trim":
            return str_trim(x)
    elif elem_ty == "List(U64)":
        if fn_kind == "append9":
            return list(x) + [9]
        if fn_kind == "rev":
            return list(reversed(x))
        if fn_kind == "drop1":
            return list(x[1:])
    raise ValueError(f"unknown transform {fn_kind} for {elem_ty}")


def _elem_ty(ty: str) -> str:
    if ty == "List(U64)":
        return "U64"
    if ty == "List(Str)":
        return "Str"
    if ty == "List(List(U64))":
        return "List(U64)"
    raise ValueError(f"not a list type: {ty}")


def _deep_copy_val(ty: str, val: Any) -> Any:
    if ty in ("U64", "Str"):
        return val
    if ty in ("List(U64)", "List(Str)"):
        return list(val)
    if ty == "List(List(U64))":
        return [list(inner) for inner in val]
    raise ValueError(ty)


def _eval_alias_step(ty: str, env: dict[str, Any], step: AliasStep, notes: list[str]) -> Any:
    op = step.op
    a = step.args
    if ty == "Str":
        if op == "str_concat":
            s1 = env[a[0]]
            s2 = env[a[1][1]] if isinstance(a[1], tuple) and a[1][0] == "var" else a[1]
            return s1 + s2
        if op == "str_trim":
            return str_trim(env[a[0]])
        if op == "str_trim_start":
            return str_trim_start(env[a[0]])
        if op == "str_trim_end":
            return str_trim_end(env[a[0]])
        if op == "str_drop_prefix":
            return str_drop_prefix(env[a[0]], a[1])
        if op == "str_drop_suffix":
            return str_drop_suffix(env[a[0]], a[1])
        if op == "str_with_prefix":
            return a[1] + env[a[0]]
        if op == "str_repeat":
            return env[a[0]] * a[1]
        if op == "str_lower":
            return str_with_ascii_lowercased(env[a[0]])
        if op == "str_upper":
            return str_with_ascii_uppercased(env[a[0]])
        if op == "str_reserve":
            return env[a[0]]
        if op == "str_release_excess":
            return env[a[0]]
        if op == "str_replace_each":
            return str_replace_each(env[a[0]], a[1], a[2])
        if op == "str_replace_first":
            return str_replace_first(env[a[0]], a[1], a[2])
        if op == "str_replace_last":
            return str_replace_last(env[a[0]], a[1], a[2])
        if op == "str_with_cap_concat":
            return env[a[0]] + a[1]
        raise ValueError(f"unknown Str op: {op}")

    # List operations
    ety = _elem_ty(ty)
    xs = env[a[0]]
    if op == "list_set":
        idx, elem = a[1], a[2]
        if 0 <= idx < len(xs):
            out = _deep_copy_val(ty, xs)
            out[idx] = _deep_copy_val(ety, elem)
            notes.append("ok")
            return out
        notes.append("oob")
        return _deep_copy_val(ty, xs)
    if op == "list_replace":
        idx, elem = a[1], a[2]
        if 0 <= idx < len(xs):
            out = _deep_copy_val(ty, xs)
            prev = out[idx]
            out[idx] = _deep_copy_val(ety, elem)
            notes.append("ok:" + fmt_val(ety, prev))
            return out
        notes.append("oob")
        return _deep_copy_val(ty, xs)
    if op == "list_swap":
        i, j = a[1], a[2]
        if 0 <= i < len(xs) and 0 <= j < len(xs):
            out = _deep_copy_val(ty, xs)
            out[i], out[j] = out[j], out[i]
            notes.append("ok")
            return out
        notes.append("oob")
        return _deep_copy_val(ty, xs)
    if op == "list_append":
        out = _deep_copy_val(ty, xs)
        out.append(_deep_copy_val(ety, a[1]))
        return out
    if op == "list_prepend":
        out = [_deep_copy_val(ety, a[1])] + _deep_copy_val(ty, xs)
        return out
    if op == "list_concat":
        rhs_spec = a[1]
        rhs = env[rhs_spec[1]] if isinstance(rhs_spec, tuple) and rhs_spec[0] == "var" else rhs_spec
        return _deep_copy_val(ty, xs) + _deep_copy_val(ty, rhs)
    if op == "list_drop_first":
        return _deep_copy_val(ty, xs[a[1]:])
    if op == "list_drop_last":
        n = a[1]
        return [] if n >= len(xs) else _deep_copy_val(ty, xs[: len(xs) - n])
    if op == "list_drop_at":
        return _deep_copy_val(ty, list_drop_at(xs, a[1]))
    if op == "list_drop_swap":
        return _deep_copy_val(ty, list_drop_swap(xs, a[1]))
    if op == "list_sublist":
        return _deep_copy_val(ty, list_sublist(xs, a[1], a[2]))
    if op == "list_take_first":
        return _deep_copy_val(ty, xs[: a[1]])
    if op == "list_take_last":
        n = a[1]
        return _deep_copy_val(ty, xs if n >= len(xs) else xs[len(xs) - n:])
    if op == "list_rev":
        return _deep_copy_val(ty, list(reversed(xs)))
    if op == "list_insert":
        idx, elem = a[1], a[2]
        if 0 <= idx <= len(xs):
            out = _deep_copy_val(ty, xs)
            out.insert(idx, _deep_copy_val(ety, elem))
            notes.append("ok")
            return out
        notes.append("oob")
        return _deep_copy_val(ty, xs)
    if op == "list_update":
        idx, fn_kind = a[1], a[2]
        if 0 <= idx < len(xs):
            out = _deep_copy_val(ty, xs)
            out[idx] = _eval_transform(ety, fn_kind, out[idx])
            notes.append("ok")
            return out
        notes.append("oob")
        return _deep_copy_val(ty, xs)
    if op == "list_keep_if":
        pred_kind = a[1]
        return [_deep_copy_val(ety, x) for x in xs if _eval_pred(ety, pred_kind, x)]
    if op == "list_drop_if":
        pred_kind = a[1]
        return [_deep_copy_val(ety, x) for x in xs if not _eval_pred(ety, pred_kind, x)]
    if op == "list_map":
        fn_kind = a[1]
        return [_eval_transform(ety, fn_kind, _deep_copy_val(ety, x)) for x in xs]
    if op == "list_reserve":
        # Check capacity contract: cap >= len(xs) + extra
        notes.append("cap_ok")
        return _deep_copy_val(ty, xs)
    if op == "list_release_excess":
        notes.append("cap_ok")
        return _deep_copy_val(ty, xs)
    if op == "list_clear":
        return []
    if op == "list_append_sublist":
        rhs_spec, start, ln = a[1], a[2], a[3]
        rhs = env[rhs_spec[1]] if isinstance(rhs_spec, tuple) and rhs_spec[0] == "var" else rhs_spec
        return _deep_copy_val(ty, list_append_sublist(xs, rhs, start, ln))
    if op == "list_append_range_within":
        ok, out = list_append_range_within(xs, a[1], a[2])
        notes.append("ok" if ok else "oob")
        return _deep_copy_val(ty, out)
    if op == "list_copy_range_within":
        ok, out = list_copy_range_within(xs, a[1], a[2], a[3])
        notes.append("ok" if ok else "oob")
        return _deep_copy_val(ty, out)
    if op == "list_sort":
        assert ty == "List(U64)"
        return sorted(xs)
    raise ValueError(f"unknown List op: {op}")


def eval_alias_case(case: AliasCase) -> str:
    """Evaluate an AliasCase under pure value semantics and return its expected output fields."""
    env: dict[str, Any] = {}
    base = _deep_copy_val(case.ty, case.init_val)
    env["v0"] = base
    notes: list[str] = []
    if case.ownership == "pre_reserved" and case.ty.startswith("List("):
        notes.append("cap_ok")
    for step in case.steps:
        env[step.out_var] = _eval_alias_step(case.ty, env, step, notes)
    for step in case.probe_steps:
        env[step.out_var] = _eval_alias_step(case.ty, env, step, notes)

    watched = [f"{w}={fmt_val(case.ty, env[w])}" for w in case.watch_vars]
    if case.immortal_name is not None:
        watched.append(f"imm={fmt_val(case.ty, case.init_val)}")
    note_str = ",".join(notes) if notes else "-"
    return f"notes={note_str} " + " ".join(watched)


# --------------------------------------------------------------------------------------------- Dec evaluator

def eval_dec_expr(expr: DecExpr, *, buggy_13689: bool = False) -> Any:
    """Evaluate a DecExpr under exact rational fixed-point semantics (or with #13689)."""
    k = expr.kind
    op = expr.op
    a = expr.args

    if k == "lit":
        return a[0]

    if k == "from_str":
        return dec_from_str(a[0])

    if k == "str_rt":
        v = eval_dec_expr(a[0], buggy_13689=buggy_13689)
        return dec_from_str(dec_to_str(v))

    if k == "attos_rt":
        v = eval_dec_expr(a[0], buggy_13689=buggy_13689)
        return v

    if k == "unop":
        v = eval_dec_expr(a[0], buggy_13689=buggy_13689)
        if op == "negate":
            return dec_negate(v)
        if op == "abs":
            return dec_abs(v)
        if op == "trunc":
            return dec_trunc(v)
        if op == "floor":
            return dec_floor(v)
        if op == "ceiling":
            return dec_ceiling(v)
        if op == "round":
            return dec_round(v)
        raise ValueError(f"unknown unop: {op}")

    if k == "try_unop":
        v = eval_dec_expr(a[0], buggy_13689=buggy_13689)
        if op == "floor_try":
            return dec_floor_try(v)
        if op == "ceiling_try":
            return dec_ceiling_try(v)
        if op == "round_try":
            return dec_round_try(v)
        raise ValueError(f"unknown try_unop: {op}")

    if k == "binop":
        x = eval_dec_expr(a[0], buggy_13689=buggy_13689)
        y = eval_dec_expr(a[1], buggy_13689=buggy_13689)
        if op == "plus":
            return dec_plus(x, y)
        if op == "minus":
            return dec_minus(x, y)
        if op == "times":
            return dec_times(x, y)
        if op == "div_by":
            return dec_div_by(x, y)
        if op == "div_trunc_by":
            # Ensure Roc's intermediate div_by doesn't crash on extreme quotients.
            dec_div_by(x, y)
            return dec_div_trunc_by(x, y)
        if op == "div_floor_by":
            dec_div_by(x, y)
            if buggy_13689:
                return dec_div_floor_by_buggy_13689(x, y)
            return dec_div_floor_by(x, y)
        if op == "rem_by":
            return dec_rem_by(x, y)
        if op == "abs_diff":
            return dec_abs_diff(x, y)
        if op == "min":
            return x if x <= y else y
        if op == "max":
            return x if x >= y else y
        if op == "plus_saturated":
            return dec_plus_saturated(x, y)
        if op == "minus_saturated":
            return dec_minus_saturated(x, y)
        if op == "times_saturated":
            return dec_times_saturated(x, y)
        raise ValueError(f"unknown binop: {op}")

    if k == "try_binop":
        x = eval_dec_expr(a[0], buggy_13689=buggy_13689)
        y = eval_dec_expr(a[1], buggy_13689=buggy_13689)
        if op == "plus_try":
            return dec_plus_try(x, y)
        if op == "minus_try":
            return dec_minus_try(x, y)
        raise ValueError(f"unknown try_binop: {op}")

    if k == "cmp":
        x = eval_dec_expr(a[0], buggy_13689=buggy_13689)
        y = eval_dec_expr(a[1], buggy_13689=buggy_13689)
        if op == "eq":
            return x == y
        if op == "neq":
            return x != y
        if op == "lt":
            return x < y
        if op == "lte":
            return x <= y
        if op == "gt":
            return x > y
        if op == "gte":
            return x >= y
        raise ValueError(f"unknown cmp: {op}")

    if k == "order":
        x = eval_dec_expr(a[0], buggy_13689=buggy_13689)
        y = eval_dec_expr(a[1], buggy_13689=buggy_13689)
        return "Before" if x < y else ("After" if x > y else "Same")

    if k == "pred":
        x = eval_dec_expr(a[0], buggy_13689=buggy_13689)
        if op == "is_zero":
            return x == 0
        if op == "is_negative":
            return x < 0
        if op == "is_positive":
            return x > 0
        raise ValueError(f"unknown pred: {op}")

    raise ValueError(f"unknown DecExpr kind: {k}")


def fmt_dec_result(ty: str, val: Any) -> str:
    if ty == "Dec":
        return f"{dec_to_str(val)}/{val}"
    if ty == "Bool":
        return "True" if val else "False"
    if ty == "Order":
        return str(val)
    if ty == "TryDec":
        if val is None:
            return "Err"
        return f"Ok({dec_to_str(val)}/{val})"
    raise ValueError(f"unknown DecCase result type: {ty}")


def eval_dec_case(case: DecCase, *, buggy_13689: bool = False) -> str:
    val = eval_dec_expr(case.expr, buggy_13689=buggy_13689)
    return fmt_dec_result(case.expr.ty, val)


def expected_lines(prog: Prog, *, buggy_13689: bool = False) -> list[str]:
    """Return every expected output line for `prog`."""
    lines: list[str] = []
    for i, c in enumerate(prog.alias_cases):
        lines.append(f"a{i} {eval_alias_case(c)}")
    for i, c in enumerate(prog.dec_cases):
        lines.append(f"d{i} {eval_dec_case(c, buggy_13689=buggy_13689)}")
    return lines
