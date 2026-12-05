"""Exact pure-Python reference evaluator and typed AST for the `box-reuse` model.

Covers all payload shapes, box-update wrapper forms (direct, overwrite,
join-routed, aliased-boxed `#13516`, polymorphic `Box(a)`), unique vs shared
(`rc >= 2`) box usage, recursive `Box`ed `Node` trees, and erased-callable
repack reuse (both positive reuse and negative non-reusable shapes).

Zero external dependencies, zero JSON.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import struct
from typing import Any


# ---------------------------------------------------------------------------
# Type identifiers (payload types that can be stored inside `Box(T)`)
# ---------------------------------------------------------------------------

T_U64 = "U64"
T_I128 = "I128"
T_DEC = "Dec"
T_F64 = "F64"
T_U8X16 = "U8x16"
T_STR = "Str"
T_ZST = "Zst"
T_NON_RC_REC = "PairNR"    # { a : U64, b : U8 }
T_NON_RC_TAG = "TagNR"     # [A(U64), B(U8)]
T_LIST_STR = "ListStr"     # List(Str)
T_RC_REC = "RecRC"         # { s : Str, xs : List(U64) }
T_RC_TAG = "TagRC"         # [A(Str), B(List(U64))]
T_BOX_STR = "BoxStr"       # Box(Str) -> boxed becomes Box(Box(Str))
T_BOX_U64 = "BoxU64"       # Box(U64) -> boxed becomes Box(Box(U64))
T_NODE = "Node"            # Node := [Leaf(Str), Cons(Str, Box(Node))]

ALL_PAYLOAD_TYPES: tuple[str, ...] = (
    T_U64,
    T_I128,
    T_DEC,
    T_F64,
    T_U8X16,
    T_STR,
    T_ZST,
    T_NON_RC_REC,
    T_NON_RC_TAG,
    T_LIST_STR,
    T_RC_REC,
    T_RC_TAG,
    T_BOX_STR,
    T_BOX_U64,
    T_NODE,
)

# Payload types eligible for `box_reuse` (mirrors `payloadNeedsOwnedUnbox == false`)
REUSE_ELIGIBLE_PAYLOADS: tuple[str, ...] = (
    T_U64,
    T_I128,
    T_DEC,
    T_F64,
    T_U8X16,
    T_STR,
    T_ZST,
    T_NON_RC_REC,
    T_NON_RC_TAG,
    T_BOX_STR,
    T_BOX_U64,
)

# Payload types whose `payloadNeedsOwnedUnbox == true` (must NOT be rewritten to box_prepare_update)
OWNED_UNBOX_PAYLOADS: tuple[str, ...] = (
    T_LIST_STR,
    T_RC_REC,
    T_RC_TAG,
    T_NODE,
)

# Capture payload shapes for erased-callable pack reuse tests
CAP_U64 = "CapU64"
CAP_STR = "CapStr"
CAP_LIST_U64 = "CapListU64"
CAP_BOX_STR = "CapBoxStr"

ALL_CAP_TYPES: tuple[str, ...] = (CAP_U64, CAP_STR, CAP_LIST_U64, CAP_BOX_STR)

DEC_SCALE = 10**18
MASK64 = (1 << 64) - 1
MASK128 = (1 << 128) - 1
MASK8 = 0xFF


# ---------------------------------------------------------------------------
# Exact arithmetic & formatting matching Roc builtins
# ---------------------------------------------------------------------------

def f64_from_bits(bits: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", bits & MASK64))[0]


def f64_to_bits(val: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", val))[0]


def f64_add_bits(a_bits: int, b_bits: int) -> int:
    return f64_to_bits(f64_from_bits(a_bits) + f64_from_bits(b_bits))


def f64_mul_bits(a_bits: int, b_bits: int) -> int:
    return f64_to_bits(f64_from_bits(a_bits) * f64_from_bits(b_bits))


def u8x16_plus_wrap(a: int, b: int) -> int:
    out = 0
    for i in range(16):
        la = (a >> (8 * i)) & 0xFF
        lb = (b >> (8 * i)) & 0xFF
        out |= ((la + lb) & 0xFF) << (8 * i)
    return out


def u8x16_splat(byte_val: int) -> int:
    b = byte_val & 0xFF
    out = 0
    for i in range(16):
        out |= b << (8 * i)
    return out


def fmt_dec(scaled: int) -> str:
    """Exact mirror of `src/builtins/dec.zig:RocDec.format_to_buf`."""
    if scaled == 0:
        return "0.0"
    neg = scaled < 0
    mag = -scaled if neg else scaled
    whole, frac = divmod(mag, DEC_SCALE)
    if frac == 0:
        frac_str = "0"
    else:
        frac_str = f"{frac:018d}".rstrip("0")
    return f"{'-' if neg else ''}{whole}.{frac_str}"


def str_drop_prefix(s: str, prefix: str) -> str:
    if s.startswith(prefix):
        return s[len(prefix):]
    return s


# ---------------------------------------------------------------------------
# Typed AST nodes (immutable value semantics)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PayloadLit:
    """Typed literal payload constructor (value depends on `ty`)."""
    ty: str
    # Value encoding by `ty`:
    #   U64: int (0..2^64-1)
    #   I128: int
    #   Dec: int (scaled by 10**18)
    #   F64: int (IEEE-754 u64 bits)
    #   U8x16: int (128-bit lane-packed bits)
    #   Str: str | tuple["slice", str, str]  (for seamless slice via drop_prefix!)
    #   Zst: None
    #   PairNR: tuple[int, int]  (a: U64, b: U8)
    #   TagNR: tuple[str, int]   ("A", u64) | ("B", u8)
    #   ListStr: tuple[str, ...]
    #   RecRC: tuple[str, tuple[int, ...]]
    #   TagRC: tuple[str, Any]   ("A", str) | ("B", tuple[int, ...])
    #   BoxStr: str | tuple["slice", str, str]
    #   BoxU64: int
    #   Node: tuple[str, ...]    non-empty list of strings from outer Cons to inner Leaf
    val: Any


@dataclass(frozen=True)
class PayloadTransform:
    """Typed pure transformation `x : ty -> ty` used inside box wrappers and poly_map."""
    ty: str
    op: str
    # Supported ops per type:
    #   U64:      "add" (k: int), "mul_add" (m, k), "branch" (thresh, a, b)
    #   I128:     "add" (k: int), "neg_add" (k: int)
    #   Dec:      "add" (k_scaled: int), "neg_add" (k_scaled: int)
    #   F64:      "add" (k_bits: int), "mul_add" (m_bits, k_bits)
    #   U8x16:    "plus_splat" (b: int), "xor_const" (bits128: int)
    #   Str:      "concat" (suf: str), "prepend_slice" (pfx: str, suf: str), "const" (s: str)
    #   Zst:      "id" ()
    #   PairNR:   "bump" (da: int, db: int)
    #   TagNR:    "flip" (da: int, db: int)
    #   ListStr:  "append" (s: str), "concat_head" (suf: str)
    #   RecRC:    "bump" (suf: str, x: int)
    #   TagRC:    "flip" (suf: str, x: int)
    #   BoxStr:   "rebox_concat" (suf: str), "rebox_const" (s: str), "rebox_slice" (pfx: str, suf: str)
    #   BoxU64:   "rebox_add" (k: int), "rebox_const" (k: int)
    #   Node:     "map_suffix" (suf: str), "push_cons" (head: str)
    params: tuple[Any, ...] = ()


@dataclass(frozen=True)
class BoxWrapperDef:
    """A top-level box-update wrapper function `name : Box(ty) -> Box(ty)`."""
    name: str
    ty: str
    kind: str  # "direct_inline" | "direct_call" | "overwrite" | "join_var" | "join_if" | "join_alias"
    in_helper: bool
    transform: PayloadTransform
    alt_transform: PayloadTransform | None = None   # for join_if
    fresh_lit: PayloadLit | None = None             # for overwrite / join_var init


@dataclass(frozen=True)
class ErasedRepackDef:
    """Top-level erased-callable repack test function.

    Kinds:
      - "step_repack": recursive `Step := [Done(Str), Next(Box(U64 -> Step))]`
        constructing two same-shape `Box(U64 -> Step)` closures, discarding the
        first, returning the second (positive reuse in both Boxy and LSS!).
      - "direct_repack": constructs two same-shape `Box(U64 -> Str)` closures
        capturing `cap_ty`, discards first, returns second.
      - "neg_call_both": constructs two same-shape `Box(U64 -> Str)` closures,
        calls BOTH and concatenates outputs (must NOT reuse first!).
      - "neg_capture_first": constructs `f1`, then `f2` capturing `f1` and
        calling `f1` (must NOT reuse `f1`!).
      - "neg_diff_layout": constructs `f1` capturing `U64`, discards it, then
        constructs `f2` capturing `RecRC` (different size/align; must NOT reuse!).
    """
    name: str
    kind: str
    cap_ty: str  # CAP_U64 | CAP_STR | CAP_LIST_U64 | CAP_BOX_STR
    in_helper: bool
    tag_a: str
    tag_b: str


@dataclass(frozen=True)
class MakeBoxStep:
    out_var: str
    lit: PayloadLit
    mix_seed: bool = True  # mix runtime `seed` (always 0) to prevent constant folding


@dataclass(frozen=True)
class ApplyWrapperStep:
    out_var: str
    wrapper_name: str
    in_var: str
    keep_in_alive: bool  # True -> shared rc>=2 (in_var also observed after update!)


@dataclass(frozen=True)
class ApplyPolyMapStep:
    out_var: str
    ty: str
    in_var: str
    transform: PayloadTransform
    keep_in_alive: bool


@dataclass(frozen=True)
class BoxLoopStep:
    out_var: str
    snap_var: str | None  # optional mid-loop shared snapshot
    ty: str
    wrapper_name: str
    init_lit: PayloadLit
    iters: int
    snap_at: int = 1


@dataclass(frozen=True)
class NodeLoopStep:
    out_var: str
    snap_var: str | None
    init_lit: PayloadLit  # ty == T_NODE
    suffix: str
    iters: int
    snap_at: int = 1


@dataclass(frozen=True)
class RunErasedRepackStep:
    out_var: str
    helper_name: str
    cap1: Any
    cap2: Any
    depth: int  # used by step_repack (1..3) and arg passed to closure


Step = (
    MakeBoxStep
    | ApplyWrapperStep
    | ApplyPolyMapStep
    | BoxLoopStep
    | NodeLoopStep
    | RunErasedRepackStep
)


@dataclass
class Program:
    seed: int
    wrappers: list[BoxWrapperDef] = field(default_factory=list)
    erased_helpers: list[ErasedRepackDef] = field(default_factory=list)
    steps: list[Step] = field(default_factory=list)
    include_known_alias: bool = False
    return_slice: bool = False  # return a seamless slice of joined output


# ---------------------------------------------------------------------------
# Reference runtime value evaluation (exact immutable functional semantics)
# ---------------------------------------------------------------------------

def eval_str_spec(spec: Any) -> str:
    if isinstance(spec, tuple) and len(spec) == 3 and spec[0] == "slice":
        _, pfx, body = spec
        return str_drop_prefix(pfx + body, pfx)
    return str(spec)


def eval_lit(lit: PayloadLit, seed_val: int = 0) -> Any:
    ty = lit.ty
    v = lit.val
    if ty == T_U64:
        return (int(v) + seed_val) & MASK64
    if ty == T_I128:
        return int(v) + seed_val
    if ty == T_DEC:
        return int(v)
    if ty == T_F64:
        return int(v) & MASK64
    if ty == T_U8X16:
        return int(v) & MASK128
    if ty == T_STR:
        return eval_str_spec(v)
    if ty == T_ZST:
        return None
    if ty == T_NON_RC_REC:
        a, b = v
        return ((int(a) + seed_val) & MASK64, int(b) & MASK8)
    if ty == T_NON_RC_TAG:
        tag, x = v
        if tag == "A":
            return ("A", (int(x) + seed_val) & MASK64)
        return ("B", int(x) & MASK8)
    if ty == T_LIST_STR:
        return tuple(eval_str_spec(s) for s in v)
    if ty == T_RC_REC:
        s, xs = v
        return (eval_str_spec(s), tuple((int(x) + seed_val) & MASK64 for x in xs))
    if ty == T_RC_TAG:
        tag, x = v
        if tag == "A":
            return ("A", eval_str_spec(x))
        return ("B", tuple((int(e) + seed_val) & MASK64 for e in x))
    if ty == T_BOX_STR:
        return eval_str_spec(v)
    if ty == T_BOX_U64:
        return (int(v) + seed_val) & MASK64
    if ty == T_NODE:
        # Encoded as nested tuple: ("Leaf", s) or ("Cons", s, tail_node)
        items = list(v)
        node: Any = ("Leaf", eval_str_spec(items[-1]))
        for s in reversed(items[:-1]):
            node = ("Cons", eval_str_spec(s), node)
        return node
    raise ValueError(f"unknown payload type {ty!r}")


def _map_node_suffix(node: Any, suf: str) -> Any:
    if node[0] == "Leaf":
        return ("Leaf", node[1] + suf)
    return ("Cons", node[1] + suf, _map_node_suffix(node[2], suf))


def eval_transform(tr: PayloadTransform, x: Any) -> Any:
    ty = tr.ty
    op = tr.op
    p = tr.params
    if ty == T_U64:
        if op == "add":
            return (x + p[0]) & MASK64
        if op == "mul_add":
            return (x * p[0] + p[1]) & MASK64
        if op == "branch":
            thresh, a, b = p
            return ((x + a) if x > thresh else (x * 2 + b)) & MASK64
    elif ty == T_I128:
        if op == "add":
            return x + p[0]
        if op == "neg_add":
            return (-x) + p[0]
    elif ty == T_DEC:
        if op == "add":
            return x + p[0]
        if op == "neg_add":
            return (-x) + p[0]
    elif ty == T_F64:
        if op == "add":
            return f64_add_bits(x, p[0])
        if op == "mul_add":
            return f64_add_bits(f64_mul_bits(x, p[0]), p[1])
    elif ty == T_U8X16:
        if op == "plus_splat":
            return u8x16_plus_wrap(x, u8x16_splat(p[0]))
        if op == "xor_const":
            return (x ^ p[0]) & MASK128
    elif ty == T_STR:
        if op == "concat":
            return x + p[0]
        if op == "prepend_slice":
            pfx, suf = p
            return str_drop_prefix(pfx + x + suf, pfx)
        if op == "const":
            return p[0]
    elif ty == T_ZST:
        return None
    elif ty == T_NON_RC_REC:
        if op == "bump":
            a, b = x
            return ((a + p[0]) & MASK64, (b + p[1]) & MASK8)
    elif ty == T_NON_RC_TAG:
        if op == "flip":
            tag, val = x
            if tag == "A":
                return ("B", ((val & MASK8) + p[1]) & MASK8)
            return ("A", (val + p[0]) & MASK64)
    elif ty == T_LIST_STR:
        if op == "append":
            return x + (p[0],)
        if op == "concat_head":
            if not x:
                return (p[0],)
            return (x[0] + p[0],) + x[1:]
    elif ty == T_RC_REC:
        if op == "bump":
            s, xs = x
            return (s + p[0], xs + (p[1],))
    elif ty == T_RC_TAG:
        if op == "flip":
            tag, val = x
            if tag == "A":
                return ("B", (len(val.encode("utf-8")), p[1]))
            return ("A", f"len={len(val)}:{p[0]}")
    elif ty == T_BOX_STR:
        if op == "rebox_concat":
            return x + p[0]
        if op == "rebox_const":
            return p[0]
        if op == "rebox_slice":
            pfx, suf = p
            return str_drop_prefix(pfx + x + suf, pfx)
    elif ty == T_BOX_U64:
        if op == "rebox_add":
            return (x + p[0]) & MASK64
        if op == "rebox_const":
            return p[0] & MASK64
    elif ty == T_NODE:
        if op == "map_suffix":
            return _map_node_suffix(x, p[0])
        if op == "push_cons":
            return ("Cons", p[0], x)
    raise ValueError(f"unsupported transform ({ty}, {op}, {p})")


def eval_join_alias(ty: str, x: Any) -> Any:
    """Pure semantic value of `use_both(Box.unbox(b), b)` where both args see `x`."""
    if ty == T_U64:
        return (x + x + 7) & MASK64
    if ty == T_I128:
        return x + x + 7
    if ty == T_STR:
        return f"{x}|{x}"
    if ty == T_BOX_STR:
        return f"{x}+{x}"
    if ty == T_BOX_U64:
        return (x + x + 3) & MASK64
    if ty == T_NON_RC_REC:
        a, b = x
        return ((a + a + 1) & MASK64, (b + b + 1) & MASK8)
    raise ValueError(f"unsupported join_alias type {ty}")


def eval_wrapper(w: BoxWrapperDef, x: Any, seed_val: int = 0) -> Any:
    if w.kind in ("direct_inline", "direct_call", "join_var"):
        return eval_transform(w.transform, x)
    if w.kind == "overwrite":
        assert w.fresh_lit is not None
        return eval_lit(w.fresh_lit, seed_val)
    if w.kind == "join_if":
        assert w.alt_transform is not None
        # Condition on payload value (deterministic!)
        cond = _payload_branch_cond(w.ty, x)
        return eval_transform(w.transform if cond else w.alt_transform, x)
    if w.kind == "join_alias":
        return eval_join_alias(w.ty, x)
    raise ValueError(f"unknown wrapper kind {w.kind!r}")


def _payload_branch_cond(ty: str, x: Any) -> bool:
    if ty == T_U64:
        return (x & 1) == 0
    if ty == T_I128:
        return x >= 0
    if ty == T_DEC:
        return x >= 0
    if ty == T_F64:
        return (x & 1) == 0
    if ty == T_U8X16:
        return (x & 1) == 0
    if ty == T_STR:
        return len(x.encode("utf-8")) > 4
    if ty == T_ZST:
        return True
    if ty == T_NON_RC_REC:
        return (x[0] & 1) == 0
    if ty == T_NON_RC_TAG:
        return x[0] == "A"
    if ty == T_LIST_STR:
        return len(x) > 1
    if ty == T_RC_REC:
        return len(x[1]) > 1
    if ty == T_RC_TAG:
        return x[0] == "A"
    if ty == T_BOX_STR:
        return len(x.encode("utf-8")) > 4
    if ty == T_BOX_U64:
        return (x & 1) == 0
    if ty == T_NODE:
        return x[0] == "Cons"
    return True


def _cap_to_str(cap_ty: str, cap: Any, x: int) -> str:
    if cap_ty == CAP_U64:
        return str((int(cap) + x) & MASK64)
    if cap_ty == CAP_STR:
        return f"{cap}#{x}"
    if cap_ty == CAP_LIST_U64:
        total = sum(int(e) for e in cap) + x
        return f"L{len(cap)}:{total}"
    if cap_ty == CAP_BOX_STR:
        return f"B({cap})#{x}"
    raise ValueError(f"unknown cap_ty {cap_ty}")


def eval_erased_repack(h: ErasedRepackDef, cap1: Any, cap2: Any, depth: int) -> str:
    if h.kind == "step_repack":
        # After `depth` recursive steps (each keeping cap2 and decrementing k),
        # base case k == 0 returns `Done("${tag_b}:${cap_to_str(cap2, acc)}")`
        # where `acc` starts at depth and steps down by 1 -> final x == depth.
        # Exact mirror of gen.py:
        #   repack(cap1, cap2) returns f2 = |k| if k == 0 Done(tag_b + ":" + cap(cap2, 0))
        #                                       else Next(repack(cap2, bump(cap2)))
        cur = cap2
        k = depth
        while k > 0:
            cur = _bump_cap(h.cap_ty, cur)
            k -= 1
        return f"{h.tag_b}:{_cap_to_str(h.cap_ty, cur, 0)}"
    if h.kind == "direct_repack":
        return f"{h.tag_b}:{_cap_to_str(h.cap_ty, cap2, depth)}"
    if h.kind == "neg_call_both":
        s1 = f"{h.tag_a}:{_cap_to_str(h.cap_ty, cap1, depth)}"
        s2 = f"{h.tag_b}:{_cap_to_str(h.cap_ty, cap2, depth + 1)}"
        return f"{s1}+{s2}"
    if h.kind == "neg_capture_first":
        s1 = f"{h.tag_a}:{_cap_to_str(h.cap_ty, cap1, depth + 1)}"
        s2 = f"{h.tag_b}:{_cap_to_str(h.cap_ty, cap2, depth)}"
        return f"{s2}<-{s1}"
    if h.kind == "neg_diff_layout":
        # cap1 is U64, cap2 is (str, tuple[int, ...])
        s, xs = cap2
        total = sum(int(e) for e in xs) + depth
        return f"{h.tag_b}:{s}:{len(xs)}:{total}"
    raise ValueError(f"unknown erased repack kind {h.kind!r}")


def _bump_cap(cap_ty: str, cap: Any) -> Any:
    if cap_ty == CAP_U64:
        return (int(cap) + 1) & MASK64
    if cap_ty == CAP_STR:
        return str(cap) + "!"
    if cap_ty == CAP_LIST_U64:
        return tuple(cap) + (len(cap),)
    if cap_ty == CAP_BOX_STR:
        return str(cap) + "!"
    raise ValueError(f"unknown cap_ty {cap_ty}")


def fmt_payload(ty: str, x: Any) -> str:
    """Canonical string rendering matching `emit_format_payload` in `gen.py`."""
    if ty == T_U64:
        return str(x)
    if ty == T_I128:
        return str(x)
    if ty == T_DEC:
        return fmt_dec(x)
    if ty == T_F64:
        return str(x)  # formatted via U64.to_str(F64.to_bits(x))
    if ty == T_U8X16:
        return str(x)  # formatted via U128.to_str(U8x16.to_u128_bits(x))
    if ty == T_STR:
        return f"S({len(x.encode('utf-8'))}):{x}"
    if ty == T_ZST:
        return "{}"
    if ty == T_NON_RC_REC:
        return f"PNR({x[0]},{x[1]})"
    if ty == T_NON_RC_TAG:
        return f"TNR.{x[0]}({x[1]})"
    if ty == T_LIST_STR:
        return f"LS({len(x)}):[" + ",".join(x) + "]"
    if ty == T_RC_REC:
        s, xs = x
        return f"RRC({s}|" + ",".join(str(e) for e in xs) + ")"
    if ty == T_RC_TAG:
        if x[0] == "A":
            return f"TRC.A({x[1]})"
        return "TRC.B([" + ",".join(str(e) for e in x[1]) + "])"
    if ty == T_BOX_STR:
        return f"BS({len(x.encode('utf-8'))}):{x}"
    if ty == T_BOX_U64:
        return f"BU({x})"
    if ty == T_NODE:
        return _fmt_node(x)
    raise ValueError(f"unknown payload type {ty!r}")


def _fmt_node(node: Any) -> str:
    if node[0] == "Leaf":
        return f"Leaf({node[1]})"
    return f"Cons({node[1]},{_fmt_node(node[2])})"


def eval_program(prog: Program, seed_val: int = 0) -> str:
    """Execute `prog` under exact pure functional semantics and return expected output `Str`."""
    wrappers = {w.name: w for w in prog.wrappers}
    erased = {h.name: h for h in prog.erased_helpers}
    env: dict[str, tuple[str, Any]] = {}  # var_name -> (ty, value)
    obs_order: list[str] = []

    def record(var: str, ty: str, val: Any, observe: bool = True) -> None:
        env[var] = (ty, val)
        if observe and var not in obs_order:
            obs_order.append(var)

    for st in prog.steps:
        if isinstance(st, MakeBoxStep):
            val = eval_lit(st.lit, seed_val if st.mix_seed else 0)
            record(st.out_var, st.lit.ty, val, observe=False)
        elif isinstance(st, ApplyWrapperStep):
            w = wrappers[st.wrapper_name]
            in_ty, in_val = env[st.in_var]
            assert in_ty == w.ty
            out_val = eval_wrapper(w, in_val, seed_val)
            if st.keep_in_alive and st.in_var not in obs_order:
                obs_order.append(st.in_var)
            record(st.out_var, w.ty, out_val, observe=True)
        elif isinstance(st, ApplyPolyMapStep):
            in_ty, in_val = env[st.in_var]
            assert in_ty == st.ty
            out_val = eval_transform(st.transform, in_val)
            if st.keep_in_alive and st.in_var not in obs_order:
                obs_order.append(st.in_var)
            record(st.out_var, st.ty, out_val, observe=True)
        elif isinstance(st, BoxLoopStep):
            w = wrappers[st.wrapper_name]
            cur = eval_lit(st.init_lit, seed_val)
            snap = cur
            for i in range(st.iters):
                cur = eval_wrapper(w, cur, seed_val)
                if st.snap_var is not None and i == st.snap_at:
                    snap = cur
            if st.snap_var is not None:
                record(st.snap_var, st.ty, snap, observe=True)
            record(st.out_var, st.ty, cur, observe=True)
        elif isinstance(st, NodeLoopStep):
            cur = eval_lit(st.init_lit, seed_val)
            snap = cur
            for i in range(st.iters):
                cur = _map_node_suffix(cur, st.suffix)
                if st.snap_var is not None and i == st.snap_at:
                    snap = cur
            if st.snap_var is not None:
                record(st.snap_var, T_NODE, snap, observe=True)
            record(st.out_var, T_NODE, cur, observe=True)
        elif isinstance(st, RunErasedRepackStep):
            h = erased[st.helper_name]
            out_s = eval_erased_repack(h, st.cap1, st.cap2, st.depth)
            record(st.out_var, "__RAW_STR__", out_s, observe=True)
        else:
            raise TypeError(f"unknown step {st!r}")

    lines: list[str] = []
    for var in obs_order:
        ty, val = env[var]
        if ty == "__RAW_STR__":
            lines.append(f"{var}={val}")
        else:
            lines.append(f"{var}={fmt_payload(ty, val)}")
    joined = "\n".join(lines)
    if prog.return_slice:
        return str_drop_prefix("BRHDR:" + joined, "BRHDR:")
    return joined
