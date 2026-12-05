"""Compositional typed random Roc program generator for wasm-dev-diff.

Generates 2-module Roc programs (`Helper.roc` + `app.roc`) by randomly composing
small typed constructs from a rich type and expression AST — no handwritten
scenario catalog. The exact same `Helper.roc` and `compute : U64 -> Str` logic
is emitted for both the wasm32 test platform and headerless native execution.

Constructs composed:
- 32-bit layout & alignment stress: padded records (`PadRec`, `PadRecStr`),
  per-seed wide records (`WideRec`, 12–20 mixed-alignment fields), nested
  recursive nominal tag unions (`Helper.Chain`, `Helper.Tree`), boxed ZSTs
  (`Box({})`), and 128-bit `U128` / `I128` / `Dec` operations.
- Cross-module calls, mutual tail recursion, and self-tail recursion (#13356).
- `List` & `Str` ops including seamless slices, `drop_last`, `append`, `concat`,
  `split_on`, list rest patterns `[a, .. as mid, b]`, and string patterns with
  delimiters & `if` guards (#13426, #13020).
- `Dict` ops (both `Dict(Str, U64)` and `Dict(Helper.Item, Str)` using derived
  `is_eq`/`to_hash`), observed canonically/order-independently so wasm32 and
  native hash seeds never cause false positives.
- Higher-order & polymorphic Boxy closures capturing refcounted values.
- Derived `is_eq` / `to_hash` / structural `Str.inspect` and custom `to_inspect`.
- `for`, `while`, and `var $...` loops updating both scalar and refcounted state.
"""
from __future__ import annotations

import copy
import random
from dataclasses import dataclass, field
from typing import Any


# ---------------------------------------------------------------------------
# Type identifiers
# ---------------------------------------------------------------------------

U8 = "U8"
U64 = "U64"
I64 = "I64"
U128 = "U128"
I128 = "I128"
DEC = "Dec"
BOOL = "Bool"
STR = "Str"
BZST = "BZst"
PAD = "PadRec"
PADS = "PadRecStr"
WIDE = "WideRec"
ITEM = "Item"
NOTE = "Note"
CHAIN = "Chain"
TREE = "Tree"
LU64 = "LU64"
LSTR = "LStr"
LLU8 = "LLU8"
DSTR = "DStr"
DITEM = "DItem"
FNI = "FnI"
FNS = "FnS"

# Type variables inside polymorphic definitions
TV_A = "TV_A"
TV_FA = "TV_FA"  # (a -> a)

WIDE_FIELD_POOL = [U8, U64, I64, U128, I128, DEC, BOOL, STR, BZST]

# Types that have structural/derived `==` and deterministic `Str.inspect`
# (excludes Dict because Dict iteration order depends on hash seed, and Fns).
INSPECTABLE_TYPES = [
    U8, U64, I64, U128, I128, DEC, BOOL, STR,
    PAD, PADS, WIDE, ITEM, NOTE, CHAIN, TREE,
    LU64, LSTR, LLU8,
]

EQ_TYPES = INSPECTABLE_TYPES + [DSTR, DITEM]

POLY_TYPES = [
    U64, I64, U128, I128, DEC, STR, BZST,
    PAD, PADS, WIDE, ITEM, NOTE, CHAIN, TREE,
    LU64, LSTR,
]

OUTPUT_TYPES = [
    U8, U64, I64, U128, I128, DEC, BOOL, STR, BZST,
    PAD, PADS, WIDE, ITEM, NOTE, CHAIN, TREE,
    LU64, LSTR, LLU8, DSTR, DITEM,
]

# String pools: short (SSO on wasm32 <= 11 bytes), heap (> 11 bytes), and
# delimiter-bearing strings for string pattern matching & split_on.
SHORT_STRS = ["", "a", "xy", "ok", "k0", "k1", "a:b", "p-q", "u/v"]
HEAP_STRS = [
    "alpha:beta:gamma_012345",
    "prefix-middle-suffix_9876",
    "dir/sub/file_wasm32_test",
    "long_heap_payload_refcount_a",
    "long_heap_payload_refcount_b",
    "seg1:seg2:seg3:seg4_extra",
    "hdr-body-tail-0123456789",
]
DELIMS = [":", "-", "/"]


def roc_str_lit(s: str) -> str:
    out = ['"']
    for ch in s:
        c = ord(ch)
        if ch in '"\\$' or c < 0x20 or c >= 0x7F:
            out.append(f"\\u({c:x})")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def roc_type_name(ty: str, in_helper: bool) -> str:
    pfx = "" if in_helper else "Helper."
    if ty == U8:
        return "U8"
    if ty == U64:
        return "U64"
    if ty == I64:
        return "I64"
    if ty == U128:
        return "U128"
    if ty == I128:
        return "I128"
    if ty == DEC:
        return "Dec"
    if ty == BOOL:
        return "Bool"
    if ty == STR:
        return "Str"
    if ty == BZST:
        return "Box({})"
    if ty == PAD:
        return f"{pfx}PadRec"
    if ty == PADS:
        return f"{pfx}PadRecStr"
    if ty == WIDE:
        return f"{pfx}WideRec"
    if ty == ITEM:
        return f"{pfx}Item"
    if ty == NOTE:
        return f"{pfx}Note"
    if ty == CHAIN:
        return f"{pfx}Chain"
    if ty == TREE:
        return f"{pfx}Tree"
    if ty == LU64:
        return "List(U64)"
    if ty == LSTR:
        return "List(Str)"
    if ty == LLU8:
        return "List(List(U8))"
    if ty == DSTR:
        return "Dict(Str, U64)"
    if ty == DITEM:
        return f"Dict({pfx}Item, Str)"
    if ty == FNI:
        return "(I64 -> I64)"
    if ty == FNS:
        return "(Str -> Str)"
    if ty == TV_A:
        return "a"
    if ty == TV_FA:
        return "(a -> a)"
    raise ValueError(f"unknown type: {ty}")


# ---------------------------------------------------------------------------
# Program & Def AST
# ---------------------------------------------------------------------------

@dataclass
class FnDef:
    name: str
    module: str  # "Helper" or "app"
    kind: str    # "plain" | "self_tail" | "mutual" | "poly" | "mk_fn" | "loop"
    params: list[tuple[str, str]]  # [(param_name, ty)]
    ret: str
    body: Any = None
    group: list[str] = field(default_factory=list)


@dataclass
class Program:
    seed: int
    wide_fields: list[tuple[str, str]]  # [(fname, ty)], len 12..20
    helper_defs: list[FnDef]
    app_defs: list[FnDef]
    outputs: list[tuple[str, Any]]  # [(ty, expr)]
    return_slice: bool = False

    def all_defs(self) -> list[FnDef]:
        return self.helper_defs + self.app_defs

    def by_name(self) -> dict[str, FnDef]:
        return {d.name: d for d in self.all_defs()}


# ---------------------------------------------------------------------------
# AST walkers & helpers (shared with reducer)
# ---------------------------------------------------------------------------

def iter_expr_children(e: Any):
    """Yield (path_step, child_expr) for every direct expression child of e."""
    if not isinstance(e, tuple) or not e:
        return
    k = e[0]
    if k in ("lit", "var", "seed", "bzst_new", "dict_empty"):
        return
    if k in ("u8_from_u64", "u128_from_u64", "i128_from_u64", "dec_from_u64",
             "u64_to_i64_small",
             "not", "bzst_is_unit", "list_len", "list_rev", "str_len", "str_trim",
             "dict_len", "inspect", "pad_a", "pad_b", "pad_c", "pad_d", "pads_s",
             "wide_get", "item_score", "item_label", "chain_depth", "tree_sum"):
        yield (1, e[1])
        return
    if k in ("bin", "cmp", "eq", "str_concat", "str_drop_pfx", "str_drop_sfx",
             "str_split", "str_join", "list_append", "list_concat", "list_drop_last",
             "list_drop_first", "dict_remove", "dict_contains", "apply_fn",
             "pad_upd", "pads_upd", "wide_upd"):
        # layout: (tag, op_or_meta, a, b) or (tag, a, b)
        if k in ("bin", "cmp", "eq", "pad_upd", "pads_upd", "wide_upd"):
            yield (2, e[2])
            yield (3, e[3])
        else:
            yield (1, e[1])
            yield (2, e[2])
        return
    if k == "if":
        yield (1, e[1])
        yield (2, e[2])
        yield (3, e[3])
        return
    if k == "let":
        # ("let", vname, vty, rhs, body)
        yield (3, e[3])
        yield (4, e[4])
        return
    if k == "call":
        # ("call", fname, args_list)
        for idx, arg in enumerate(e[2]):
            yield ((2, idx), arg)
        return
    if k == "poly_call":
        # ("poly_call", fname, inst_ty, fn_expr, count_expr, val_expr)
        yield (3, e[3])
        yield (4, e[4])
        yield (5, e[5])
        return
    if k == "lam":
        # ("lam", pname, pty, body)
        yield (3, e[3])
        return
    if k == "list":
        # ("list", elem_ty, items)
        for idx, it in enumerate(e[2]):
            yield ((2, idx), it)
        return
    if k == "pad":
        # ("pad", a, b, c, d)
        for i in (1, 2, 3, 4):
            yield (i, e[i])
        return
    if k == "pads":
        # ("pads", a, b, c, d, s)
        for i in (1, 2, 3, 4, 5):
            yield (i, e[i])
        return
    if k == "wide":
        # ("wide", [exprs...])
        for idx, fe in enumerate(e[1]):
            yield ((1, idx), fe)
        return
    if k == "item":
        for i in (1, 2, 3):
            yield (i, e[i])
        return
    if k == "note_q":
        yield (1, e[1])
        return
    if k == "note_l":
        yield (1, e[1])
        yield (2, e[2])
        return
    if k == "chain_nil":
        return
    if k == "chain_cons":
        for i in (1, 2, 3):
            yield (i, e[i])
        return
    if k == "tree_leaf":
        yield (1, e[1])
        yield (2, e[2])
        return
    if k == "tree_branch":
        for i in (1, 2, 3):
            yield (i, e[i])
        return
    if k == "dict_insert":
        # ("dict_insert", dty, d, k, v)
        yield (2, e[2])
        yield (3, e[3])
        yield (4, e[4])
        return
    if k == "dict_get_or":
        # ("dict_get_or", dty, d, k, default)
        yield (2, e[2])
        yield (3, e[3])
        yield (4, e[4])
        return
    if k == "list_map_u64":
        # ("list_map_u64", xs, pname, body)
        yield (1, e[1])
        yield (3, e[3])
        return
    if k == "match_chain":
        # ("match_chain", scrut, nil_e, vname, sname, rname, cons_e)
        yield (1, e[1])
        yield (2, e[2])
        yield (6, e[6])
        return
    if k == "match_tree":
        # ("match_tree", scrut, bname, nname, leaf_e, sname, lname, rname, br_e)
        yield (1, e[1])
        yield (4, e[4])
        yield (8, e[8])
        return
    if k == "match_note":
        # ("match_note", scrut, bname, q_e, sname, kname, l_e)
        yield (1, e[1])
        yield (3, e[3])
        yield (6, e[6])
        return
    if k == "match_list_rest":
        # ("match_list_rest", list_ty, scrut, a, mid, b, both_e, hd, tl, head_e, empty_e)
        yield (2, e[2])
        yield (6, e[6])
        yield (9, e[9])
        yield (10, e[10])
        return
    if k == "match_str_pat":
        # ("match_str_pat", scrut, delim, lhs, rhs, guard_e, hit_e, other, miss_e)
        yield (1, e[1])
        yield (5, e[5])
        yield (6, e[6])
        yield (8, e[8])
        return
    if k == "for_loop":
        # ("for_loop", acc_ty, init_e, iter_ty, list_e, item_name, step_e)
        yield (2, e[2])
        yield (4, e[4])
        yield (6, e[6])
        return
    if k == "while_loop":
        # ("while_loop", acc_ty, init_e, limit_e, step_e)
        yield (2, e[2])
        yield (3, e[3])
        yield (4, e[4])
        return
    if k == "drop_last_alias":
        # ("drop_last_alias", inner_e, extra_u8_e, drop_k_e)
        yield (1, e[1])
        yield (2, e[2])
        yield (3, e[3])
        return


def walk_expr(e: Any):
    if not isinstance(e, tuple) or not e:
        return
    yield e
    for _, ch in iter_expr_children(e):
        yield from walk_expr(ch)


def used_vars(e: Any) -> set[str]:
    out: set[str] = set()
    for node in walk_expr(e):
        if node[0] == "var":
            out.add(node[1])
    return out


def called_fns(e: Any) -> set[str]:
    out: set[str] = set()
    for node in walk_expr(e):
        if node[0] in ("call", "poly_call"):
            out.add(node[1])
    return out


def is_runtime_expr(e: Any, outer_vars: set[str]) -> bool:
    """True when `e` depends on an opaque outer parameter or `seed`."""
    for node in walk_expr(e):
        if node[0] == "seed":
            return True
        if node[0] == "var" and node[1] in outer_vars:
            return True
    return False


# ---------------------------------------------------------------------------
# Compositional Random Generator
# ---------------------------------------------------------------------------

class Generator:
    def __init__(self, seed: int):
        self.seed = seed
        self.rng = random.Random(seed)
        self.counter = 0
        self.wide_fields: list[tuple[str, str]] = []
        self.helper_defs: list[FnDef] = []
        self.app_defs: list[FnDef] = []

    def fresh(self, prefix: str) -> str:
        self.counter += 1
        return f"{prefix}{self.counter}"

    def make_wide_fields(self) -> list[tuple[str, str]]:
        n = self.rng.randint(12, 20)
        # Ensure we always include at least one U8, U64, U128, Str, Box({})
        # for genuine 32-bit alignment padding + ARC + ZST stress.
        must = [U8, U64, U128, I128, DEC, STR, BZST]
        rest = [self.rng.choice(WIDE_FIELD_POOL) for _ in range(n - len(must))]
        tys = must + rest
        self.rng.shuffle(tys)
        return [(f"f{i}", ty) for i, ty in enumerate(tys)]

    # --- Safe runtime-dependent leaves -------------------------------------

    def lit(self, ty: str, ctx: dict[str, Any]) -> Any:
        r = self.rng
        has_seed = ctx.get("has_seed", False)

        if ty == U8:
            v = r.choice([0, 1, 2, 7, 13, 42, 127, 200, 255])
            if has_seed and r.random() < 0.35:
                return ("u8_from_u64", ("bin", "+", ("lit", U64, v), ("seed",)))
            return ("lit", U8, v)

        if ty == U64:
            v = r.choice([0, 1, 2, 3, 5, 7, 11, 19, 42, 100])
            if has_seed and r.random() < 0.55:
                return ("bin", "+", ("lit", U64, v), ("seed",))
            return ("lit", U64, v)

        if ty == I64:
            v = r.choice([-17, -5, -1, 0, 1, 3, 9, 23, 50])
            return ("lit", I64, v)

        if ty == U128:
            # Mix small values and values > 2^64 (128-bit high-limb stress!)
            if r.random() < 0.5:
                v = r.choice([
                    0, 1, 42, 999,
                    18_446_744_073_709_551_617,  # 2^64 + 1
                    340_282_366_920_938_463_463,
                ])
            else:
                v = r.randint(1, 500) * 1_000_000_000_000_000_000_000
            if has_seed and r.random() < 0.5:
                return ("bin", "+", ("lit", U128, v), ("u128_from_u64", ("seed",)))
            return ("lit", U128, v)

        if ty == I128:
            v = r.choice([
                -340_282_366_920_938_463_463,
                -18_446_744_073_709_551_619,
                -42, -1, 0, 1, 77,
                18_446_744_073_709_551_619,
                250_000_000_000_000_000_000_001,
            ])
            if has_seed and r.random() < 0.5:
                return ("bin", "+", ("lit", I128, v), ("i128_from_u64", ("seed",)))
            return ("lit", I128, v)

        if ty == DEC:
            v = r.choice(["-12.5", "-3.25", "-0.5", "0.0", "0.25", "1.5", "7.75", "19.125"])
            if has_seed and r.random() < 0.45:
                return ("bin", "+", ("lit", DEC, v), ("dec_from_u64", ("seed",)))
            return ("lit", DEC, v)

        if ty == BOOL:
            return ("lit", BOOL, r.random() < 0.5)

        if ty == STR:
            if r.random() < 0.55:
                s = r.choice(HEAP_STRS)
            else:
                s = r.choice(SHORT_STRS)
            # Runtime-allocated heap string via Str.concat with runtime conditional
            if has_seed and r.random() < 0.65 and len(s) >= 2:
                mid = len(s) // 2
                return (
                    "str_concat",
                    ("lit", STR, s[:mid]),
                    ("if", ("cmp", "==", ("seed",), ("lit", U64, 0)),
                     ("lit", STR, s[mid:]),
                     ("lit", STR, "!")),
                )
            return ("lit", STR, s)

        if ty == BZST:
            return ("bzst_new",)

        if ty == PAD:
            return ("pad", self.lit(U8, ctx), self.lit(U64, ctx), self.lit(U8, ctx), self.lit(U128, ctx))

        if ty == PADS:
            return ("pads", self.lit(U8, ctx), self.lit(U64, ctx), self.lit(U8, ctx),
                    self.lit(U128, ctx), self.lit(STR, ctx))

        if ty == WIDE:
            return ("wide", [self.lit(fty, ctx) for _, fty in self.wide_fields])

        if ty == ITEM:
            return ("item", self.lit(U8, ctx), self.lit(U64, ctx), self.lit(STR, ctx))

        if ty == NOTE:
            if r.random() < 0.45:
                return ("note_q", self.lit(U8, ctx))
            return ("note_l", self.lit(STR, ctx), self.lit(U64, ctx))

        if ty == CHAIN:
            return ("chain_nil",)

        if ty == TREE:
            return ("tree_leaf", self.lit(U8, ctx), self.lit(U128, ctx))

        if ty == LU64:
            return ("list", U64, [self.lit(U64, ctx) for _ in range(r.randint(0, 4))])

        if ty == LSTR:
            return ("list", STR, [self.lit(STR, ctx) for _ in range(r.randint(0, 3))])

        if ty == LLU8:
            inner_n = r.randint(1, 3)
            items = [
                ("list", U8, [self.lit(U8, ctx) for _ in range(r.randint(1, 3))])
                for _ in range(inner_n)
            ]
            return ("list", "List(U8)", items)

        if ty == DSTR:
            return ("dict_empty", DSTR)

        if ty == DITEM:
            return ("dict_empty", DITEM)

        if ty == FNI:
            p = self.fresh("p")
            k = r.choice([-3, -1, 1, 2, 5])
            return ("lam", p, I64, ("bin", "+", ("var", p), ("lit", I64, k)))

        if ty == FNS:
            p = self.fresh("p")
            sfx = r.choice(["_x", ":1", "-tag", "_wasm32_long_sfx"])
            return ("lam", p, STR, ("str_concat", ("var", p), ("lit", STR, sfx)))

        if ty == TV_A:
            avars = [v for v, t in ctx["env"] if t == TV_A]
            if avars:
                return ("var", r.choice(avars))
            raise RuntimeError("no TV_A variable in scope")

        if ty == TV_FA:
            favars = [v for v, t in ctx["env"] if t == TV_FA]
            if favars:
                return ("var", r.choice(favars))
            p = self.fresh("p")
            return ("lam", p, TV_A, ("var", p))

        raise ValueError(f"unsupported lit type: {ty}")

    def small_count(self, ctx: dict[str, Any], hi: int = 5) -> Any:
        k = self.rng.randint(1, hi)
        if ctx.get("has_seed", False) and self.rng.random() < 0.75:
            return ("bin", "+", ("lit", U64, k), ("seed",))
        return ("lit", U64, k)

    def callable_defs(self, ctx: dict[str, Any], ty: str) -> list[FnDef]:
        avail: list[FnDef] = ctx["defs"]
        return [d for d in avail if d.ret == ty and d.kind != "poly"]

    def poly_defs(self, ctx: dict[str, Any]) -> list[FnDef]:
        return [d for d in ctx["defs"] if d.kind == "poly"]

    # --- Compositional expression generator --------------------------------

    def expr(self, ty: str, ctx: dict[str, Any], depth: int) -> Any:
        r = self.rng
        env_matching = [v for v, t in ctx["env"] if t == ty]

        if depth <= 0:
            if env_matching and r.random() < 0.65:
                return ("var", r.choice(env_matching))
            return self.lit(ty, ctx)

        # Pick from applicable compositional constructors
        choices: list[str] = ["lit"]
        if env_matching:
            choices.extend(["var", "var"])
        if self.callable_defs(ctx, ty):
            choices.extend(["call", "call"])
        if ty in POLY_TYPES and self.poly_defs(ctx):
            choices.append("poly_call")
        if self.has_dynamic_source(ctx):
            choices.append("if")
        choices.append("let")

        # Pattern-matching expressions producing any concrete value type
        if depth >= 2 and ty not in (TV_A, TV_FA):
            if r.random() < 0.55 and self.has_dynamic_source(ctx):
                choices.extend([
                    "match_chain", "match_tree", "match_note",
                    "match_list_rest", "match_str_pat",
                ])

        # Type-specific compositional operations
        if ty == U8:
            choices.extend(["u8_wrap", "pad_proj"])
        elif ty == U64:
            choices.extend([
                "u64_arith", "list_len", "str_len", "dict_len",
                "pad_proj", "item_proj", "chain_depth", "for_loop", "while_loop",
            ])
        elif ty == I64:
            choices.extend(["i64_arith", "apply_fni", "for_loop"])
        elif ty == U128:
            choices.extend(["u128_arith", "pad_proj", "tree_sum"])
        elif ty == I128:
            choices.extend(["i128_arith"])
        elif ty == DEC:
            choices.extend(["dec_arith"])
        elif ty == BOOL:
            choices.extend(["cmp", "eq", "not", "bzst_check", "dict_contains"])
        elif ty == STR:
            choices.extend([
                "str_concat", "str_slice", "str_join", "apply_fns",
                "inspect", "pads_proj", "item_proj", "for_loop", "while_loop",
            ])
        elif ty == BZST:
            choices.extend(["bzst_new"])
        elif ty == PAD:
            choices.extend(["pad_mk", "pad_upd"])
        elif ty == PADS:
            choices.extend(["pads_mk", "pads_upd"])
        elif ty == WIDE:
            choices.extend(["wide_mk", "wide_upd"])
        elif ty == ITEM:
            choices.extend(["item_mk"])
        elif ty == NOTE:
            choices.extend(["note_mk"])
        elif ty == CHAIN:
            choices.extend(["chain_cons", "chain_cons"])
        elif ty == TREE:
            choices.extend(["tree_branch", "tree_branch"])
        elif ty == LU64:
            choices.extend([
                "list_lit", "list_append", "list_concat", "list_drop_last",
                "list_drop_first", "list_rev", "list_map_u64", "for_loop",
            ])
        elif ty == LSTR:
            choices.extend([
                "list_lit", "list_append", "list_concat", "list_drop_last",
                "str_split", "for_loop",
            ])
        elif ty == LLU8:
            choices.extend([
                "list_lit", "list_drop_last", "list_concat", "drop_last_alias",
            ])
        elif ty == DSTR:
            choices.extend(["dict_insert", "dict_insert", "dict_remove"])
        elif ty == DITEM:
            choices.extend(["dict_insert", "dict_insert", "dict_remove"])
        elif ty == FNI:
            choices.extend(["lam_cap"])
        elif ty == FNS:
            choices.extend(["lam_cap"])

        pick = r.choice(choices)
        d1 = depth - 1

        if pick == "lit":
            return self.lit(ty, ctx)
        if pick == "var":
            return ("var", r.choice(env_matching))
        if pick == "call":
            fn = r.choice(self.callable_defs(ctx, ty))
            args = []
            for pname, pty in fn.params:
                if pty == U64 and pname in ("n", "cnt", "steps"):
                    args.append(self.small_count(ctx, 5))
                else:
                    args.append(self.expr(pty, ctx, d1))
            return ("call", fn.name, args)
        if pick == "poly_call":
            pfn = r.choice(self.poly_defs(ctx))
            fexpr = self.poly_endomorphism(ty, ctx, d1)
            cnt = self.small_count(ctx, 4)
            val = self.expr(ty, ctx, d1)
            return ("poly_call", pfn.name, ty, fexpr, cnt, val)
        if pick == "if":
            cond = self.dynamic_bool(ctx, d1)
            t_e = self.expr(ty, ctx, d1)
            f_e = self.expr(ty, ctx, d1)
            return ("if", cond, t_e, f_e)
        if pick == "let":
            vty = r.choice([U8, U64, I64, U128, DEC, STR, BZST, PAD, PADS, ITEM, NOTE, CHAIN, LU64, LSTR, DSTR])
            vname = self.fresh("v")
            rhs = self.expr(vty, ctx, d1)
            sub_ctx = {**ctx, "env": ctx["env"] + [(vname, vty)]}
            body = self.expr(ty, sub_ctx, d1)
            return ("let", vname, vty, rhs, body)

        # Pattern matches (ensure scrutinee is runtime-dependent to avoid unconditional-condition warnings)
        if pick == "match_chain":
            scrut = self.runtime_scrutinee(CHAIN, ctx, d1)
            nil_e = self.expr(ty, ctx, d1)
            vn = self.fresh("cv")
            sn = self.fresh("cs")
            rn = self.fresh("cr")
            sub_ctx = {**ctx, "env": ctx["env"] + [(vn, U64), (sn, STR), (rn, CHAIN)]}
            cons_e = self.expr(ty, sub_ctx, d1)
            return ("match_chain", scrut, nil_e, vn, sn, rn, cons_e)

        if pick == "match_tree":
            scrut = self.runtime_scrutinee(TREE, ctx, d1)
            bn = self.fresh("tb")
            nn = self.fresh("tn")
            leaf_ctx = {**ctx, "env": ctx["env"] + [(bn, U8), (nn, U128)]}
            leaf_e = self.expr(ty, leaf_ctx, d1)
            sn = self.fresh("ts")
            ln = self.fresh("tl")
            rn = self.fresh("tr")
            br_ctx = {**ctx, "env": ctx["env"] + [(sn, STR), (ln, TREE), (rn, TREE)]}
            br_e = self.expr(ty, br_ctx, d1)
            return ("match_tree", scrut, bn, nn, leaf_e, sn, ln, rn, br_e)

        if pick == "match_note":
            scrut = self.runtime_scrutinee(NOTE, ctx, d1)
            bn = self.fresh("nb")
            q_ctx = {**ctx, "env": ctx["env"] + [(bn, U8)]}
            q_e = self.expr(ty, q_ctx, d1)
            sn = self.fresh("ns")
            kn = self.fresh("nk")
            l_ctx = {**ctx, "env": ctx["env"] + [(sn, STR), (kn, U64)]}
            l_e = self.expr(ty, l_ctx, d1)
            return ("match_note", scrut, bn, q_e, sn, kn, l_e)

        if pick == "match_list_rest":
            lty = r.choice([LU64, LSTR, LLU8])
            ety = {LU64: U64, LSTR: STR, LLU8: "List(U8)"}[lty]
            scrut = self.runtime_scrutinee(lty, ctx, d1)
            an, midn, bn = self.fresh("la"), self.fresh("lmid"), self.fresh("lb")
            env_both = list(ctx["env"]) + [(midn, lty)]
            if ety != "List(U8)":
                env_both.extend([(an, ety), (bn, ety)])
            both_e = self.expr(ty, {**ctx, "env": env_both}, d1)
            hdn, tln = self.fresh("lhd"), self.fresh("ltl")
            env_head = list(ctx["env"]) + [(tln, lty)]
            if ety != "List(U8)":
                env_head.append((hdn, ety))
            head_e = self.expr(ty, {**ctx, "env": env_head}, d1)
            empty_e = self.expr(ty, ctx, d1)
            return ("match_list_rest", lty, scrut, an, midn, bn, both_e, hdn, tln, head_e, empty_e)

        if pick == "match_str_pat":
            scrut = self.runtime_scrutinee(STR, ctx, d1)
            delim = r.choice(DELIMS)
            lhs = self.fresh("sl")
            rhs = self.fresh("sr")
            # Guard uses captured seamless slices (exercises #13426 guard + capture RC!)
            guard_e = ("cmp", ">", ("str_len", ("var", lhs)), ("lit", U64, 0))
            hit_ctx = {**ctx, "env": ctx["env"] + [(lhs, STR), (rhs, STR)]}
            hit_e = self.expr(ty, hit_ctx, d1)
            oth = self.fresh("so")
            miss_ctx = {**ctx, "env": ctx["env"] + [(oth, STR)]}
            miss_e = self.expr(ty, miss_ctx, d1)
            return ("match_str_pat", scrut, delim, lhs, rhs, guard_e, hit_e, oth, miss_e)

        # Scalar / 128-bit / Dec
        if pick == "u8_wrap":
            return ("u8_from_u64", self.expr(U64, ctx, d1))
        if pick == "u64_arith":
            op = r.choice(["+", "safe_sub_u64", "mod_small"])
            return ("bin", op, self.expr(U64, ctx, d1), self.expr(U64, ctx, d1))
        if pick == "i64_arith":
            op = r.choice(["+", "-"])
            return ("bin", op, self.expr(I64, ctx, d1), self.expr(I64, ctx, d1))
        if pick == "u128_arith":
            op = r.choice(["+", "safe_sub_u128", "div_small", "rem_small"])
            return ("bin", op, self.expr(U128, ctx, d1), self.expr(U128, ctx, d1))
        if pick == "i128_arith":
            op = r.choice(["+", "-", "div_small", "rem_small"])
            return ("bin", op, self.expr(I128, ctx, d1), self.expr(I128, ctx, d1))
        if pick == "dec_arith":
            op = r.choice(["+", "-", "dec_half"])
            return ("bin", op, self.expr(DEC, ctx, d1), self.expr(DEC, ctx, d1))

        # Projections
        if pick == "pad_proj":
            if ty == U8:
                op = r.choice(["pad_a", "pad_c"])
                return (op, self.expr(r.choice([PAD, PADS]), ctx, d1))
            if ty == U64:
                return ("pad_b", self.expr(r.choice([PAD, PADS]), ctx, d1))
            if ty == U128:
                return ("pad_d", self.expr(r.choice([PAD, PADS]), ctx, d1))
        if pick == "pads_proj":
            return ("pads_s", self.expr(PADS, ctx, d1))
        if pick == "item_proj":
            if ty == U64:
                return ("item_score", self.expr(ITEM, ctx, d1))
            return ("item_label", self.expr(ITEM, ctx, d1))
        if pick == "list_len":
            return ("list_len", self.expr(r.choice([LU64, LSTR, LLU8]), ctx, d1))
        if pick == "str_len":
            return ("str_len", self.expr(STR, ctx, d1))
        if pick == "dict_len":
            return ("dict_len", self.expr(r.choice([DSTR, DITEM]), ctx, d1))
        if pick == "chain_depth":
            return ("chain_depth", self.expr(CHAIN, ctx, d1))
        if pick == "tree_sum":
            return ("tree_sum", self.expr(TREE, ctx, d1))

        # Booleans
        if pick == "cmp":
            cty = r.choice([U8, U64, I64, U128, I128, DEC])
            op = r.choice(["==", "!=", "<", "<=", ">", ">="])
            return ("cmp", op, self.expr(cty, ctx, d1), self.expr(cty, ctx, d1))
        if pick == "eq":
            ety = r.choice(EQ_TYPES)
            op = r.choice(["==", "!="])
            return ("eq", op, self.expr(ety, ctx, d1), self.expr(ety, ctx, d1))
        if pick == "not":
            return ("not", self.expr(BOOL, ctx, d1))
        if pick == "bzst_check":
            return ("bzst_is_unit", self.expr(BZST, ctx, d1))
        if pick == "dict_contains":
            if r.random() < 0.5:
                return ("dict_contains", self.expr(DSTR, ctx, d1), self.expr(STR, ctx, d1))
            return ("dict_contains", self.expr(DITEM, ctx, d1), self.expr(ITEM, ctx, d1))

        # Strings
        if pick == "str_concat":
            return ("str_concat", self.expr(STR, ctx, d1), self.expr(STR, ctx, d1))
        if pick == "str_slice":
            sub_op = r.choice(["str_drop_pfx", "str_drop_sfx", "str_trim"])
            if sub_op == "str_trim":
                return ("str_trim", self.expr(STR, ctx, d1))
            pfx = r.choice(["alpha:", "prefix-", "dir/", "long_", "x"])
            return (sub_op, self.expr(STR, ctx, d1), ("lit", STR, pfx))
        if pick == "str_join":
            return ("str_join", self.expr(LSTR, ctx, d1), ("lit", STR, r.choice([",", "|", "-"])))
        if pick == "apply_fns":
            return ("apply_fn", self.expr(FNS, ctx, d1), self.expr(STR, ctx, d1))
        if pick == "apply_fni":
            return ("apply_fn", self.expr(FNI, ctx, d1), self.expr(I64, ctx, d1))
        if pick == "inspect":
            ity = r.choice([ITEM, NOTE, PAD, PADS, CHAIN, TREE, U128, I128, DEC])
            return ("inspect", self.expr(ity, ctx, d1))

        # Box({})
        if pick == "bzst_new":
            return ("bzst_new",)

        # Records
        if pick == "pad_mk":
            return ("pad", self.expr(U8, ctx, d1), self.expr(U64, ctx, d1),
                    self.expr(U8, ctx, d1), self.expr(U128, ctx, d1))
        if pick == "pad_upd":
            fld = r.choice([("a", U8), ("b", U64), ("c", U8), ("d", U128)])
            return ("pad_upd", fld[0], self.expr(PAD, ctx, d1), self.expr(fld[1], ctx, d1))
        if pick == "pads_mk":
            return ("pads", self.expr(U8, ctx, d1), self.expr(U64, ctx, d1),
                    self.expr(U8, ctx, d1), self.expr(U128, ctx, d1), self.expr(STR, ctx, d1))
        if pick == "pads_upd":
            fld = r.choice([("a", U8), ("b", U64), ("d", U128), ("s", STR)])
            return ("pads_upd", fld[0], self.expr(PADS, ctx, d1), self.expr(fld[1], ctx, d1))
        if pick == "wide_mk":
            return ("wide", [self.expr(fty, ctx, max(0, d1 - 1)) for _, fty in self.wide_fields])
        if pick == "wide_upd":
            fname, fty = r.choice(self.wide_fields)
            return ("wide_upd", fname, self.expr(WIDE, ctx, d1), self.expr(fty, ctx, d1))

        # Nominals & Recursive Tag Unions
        if pick == "item_mk":
            return ("item", self.expr(U8, ctx, d1), self.expr(U64, ctx, d1), self.expr(STR, ctx, d1))
        if pick == "note_mk":
            if r.random() < 0.4:
                return ("note_q", self.expr(U8, ctx, d1))
            return ("note_l", self.expr(STR, ctx, d1), self.expr(U64, ctx, d1))
        if pick == "chain_cons":
            return ("chain_cons", self.expr(U64, ctx, d1), self.expr(STR, ctx, d1), self.expr(CHAIN, ctx, d1))
        if pick == "tree_branch":
            return ("tree_branch", self.expr(STR, ctx, d1), self.expr(TREE, ctx, d1), self.expr(TREE, ctx, d1))

        # Lists
        if pick == "list_lit":
            if ty == LU64:
                return ("list", U64, [self.expr(U64, ctx, d1) for _ in range(r.randint(0, 4))])
            if ty == LSTR:
                return ("list", STR, [self.expr(STR, ctx, d1) for _ in range(r.randint(0, 3))])
            return self.lit(LLU8, ctx)
        if pick == "list_append":
            ety = U64 if ty == LU64 else STR
            return ("list_append", self.expr(ty, ctx, d1), self.expr(ety, ctx, d1))
        if pick == "list_concat":
            return ("list_concat", self.expr(ty, ctx, d1), self.expr(ty, ctx, d1))
        if pick == "list_drop_last":
            return ("list_drop_last", self.expr(ty, ctx, d1), self.small_count(ctx, 2))
        if pick == "list_drop_first":
            return ("list_drop_first", self.expr(ty, ctx, d1), self.small_count(ctx, 2))
        if pick == "list_rev":
            return ("list_rev", self.expr(ty, ctx, d1))
        if pick == "list_map_u64":
            p = self.fresh("m")
            sub_ctx = {**ctx, "env": ctx["env"] + [(p, U64)]}
            return ("list_map_u64", self.expr(LU64, ctx, d1), p, self.expr(U64, sub_ctx, max(0, d1 - 1)))
        if pick == "str_split":
            return ("str_split", self.expr(STR, ctx, d1), ("lit", STR, r.choice(DELIMS)))
        if pick == "drop_last_alias":
            inner_e = ("list", U8, [self.lit(U8, ctx) for _ in range(r.randint(1, 3))])
            return ("drop_last_alias", inner_e, self.lit(U8, ctx), self.small_count(ctx, 2))

        # Dicts
        if pick == "dict_insert":
            if ty == DSTR:
                return ("dict_insert", DSTR, self.expr(DSTR, ctx, d1), self.expr(STR, ctx, d1), self.expr(U64, ctx, d1))
            return ("dict_insert", DITEM, self.expr(DITEM, ctx, d1), self.expr(ITEM, ctx, d1), self.expr(STR, ctx, d1))
        if pick == "dict_remove":
            if ty == DSTR:
                return ("dict_remove", self.expr(DSTR, ctx, d1), self.expr(STR, ctx, d1))
            return ("dict_remove", self.expr(DITEM, ctx, d1), self.expr(ITEM, ctx, d1))

        # Closures capturing refcounted outer state
        if pick == "lam_cap":
            if ty == FNI:
                cap = self.fresh("cap")
                p = self.fresh("p")
                cap_e = self.expr(STR, ctx, max(0, d1 - 1))
                body = ("bin", "+", ("var", p),
                        ("u64_to_i64_small", ("str_len", ("var", cap))))
                return ("let", cap, STR, cap_e, ("lam", p, I64, body))
            cap = self.fresh("cap")
            p = self.fresh("p")
            cap_e = self.expr(STR, ctx, max(0, d1 - 1))
            body = ("str_concat", ("var", p), ("var", cap))
            return ("let", cap, STR, cap_e, ("lam", p, STR, body))

        # Loops (`for` / `while` with unique `var $accN`)
        if pick == "for_loop":
            it_ty = r.choice([LU64, LSTR])
            elem_ty = U64 if it_ty == LU64 else STR
            lst_e = self.expr(it_ty, ctx, d1)
            init_e = self.expr(ty, ctx, d1)
            acc_var = "$" + self.fresh("acc")
            iname = self.fresh("el")
            step_e = self.loop_step(ty, elem_ty, acc_var, iname)
            if it_ty == LU64:
                iter_mode = r.choice(["plain", "iter_map", "iter_rev"])
            else:
                iter_mode = r.choice(["plain", "iter_rev"])
            return ("for_loop", ty, init_e, it_ty, lst_e, iname, step_e, acc_var, iter_mode)

        if pick == "while_loop":
            init_e = self.expr(ty, ctx, d1)
            lim_e = self.small_count(ctx, 4)
            acc_var = "$" + self.fresh("acc")
            idx_var = "$" + self.fresh("idx")
            step_e = self.while_step(ty, acc_var, idx_var)
            return ("while_loop", ty, init_e, lim_e, step_e, acc_var, idx_var)

        return self.lit(ty, ctx)

    def loop_step(self, acc_ty: str, elem_ty: str, acc_var: str, iname: str) -> Any:
        if acc_ty == U64:
            if elem_ty == U64:
                return ("bin", "+", ("var", acc_var), ("var", iname))
            return ("bin", "+", ("var", acc_var), ("str_len", ("var", iname)))
        if acc_ty == I64:
            if elem_ty == U64:
                return ("bin", "+", ("var", acc_var), ("lit", I64, 3))
            return ("bin", "+", ("var", acc_var), ("lit", I64, -2))
        if acc_ty == STR:
            if elem_ty == STR:
                return ("str_concat", ("var", acc_var), ("str_concat", ("lit", STR, ":"), ("var", iname)))
            return ("str_concat", ("var", acc_var), ("lit", STR, "+"))
        if acc_ty == LU64:
            if elem_ty == U64:
                return ("list_append", ("var", acc_var), ("bin", "+", ("var", iname), ("lit", U64, 1)))
            return ("list_append", ("var", acc_var), ("str_len", ("var", iname)))
        if acc_ty == LSTR:
            if elem_ty == STR:
                return ("list_append", ("var", acc_var), ("var", iname))
            return ("list_append", ("var", acc_var), ("lit", STR, "it"))
        return ("var", acc_var)

    def while_step(self, acc_ty: str, acc_var: str, idx_var: str) -> Any:
        if acc_ty == U64:
            return ("bin", "+", ("var", acc_var), ("bin", "+", ("var", idx_var), ("lit", U64, 1)))
        if acc_ty == STR:
            return ("str_concat", ("var", acc_var), ("lit", STR, "-w"))
        return ("var", acc_var)

    def poly_endomorphism(self, ty: str, ctx: dict[str, Any], depth: int) -> Any:
        """Build a well-typed `(ty -> ty)` closure, often capturing refcounted state."""
        p = self.fresh("px")
        r = self.rng
        if ty == U64:
            return ("lam", p, U64, ("bin", "+", ("var", p), ("lit", U64, r.randint(1, 5))))
        if ty == I64:
            return ("lam", p, I64, ("bin", "+", ("var", p), ("lit", I64, r.choice([-3, 2, 7]))))
        if ty == U128:
            return ("lam", p, U128, ("bin", "+", ("var", p), ("lit", U128, 1_000_000_000_001)))
        if ty == I128:
            return ("lam", p, I128, ("bin", "-", ("var", p), ("lit", I128, 999_999_999_999)))
        if ty == DEC:
            return ("lam", p, DEC, ("bin", "+", ("var", p), ("lit", DEC, "0.25")))
        if ty == STR:
            sfx = r.choice([":p", "-q", "_poly_boxy_str"])
            return ("lam", p, STR, ("str_concat", ("var", p), ("lit", STR, sfx)))
        if ty == BZST:
            return ("lam", p, BZST,
                    ("let", "_u", BOOL, ("bzst_is_unit", ("var", p)), ("bzst_new",)))
        if ty == PAD:
            return ("lam", p, PAD, ("pad_upd", "b", ("var", p),
                    ("bin", "+", ("pad_b", ("var", p)), ("lit", U64, 1))))
        if ty == PADS:
            return ("lam", p, PADS, ("pads_upd", "s", ("var", p),
                    ("str_concat", ("pads_s", ("var", p)), ("lit", STR, "!"))))
        if ty == WIDE:
            fname, fty = self.wide_fields[0]
            return ("lam", p, WIDE, ("wide_upd", fname, ("var", p), self.lit(fty, ctx)))
        if ty == ITEM:
            return ("lam", p, ITEM,
                    ("item", ("lit", U8, 5), ("bin", "+", ("item_score", ("var", p)), ("lit", U64, 1)),
                     ("str_concat", ("item_label", ("var", p)), ("lit", STR, "+"))))
        if ty == NOTE:
            bn, sn, kn = self.fresh("b"), self.fresh("s"), self.fresh("k")
            return ("lam", p, NOTE,
                    ("match_note", ("var", p),
                     bn, ("note_l", ("lit", STR, "up"), ("lit", U64, 1)),
                     sn, kn, ("note_l", ("str_concat", ("var", sn), ("lit", STR, "!")),
                              ("bin", "+", ("var", kn), ("lit", U64, 1)))))
        if ty == CHAIN:
            return ("lam", p, CHAIN, ("chain_cons", ("lit", U64, 1), ("lit", STR, "c"), ("var", p)))
        if ty == TREE:
            return ("lam", p, TREE, ("tree_branch", ("lit", STR, "b"),
                    ("var", p), ("tree_leaf", ("lit", U8, 1), ("lit", U128, 2))))
        if ty == LU64:
            return ("lam", p, LU64, ("list_append", ("var", p), ("lit", U64, 9)))
        if ty == LSTR:
            return ("lam", p, LSTR, ("list_append", ("var", p), ("lit", STR, "el")))
        return ("lam", p, ty, ("var", p))

    # --- Top-level function generators -------------------------------------

    def make_poly_def(self, module: str) -> FnDef:
        name = self.fresh("h_poly_" if module == "Helper" else "a_poly_")
        # Self-tail recursive polymorphic iterator: (a -> a), U64, a -> a
        d = FnDef(
            name=name,
            module=module,
            kind="poly",
            params=[("f", TV_FA), ("n", U64), ("x", TV_A)],
            ret=TV_A,
            group=[name],
        )
        d.body = (
            "if",
            ("cmp", "==", ("var", "n"), ("lit", U64, 0)),
            ("var", "x"),
            ("call", name, [
                ("var", "f"),
                ("bin", "safe_sub", ("var", "n"), ("lit", U64, 1)),
                ("apply_fn", ("var", "f"), ("var", "x")),
            ]),
        )
        return d

    def make_mutual_tail_group(self, module: str, avail: list[FnDef]) -> list[FnDef]:
        pfx = "h_" if module == "Helper" else "a_"
        a_name = self.fresh(pfx + "even_")
        b_name = self.fresh(pfx + "odd_")
        acc_ty = self.rng.choice([U64, STR, PADS, CHAIN, U128, WIDE])
        extra_ty = self.rng.choice([STR, BZST, PAD, ITEM])
        params = [("n", U64), ("acc", acc_ty), ("tag", extra_ty)]
        da = FnDef(a_name, module, "mutual", list(params), acc_ty, group=[a_name, b_name])
        db = FnDef(b_name, module, "mutual", list(params), acc_ty, group=[a_name, b_name])

        ctx_a = {"defs": avail, "env": list(params), "params": list(params), "has_seed": False}
        ctx_b = {"defs": avail, "env": list(params), "params": list(params), "has_seed": False}

        step_a = self.tail_acc_step(acc_ty, "acc", "tag", extra_ty, 1)
        step_b = self.tail_acc_step(acc_ty, "acc", "tag", extra_ty, 2)

        da.body = (
            "if",
            ("cmp", "==", ("var", "n"), ("lit", U64, 0)),
            self.tail_base_expr(acc_ty, "acc", "tag", extra_ty, ctx_a),
            ("call", b_name, [
                ("bin", "safe_sub", ("var", "n"), ("lit", U64, 1)),
                step_a,
                ("var", "tag"),
            ]),
        )
        db.body = (
            "if",
            ("cmp", "==", ("var", "n"), ("lit", U64, 0)),
            self.tail_base_expr(acc_ty, "acc", "tag", extra_ty, ctx_b),
            ("call", a_name, [
                ("bin", "safe_sub", ("var", "n"), ("lit", U64, 1)),
                step_b,
                ("var", "tag"),
            ]),
        )
        return [da, db]

    def make_self_tail_def(self, module: str, avail: list[FnDef]) -> FnDef:
        pfx = "h_" if module == "Helper" else "a_"
        name = self.fresh(pfx + "tail_")
        acc_ty = self.rng.choice([STR, U64, PADS, CHAIN, LU64, DSTR, U128, DEC])
        params = [("n", U64), ("acc", acc_ty)]
        d = FnDef(name, module, "self_tail", params, acc_ty, group=[name])
        step = self.tail_acc_step(acc_ty, "acc", None, None, 3)
        d.body = (
            "if",
            ("cmp", "==", ("var", "n"), ("lit", U64, 0)),
            ("var", "acc"),
            ("call", name, [
                ("bin", "safe_sub", ("var", "n"), ("lit", U64, 1)),
                step,
            ]),
        )
        return d

    def tail_acc_step(self, acc_ty: str, acc: str, tag: str | None, tag_ty: str | None, k: int) -> Any:
        if acc_ty == U64:
            return ("bin", "+", ("var", acc), ("lit", U64, k))
        if acc_ty == U128:
            return ("bin", "+", ("var", acc), ("lit", U128, k * 1_000_000_000_000))
        if acc_ty == DEC:
            return ("bin", "+", ("var", acc), ("lit", DEC, "0.5" if k == 1 else "1.25"))
        if acc_ty == STR:
            tok = ":e" if k == 1 else ("-o" if k == 2 else "/t")
            return ("str_concat", ("var", acc), ("lit", STR, tok))
        if acc_ty == PADS:
            return ("pads_upd", "s",
                    ("pads_upd", "b", ("var", acc), ("bin", "+", ("pad_b", ("var", acc)), ("lit", U64, k))),
                    ("str_concat", ("pads_s", ("var", acc)), ("lit", STR, ":")))
        if acc_ty == WIDE:
            fname, fty = self.wide_fields[k % len(self.wide_fields)]
            return ("wide_upd", fname, ("var", acc), self.lit(fty, {"has_seed": False}))
        if acc_ty == CHAIN:
            return ("chain_cons", ("lit", U64, k), ("lit", STR, f"n{k}"), ("var", acc))
        if acc_ty == LU64:
            return ("list_append", ("var", acc), ("lit", U64, k))
        if acc_ty == DSTR:
            return ("dict_insert", DSTR, ("var", acc), ("lit", STR, f"k{k}"), ("lit", U64, k))
        return ("var", acc)

    def has_dynamic_source(self, ctx: dict[str, Any]) -> bool:
        if ctx.get("has_seed", False):
            return True
        return any(t != BZST for _, t in ctx.get("params", []))

    def runtime_scrutinee(self, ty: str, ctx: dict[str, Any], depth: int) -> Any:
        """Build a value of `ty` that is NOT statically known at compile time."""
        param_names = {v for v, _ in ctx.get("params", [])}
        param_m = [v for v, t in ctx.get("params", []) if t == ty]
        if param_m and self.rng.random() < 0.65:
            return ("var", self.rng.choice(param_m))
        e = self.expr(ty, ctx, depth)
        if is_runtime_expr(e, param_names):
            return e
        # Wrap with a dynamic branch so the scrutinee is runtime-dependent
        cond = self.dynamic_bool(ctx, 0)
        alt = self.alt_value(ty)
        return ("if", cond, e, alt)

    def alt_value(self, ty: str) -> Any:
        if ty == CHAIN:
            return ("chain_cons", ("lit", U64, 1), ("lit", STR, "alt"), ("chain_nil",))
        if ty == TREE:
            return ("tree_branch", ("lit", STR, "alt"),
                    ("tree_leaf", ("lit", U8, 1), ("lit", U128, 2)),
                    ("tree_leaf", ("lit", U8, 3), ("lit", U128, 4)))
        if ty == NOTE:
            return ("note_q", ("lit", U8, 9))
        if ty == LU64:
            return ("list", U64, [("lit", U64, 1), ("lit", U64, 2), ("lit", U64, 3)])
        if ty == LSTR:
            return ("list", STR, [("lit", STR, "a:b"), ("lit", STR, "c-d"), ("lit", STR, "e/f")])
        if ty == LLU8:
            return ("list", "List(U8)", [("list", U8, [("lit", U8, 1)]), ("list", U8, [("lit", U8, 2)])])
        if ty == STR:
            return ("lit", STR, "alt:val:end_heap_str")
        return self.lit(ty, {"has_seed": False, "env": [], "params": []})

    def dynamic_bool(self, ctx: dict[str, Any], depth: int) -> Any:
        """Build a Bool expression depending ONLY on opaque params or `seed` (never constant)."""
        r = self.rng
        params = ctx.get("params", [])
        bvars = [v for v, t in params if t == BOOL]
        if bvars and r.random() < 0.45:
            return ("var", r.choice(bvars))
        u64vars = [v for v, t in params if t == U64]
        if u64vars and r.random() < 0.45:
            return ("cmp", r.choice([">", "<", "==", "!="]), ("var", r.choice(u64vars)), ("lit", U64, r.randint(0, 5)))
        strvars = [v for v, t in params if t == STR]
        if strvars and r.random() < 0.45:
            return ("cmp", ">", ("str_len", ("var", r.choice(strvars))), ("lit", U64, r.randint(0, 8)))
        i64vars = [v for v, t in params if t == I64]
        if i64vars and r.random() < 0.45:
            return ("cmp", ">=", ("var", r.choice(i64vars)), ("lit", I64, r.randint(-5, 5)))
        if ctx.get("has_seed", False):
            return ("cmp", "==", ("seed",), ("lit", U64, r.choice([0, 1])))
        for v, t in params:
            if t in INSPECTABLE_TYPES:
                return ("cmp", ">", ("str_len", ("inspect", ("var", v))), ("lit", U64, r.randint(1, 10)))
            if t == DSTR or t == DITEM:
                return ("cmp", ">", ("dict_len", ("var", v)), ("lit", U64, 0))
        return ("cmp", "==", ("seed",), ("lit", U64, 0))

    def tail_base_expr(self, acc_ty: str, acc: str, tag: str, tag_ty: str, ctx: dict[str, Any]) -> Any:
        # Touch `tag` so it is genuinely live across the mutual tail loop (no unused warning!)
        if tag_ty == BZST:
            return ("let", "_bz", BOOL, ("bzst_is_unit", ("var", tag)), ("var", acc))
        if tag_ty == STR and acc_ty == STR:
            return ("str_concat", ("var", acc), ("var", tag))
        if tag_ty == STR and acc_ty == U64:
            return ("bin", "+", ("var", acc), ("str_len", ("var", tag)))
        if tag_ty == ITEM and acc_ty == U64:
            return ("bin", "+", ("var", acc), ("item_score", ("var", tag)))
        if tag_ty == PAD and acc_ty == U64:
            return ("bin", "+", ("var", acc), ("pad_b", ("var", tag)))
        return ("let", "_tlen", U64, ("str_len", ("inspect", ("var", tag))), ("var", acc))

    def make_mk_fn_def(self, module: str, avail: list[FnDef]) -> FnDef:
        pfx = "h_" if module == "Helper" else "a_"
        name = self.fresh(pfx + "mkfn_")
        ret = self.rng.choice([FNI, FNS])
        params = [("s", STR), ("k", I64)]
        d = FnDef(name, module, "mk_fn", params, ret)
        p = self.fresh("arg")
        if ret == FNI:
            d.body = (
                "lam", p, I64,
                ("bin", "+", ("bin", "+", ("var", p), ("var", "k")),
                 ("u64_to_i64_small", ("str_len", ("var", "s")))),
            )
        else:
            d.body = (
                "lam", p, STR,
                ("if", ("cmp", ">=", ("var", "k"), ("lit", I64, 0)),
                 ("str_concat", ("var", p), ("var", "s")),
                 ("str_concat", ("var", "s"), ("var", p))),
            )
        return d

    def make_plain_def(self, module: str, avail: list[FnDef]) -> FnDef:
        pfx = "h_" if module == "Helper" else "a_"
        name = self.fresh(pfx + "fn_")
        param_pool = [U8, U64, I64, U128, I128, DEC, BOOL, STR, BZST,
                      PAD, PADS, WIDE, ITEM, NOTE, CHAIN, TREE, LU64, LSTR, DSTR]
        ret_pool = [U8, U64, I64, U128, I128, DEC, BOOL, STR, BZST,
                    PAD, PADS, WIDE, ITEM, NOTE, CHAIN, TREE, LU64, LSTR, LLU8, DSTR, DITEM]
        nparams = self.rng.randint(1, 3)
        params = [(f"p{i}", self.rng.choice(param_pool)) for i in range(nparams)]
        ret = self.rng.choice(ret_pool)
        ctx = {"defs": avail, "env": list(params), "params": list(params), "has_seed": False}
        body = self.expr(ret, ctx, depth=2)
        d = FnDef(name, module, "plain", params, ret, body=body)
        return d

    def generate(self) -> Program:
        r = self.rng
        self.wide_fields = self.make_wide_fields()

        # Build Helper.roc definitions (exported cross-module targets)
        self.helper_defs.append(self.make_poly_def("Helper"))
        self.helper_defs.extend(self.make_mutual_tail_group("Helper", list(self.helper_defs)))
        self.helper_defs.append(self.make_self_tail_def("Helper", list(self.helper_defs)))
        self.helper_defs.append(self.make_mk_fn_def("Helper", list(self.helper_defs)))
        for _ in range(r.randint(2, 4)):
            self.helper_defs.append(self.make_plain_def("Helper", list(self.helper_defs)))

        # Build app.roc definitions (calling Helper + earlier app defs)
        all_so_far = list(self.helper_defs)
        if r.random() < 0.7:
            d = self.make_poly_def("app")
            self.app_defs.append(d)
            all_so_far.append(d)
        if r.random() < 0.7:
            grp = self.make_mutual_tail_group("app", list(all_so_far))
            self.app_defs.extend(grp)
            all_so_far.extend(grp)
        d_st = self.make_self_tail_def("app", list(all_so_far))
        self.app_defs.append(d_st)
        all_so_far.append(d_st)
        for _ in range(r.randint(2, 4)):
            dp = self.make_plain_def("app", list(all_so_far))
            self.app_defs.append(dp)
            all_so_far.append(dp)

        # Build compute : U64 -> Str outputs covering diverse types per program
        ctx = {"defs": all_so_far, "env": [("seed", U64)], "params": [("seed", U64)], "has_seed": True}
        # Guarantee each program exercises a broad cross-section of types
        core_tys = [
            r.choice([PAD, PADS]),
            WIDE,
            r.choice([U128, I128, DEC]),
            r.choice([CHAIN, TREE]),
            r.choice([DSTR, DITEM]),
            r.choice([LU64, LSTR, LLU8]),
            STR,
            BZST,
        ]
        extra_n = r.randint(1, 3)
        out_tys = core_tys + [r.choice(OUTPUT_TYPES) for _ in range(extra_n)]
        r.shuffle(out_tys)
        outputs = [(ty, self.expr(ty, ctx, depth=3)) for ty in out_tys]

        return Program(
            seed=self.seed,
            wide_fields=self.wide_fields,
            helper_defs=self.helper_defs,
            app_defs=self.app_defs,
            outputs=outputs,
            return_slice=(r.random() < 0.25),
        )


# ---------------------------------------------------------------------------
# Roc Source Emitter
# ---------------------------------------------------------------------------

class Emitter:
    def __init__(self, prog: Program, collapse: bool = False):
        self.prog = prog
        self.collapse = collapse
        self.by = prog.by_name()
        self._tmp = 0

    def tmp(self, prefix: str) -> str:
        self._tmp += 1
        return f"t_{prefix}_{self._tmp}"

    def qual_fn(self, name: str, cur_mod: str) -> str:
        d = self.by[name]
        if self.collapse:
            return name
        if d.module == "Helper":
            return f"Helper.{name}"
        return name

    def qual_ty(self, ty: str, in_helper: bool) -> str:
        if self.collapse:
            return roc_type_name(ty, True)
        return roc_type_name(ty, in_helper)

    def qual_ctor(self, base: str, in_helper: bool) -> str:
        if self.collapse or in_helper:
            return base
        return f"Helper.{base}"

    def emit_expr(self, e: Any, cur_mod: str, ind: int) -> str:
        in_h = (cur_mod == "Helper") and not self.collapse
        pad = "\t" * ind
        pad1 = "\t" * (ind + 1)
        pad2 = "\t" * (ind + 2)
        k = e[0]

        if k == "lit":
            ty, val = e[1], e[2]
            if ty == U8:
                return f"{val}.U8"
            if ty == U64:
                return f"{val}.U64"
            if ty == I64:
                return f"({val}.I64)" if val < 0 else f"{val}.I64"
            if ty == U128:
                return f"{val}.U128"
            if ty == I128:
                return f"({val}.I128)" if val < 0 else f"{val}.I128"
            if ty == DEC:
                return f"({val}.Dec)" if str(val).startswith("-") else f"{val}.Dec"
            if ty == BOOL:
                return "True" if val else "False"
            if ty == STR:
                return roc_str_lit(val)
            raise ValueError(f"bad lit ty: {ty}")

        if k == "var":
            return e[1]

        if k == "seed":
            return "seed"

        if k == "bzst_new":
            return "Box.box({})"

        if k == "bzst_is_unit":
            return f"(Box.unbox({self.emit_expr(e[1], cur_mod, ind)}) == {{}})"

        if k == "u8_from_u64":
            return f"({self.emit_expr(e[1], cur_mod, ind)}).to_u8_wrap()"

        if k == "u128_from_u64":
            return f"({self.emit_expr(e[1], cur_mod, ind)}).to_u128()"

        if k == "i128_from_u64":
            return f"({self.emit_expr(e[1], cur_mod, ind)}).to_i128()"

        if k == "dec_from_u64":
            return f"({self.emit_expr(e[1], cur_mod, ind)}).to_dec()"

        if k == "u64_to_i64_small":
            return f"(({self.emit_expr(e[1], cur_mod, ind)}) % 1000).to_i64_wrap()"

        if k == "not":
            return f"!({self.emit_expr(e[1], cur_mod, ind)})"

        if k == "bin":
            op, a, b = e[1], self.emit_expr(e[2], cur_mod, ind), self.emit_expr(e[3], cur_mod, ind)
            q = "" if (self.collapse or in_h) else "Helper."
            if op in ("safe_sub", "safe_sub_u64"):
                return f"{q}safe_sub_u64({a}, {b})"
            if op == "safe_sub_u128":
                return f"{q}safe_sub_u128({a}, {b})"
            if op == "mod_small":
                return f"(({a}) % ((({b}) % 13) + 1))"
            if op == "div_small":
                return f"(({a}) // 7 + ({b}) // 11)"
            if op == "rem_small":
                return f"(({a}) % 97 + ({b}) % 53)"
            if op == "dec_half":
                return f"((({a}) / 2.0.Dec) + (({b}) / 4.0.Dec))"
            return f"(({a}) {op} ({b}))"

        if k in ("cmp", "eq"):
            op = e[1]
            a = self.emit_expr(e[2], cur_mod, ind)
            b = self.emit_expr(e[3], cur_mod, ind)
            return f"(({a}) {op} ({b}))"

        if k == "if":
            c = self.emit_expr(e[1], cur_mod, ind)
            t = self.emit_expr(e[2], cur_mod, ind + 1)
            f = self.emit_expr(e[3], cur_mod, ind + 1)
            return f"if {c} {{\n{pad1}{t}\n{pad}}} else {{\n{pad1}{f}\n{pad}}}"

        if k == "let":
            vname, vty, rhs_e, body_e = e[1], e[2], e[3], e[4]
            rhs = self.emit_expr(rhs_e, cur_mod, ind + 1)
            used = used_vars(body_e)
            if vname.startswith("_") or vname not in used:
                bind_name = vname if vname.startswith("_") else f"_{vname}"
                tdecl = ""
            else:
                bind_name = vname
                tdecl = f"{pad1}{bind_name} : {self.qual_ty(vty, in_h)}\n"
            body = self.emit_expr(body_e, cur_mod, ind + 1)
            return f"{{\n{tdecl}{pad1}{bind_name} = {rhs}\n{pad1}{body}\n{pad}}}"

        if k == "call":
            fname, args = e[1], e[2]
            qfn = self.qual_fn(fname, cur_mod)
            astr = ", ".join(self.emit_expr(a, cur_mod, ind) for a in args)
            return f"{qfn}({astr})"

        if k == "poly_call":
            fname, _ity, fe, cnt, val = e[1], e[2], e[3], e[4], e[5]
            qfn = self.qual_fn(fname, cur_mod)
            return f"{qfn}({self.emit_expr(fe, cur_mod, ind)}, {self.emit_expr(cnt, cur_mod, ind)}, {self.emit_expr(val, cur_mod, ind)})"

        if k == "lam":
            pname, _pty, body_e = e[1], e[2], e[3]
            used = used_vars(body_e)
            bp = pname if pname in used else f"_{pname}"
            return f"(|{bp}| {self.emit_expr(body_e, cur_mod, ind)})"

        if k == "apply_fn":
            return f"({self.emit_expr(e[1], cur_mod, ind)})({self.emit_expr(e[2], cur_mod, ind)})"

        if k == "list":
            items = ", ".join(self.emit_expr(x, cur_mod, ind) for x in e[2])
            return f"[{items}]"

        if k == "list_len":
            return f"List.len({self.emit_expr(e[1], cur_mod, ind)})"

        if k == "list_append":
            return f"List.append({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "list_concat":
            return f"List.concat({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "list_drop_last":
            return f"List.drop_last({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "list_drop_first":
            return f"List.drop_first({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "list_rev":
            return f"List.rev({self.emit_expr(e[1], cur_mod, ind)})"

        if k == "list_map_u64":
            xs = self.emit_expr(e[1], cur_mod, ind)
            pname = e[2]
            bp = pname if pname in used_vars(e[3]) else f"_{pname}"
            body = self.emit_expr(e[3], cur_mod, ind)
            return f"List.map({xs}, |{bp}| {body})"

        if k == "str_len":
            return f"Str.count_utf8_bytes({self.emit_expr(e[1], cur_mod, ind)})"

        if k == "str_concat":
            return f"Str.concat({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "str_drop_pfx":
            return f"Str.drop_prefix({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "str_drop_sfx":
            return f"Str.drop_suffix({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "str_trim":
            return f"Str.trim({self.emit_expr(e[1], cur_mod, ind)})"

        if k == "str_split":
            return f"Str.split_on({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "str_join":
            return f"Str.join_with({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "inspect":
            return f"Str.inspect({self.emit_expr(e[1], cur_mod, ind)})"

        if k == "pad":
            return (
                f"{{ "
                f"a: {self.emit_expr(e[1], cur_mod, ind)}, "
                f"b: {self.emit_expr(e[2], cur_mod, ind)}, "
                f"c: {self.emit_expr(e[3], cur_mod, ind)}, "
                f"d: {self.emit_expr(e[4], cur_mod, ind)} }}"
            )

        if k == "pad_upd":
            fld, rec, val = e[1], self.emit_expr(e[2], cur_mod, ind), self.emit_expr(e[3], cur_mod, ind)
            pr = self.tmp("pr")
            return f"{{\n{pad1}{pr} = {rec}\n{pad1}{{ ..{pr}, {fld}: {val} }}\n{pad}}}"

        if k == "pads":
            return (
                f"{{ "
                f"a: {self.emit_expr(e[1], cur_mod, ind)}, "
                f"b: {self.emit_expr(e[2], cur_mod, ind)}, "
                f"c: {self.emit_expr(e[3], cur_mod, ind)}, "
                f"d: {self.emit_expr(e[4], cur_mod, ind)}, "
                f"s: {self.emit_expr(e[5], cur_mod, ind)} }}"
            )

        if k == "pads_upd":
            fld, rec, val = e[1], self.emit_expr(e[2], cur_mod, ind), self.emit_expr(e[3], cur_mod, ind)
            ps = self.tmp("ps")
            return f"{{\n{pad1}{ps} = {rec}\n{pad1}{{ ..{ps}, {fld}: {val} }}\n{pad}}}"

        if k in ("pad_a", "pad_b", "pad_c", "pad_d", "pads_s"):
            fld = k.split("_")[1]
            return f"({self.emit_expr(e[1], cur_mod, ind)}).{fld}"

        if k == "wide":
            parts = [f"{fname}: {self.emit_expr(fe, cur_mod, ind)}"
                     for (fname, _), fe in zip(self.prog.wide_fields, e[1])]
            return f"{self.qual_ctor('WideRec', in_h)}.{{ " + ", ".join(parts) + " }"

        if k == "wide_upd":
            fld, rec, val = e[1], self.emit_expr(e[2], cur_mod, ind), self.emit_expr(e[3], cur_mod, ind)
            wr = self.tmp("wr")
            parts = [
                f"{fname}: {val if fname == fld else f'{wr}.{fname}'}"
                for fname, _ in self.prog.wide_fields
            ]
            return (
                f"{{\n{pad1}{wr} = {rec}\n"
                f"{pad1}{self.qual_ctor('WideRec', in_h)}.{{ " + ", ".join(parts) + f" }}\n{pad}}}"
            )

        if k == "item":
            return (
                f"{self.qual_ctor('Item', in_h)}.{{ "
                f"tag: {self.emit_expr(e[1], cur_mod, ind)}, "
                f"score: {self.emit_expr(e[2], cur_mod, ind)}, "
                f"label: {self.emit_expr(e[3], cur_mod, ind)} }}"
            )

        if k == "item_score":
            return f"({self.emit_expr(e[1], cur_mod, ind)}).score"

        if k == "item_label":
            return f"({self.emit_expr(e[1], cur_mod, ind)}).label"

        if k == "note_q":
            return f"{self.qual_ctor('Note', in_h)}.Quiet({self.emit_expr(e[1], cur_mod, ind)})"

        if k == "note_l":
            return f"{self.qual_ctor('Note', in_h)}.Loud({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "chain_nil":
            return f"{self.qual_ctor('Chain', in_h)}.Nil"

        if k == "chain_cons":
            return (
                f"{self.qual_ctor('Chain', in_h)}.Cons("
                f"{self.emit_expr(e[1], cur_mod, ind)}, "
                f"{self.emit_expr(e[2], cur_mod, ind)}, "
                f"{self.emit_expr(e[3], cur_mod, ind)})"
            )

        if k == "chain_depth":
            q = "" if (self.collapse or in_h) else "Helper."
            return f"{q}chain_depth({self.emit_expr(e[1], cur_mod, ind)})"

        if k == "tree_leaf":
            return f"{self.qual_ctor('Tree', in_h)}.Leaf({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "tree_branch":
            return (
                f"{self.qual_ctor('Tree', in_h)}.Branch("
                f"{self.emit_expr(e[1], cur_mod, ind)}, "
                f"{self.emit_expr(e[2], cur_mod, ind)}, "
                f"{self.emit_expr(e[3], cur_mod, ind)})"
            )

        if k == "tree_sum":
            q = "" if (self.collapse or in_h) else "Helper."
            return f"{q}tree_sum({self.emit_expr(e[1], cur_mod, ind)})"

        if k == "dict_empty":
            return "Dict.empty()"

        if k == "dict_insert":
            return f"Dict.insert({self.emit_expr(e[2], cur_mod, ind)}, {self.emit_expr(e[3], cur_mod, ind)}, {self.emit_expr(e[4], cur_mod, ind)})"

        if k == "dict_remove":
            return f"Dict.remove({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "dict_len":
            return f"Dict.len({self.emit_expr(e[1], cur_mod, ind)})"

        if k == "dict_contains":
            return f"Dict.contains({self.emit_expr(e[1], cur_mod, ind)}, {self.emit_expr(e[2], cur_mod, ind)})"

        if k == "match_chain":
            _, scrut, nil_e, vn, sn, rn, cons_e = e
            u = used_vars(cons_e)
            pv = vn if vn in u else "_"
            ps = sn if sn in u else "_"
            pr = rn if rn in u else "_"
            cc = self.qual_ctor("Chain", in_h)
            return (
                f"match {self.emit_expr(scrut, cur_mod, ind)} {{\n"
                f"{pad1}{cc}.Nil => {self.emit_expr(nil_e, cur_mod, ind + 1)}\n"
                f"{pad1}{cc}.Cons({pv}, {ps}, {pr}) => {self.emit_expr(cons_e, cur_mod, ind + 1)}\n"
                f"{pad}}}"
            )

        if k == "match_tree":
            _, scrut, bn, nn, leaf_e, sn, ln, rn, br_e = e
            ul = used_vars(leaf_e)
            ub = used_vars(br_e)
            pb = bn if bn in ul else "_"
            pn = nn if nn in ul else "_"
            ps = sn if sn in ub else "_"
            pl = ln if ln in ub else "_"
            pr = rn if rn in ub else "_"
            tc = self.qual_ctor("Tree", in_h)
            return (
                f"match {self.emit_expr(scrut, cur_mod, ind)} {{\n"
                f"{pad1}{tc}.Leaf({pb}, {pn}) => {self.emit_expr(leaf_e, cur_mod, ind + 1)}\n"
                f"{pad1}{tc}.Branch({ps}, {pl}, {pr}) => {self.emit_expr(br_e, cur_mod, ind + 1)}\n"
                f"{pad}}}"
            )

        if k == "match_note":
            _, scrut, bn, q_e, sn, kn, l_e = e
            uq = used_vars(q_e)
            ul = used_vars(l_e)
            pb = bn if bn in uq else "_"
            ps = sn if sn in ul else "_"
            pk = kn if kn in ul else "_"
            nc = self.qual_ctor("Note", in_h)
            return (
                f"match {self.emit_expr(scrut, cur_mod, ind)} {{\n"
                f"{pad1}{nc}.Quiet({pb}) => {self.emit_expr(q_e, cur_mod, ind + 1)}\n"
                f"{pad1}{nc}.Loud({ps}, {pk}) => {self.emit_expr(l_e, cur_mod, ind + 1)}\n"
                f"{pad}}}"
            )

        if k == "match_list_rest":
            _, _lty, scrut, an, midn, bn, both_e, hdn, tln, head_e, empty_e = e
            ub = used_vars(both_e)
            uh = used_vars(head_e)
            pa = an if an in ub else "_"
            pmid = f".. as {midn}" if midn in ub else ".."
            pb = bn if bn in ub else "_"
            phd = hdn if hdn in uh else "_"
            ptl = f".. as {tln}" if tln in uh else ".."
            return (
                f"match {self.emit_expr(scrut, cur_mod, ind)} {{\n"
                f"{pad1}[{pa}, {pmid}, {pb}] => {self.emit_expr(both_e, cur_mod, ind + 1)}\n"
                f"{pad1}[{phd}, {ptl}] => {self.emit_expr(head_e, cur_mod, ind + 1)}\n"
                f"{pad1}[] => {self.emit_expr(empty_e, cur_mod, ind + 1)}\n"
                f"{pad}}}"
            )

        if k == "match_str_pat":
            _, scrut, delim, lhs, rhs, guard_e, hit_e, oth, miss_e = e
            uh = used_vars(hit_e) | used_vars(guard_e)
            um = used_vars(miss_e)
            pl = lhs if lhs in uh else "_"
            pr = rhs if rhs in uh else "_"
            po = oth if oth in um else "_"
            return (
                f"match {self.emit_expr(scrut, cur_mod, ind)} {{\n"
                f'{pad1}"${{{pl}}}{delim}${{{pr}}}" if {self.emit_expr(guard_e, cur_mod, ind + 1)} => '
                f"{self.emit_expr(hit_e, cur_mod, ind + 1)}\n"
                f"{pad1}{po} => {self.emit_expr(miss_e, cur_mod, ind + 1)}\n"
                f"{pad}}}"
            )

        if k == "for_loop":
            _, _acc_ty, init_e, _it_ty, list_e, iname, step_e, acc_var, iter_mode = e
            u = used_vars(step_e)
            pi = iname if iname in u else "_"
            src = self.emit_expr(list_e, cur_mod, ind + 1)
            if iter_mode == "iter_map":
                mp = self.tmp("mp")
                src = f"({src}).iter().map(|{mp}| {mp} + 1).append(7.U64)"
            elif iter_mode == "iter_rev":
                src = f"({src}).iter_rev()"
            return (
                f"{{\n"
                f"{pad1}var {acc_var} = {self.emit_expr(init_e, cur_mod, ind + 1)}\n"
                f"{pad1}for {pi} in {src} {{\n"
                f"{pad2}{acc_var} = {self.emit_expr(step_e, cur_mod, ind + 2)}\n"
                f"{pad1}}}\n"
                f"{pad1}{acc_var}\n"
                f"{pad}}}"
            )

        if k == "while_loop":
            _, _acc_ty, init_e, lim_e, step_e, acc_var, idx_var = e
            wlim = self.tmp("wlim")
            return (
                f"{{\n"
                f"{pad1}var {acc_var} = {self.emit_expr(init_e, cur_mod, ind + 1)}\n"
                f"{pad1}var {idx_var} = 0.U64\n"
                f"{pad1}{wlim} = {self.emit_expr(lim_e, cur_mod, ind + 1)}\n"
                f"{pad1}while {idx_var} < {wlim} {{\n"
                f"{pad2}{acc_var} = {self.emit_expr(step_e, cur_mod, ind + 2)}\n"
                f"{pad2}{idx_var} = {idx_var} + 1\n"
                f"{pad1}}}\n"
                f"{pad1}{acc_var}\n"
                f"{pad}}}"
            )

        if k == "drop_last_alias":
            # Exercises #13020: nested List(List(U8)) alias + drop_last + append
            inner_e, extra_e, drop_e = e[1], e[2], e[3]
            tin = self.tmp("in")
            tout = self.tmp("out")
            tkept = self.tmp("kept")
            tgrown = self.tmp("grown")
            return (
                f"{{\n"
                f"{pad1}{tin} = List.concat(List.with_capacity(6), {self.emit_expr(inner_e, cur_mod, ind + 1)})\n"
                f"{pad1}{tout} = [[1.U8, 2.U8], {tin}]\n"
                f"{pad1}{tkept} = List.drop_last({tout}, {self.emit_expr(drop_e, cur_mod, ind + 1)})\n"
                f"{pad1}{tgrown} = List.append({tin}, {self.emit_expr(extra_e, cur_mod, ind + 1)})\n"
                f"{pad1}List.append({tkept}, {tgrown})\n"
                f"{pad}}}"
            )

        raise ValueError(f"unknown expr node: {k}")

    def emit_def(self, d: FnDef, ind: int) -> str:
        in_h = (d.module == "Helper") and not self.collapse
        pad = "\t" * ind
        ptys = ", ".join(self.qual_ty(t, in_h) for _, t in d.params)
        rty = self.qual_ty(d.ret, in_h)
        u = used_vars(d.body)
        pnames = ", ".join(p if p in u else f"_{p}" for p, _ in d.params)
        body = self.emit_expr(d.body, d.module, ind)
        return f"{pad}{d.name} : {ptys} -> {rty}\n{pad}{d.name} = |{pnames}| {body}"

    def emit_types_block(self, ind: int) -> str:
        pad = "\t" * ind
        pad1 = "\t" * (ind + 1)
        pad2 = "\t" * (ind + 2)
        in_h = True
        wfields = ", ".join(f"{fn} : {self.qual_ty(ft, in_h)}" for fn, ft in self.prog.wide_fields)
        # Note: Box({}) does not support derived is_eq in structural/nominal records?
        # Wait: let's check! Instead of deriving is_eq on WideRec with Box({}), we give
        # WideRec a clean custom is_eq that compares all fields (unboxing Box({}))!
        eq_terms = []
        for fn, ft in self.prog.wide_fields:
            if ft == BZST:
                eq_terms.append(f"(Box.unbox(a.{fn}) == Box.unbox(b.{fn}))")
            else:
                eq_terms.append(f"(a.{fn} == b.{fn})")
        wide_eq = " and ".join(eq_terms)

        # Deterministic render/inspect helper for WideRec (since Box({}) is inside WideRec)
        inspect_parts = []
        for fn, ft in self.prog.wide_fields:
            if ft == BZST:
                inspect_parts.append(f'"{fn}=Box()"')
            else:
                inspect_parts.append(f'"{fn}="->Str.concat(Str.inspect(w.{fn}))')
        # Avoid pipe syntax; use Str.concat cleanly:
        inspect_parts = []
        for fn, ft in self.prog.wide_fields:
            if ft == BZST:
                inspect_parts.append(f'"{fn}:BZ"')
            else:
                inspect_parts.append(f'Str.concat("{fn}:", Str.inspect(w.{fn}))')
        wide_inspect = f'Str.join_with([{", ".join(inspect_parts)}], ",")'

        lines = [
            f"{pad}PadRec : {{ a : U8, b : U64, c : U8, d : U128 }}",
            "",
            f"{pad}PadRecStr : {{ a : U8, b : U64, c : U8, d : U128, s : Str }}",
            "",
            f"{pad}WideRec := {{ {wfields} }}.{{",
            f"{pad1}is_eq : WideRec, WideRec -> Bool",
            f"{pad1}is_eq = |a, b| {wide_eq}",
            f"{pad1}to_inspect : WideRec -> Str",
            f"{pad1}to_inspect = |w| {wide_inspect}",
            f"{pad}}}",
            "",
            f"{pad}Item := {{ tag : U8, score : U64, label : Str }}.{{",
            f"{pad1}is_eq : _",
            f"{pad1}to_hash : _",
            f"{pad}}}",
            "",
            f"{pad}Note := [Quiet(U8), Loud(Str, U64)].{{",
            f"{pad1}is_eq : _",
            f"{pad1}to_inspect : Note -> Str",
            f"{pad1}to_inspect = |n| match n {{",
            f'{pad2}Quiet(b) => "Q(${{b.to_str()}})"',
            f'{pad2}Loud(s, k) => "L(${{s}}:${{k.to_str()}})"',
            f"{pad1}}}",
            f"{pad}}}",
            "",
            f"{pad}Chain := [Nil, Cons(U64, Str, Chain)].{{",
            f"{pad1}is_eq : _",
            f"{pad}}}",
            "",
            f"{pad}Tree := [Leaf(U8, U128), Branch(Str, Tree, Tree)].{{",
            f"{pad1}is_eq : _",
            f"{pad}}}",
            "",
            f"{pad}chain_depth : Chain -> U64",
            f"{pad}chain_depth = |c| match c {{",
            f"{pad1}Chain.Nil => 0.U64",
            f"{pad1}Chain.Cons(v, s, rest) => (v % 17) + Str.count_utf8_bytes(s) + {'Helper.' if not self.collapse else ''}chain_depth(rest)",
            f"{pad}}}",
            "",
            f"{pad}tree_sum : Tree -> U128",
            f"{pad}tree_sum = |t| match t {{",
            f"{pad1}Tree.Leaf(b, n) => b.to_u128() + (n % 1000000007.U128)",
            f"{pad1}Tree.Branch(s, l, r) => Str.count_utf8_bytes(s).to_u128() + {'Helper.' if not self.collapse else ''}tree_sum(l) + {'Helper.' if not self.collapse else ''}tree_sum(r)",
            f"{pad}}}",
            "",
            f"{pad}safe_sub_u64 : U64, U64 -> U64",
            f"{pad}safe_sub_u64 = |x, y| if x >= y (x - y) else (y - x)",
            "",
            f"{pad}safe_sub_u128 : U128, U128 -> U128",
            f"{pad}safe_sub_u128 = |x, y| if x >= y (x - y) else (y - x)",
        ]
        return "\n".join(lines)

    def render_output(self, idx: int, ty: str) -> str:
        var = f"o{idx}"
        if ty == STR:
            return var
        if ty == BZST:
            return f"Str.inspect(Box.unbox({var}))"
        if ty == DSTR:
            # Canonical order-independent observation for Dict(Str, U64)
            return f"fmt_dstr({var})"
        if ty == DITEM:
            # Canonical order-independent observation for Dict(Helper.Item, Str)
            return f"fmt_ditem({var})"
        return f"Str.inspect({var})"

    def emit_dict_formatters(self) -> str:
        in_h = self.collapse
        dstr_t = self.qual_ty(DSTR, in_h)
        ditem_t = self.qual_ty(DITEM, in_h)
        used_tys = {ty for ty, _ in self.prog.outputs}
        blocks = []
        if DSTR in used_tys:
            blocks.append(
                f"fmt_dstr : {dstr_t} -> Str\n"
                f"fmt_dstr = |d| {{\n"
                f"\tsum = Dict.fold(d, 0.U64, |acc, k, v| acc + Str.count_utf8_bytes(k) * 31 + (v % 10007))\n"
                f'\t"DS(${{Dict.len(d).to_str()}}:${{sum.to_str()}})"\n'
                f"}}"
            )
        if DITEM in used_tys:
            blocks.append(
                f"fmt_ditem : {ditem_t} -> Str\n"
                f"fmt_ditem = |d| {{\n"
                f"\tsum = Dict.fold(d, 0.U64, |acc, k, v| acc + k.tag.to_u64() + (k.score % 997) + Str.count_utf8_bytes(k.label) * 7 + Str.count_utf8_bytes(v) * 13)\n"
                f'\t"DI(${{Dict.len(d).to_str()}}:${{sum.to_str()}})"\n'
                f"}}"
            )
        return "\n\n".join(blocks)

    def files(self, target: str) -> dict[str, str]:
        """Return {filename: source} for target == 'native' or 'wasm'."""
        out: dict[str, str] = {}

        if not self.collapse:
            h_parts = ["Helper :: [].{", self.emit_types_block(1)]
            for d in self.prog.helper_defs:
                h_parts.append("")
                h_parts.append(self.emit_def(d, 1))
            h_parts.append("}")
            out["Helper.roc"] = "\n".join(h_parts) + "\n"

        app_parts: list[str] = []
        if target == "wasm":
            app_parts.append('app [main!] { pf: platform "./platform/main.roc" }')
            app_parts.append("")
        if not self.collapse:
            app_parts.append("import Helper")
            app_parts.append("")
        else:
            app_parts.append(self.emit_types_block(0))
            app_parts.append("")
            for d in self.prog.helper_defs:
                app_parts.append(self.emit_def(d, 0))
                app_parts.append("")

        for d in self.prog.app_defs:
            app_parts.append(self.emit_def(d, 0))
            app_parts.append("")

        fmts = self.emit_dict_formatters()
        if fmts:
            app_parts.append(fmts)
            app_parts.append("")

        # Build compute : U64 -> Str
        uses_seed = any(
            node[0] in ("seed",) or (node[0] == "var" and node[1] == "seed")
            for _, e in self.prog.outputs
            for node in walk_expr(e)
        )
        seed_param = "seed" if uses_seed else "_seed"
        comp_lines = [
            "compute : U64 -> Str",
            f"compute = |{seed_param}| {{",
        ]
        for idx, (ty, e) in enumerate(self.prog.outputs):
            comp_lines.append(f"\to{idx} : {self.qual_ty(ty, self.collapse)}")
            comp_lines.append(f"\to{idx} = {self.emit_expr(e, 'app', 1)}")
        rendered = ", ".join(self.render_output(i, ty) for i, (ty, _) in enumerate(self.prog.outputs))
        comp_lines.append(f"\tlines = [{rendered}]")
        if self.prog.return_slice:
            # Return a seamless slice of a heap-allocated string to stress host wasm_free_result!
            comp_lines.append('\tjoined = Str.concat("HDR:", Str.join_with(lines, "\\n"))')
            comp_lines.append('\tStr.drop_prefix(joined, "HDR:")')
        else:
            comp_lines.append('\tStr.join_with(lines, "\\n")')
        comp_lines.append("}")
        app_parts.append("\n".join(comp_lines))
        app_parts.append("")

        if target == "wasm":
            app_parts.append("main! : U64 => Str")
            app_parts.append("main! = |seed| compute(seed)")
        else:
            app_parts.append("main! = |args| {")
            app_parts.append("\tseed = args.len() * 0")
            app_parts.append('\techo!(Str.concat(compute(seed), "\\u(001e)END"))')
            app_parts.append("\tOk({})")
            app_parts.append("}")

        out["app.roc"] = "\n".join(app_parts) + "\n"
        return out


def generate(seed: int) -> Program:
    return Generator(seed).generate()


def clone_program(prog: Program) -> Program:
    return copy.deepcopy(prog)
