"""Compositional typed random AST generator, dual-target emitter, and reducer for `box-reuse`.

Generates 2-module Roc programs (`Helper.roc` + `app.roc`) by randomly composing
small typed constructs from `ref_eval.py`'s AST — no handwritten scenario catalog.
The exact same `Helper.roc` and `compute : U64 -> Str` logic is emitted for both
headerless native execution (with `\\u(001e)END` sentinel) and the self-contained
wasm32 host platform.
"""
from __future__ import annotations

import copy
import random
from typing import Any

import ref_eval as ref
from ref_eval import (
    ALL_CAP_TYPES,
    ALL_PAYLOAD_TYPES,
    CAP_BOX_STR,
    CAP_LIST_U64,
    CAP_STR,
    CAP_U64,
    DEC_SCALE,
    OWNED_UNBOX_PAYLOADS,
    REUSE_ELIGIBLE_PAYLOADS,
    T_BOX_STR,
    T_BOX_U64,
    T_DEC,
    T_F64,
    T_I128,
    T_LIST_STR,
    T_NODE,
    T_NON_RC_REC,
    T_NON_RC_TAG,
    T_RC_REC,
    T_RC_TAG,
    T_STR,
    T_U64,
    T_U8X16,
    T_ZST,
    ApplyPolyMapStep,
    ApplyWrapperStep,
    BoxLoopStep,
    BoxWrapperDef,
    ErasedRepackDef,
    MakeBoxStep,
    NodeLoopStep,
    PayloadLit,
    PayloadTransform,
    Program,
    RunErasedRepackStep,
    Step,
)


# ---------------------------------------------------------------------------
# String and scalar pools (SSO <= 11 bytes, heap > 11 bytes, slice prefixes)
# ---------------------------------------------------------------------------

SHORT_STRS = ("", "a", "xy", "ok", "k0", "s1", "hi!")
HEAP_STRS = (
    "heap_payload_alpha_0123456",
    "heap_payload_beta_98765432",
    "box_reuse_long_string_val_a",
    "box_reuse_long_string_val_b",
    "refcounted_str_elem_1234567",
)
SLICE_PREFIXES = ("PFX:", "HDR_", "TAG/")
SUFFIXES = ("!", ":ok", "_heap_suffix_012345", "+1", "_x")

# Exact finite F64 IEEE-754 bit patterns (clean non-NaN values for arithmetic)
F64_BITS_POOL = (
    0x0000000000000000,  # 0.0
    0x3FF0000000000000,  # 1.0
    0xBFF0000000000000,  # -1.0
    0x3FE0000000000000,  # 0.5
    0x4004000000000000,  # 2.5
    0xC00C000000000000,  # -3.5
    0x4024000000000000,  # 10.0
    0x3FD0000000000000,  # 0.25
)

DEC_SCALED_POOL = (
    0,
    DEC_SCALE,             # 1.0
    -DEC_SCALE,            # -1.0
    DEC_SCALE // 2,        # 0.5
    DEC_SCALE // 4,        # 0.25
    -3 * (DEC_SCALE // 4), # -0.75
    5 * (DEC_SCALE // 2),  # 2.5
    12 * DEC_SCALE + (DEC_SCALE // 8),  # 12.125
)

JOIN_ALIAS_TYPES = (T_U64, T_I128, T_STR, T_BOX_STR, T_BOX_U64, T_NON_RC_REC)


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


def _rand_str_spec(rng: random.Random) -> Any:
    r = rng.randrange(3)
    if r == 0:
        return rng.choice(SHORT_STRS)
    if r == 1:
        return rng.choice(HEAP_STRS)
    return ("slice", rng.choice(SLICE_PREFIXES), rng.choice(HEAP_STRS))


def _rand_plain_str(rng: random.Random) -> str:
    return rng.choice(SHORT_STRS if rng.random() < 0.45 else HEAP_STRS)


def rand_payload_lit(rng: random.Random, ty: str) -> PayloadLit:
    if ty == T_U64:
        return PayloadLit(ty, rng.randint(1, 500))
    if ty == T_I128:
        return PayloadLit(ty, rng.choice([-100000000000000000003, -42, 0, 17, 100000000000000000007]))
    if ty == T_DEC:
        return PayloadLit(ty, rng.choice(DEC_SCALED_POOL))
    if ty == T_F64:
        return PayloadLit(ty, rng.choice(F64_BITS_POOL))
    if ty == T_U8X16:
        b = rng.randint(1, 200)
        bits = ref.u8x16_splat(b) ^ (rng.randint(1, 0xFFFF) << 64) ^ rng.randint(1, 0xFFFF)
        return PayloadLit(ty, bits & ref.MASK128)
    if ty == T_STR:
        return PayloadLit(ty, _rand_str_spec(rng))
    if ty == T_ZST:
        return PayloadLit(ty, None)
    if ty == T_NON_RC_REC:
        return PayloadLit(ty, (rng.randint(1, 300), rng.randint(1, 200)))
    if ty == T_NON_RC_TAG:
        if rng.random() < 0.5:
            return PayloadLit(ty, ("A", rng.randint(1, 300)))
        return PayloadLit(ty, ("B", rng.randint(1, 200)))
    if ty == T_LIST_STR:
        n = rng.randint(1, 3)
        return PayloadLit(ty, tuple(_rand_str_spec(rng) for _ in range(n)))
    if ty == T_RC_REC:
        xs = tuple(rng.randint(1, 90) for _ in range(rng.randint(1, 3)))
        return PayloadLit(ty, (_rand_str_spec(rng), xs))
    if ty == T_RC_TAG:
        if rng.random() < 0.5:
            return PayloadLit(ty, ("A", _rand_str_spec(rng)))
        xs = tuple(rng.randint(1, 90) for _ in range(rng.randint(1, 3)))
        return PayloadLit(ty, ("B", xs))
    if ty == T_BOX_STR:
        return PayloadLit(ty, _rand_str_spec(rng))
    if ty == T_BOX_U64:
        return PayloadLit(ty, rng.randint(1, 400))
    if ty == T_NODE:
        depth = rng.randint(2, 4)
        return PayloadLit(ty, tuple(_rand_str_spec(rng) for _ in range(depth)))
    raise ValueError(f"unknown ty {ty}")


def rand_transform(rng: random.Random, ty: str) -> PayloadTransform:
    if ty == T_U64:
        op = rng.choice(["add", "mul_add", "branch"])
        if op == "add":
            return PayloadTransform(ty, "add", (rng.randint(1, 30),))
        if op == "mul_add":
            return PayloadTransform(ty, "mul_add", (rng.randint(2, 3), rng.randint(1, 15)))
        return PayloadTransform(ty, "branch", (rng.randint(10, 200), rng.randint(1, 20), rng.randint(1, 20)))
    if ty == T_I128:
        op = rng.choice(["add", "neg_add"])
        return PayloadTransform(ty, op, (rng.choice([-10000000000000000001, 13, 10000000000000000009]),))
    if ty == T_DEC:
        op = rng.choice(["add", "neg_add"])
        return PayloadTransform(ty, op, (rng.choice(DEC_SCALED_POOL[1:]),))
    if ty == T_F64:
        op = rng.choice(["add", "mul_add"])
        if op == "add":
            return PayloadTransform(ty, "add", (rng.choice(F64_BITS_POOL[1:]),))
        return PayloadTransform(ty, "mul_add", (0x3FE0000000000000, rng.choice(F64_BITS_POOL[1:])))  # *0.5 + k
    if ty == T_U8X16:
        if rng.random() < 0.5:
            return PayloadTransform(ty, "plus_splat", (rng.randint(1, 19),))
        mask = (rng.randint(1, 0xFFFF) << 80) | rng.randint(1, 0xFFFF)
        return PayloadTransform(ty, "xor_const", (mask,))
    if ty == T_STR:
        op = rng.choice(["concat", "prepend_slice", "const"])
        if op == "concat":
            return PayloadTransform(ty, "concat", (rng.choice(SUFFIXES),))
        if op == "prepend_slice":
            return PayloadTransform(ty, "prepend_slice", (rng.choice(SLICE_PREFIXES), rng.choice(SUFFIXES)))
        return PayloadTransform(ty, "const", (_rand_plain_str(rng),))
    if ty == T_ZST:
        return PayloadTransform(ty, "id", ())
    if ty == T_NON_RC_REC:
        return PayloadTransform(ty, "bump", (rng.randint(1, 25), rng.randint(1, 17)))
    if ty == T_NON_RC_TAG:
        return PayloadTransform(ty, "flip", (rng.randint(1, 25), rng.randint(1, 17)))
    if ty == T_LIST_STR:
        op = rng.choice(["append", "concat_head"])
        return PayloadTransform(ty, op, (rng.choice(SUFFIXES),))
    if ty == T_RC_REC:
        return PayloadTransform(ty, "bump", (rng.choice(SUFFIXES), rng.randint(1, 40)))
    if ty == T_RC_TAG:
        return PayloadTransform(ty, "flip", (rng.choice(SUFFIXES), rng.randint(1, 40)))
    if ty == T_BOX_STR:
        op = rng.choice(["rebox_concat", "rebox_const", "rebox_slice"])
        if op == "rebox_concat":
            return PayloadTransform(ty, "rebox_concat", (rng.choice(SUFFIXES),))
        if op == "rebox_const":
            return PayloadTransform(ty, "rebox_const", (_rand_plain_str(rng),))
        return PayloadTransform(ty, "rebox_slice", (rng.choice(SLICE_PREFIXES), rng.choice(SUFFIXES)))
    if ty == T_BOX_U64:
        op = rng.choice(["rebox_add", "rebox_const"])
        return PayloadTransform(ty, op, (rng.randint(1, 40),))
    if ty == T_NODE:
        op = rng.choice(["map_suffix", "push_cons"])
        return PayloadTransform(ty, op, (rng.choice(SUFFIXES),))
    raise ValueError(f"unknown ty {ty}")


def _rand_cap_val(rng: random.Random, cap_ty: str) -> Any:
    if cap_ty == CAP_U64:
        return rng.randint(1, 200)
    if cap_ty == CAP_STR:
        return _rand_plain_str(rng)
    if cap_ty == CAP_LIST_U64:
        return tuple(rng.randint(1, 50) for _ in range(rng.randint(1, 3)))
    if cap_ty == CAP_BOX_STR:
        return _rand_plain_str(rng)
    raise ValueError(f"unknown cap_ty {cap_ty}")


# ---------------------------------------------------------------------------
# Compositional Generator
# ---------------------------------------------------------------------------

class Generator:
    def __init__(self, seed: int, *, include_known_alias: bool = False) -> None:
        self.seed = seed
        self.include_known_alias = include_known_alias
        self.rng = random.Random(seed)
        self._vid = 0

    def _fresh_var(self, prefix: str = "v") -> str:
        self._vid += 1
        return f"{prefix}{self._vid}"

    def generate(self) -> Program:
        rng = self.rng

        # 1. Pick a diverse random subset of payload types for this program:
        #    always mix reuse-eligible payloads (scalars, Str, nested Box, non-RC aggregates, ZST)
        #    and owned-unbox payloads (List(Str), RC rec/tag, recursive Node).
        k_elig = rng.randint(4, 7)
        elig_sample = rng.sample(list(REUSE_ELIGIBLE_PAYLOADS), k_elig)
        # Ensure Str or BoxStr appears often to stress RC payloads inside Box!
        if T_STR not in elig_sample and rng.random() < 0.7:
            elig_sample[0] = T_STR
        if T_BOX_STR not in elig_sample and rng.random() < 0.5:
            elig_sample[-1] = T_BOX_STR

        k_owned = rng.randint(2, len(OWNED_UNBOX_PAYLOADS))
        owned_sample = rng.sample(list(OWNED_UNBOX_PAYLOADS), k_owned)
        chosen_types = elig_sample + owned_sample
        rng.shuffle(chosen_types)

        # 2. Compositionally generate BoxWrapperDefs across the chosen types
        wrappers: list[BoxWrapperDef] = []
        wrapper_kinds_base = ["direct_inline", "direct_call", "overwrite", "join_var", "join_if"]
        for idx, ty in enumerate(chosen_types):
            # Generate 1 or 2 wrappers for each type
            n_w = 2 if (idx < 3 and rng.random() < 0.65) else 1
            for j in range(n_w):
                kind = rng.choice([k for k in wrapper_kinds_base if not (ty == T_ZST and k == "join_if")])
                # Keep at least one direct_call or join_var for early reuse-eligible types
                if idx == 0 and j == 0 and ty in REUSE_ELIGIBLE_PAYLOADS:
                    kind = rng.choice(["direct_inline", "direct_call", "join_var"])
                wname = f"upd_{ty.lower()}_{idx}_{j}"
                tr = rand_transform(rng, ty)
                alt = rand_transform(rng, ty) if kind == "join_if" else None
                fresh = rand_payload_lit(rng, ty) if kind in ("overwrite", "join_var") else None
                in_helper = rng.random() < 0.45
                wrappers.append(BoxWrapperDef(
                    name=wname,
                    ty=ty,
                    kind=kind,
                    in_helper=in_helper,
                    transform=tr,
                    alt_transform=alt,
                    fresh_lit=fresh,
                ))

        if self.include_known_alias:
            aty = rng.choice(JOIN_ALIAS_TYPES)
            wrappers.append(BoxWrapperDef(
                name=f"upd_alias_{aty.lower()}",
                ty=aty,
                kind="join_alias",
                in_helper=rng.random() < 0.5,
                transform=rand_transform(rng, aty),
                fresh_lit=rand_payload_lit(rng, aty),
            ))

        # 3. Compositionally generate ErasedRepackDefs (both positive reuse and negative cases!)
        erased_helpers: list[ErasedRepackDef] = []
        # Always include 1-2 positive step_repack / direct_repack helpers with random capture types
        pos_cap_1 = rng.choice(ALL_CAP_TYPES)
        erased_helpers.append(ErasedRepackDef(
            name="er_step_0",
            kind="step_repack",
            cap_ty=pos_cap_1,
            in_helper=rng.random() < 0.5,
            tag_a=f"sa{rng.randint(1, 9)}",
            tag_b=f"sb{rng.randint(1, 9)}",
        ))
        if rng.random() < 0.7:
            pos_cap_2 = rng.choice(ALL_CAP_TYPES)
            erased_helpers.append(ErasedRepackDef(
                name="er_dir_1",
                kind="direct_repack",
                cap_ty=pos_cap_2,
                in_helper=rng.random() < 0.5,
                tag_a=f"da{rng.randint(1, 9)}",
                tag_b=f"db{rng.randint(1, 9)}",
            ))
        # Include 1-2 negative erased-callable repack cases (must NOT unsoundly reuse!)
        neg_kinds = rng.sample(["neg_call_both", "neg_capture_first", "neg_diff_layout"], rng.randint(1, 2))
        for ni, nk in enumerate(neg_kinds):
            erased_helpers.append(ErasedRepackDef(
                name=f"er_neg_{ni}",
                kind=nk,
                cap_ty=rng.choice(ALL_CAP_TYPES),
                in_helper=rng.random() < 0.5,
                tag_a=f"na{ni}",
                tag_b=f"nb{ni}",
            ))

        # 4. Compositionally build `compute` steps manipulating typed box bindings
        steps: list[Step] = []
        live_by_type: dict[str, list[str]] = {}

        def ensure_box(ty: str) -> str:
            existing = live_by_type.get(ty)
            if existing and rng.random() < 0.55:
                return rng.choice(existing)
            v = self._fresh_var("b")
            steps.append(MakeBoxStep(out_var=v, lit=rand_payload_lit(rng, ty), mix_seed=True))
            live_by_type.setdefault(ty, []).append(v)
            return v

        # Call every wrapper at least once (and often twice: once unique, once shared!)
        # Calling each wrapper from 2 sites also keeps `--opt=speed --specialize=yes` from
        # single-use-inlining every wrapper away, so `box_prepare_update` fires cleanly!
        for w in wrappers:
            in1 = ensure_box(w.ty)
            out1 = self._fresh_var("r")
            keep1 = rng.random() < 0.35
            steps.append(ApplyWrapperStep(out_var=out1, wrapper_name=w.name, in_var=in1, keep_in_alive=keep1))
            if not keep1 and in1 in live_by_type.get(w.ty, []):
                # Unique consumption: remove `in1` from pool so it stays genuinely unique (rc == 1)!
                live_by_type[w.ty].remove(in1)
            live_by_type.setdefault(w.ty, []).append(out1)

            # Second call with opposite sharing polarity (exercises BOTH unique rc==1 and shared rc>=2!)
            in2 = ensure_box(w.ty)
            out2 = self._fresh_var("r")
            keep2 = not keep1
            steps.append(ApplyWrapperStep(out_var=out2, wrapper_name=w.name, in_var=in2, keep_in_alive=keep2))
            if not keep2 and in2 in live_by_type.get(w.ty, []):
                live_by_type[w.ty].remove(in2)
            live_by_type.setdefault(w.ty, []).append(out2)

        # Polymorphic `poly_map` instantiations across 2-4 random payload types
        for pty in rng.sample(chosen_types, min(len(chosen_types), rng.randint(2, 4))):
            in_v = ensure_box(pty)
            out_v = self._fresh_var("pm")
            keep = rng.random() < 0.5
            steps.append(ApplyPolyMapStep(
                out_var=out_v,
                ty=pty,
                in_var=in_v,
                transform=rand_transform(rng, pty),
                keep_in_alive=keep,
            ))
            if not keep and in_v in live_by_type.get(pty, []):
                live_by_type[pty].remove(in_v)
            live_by_type.setdefault(pty, []).append(out_v)

        # 1-2 box-update loops (with optional mid-loop shared snapshot!)
        loop_wrappers = [w for w in wrappers if w.kind != "join_alias"]
        for lw in rng.sample(loop_wrappers, min(len(loop_wrappers), rng.randint(1, 2))):
            iters = rng.randint(2, 4)
            take_snap = rng.random() < 0.65
            snap_v = self._fresh_var("snap") if take_snap else None
            out_v = self._fresh_var("lp")
            steps.append(BoxLoopStep(
                out_var=out_v,
                snap_var=snap_v,
                ty=lw.ty,
                wrapper_name=lw.name,
                init_lit=rand_payload_lit(rng, lw.ty),
                iters=iters,
                snap_at=rng.randint(0, iters - 1),
            ))

        # Recursive `Node` loop (exercises recursive Box(Node) updates + optional shared snapshot)
        if T_NODE in chosen_types or rng.random() < 0.6:
            iters = rng.randint(2, 3)
            snap_v = self._fresh_var("nsnap") if rng.random() < 0.6 else None
            steps.append(NodeLoopStep(
                out_var=self._fresh_var("node"),
                snap_var=snap_v,
                init_lit=rand_payload_lit(rng, T_NODE),
                suffix=rng.choice(SUFFIXES),
                iters=iters,
                snap_at=0,
            ))

        # Run every erased-callable repack helper (twice for step_repack so it isn't single-use inlined!)
        for eh in erased_helpers:
            n_calls = 2 if eh.kind == "step_repack" else 1
            for _ in range(n_calls):
                if eh.kind == "neg_diff_layout":
                    c1 = rng.randint(1, 100)
                    c2 = (_rand_plain_str(rng), tuple(rng.randint(1, 40) for _ in range(rng.randint(1, 3))))
                else:
                    c1 = _rand_cap_val(rng, eh.cap_ty)
                    c2 = _rand_cap_val(rng, eh.cap_ty)
                steps.append(RunErasedRepackStep(
                    out_var=self._fresh_var("er"),
                    helper_name=eh.name,
                    cap1=c1,
                    cap2=c2,
                    depth=rng.randint(1, 3),
                ))

        return Program(
            seed=self.seed,
            wrappers=wrappers,
            erased_helpers=erased_helpers,
            steps=steps,
            include_known_alias=self.include_known_alias,
            return_slice=rng.random() < 0.35,
        )


# ---------------------------------------------------------------------------
# Dual-target Roc Emitter (`Helper.roc` + `app.roc` for native and wasm)
# ---------------------------------------------------------------------------

class Emitter:
    def __init__(self, prog: Program) -> None:
        self.prog = prog
        self.wrappers = {w.name: w for w in prog.wrappers}
        self.erased = {h.name: h for h in prog.erased_helpers}

    def _qual(self, name: str, in_helper: bool) -> str:
        return f"Helper.{name}" if in_helper else f"Helper.{name}"

    def roc_type(self, ty: str, in_helper: bool) -> str:
        if ty == T_U64:
            return "U64"
        if ty == T_I128:
            return "I128"
        if ty == T_DEC:
            return "Dec"
        if ty == T_F64:
            return "F64"
        if ty == T_U8X16:
            return "U8x16"
        if ty == T_STR:
            return "Str"
        if ty == T_ZST:
            return "{}"
        if ty == T_NON_RC_REC:
            return self._qual("PairNR", in_helper)
        if ty == T_NON_RC_TAG:
            return self._qual("TagNR", in_helper)
        if ty == T_LIST_STR:
            return "List(Str)"
        if ty == T_RC_REC:
            return self._qual("RecRC", in_helper)
        if ty == T_RC_TAG:
            return self._qual("TagRC", in_helper)
        if ty == T_BOX_STR:
            return "Box(Str)"
        if ty == T_BOX_U64:
            return "Box(U64)"
        if ty == T_NODE:
            return self._qual("Node", in_helper)
        raise ValueError(f"unknown ty {ty}")

    def cap_roc_type(self, cap_ty: str) -> str:
        if cap_ty == CAP_U64:
            return "U64"
        if cap_ty == CAP_STR:
            return "Str"
        if cap_ty == CAP_LIST_U64:
            return "List(U64)"
        if cap_ty == CAP_BOX_STR:
            return "Box(Str)"
        raise ValueError(f"unknown cap_ty {cap_ty}")

    def emit_str_spec(self, spec: Any) -> str:
        if isinstance(spec, tuple) and len(spec) == 3 and spec[0] == "slice":
            _, pfx, body = spec
            return f"Str.drop_prefix(Str.concat({roc_str_lit(pfx)}, {roc_str_lit(body)}), {roc_str_lit(pfx)})"
        return roc_str_lit(str(spec))

    def emit_dec_lit(self, scaled: int) -> str:
        s = ref.fmt_dec(scaled)
        return f"({s}.Dec)" if s.startswith("-") else f"{s}.Dec"

    def emit_i128_lit(self, val: int) -> str:
        return f"({val}.I128)" if val < 0 else f"{val}.I128"

    def emit_lit(self, lit: PayloadLit, in_helper: bool, seed_expr: str | None = None) -> str:
        ty = lit.ty
        v = lit.val
        sd = seed_expr
        if ty == T_U64:
            return f"U64.plus_wrap({v}.U64, {sd})" if sd else f"{v}.U64"
        if ty == T_I128:
            base = self.emit_i128_lit(v)
            return f"I128.plus_wrap({base}, U64.to_i128({sd}))" if sd else base
        if ty == T_DEC:
            return self.emit_dec_lit(v)
        if ty == T_F64:
            bits = f"U64.plus_wrap({v}.U64, {sd})" if sd else f"{v}.U64"
            return f"F64.from_bits({bits})"
        if ty == T_U8X16:
            bits = f"U128.plus_wrap({v}.U128, U64.to_u128({sd}))" if sd else f"{v}.U128"
            return f"U8x16.from_u128_bits({bits})"
        if ty == T_STR:
            return self.emit_str_spec(v)
        if ty == T_ZST:
            return "{}"
        if ty == T_NON_RC_REC:
            a, b = v
            ae = f"U64.plus_wrap({a}.U64, {sd})" if sd else f"{a}.U64"
            return f"{{ a: {ae}, b: {b}.U8 }}"
        if ty == T_NON_RC_TAG:
            tag, x = v
            q = self._qual("TagNR", in_helper)
            if tag == "A":
                xe = f"U64.plus_wrap({x}.U64, {sd})" if sd else f"{x}.U64"
                return f"{q}.A({xe})"
            return f"{q}.B({x}.U8)"
        if ty == T_LIST_STR:
            elems = ", ".join(self.emit_str_spec(s) for s in v)
            return f"[{elems}]"
        if ty == T_RC_REC:
            s, xs = v
            se = self.emit_str_spec(s)
            xse = ", ".join(f"U64.plus_wrap({e}.U64, {sd})" if sd else f"{e}.U64" for e in xs)
            return f"{{ s: {se}, xs: [{xse}] }}"
        if ty == T_RC_TAG:
            tag, x = v
            q = self._qual("TagRC", in_helper)
            if tag == "A":
                return f"{q}.A({self.emit_str_spec(x)})"
            xse = ", ".join(f"U64.plus_wrap({e}.U64, {sd})" if sd else f"{e}.U64" for e in x)
            return f"{q}.B([{xse}])"
        if ty == T_BOX_STR:
            return f"Box.box({self.emit_str_spec(v)})"
        if ty == T_BOX_U64:
            xe = f"U64.plus_wrap({v}.U64, {sd})" if sd else f"{v}.U64"
            return f"Box.box({xe})"
        if ty == T_NODE:
            q = self._qual("Node", in_helper)
            items = list(v)
            expr = f"{q}.Leaf({self.emit_str_spec(items[-1])})"
            for s in reversed(items[:-1]):
                expr = f"{q}.Cons({self.emit_str_spec(s)}, Box.box({expr}))"
            return expr
        raise ValueError(f"unknown ty {ty}")

    def emit_cap_val(self, cap_ty: str, val: Any, seed_expr: str) -> str:
        if cap_ty == CAP_U64:
            return f"U64.plus_wrap({val}.U64, {seed_expr})"
        if cap_ty == CAP_STR:
            return f"Str.concat({roc_str_lit(str(val))}, if {seed_expr} == 0 \"\" else \"!\")"
        if cap_ty == CAP_LIST_U64:
            xs = ", ".join(f"U64.plus_wrap({e}.U64, {seed_expr})" for e in val)
            return f"[{xs}]"
        if cap_ty == CAP_BOX_STR:
            return f"Box.box(Str.concat({roc_str_lit(str(val))}, if {seed_expr} == 0 \"\" else \"!\"))"
        raise ValueError(f"unknown cap_ty {cap_ty}")

    def emit_transform_expr(self, tr: PayloadTransform, var: str, in_helper: bool) -> str:
        ty = tr.ty
        op = tr.op
        p = tr.params
        if ty == T_U64:
            if op == "add":
                return f"U64.plus_wrap({var}, {p[0]}.U64)"
            if op == "mul_add":
                return f"U64.plus_wrap({var} * {p[0]}.U64, {p[1]}.U64)"
            if op == "branch":
                thresh, a, b = p
                return f"if {var} > {thresh}.U64 U64.plus_wrap({var}, {a}.U64) else U64.plus_wrap({var} * 2.U64, {b}.U64)"
        elif ty == T_I128:
            k = self.emit_i128_lit(p[0])
            if op == "add":
                return f"I128.plus_wrap({var}, {k})"
            if op == "neg_add":
                return f"I128.plus_wrap(I128.minus_wrap(0.I128, {var}), {k})"
        elif ty == T_DEC:
            k = self.emit_dec_lit(p[0])
            if op == "add":
                return f"({var} + {k})"
            if op == "neg_add":
                return f"((0.0.Dec - {var}) + {k})"
        elif ty == T_F64:
            if op == "add":
                return f"({var} + F64.from_bits({p[0]}.U64))"
            if op == "mul_add":
                return f"(({var} * F64.from_bits({p[0]}.U64)) + F64.from_bits({p[1]}.U64))"
        elif ty == T_U8X16:
            if op == "plus_splat":
                return f"U8x16.plus_wrap({var}, U8x16.splat({p[0]}.U8))"
            if op == "xor_const":
                return f"U8x16.bitwise_xor({var}, U8x16.from_u128_bits({p[0]}.U128))"
        elif ty == T_STR:
            if op == "concat":
                return f"Str.concat({var}, {roc_str_lit(p[0])})"
            if op == "prepend_slice":
                pfx, suf = p
                return f"Str.drop_prefix(Str.concat({roc_str_lit(pfx)}, Str.concat({var}, {roc_str_lit(suf)})), {roc_str_lit(pfx)})"
            if op == "const":
                return roc_str_lit(p[0])
        elif ty == T_ZST:
            return var
        elif ty == T_NON_RC_REC:
            return f"{{ a: U64.plus_wrap({var}.a, {p[0]}.U64), b: U8.plus_wrap({var}.b, {p[1]}.U8) }}"
        elif ty == T_NON_RC_TAG:
            q = self._qual("TagNR", in_helper)
            return (
                f"match {var} {{ "
                f"A(nv) => {q}.B(U8.plus_wrap(U64.to_u8_wrap(nv), {p[1]}.U8)), "
                f"B(bv) => {q}.A(U64.plus_wrap(U8.to_u64(bv), {p[0]}.U64)) "
                f"}}"
            )
        elif ty == T_LIST_STR:
            if op == "append":
                return f"List.append({var}, {roc_str_lit(p[0])})"
            if op == "concat_head":
                s = roc_str_lit(p[0])
                return f"match {var} {{ [hv, .. as restv] => List.concat([Str.concat(hv, {s})], restv), [] => [{s}] }}"
        elif ty == T_RC_REC:
            return f"{{ s: Str.concat({var}.s, {roc_str_lit(p[0])}), xs: List.append({var}.xs, {p[1]}.U64) }}"
        elif ty == T_RC_TAG:
            q = self._qual("TagRC", in_helper)
            return (
                f"match {var} {{ "
                f"A(sv) => {q}.B([Str.count_utf8_bytes(sv), {p[1]}.U64]), "
                f"B(xsv) => {q}.A(Str.concat(\"len=\", Str.concat(U64.to_str(List.len(xsv)), Str.concat(\":\", {roc_str_lit(p[0])})))) "
                f"}}"
            )
        elif ty == T_BOX_STR:
            if op == "rebox_concat":
                return f"Box.box(Str.concat(Box.unbox({var}), {roc_str_lit(p[0])}))"
            if op == "rebox_const":
                return f"Box.box({roc_str_lit(p[0])})"
            if op == "rebox_slice":
                pfx, suf = p
                return f"Box.box(Str.drop_prefix(Str.concat({roc_str_lit(pfx)}, Str.concat(Box.unbox({var}), {roc_str_lit(suf)})), {roc_str_lit(pfx)}))"
        elif ty == T_BOX_U64:
            if op == "rebox_add":
                return f"Box.box(U64.plus_wrap(Box.unbox({var}), {p[0]}.U64))"
            if op == "rebox_const":
                return f"Box.box({p[0]}.U64)"
        elif ty == T_NODE:
            mn = self._qual("map_node", in_helper)
            qn = self._qual("Node", in_helper)
            if op == "map_suffix":
                return f"{mn}({var}, {roc_str_lit(p[0])})"
            if op == "push_cons":
                return f"{qn}.Cons({roc_str_lit(p[0])}, Box.box({var}))"
        raise ValueError(f"unsupported transform ({ty}, {op}, {p})")

    def emit_branch_cond(self, ty: str, var: str) -> str:
        if ty == T_U64:
            return f"U64.rem_by({var}, 2.U64) == 0.U64"
        if ty == T_I128:
            return f"{var} >= 0.I128"
        if ty == T_DEC:
            return f"{var} >= 0.0.Dec"
        if ty == T_F64:
            return f"U64.rem_by(F64.to_bits({var}), 2.U64) == 0.U64"
        if ty == T_U8X16:
            return f"(U8x16.to_u128_bits({var}) % 2.U128) == 0.U128"
        if ty == T_STR:
            return f"Str.count_utf8_bytes({var}) > 4.U64"
        if ty == T_ZST:
            return "Bool.True"
        if ty == T_NON_RC_REC:
            return f"U64.rem_by({var}.a, 2.U64) == 0.U64"
        if ty == T_NON_RC_TAG:
            return f"match {var} {{ A(_) => Bool.True, B(_) => Bool.False }}"
        if ty == T_LIST_STR:
            return f"List.len({var}) > 1.U64"
        if ty == T_RC_REC:
            return f"List.len({var}.xs) > 1.U64"
        if ty == T_RC_TAG:
            return f"match {var} {{ A(_) => Bool.True, B(_) => Bool.False }}"
        if ty == T_BOX_STR:
            return f"Str.count_utf8_bytes(Box.unbox({var})) > 4.U64"
        if ty == T_BOX_U64:
            return f"U64.rem_by(Box.unbox({var}), 2.U64) == 0.U64"
        if ty == T_NODE:
            return f"match {var} {{ Cons(_, _) => Bool.True, Leaf(_) => Bool.False }}"
        return "Bool.True"

    def emit_join_alias_body(self, ty: str) -> str:
        if ty == T_U64:
            return "U64.plus_wrap(U64.plus_wrap(x, Box.unbox(b)), 7.U64)"
        if ty == T_I128:
            return "I128.plus_wrap(I128.plus_wrap(x, Box.unbox(b)), 7.I128)"
        if ty == T_STR:
            return 'Str.concat(x, Str.concat("|", Box.unbox(b)))'
        if ty == T_BOX_STR:
            return 'Box.box(Str.concat(Box.unbox(x), Str.concat("+", Box.unbox(Box.unbox(b)))))'
        if ty == T_BOX_U64:
            return "Box.box(U64.plus_wrap(U64.plus_wrap(Box.unbox(x), Box.unbox(Box.unbox(b))), 3.U64))"
        if ty == T_NON_RC_REC:
            return "{ a: U64.plus_wrap(U64.plus_wrap(x.a, Box.unbox(b).a), 1.U64), b: U8.plus_wrap(U8.plus_wrap(x.b, Box.unbox(b).b), 1.U8) }"
        raise ValueError(f"unsupported join_alias ty {ty}")

    def emit_wrapper(self, w: BoxWrapperDef) -> str:
        inh = w.in_helper
        rty = self.roc_type(w.ty, inh)
        lines: list[str] = []

        if w.kind == "direct_inline":
            xparam = "_x" if (w.ty == T_STR and w.transform.op == "const") or (w.ty == T_BOX_STR and w.transform.op == "rebox_const") or (w.ty == T_BOX_U64 and w.transform.op == "rebox_const") else "x"
            body = self.emit_transform_expr(w.transform, xparam, inh)
            lines.append(f"{w.name} : Box({rty}) -> Box({rty})")
            lines.append(f"{w.name} = |b| {{")
            lines.append(f"\t{xparam} = Box.unbox(b)")
            lines.append(f"\tBox.box({body})")
            lines.append("}")
        elif w.kind == "direct_call":
            sname = f"{w.name}_step"
            sref = f"Helper.{sname}" if inh else sname
            xparam = "_x" if (w.ty == T_STR and w.transform.op == "const") or (w.ty == T_BOX_STR and w.transform.op == "rebox_const") or (w.ty == T_BOX_U64 and w.transform.op == "rebox_const") else "x"
            body = self.emit_transform_expr(w.transform, xparam, inh)
            lines.append(f"{sname} : {rty} -> {rty}")
            lines.append(f"{sname} = |{xparam}| {body}")
            lines.append("")
            lines.append(f"{w.name} : Box({rty}) -> Box({rty})")
            lines.append(f"{w.name} = |b| Box.box({sref}(Box.unbox(b)))")
        elif w.kind == "overwrite":
            assert w.fresh_lit is not None
            fresh = self.emit_lit(w.fresh_lit, inh)
            lines.append(f"{w.name} : Box({rty}) -> Box({rty})")
            lines.append(f"{w.name} = |b| {{")
            lines.append("\t_ = Box.unbox(b)")
            lines.append(f"\tBox.box({fresh})")
            lines.append("}")
        elif w.kind == "join_var":
            assert w.fresh_lit is not None
            sname = f"{w.name}_step"
            sref = f"Helper.{sname}" if inh else sname
            xparam = "_x" if (w.ty == T_STR and w.transform.op == "const") or (w.ty == T_BOX_STR and w.transform.op == "rebox_const") or (w.ty == T_BOX_U64 and w.transform.op == "rebox_const") else "x"
            body = self.emit_transform_expr(w.transform, xparam, inh)
            init_e = self.emit_lit(w.fresh_lit, inh)
            lines.append(f"{sname} : {rty} -> {rty}")
            lines.append(f"{sname} = |{xparam}| {body}")
            lines.append("")
            lines.append(f"{w.name} : Box({rty}) -> Box({rty})")
            lines.append(f"{w.name} = |b| {{")
            lines.append("\tx = Box.unbox(b)")
            lines.append(f"\tvar $y = {init_e}")
            lines.append(f"\t$y = {sref}(x)")
            lines.append("\tBox.box($y)")
            lines.append("}")
        elif w.kind == "join_if":
            assert w.alt_transform is not None
            sa = f"{w.name}_a"
            sb = f"{w.name}_b"
            saref = f"Helper.{sa}" if inh else sa
            sbref = f"Helper.{sb}" if inh else sb
            pa = "_x" if (w.ty == T_STR and w.transform.op == "const") or (w.ty == T_BOX_STR and w.transform.op == "rebox_const") or (w.ty == T_BOX_U64 and w.transform.op == "rebox_const") else "x"
            pb = "_x" if (w.ty == T_STR and w.alt_transform.op == "const") or (w.ty == T_BOX_STR and w.alt_transform.op == "rebox_const") or (w.ty == T_BOX_U64 and w.alt_transform.op == "rebox_const") else "x"
            lines.append(f"{sa} : {rty} -> {rty}")
            lines.append(f"{sa} = |{pa}| {self.emit_transform_expr(w.transform, pa, inh)}")
            lines.append("")
            lines.append(f"{sb} : {rty} -> {rty}")
            lines.append(f"{sb} = |{pb}| {self.emit_transform_expr(w.alt_transform, pb, inh)}")
            lines.append("")
            lines.append(f"{w.name} : Box({rty}) -> Box({rty})")
            lines.append(f"{w.name} = |b| {{")
            lines.append("\tx = Box.unbox(b)")
            lines.append(f"\tBox.box(if {self.emit_branch_cond(w.ty, 'x')} {saref}(x) else {sbref}(x))")
            lines.append("}")
        elif w.kind == "join_alias":
            assert w.fresh_lit is not None
            bname = f"{w.name}_both"
            bref = f"Helper.{bname}" if inh else bname
            init_e = self.emit_lit(w.fresh_lit, inh)
            lines.append(f"{bname} : {rty}, Box({rty}) -> {rty}")
            lines.append(f"{bname} = |x, b| {self.emit_join_alias_body(w.ty)}")
            lines.append("")
            lines.append(f"{w.name} : Box({rty}) -> Box({rty})")
            lines.append(f"{w.name} = |b| {{")
            lines.append("\tx = Box.unbox(b)")
            lines.append(f"\tvar $y = {init_e}")
            lines.append(f"\t$y = {bref}(x, b)")
            lines.append("\tBox.box($y)")
            lines.append("}")
        else:
            raise ValueError(f"unknown wrapper kind {w.kind}")
        return "\n".join(lines)

    def _emit_cap_to_str(self, cap_ty: str, cvar: str, xvar: str, in_helper: bool) -> str:
        if cap_ty == CAP_U64:
            return f"U64.to_str(U64.plus_wrap({cvar}, {xvar}))"
        if cap_ty == CAP_STR:
            return f'Str.concat({cvar}, Str.concat("#", U64.to_str({xvar})))'
        if cap_ty == CAP_LIST_U64:
            sl = self._qual("sum_u64", in_helper)
            return (
                f'Str.concat("L", Str.concat(U64.to_str(List.len({cvar})), '
                f'Str.concat(":", U64.to_str(U64.plus_wrap({sl}({cvar}), {xvar})))))'
            )
        if cap_ty == CAP_BOX_STR:
            return f'Str.concat("B(", Str.concat(Box.unbox({cvar}), Str.concat(")#", U64.to_str({xvar}))))'
        raise ValueError(f"unknown cap_ty {cap_ty}")

    def _emit_bump_cap(self, cap_ty: str, cvar: str) -> str:
        if cap_ty == CAP_U64:
            return f"U64.plus_wrap({cvar}, 1.U64)"
        if cap_ty == CAP_STR:
            return f'Str.concat({cvar}, "!")'
        if cap_ty == CAP_LIST_U64:
            return f"List.append({cvar}, List.len({cvar}))"
        if cap_ty == CAP_BOX_STR:
            return f'Box.box(Str.concat(Box.unbox({cvar}), "!"))'
        raise ValueError(f"unknown cap_ty {cap_ty}")

    def emit_erased_helper(self, h: ErasedRepackDef) -> str:
        inh = h.in_helper
        cty = self.cap_roc_type(h.cap_ty)
        step_ty = self._qual("Step", inh)
        ta = roc_str_lit(h.tag_a + ":")
        tb = roc_str_lit(h.tag_b + ":")
        lines: list[str] = []

        if h.kind == "step_repack":
            s1 = self._emit_cap_to_str(h.cap_ty, "c1", "0.U64", inh)
            s2 = self._emit_cap_to_str(h.cap_ty, "c2", "0.U64", inh)
            b1 = self._emit_bump_cap(h.cap_ty, "c1")
            b2 = self._emit_bump_cap(h.cap_ty, "c2")
            self_ref = f"Helper.{h.name}" if inh else h.name
            lines.append(f"{h.name} : {cty}, {cty} -> Box(U64 -> {step_ty})")
            lines.append(f"{h.name} = |c1, c2| {{")
            lines.append(f"\t_f1 : Box(U64 -> {step_ty})")
            lines.append(f"\t_f1 = Box.box(|k| if k == 0.U64 {step_ty}.Done(Str.concat({ta}, {s1})) else {step_ty}.Next({self_ref}(c1, {b1})))")
            lines.append(f"\tf2 : Box(U64 -> {step_ty})")
            lines.append(f"\tf2 = Box.box(|k| if k == 0.U64 {step_ty}.Done(Str.concat({tb}, {s2})) else {step_ty}.Next({self_ref}(c2, {b2})))")
            lines.append("\tf2")
            lines.append("}")
        elif h.kind == "direct_repack":
            s1 = self._emit_cap_to_str(h.cap_ty, "c1", "x", inh)
            s2 = self._emit_cap_to_str(h.cap_ty, "c2", "x", inh)
            lines.append(f"{h.name} : {cty}, {cty} -> Box(U64 -> Str)")
            lines.append(f"{h.name} = |c1, c2| {{")
            lines.append("\t_f1 : Box(U64 -> Str)")
            lines.append(f"\t_f1 = Box.box(|x| Str.concat({ta}, {s1}))")
            lines.append("\tf2 : Box(U64 -> Str)")
            lines.append(f"\tf2 = Box.box(|x| Str.concat({tb}, {s2}))")
            lines.append("\tf2")
            lines.append("}")
        elif h.kind == "neg_call_both":
            s1 = self._emit_cap_to_str(h.cap_ty, "c1", "x", inh)
            s2 = self._emit_cap_to_str(h.cap_ty, "c2", "x", inh)
            lines.append(f"{h.name} : {cty}, {cty}, U64 -> Str")
            lines.append(f"{h.name} = |c1, c2, d| {{")
            lines.append("\tf1 : Box(U64 -> Str)")
            lines.append(f"\tf1 = Box.box(|x| Str.concat({ta}, {s1}))")
            lines.append("\tf2 : Box(U64 -> Str)")
            lines.append(f"\tf2 = Box.box(|x| Str.concat({tb}, {s2}))")
            lines.append('\tStr.concat(Box.unbox(f1)(d), Str.concat("+", Box.unbox(f2)(U64.plus_wrap(d, 1.U64))))')
            lines.append("}")
        elif h.kind == "neg_capture_first":
            s1 = self._emit_cap_to_str(h.cap_ty, "c1", "x", inh)
            s2 = self._emit_cap_to_str(h.cap_ty, "c2", "x", inh)
            lines.append(f"{h.name} : {cty}, {cty} -> Box(U64 -> Str)")
            lines.append(f"{h.name} = |c1, c2| {{")
            lines.append("\tf1 : Box(U64 -> Str)")
            lines.append(f"\tf1 = Box.box(|x| Str.concat({ta}, {s1}))")
            lines.append("\tf2 : Box(U64 -> Str)")
            lines.append(f'\tf2 = Box.box(|x| Str.concat(Str.concat({tb}, {s2}), Str.concat("<-", Box.unbox(f1)(U64.plus_wrap(x, 1.U64)))))')
            lines.append("\tf2")
            lines.append("}")
        elif h.kind == "neg_diff_layout":
            rrc = self._qual("RecRC", inh)
            sl = self._qual("sum_u64", inh)
            lines.append(f"{h.name} : U64, {rrc} -> Box(U64 -> Str)")
            lines.append(f"{h.name} = |c1, c2| {{")
            lines.append("\t_f1 : Box(U64 -> Str)")
            lines.append(f"\t_f1 = Box.box(|x| Str.concat({ta}, U64.to_str(U64.plus_wrap(c1, x))))")
            lines.append("\tf2 : Box(U64 -> Str)")
            lines.append(
                f'\tf2 = Box.box(|x| Str.concat({tb}, Str.concat(c2.s, Str.concat(":", '
                f'Str.concat(U64.to_str(List.len(c2.xs)), Str.concat(":", U64.to_str(U64.plus_wrap({sl}(c2.xs), x))))))))'
            )
            lines.append("\tf2")
            lines.append("}")
        else:
            raise ValueError(f"unknown erased kind {h.kind}")
        return "\n".join(lines)

    def emit_fmt_expr(self, ty: str, box_var: str) -> str:
        x = f"Box.unbox({box_var})"
        if ty == T_U64:
            return f"U64.to_str({x})"
        if ty == T_I128:
            return f"I128.to_str({x})"
        if ty == T_DEC:
            return f"Dec.to_str({x})"
        if ty == T_F64:
            return f"U64.to_str(F64.to_bits({x}))"
        if ty == T_U8X16:
            return f"U128.to_str(U8x16.to_u128_bits({x}))"
        if ty == T_STR:
            return f'Helper.fmt_str({x})'
        if ty == T_ZST:
            return f'{{ _ = {x}\n\t"{{}}" }}'
        if ty == T_NON_RC_REC:
            return f"Helper.fmt_pair_nr({x})"
        if ty == T_NON_RC_TAG:
            return f"Helper.fmt_tag_nr({x})"
        if ty == T_LIST_STR:
            return f"Helper.fmt_list_str({x})"
        if ty == T_RC_REC:
            return f"Helper.fmt_rec_rc({x})"
        if ty == T_RC_TAG:
            return f"Helper.fmt_tag_rc({x})"
        if ty == T_BOX_STR:
            return f"Helper.fmt_box_str({x})"
        if ty == T_BOX_U64:
            return f'Str.concat("BU(", Str.concat(U64.to_str(Box.unbox({x})), ")"))'
        if ty == T_NODE:
            return f"Helper.fmt_node({x})"
        raise ValueError(f"unknown ty {ty}")

    def _emit_helper_roc(self) -> str:
        body: list[str] = [
            "PairNR : { a : U64, b : U8 }",
            "TagNR := [A(U64), B(U8)]",
            "RecRC : { s : Str, xs : List(U64) }",
            "TagRC := [A(Str), B(List(U64))]",
            "Node := [Leaf(Str), Cons(Str, Box(Node))]",
            "Step := [Done(Str), Next(Box(U64 -> Step))]",
            "",
            "poly_map : Box(a), (a -> a) -> Box(a)",
            "poly_map = |b, f| Box.box(f(Box.unbox(b)))",
            "",
            "map_node : Node, Str -> Node",
            "map_node = |node, suf|",
            "\tmatch node {",
            "\t\tLeaf(s) => Helper.Node.Leaf(Str.concat(s, suf))",
            "\t\tCons(s, rest) => Helper.Node.Cons(Str.concat(s, suf), Helper.upd_box_node(rest, suf))",
            "\t}",
            "",
            "upd_box_node : Box(Node), Str -> Box(Node)",
            "upd_box_node = |bn, suf| Box.box(Helper.map_node(Box.unbox(bn), suf))",
            "",
            "run_step : Box(U64 -> Step), U64 -> Str",
            "run_step = |bf, k|",
            "\tmatch Box.unbox(bf)(k) {",
            "\t\tDone(s) => s",
            "\t\tNext(g) => Helper.run_step(g, if k > 0.U64 k - 1.U64 else 0.U64)",
            "\t}",
            "",
            "sum_u64 : List(U64) -> U64",
            "sum_u64 = |xs| {",
            "\tvar $acc = 0.U64",
            "\tfor x in xs {",
            "\t\t$acc = U64.plus_wrap($acc, x)",
            "\t}",
            "\t$acc",
            "}",
            "",
            "fmt_str : Str -> Str",
            'fmt_str = |s| Str.concat("S(", Str.concat(U64.to_str(Str.count_utf8_bytes(s)), Str.concat("):", s)))',
            "",
            "fmt_pair_nr : PairNR -> Str",
            'fmt_pair_nr = |p| Str.concat("PNR(", Str.concat(U64.to_str(p.a), Str.concat(",", Str.concat(U8.to_str(p.b), ")"))))',
            "",
            "fmt_tag_nr : TagNR -> Str",
            "fmt_tag_nr = |t|",
            "\tmatch t {",
            '\t\tA(n) => Str.concat("TNR.A(", Str.concat(U64.to_str(n), ")"))',
            '\t\tB(b) => Str.concat("TNR.B(", Str.concat(U8.to_str(b), ")"))',
            "\t}",
            "",
            "fmt_list_str : List(Str) -> Str",
            'fmt_list_str = |xs| Str.concat("LS(", Str.concat(U64.to_str(List.len(xs)), Str.concat("):[", Str.concat(Str.join_with(xs, ","), "]"))))',
            "",
            "fmt_rec_rc : RecRC -> Str",
            'fmt_rec_rc = |r| Str.concat("RRC(", Str.concat(r.s, Str.concat("|", Str.concat(Str.join_with(List.map(r.xs, U64.to_str), ","), ")"))))',
            "",
            "fmt_tag_rc : TagRC -> Str",
            "fmt_tag_rc = |t|",
            "\tmatch t {",
            '\t\tA(s) => Str.concat("TRC.A(", Str.concat(s, ")"))',
            '\t\tB(xs) => Str.concat("TRC.B([", Str.concat(Str.join_with(List.map(xs, U64.to_str), ","), "])"))',
            "\t}",
            "",
            "fmt_box_str : Box(Str) -> Str",
            "fmt_box_str = |bs| {",
            "\ts = Box.unbox(bs)",
            '\tStr.concat("BS(", Str.concat(U64.to_str(Str.count_utf8_bytes(s)), Str.concat("):", s)))',
            "}",
            "",
            "fmt_node : Node -> Str",
            "fmt_node = |n|",
            "\tmatch n {",
            '\t\tLeaf(s) => Str.concat("Leaf(", Str.concat(s, ")"))',
            '\t\tCons(s, rest) => Str.concat("Cons(", Str.concat(s, Str.concat(",", Str.concat(Helper.fmt_node(Box.unbox(rest)), ")"))))',
            "\t}",
            "",
        ]
        for w in self.prog.wrappers:
            if w.in_helper:
                body.extend(self.emit_wrapper(w).splitlines())
                body.append("")
        for h in self.prog.erased_helpers:
            if h.in_helper:
                body.extend(self.emit_erased_helper(h).splitlines())
                body.append("")

        indented = [("\t" + ln if ln else "") for ln in body]
        return "Helper :: [].{\n" + "\n".join(indented) + "\n}\n"

    def _emit_app_roc(self, target: str) -> str:
        parts: list[str] = []
        if target == "wasm":
            parts.append('app [main!] { pf: platform "./platform/main.roc" }')
            parts.append("")
        parts.append("import Helper")
        parts.append("")

        for w in self.prog.wrappers:
            if not w.in_helper:
                parts.append(self.emit_wrapper(w))
                parts.append("")
        for h in self.prog.erased_helpers:
            if not h.in_helper:
                parts.append(self.emit_erased_helper(h))
                parts.append("")

        # Build `compute : U64 -> Str`
        env_types: dict[str, str] = {}
        obs_order: list[str] = []
        body_lines: list[str] = []

        def track(v: str, ty: str, observe: bool = True) -> None:
            env_types[v] = ty
            if observe and v not in obs_order:
                obs_order.append(v)

        for st in self.prog.steps:
            if isinstance(st, MakeBoxStep):
                lit_e = self.emit_lit(st.lit, False, "seed" if st.mix_seed else None)
                rty = self.roc_type(st.lit.ty, False)
                body_lines.append(f"\t{st.out_var} : Box({rty})")
                body_lines.append(f"\t{st.out_var} = Box.box({lit_e})")
                track(st.out_var, st.lit.ty, observe=False)
            elif isinstance(st, ApplyWrapperStep):
                w = self.wrappers[st.wrapper_name]
                wref = f"Helper.{w.name}" if w.in_helper else w.name
                body_lines.append(f"\t{st.out_var} = {wref}({st.in_var})")
                if st.keep_in_alive and st.in_var not in obs_order:
                    obs_order.append(st.in_var)
                track(st.out_var, w.ty, observe=True)
            elif isinstance(st, ApplyPolyMapStep):
                xparam = "_x" if (st.ty == T_STR and st.transform.op == "const") or (st.ty == T_BOX_STR and st.transform.op == "rebox_const") or (st.ty == T_BOX_U64 and st.transform.op == "rebox_const") else "x"
                tr_e = self.emit_transform_expr(st.transform, xparam, False)
                body_lines.append(f"\t{st.out_var} = Helper.poly_map({st.in_var}, |{xparam}| {tr_e})")
                if st.keep_in_alive and st.in_var not in obs_order:
                    obs_order.append(st.in_var)
                track(st.out_var, st.ty, observe=True)
            elif isinstance(st, BoxLoopStep):
                w = self.wrappers[st.wrapper_name]
                wref = f"Helper.{w.name}" if w.in_helper else w.name
                init_e = self.emit_lit(st.init_lit, False, "seed")
                idx_v = f"$i_{st.out_var}"
                cur_v = f"$b_{st.out_var}"
                body_lines.append(f"\tvar {cur_v} = Box.box({init_e})")
                if st.snap_var is not None:
                    sn_v = f"$sn_{st.out_var}"
                    body_lines.append(f"\tvar {sn_v} = {cur_v}")
                body_lines.append(f"\tvar {idx_v} = 0.U64")
                body_lines.append(f"\twhile {idx_v} < {st.iters}.U64 {{")
                body_lines.append(f"\t\t{cur_v} = {wref}({cur_v})")
                if st.snap_var is not None:
                    body_lines.append(f"\t\tif {idx_v} == {st.snap_at}.U64 {{")
                    body_lines.append(f"\t\t\t{sn_v} = {cur_v}")
                    body_lines.append("\t\t}")
                body_lines.append(f"\t\t{idx_v} = {idx_v} + 1.U64")
                body_lines.append("\t}")
                if st.snap_var is not None:
                    body_lines.append(f"\t{st.snap_var} = {sn_v}")
                    track(st.snap_var, st.ty, observe=True)
                body_lines.append(f"\t{st.out_var} = {cur_v}")
                track(st.out_var, st.ty, observe=True)
            elif isinstance(st, NodeLoopStep):
                init_e = self.emit_lit(st.init_lit, False, "seed")
                idx_v = f"$i_{st.out_var}"
                cur_v = f"$n_{st.out_var}"
                body_lines.append(f"\tvar {cur_v} = Box.box({init_e})")
                if st.snap_var is not None:
                    sn_v = f"$sn_{st.out_var}"
                    body_lines.append(f"\tvar {sn_v} = {cur_v}")
                body_lines.append(f"\tvar {idx_v} = 0.U64")
                body_lines.append(f"\twhile {idx_v} < {st.iters}.U64 {{")
                body_lines.append(f"\t\t{cur_v} = Helper.upd_box_node({cur_v}, {roc_str_lit(st.suffix)})")
                if st.snap_var is not None:
                    body_lines.append(f"\t\tif {idx_v} == {st.snap_at}.U64 {{")
                    body_lines.append(f"\t\t\t{sn_v} = {cur_v}")
                    body_lines.append("\t\t}")
                body_lines.append(f"\t\t{idx_v} = {idx_v} + 1.U64")
                body_lines.append("\t}")
                if st.snap_var is not None:
                    body_lines.append(f"\t{st.snap_var} = {sn_v}")
                    track(st.snap_var, T_NODE, observe=True)
                body_lines.append(f"\t{st.out_var} = {cur_v}")
                track(st.out_var, T_NODE, observe=True)
            elif isinstance(st, RunErasedRepackStep):
                h = self.erased[st.helper_name]
                href = f"Helper.{h.name}" if h.in_helper else h.name
                if h.kind == "neg_diff_layout":
                    c1e = f"U64.plus_wrap({st.cap1}.U64, seed)"
                    s, xs = st.cap2
                    xse = ", ".join(f"U64.plus_wrap({e}.U64, seed)" for e in xs)
                    c2e = f"{{ s: {roc_str_lit(s)}, xs: [{xse}] }}"
                else:
                    c1e = self.emit_cap_val(h.cap_ty, st.cap1, "seed")
                    c2e = self.emit_cap_val(h.cap_ty, st.cap2, "seed")
                if h.kind == "step_repack":
                    body_lines.append(f"\t{st.out_var} = Helper.run_step({href}({c1e}, {c2e}), {st.depth}.U64)")
                elif h.kind == "neg_call_both":
                    body_lines.append(f"\t{st.out_var} = {href}({c1e}, {c2e}, {st.depth}.U64)")
                else:
                    body_lines.append(f"\t{st.out_var} = Box.unbox({href}({c1e}, {c2e}))({st.depth}.U64)")
                track(st.out_var, "__RAW_STR__", observe=True)

        # Render every observed variable
        rendered: list[str] = []
        for idx, var in enumerate(obs_order):
            ty = env_types[var]
            lv = f"ln_{idx}"
            if ty == "__RAW_STR__":
                body_lines.append(f'\t{lv} = Str.concat({roc_str_lit(var + "=")}, {var})')
            else:
                fmt_e = self.emit_fmt_expr(ty, var)
                body_lines.append(f'\t{lv} = Str.concat({roc_str_lit(var + "=")}, {fmt_e})')
            rendered.append(lv)

        uses_seed = any("seed" in ln for ln in body_lines)
        seed_param = "seed" if uses_seed else "_seed"
        parts.append("compute : U64 -> Str")
        parts.append(f"compute = |{seed_param}| {{")
        parts.extend(body_lines)
        parts.append(f"\tlines = [{', '.join(rendered)}]")
        if self.prog.return_slice:
            parts.append('\tjoined = Str.concat("BRHDR:", Str.join_with(lines, "\\n"))')
            parts.append('\tStr.drop_prefix(joined, "BRHDR:")')
        else:
            parts.append('\tStr.join_with(lines, "\\n")')
        parts.append("}")
        parts.append("")

        if target == "wasm":
            parts.append("main! : U64 => Str")
            parts.append("main! = |seed| compute(seed)")
        else:
            parts.append("main! = |args| {")
            parts.append("\tseed = List.len(args) * 0.U64")
            parts.append('\techo!(Str.concat(compute(seed), "\\u(001e)END"))')
            parts.append("\tOk({})")
            parts.append("}")

        return "\n".join(parts) + "\n"

    def files(self, target: str) -> dict[str, str]:
        return {
            "Helper.roc": self._emit_helper_roc(),
            "app.roc": self._emit_app_roc(target),
        }


def generate(seed: int, *, include_known_alias: bool = False) -> Program:
    return Generator(seed, include_known_alias=include_known_alias).generate()


def clone_program(prog: Program) -> Program:
    return copy.deepcopy(prog)


# ---------------------------------------------------------------------------
# AST Reducer (delta-debugging candidates for automatic minimization)
# ---------------------------------------------------------------------------

def prune_unused_defs(prog: Program) -> Program:
    """Remove unused MakeBoxSteps, wrappers, and erased_helpers."""
    used_vars: set[str] = set()
    for st in prog.steps:
        used_vars.update(_step_used_vars(st))
    prog.steps = [
        st for st in prog.steps
        if not isinstance(st, MakeBoxStep) or st.out_var in used_vars
    ]
    used_w: set[str] = set()
    used_e: set[str] = set()
    for st in prog.steps:
        if isinstance(st, (ApplyWrapperStep, BoxLoopStep)):
            used_w.add(st.wrapper_name)
        elif isinstance(st, RunErasedRepackStep):
            used_e.add(st.helper_name)
    prog.wrappers = [w for w in prog.wrappers if w.name in used_w]
    prog.erased_helpers = [h for h in prog.erased_helpers if h.name in used_e]
    return prog


def _step_defined_vars(st: Step) -> set[str]:
    if isinstance(st, (BoxLoopStep, NodeLoopStep)):
        out = {st.out_var}
        if st.snap_var is not None:
            out.add(st.snap_var)
        return out
    return {st.out_var}


def _step_used_vars(st: Step) -> set[str]:
    if isinstance(st, (ApplyWrapperStep, ApplyPolyMapStep)):
        return {st.in_var}
    return set()


def _drop_step_closure(steps: list[Step], drop_idx: int) -> list[Step]:
    """Drop step `drop_idx` plus any downstream steps depending on its defined vars."""
    removed_vars = _step_defined_vars(steps[drop_idx])
    kept: list[Step] = []
    for idx, st in enumerate(steps):
        if idx == drop_idx:
            continue
        if _step_used_vars(st) & removed_vars:
            removed_vars = removed_vars | _step_defined_vars(st)
            continue
        kept.append(st)
    return kept


def reduce_candidates(prog: Program) -> list[Program]:
    """Yield smaller valid Program variants in coarsest-to-finest order."""
    cands: list[Program] = []

    # 1. Drop return_slice if enabled
    if prog.return_slice:
        p = clone_program(prog)
        p.return_slice = False
        cands.append(p)

    # 2. Coarse chunk drops (first half / second half)
    n = len(prog.steps)
    if n >= 6:
        mid = n // 2
        # Try keeping only first half
        p1 = clone_program(prog)
        p1.steps = p1.steps[:mid]
        if p1.steps:
            cands.append(prune_unused_defs(p1))

    # 3. Single step drops (with dependency closure)
    for idx in range(n - 1, -1, -1):
        new_steps = _drop_step_closure(prog.steps, idx)
        if not new_steps or len(new_steps) == n:
            continue
        # Ensure at least one observable step remains
        if not any(not isinstance(s, MakeBoxStep) for s in new_steps):
            continue
        p = clone_program(prog)
        p.steps = new_steps
        cands.append(prune_unused_defs(p))

    # 4. Shrink loop iteration counts / remove snapshots / shrink depth
    for idx, st in enumerate(prog.steps):
        if isinstance(st, BoxLoopStep):
            if st.snap_var is not None:
                p = clone_program(prog)
                p.steps[idx] = BoxLoopStep(st.out_var, None, st.ty, st.wrapper_name, st.init_lit, st.iters, 0)
                cands.append(p)
            if st.iters > 1:
                p = clone_program(prog)
                p.steps[idx] = BoxLoopStep(st.out_var, st.snap_var, st.ty, st.wrapper_name, st.init_lit, st.iters - 1, min(st.snap_at, st.iters - 2))
                cands.append(p)
        elif isinstance(st, NodeLoopStep):
            if st.snap_var is not None:
                p = clone_program(prog)
                p.steps[idx] = NodeLoopStep(st.out_var, None, st.init_lit, st.suffix, st.iters, 0)
                cands.append(p)
            if st.iters > 1:
                p = clone_program(prog)
                p.steps[idx] = NodeLoopStep(st.out_var, st.snap_var, st.init_lit, st.suffix, st.iters - 1, min(st.snap_at, st.iters - 2))
                cands.append(p)
        elif isinstance(st, RunErasedRepackStep) and st.depth > 1:
            p = clone_program(prog)
            p.steps[idx] = RunErasedRepackStep(st.out_var, st.helper_name, st.cap1, st.cap2, st.depth - 1)
            cands.append(p)

    # 5. Move helper definitions into app.roc if possible (simplifies multi-module repros)
    for idx, w in enumerate(prog.wrappers):
        if w.in_helper:
            p = clone_program(prog)
            p.wrappers[idx] = BoxWrapperDef(w.name, w.ty, w.kind, False, w.transform, w.alt_transform, w.fresh_lit)
            cands.append(p)
    for idx, h in enumerate(prog.erased_helpers):
        if h.in_helper:
            p = clone_program(prog)
            p.erased_helpers[idx] = ErasedRepackDef(h.name, h.kind, h.cap_ty, False, h.tag_a, h.tag_b)
            cands.append(p)

    return cands
