"""Compositional multi-module diamond DAG generator, semantic edit mutator, and Roc emitter.

Generates well-typed 5-to-6-file Roc module graphs (`Base.roc`, `Left.roc`, `Right.roc`,
`Mid.roc`, optional `Leaf.roc`, `app.roc`) directly as `ref_eval.DagProgram` ASTs, mutates
1-2 modules semantically for warm-cache vs clean-build differential testing (M2), and emits
negative encapsulation probes (M3) for opaque `::` types.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
import random
from typing import Any

import ref_eval as ref


SHORT_STRS = ["a", "hi", "ok", "zz", "roc", "mid", "tag", "q_r"]
HEAP_STRS = [
    "heap_diamond_payload_0123456789abcdef",
    "cross_module_opaque_str_0123456789xyz",
    "incremental_cache_token_9876543210abc",
    "row_poly_preserved_string_01234567890",
]
ROW_SUFFIXES = ["_L", "_R", "_M", "_F", "!", "+", "_x", "_q"]
PRIV_NAMES_PRE = ["a_pad", "a_flag", "a_mark", "a_note"]
PRIV_NAMES_MID = ["m_pad", "m_flag", "m_num", "m_lbl"]
PRIV_NAMES_POST = ["z_pad", "z_flag", "z_num", "z_lbl"]


# ---------------------------------------------------------------------------
# Compositional formula & field generators
# ---------------------------------------------------------------------------

def _pick_str(rng: random.Random, allow_heap: bool = True) -> str:
    if allow_heap and rng.random() < 0.35:
        return rng.choice(HEAP_STRS)
    return rng.choice(SHORT_STRS)


def gen_formula(
    rng: random.Random,
    var_names: list[str],
    depth: int = 2,
    allow_mul: bool = True,
) -> ref.Formula:
    """Build a bounded, overflow-safe scalar Formula AST over `var_names`."""
    if depth <= 0 or (depth == 1 and rng.random() < 0.35):
        if var_names and rng.random() < 0.72:
            return ref.FVar(rng.choice(var_names))
        return ref.FInt(rng.randint(-12, 12))

    kind = rng.choice(["add", "sub", "mul", "rem", "ifpos"] if allow_mul else ["add", "sub", "rem", "ifpos"])
    if kind in ("add", "sub"):
        l = gen_formula(rng, var_names, depth - 1, allow_mul=allow_mul)
        r = gen_formula(rng, var_names, depth - 1, allow_mul=False)
        return ref.FBin(kind, l, r)
    if kind == "mul":
        # Keep one factor small constant in [-4, 4] so I64 never overflows across nested calls
        v = gen_formula(rng, var_names, depth - 1, allow_mul=False)
        c = ref.FInt(rng.choice([-3, -2, 2, 3, 4]))
        return ref.FBin("mul", v, c)
    if kind == "rem":
        l = gen_formula(rng, var_names, depth - 1, allow_mul=False)
        d = ref.FInt(rng.choice([5, 7, 11, 13, 17]))
        return ref.FBin("rem", l, d)
    # ifpos
    cond = gen_formula(rng, var_names, depth - 1, allow_mul=False)
    t_e = gen_formula(rng, var_names, depth - 1, allow_mul=False)
    e_e = gen_formula(rng, var_names, depth - 1, allow_mul=False)
    return ref.FIfPos(cond, t_e, e_e)


def gen_priv_field(rng: random.Random, name: str) -> ref.FieldSpec:
    ty = rng.choice(["U8", "Bool", "I64", "Str"])
    if ty == "U8":
        val: Any = rng.randint(0, 200)
    elif ty == "Bool":
        val = rng.choice([True, False])
    elif ty == "I64":
        val = rng.randint(-15, 25)
    else:
        val = _pick_str(rng, allow_heap=True)
    weight = rng.choice([0, 1, 1, 2])
    return ref.FieldSpec(name=name, ty=ty, val=val, weight=weight)


def gen_priv_fields(rng: random.Random, min_n: int = 0, max_n: int = 3) -> tuple[ref.FieldSpec, ...]:
    n = rng.randint(min_n, max_n)
    pools = [PRIV_NAMES_PRE, PRIV_NAMES_MID, PRIV_NAMES_POST]
    chosen_pools = rng.sample(pools, k=n)
    fields = [gen_priv_field(rng, rng.choice(pool)) for pool in chosen_pools]
    return tuple(fields)


def gen_token_extras(rng: random.Random) -> tuple[ref.ExtraTagSpec, ...]:
    n = rng.randint(0, 2)
    cands = [
        ref.ExtraTagSpec("A0", None),
        ref.ExtraTagSpec("Marker", "U8"),
        ref.ExtraTagSpec("Shadow", "I64"),
        ref.ExtraTagSpec("Note", "Str"),
    ]
    return tuple(rng.sample(cands, k=n))


def gen_row_schema(rng: random.Random) -> ref.RowSchema:
    pre_f = gen_priv_field(rng, rng.choice(["a_pad", "a_hdr", "a_tag"]))
    mid_f = gen_priv_field(rng, rng.choice(["m_mid", "m_flg", "m_num"]))
    post_f = gen_priv_field(rng, rng.choice(["z_tail", "z_end", "z_aux"]))
    return ref.RowSchema(
        pre_name=pre_f.name,
        pre_ty=pre_f.ty,
        pre_val=pre_f.val,
        mid_name=mid_f.name,
        mid_ty=mid_f.ty,
        mid_val=mid_f.val,
        post_name=post_f.name,
        post_ty=post_f.ty,
        post_val=post_f.val,
    )


# ---------------------------------------------------------------------------
# Module DAG generator
# ---------------------------------------------------------------------------

def _gen_base_mod(rng: random.Random) -> ref.BaseMod:
    return ref.BaseMod(
        secret_privs=gen_priv_fields(rng, 1, 3),
        secret_score=gen_formula(rng, ["v", "tlen", "priv"], depth=2),
        token_extras=gen_token_extras(rng),
        token_hidden_score=gen_formula(rng, ["n", "tlen"], depth=2),
        token_sealed_score=gen_formula(rng, ["n"], depth=2),
        vault_privs=gen_priv_fields(rng, 0, 2),
        vault_score=gen_formula(rng, ["pscore", "salt", "priv"], depth=2, allow_mul=False),
        meter_default_bonus=rng.randint(-8, 15),
        meter_score=gen_formula(rng, ["x", "bonus", "nlen"], depth=2),
        wrap_box_bias=rng.randint(-7, 11),
        wrap_empty_score=rng.randint(-9, 13),
        base_num_expr=gen_formula(rng, [], depth=2),
        base_str=_pick_str(rng, allow_heap=True),
        base_token_is_hidden=rng.choice([True, False]),
        base_token_n=rng.randint(-10, 15),
        base_meter_x=rng.randint(-10, 15),
        base_meter_note=_pick_str(rng, allow_heap=True),
    )


def _gen_branch_mod(rng: random.Random, name: str) -> ref.BranchMod:
    is_left = name == "Left"
    # Ensure Left and Right have distinct suffixes and distinct formulas
    suffix = rng.choice(["_L", "_l1", "+L"] if is_left else ["_R", "_r2", "!R"])
    return ref.BranchMod(
        name=name,
        opaque_name="LBox" if is_left else "RSeal",
        opaque_privs=gen_priv_fields(rng, 1, 2),
        opaque_score=gen_formula(rng, ["iscore", "k", "priv"], depth=2, allow_mul=False),
        nominal_name="LRec" if is_left else "RBox",
        nominal_default_pad=rng.randint(-6, 12),
        nominal_score=gen_formula(rng, ["mscore", "w", "pad"], depth=2, allow_mul=False),
        step_formula=gen_formula(rng, ["x"], depth=2),
        combine_formula=gen_formula(rng, ["a", "b"], depth=2, allow_mul=False),
        tag_val_formula=gen_formula(rng, ["v", "tlen"], depth=2),
        adjuster_formula=gen_formula(rng, ["k", "x", "sx"], depth=2, allow_mul=False),
        row_suffix=suffix,
        ctfe_step_arg=rng.randint(-7, 9),
        ctfe_opaque_k=rng.randint(-8, 12),
    )


def _gen_mid_mod(rng: random.Random) -> ref.MidMod:
    outer = rng.choice(["Left", "Right"])
    inner = "Right" if outer == "Left" else "Left"
    return ref.MidMod(
        vp_privs=gen_priv_fields(rng, 0, 2),
        vp_score=gen_formula(rng, ["ls", "rs", "priv"], depth=2, allow_mul=False),
        bridge_score=gen_formula(rng, ["ls", "rs", "bias"], depth=2, allow_mul=False),
        mid_bias=rng.randint(-9, 13),
        diamond_outer_branch=outer,
        diamond_inner_branch=inner,
        row_suffix=rng.choice(["_M", "#M", ":M"]),
    )


def _gen_leaf_mod(rng: random.Random) -> ref.LeafMod:
    return ref.LeafMod(
        seal_privs=gen_priv_fields(rng, 1, 2),
        seal_score=gen_formula(rng, ["bs", "extra", "priv"], depth=2, allow_mul=False),
        leaf_bias=rng.randint(-7, 11),
        combine_branch=rng.choice(["Left", "Right"]),
        row_suffix=rng.choice(["_F", "~F"]),
    )


# ---------------------------------------------------------------------------
# Compositional ObjExpr / AppExpr / CaseSpec generators
# ---------------------------------------------------------------------------

def _gen_secret(rng: random.Random, depth: int = 2) -> ref.ObjExpr:
    if depth <= 0:
        if rng.random() < 0.4:
            return ref.ObjCtfeSecret()
        return ref.ObjMakeSecret(rng.randint(-12, 15), _pick_str(rng), use_z=True)
    kind = rng.choice(["ctfe", "make", "bump", "retag", "twice", "unseal"])
    if kind == "ctfe":
        return ref.ObjCtfeSecret()
    if kind == "make":
        return ref.ObjMakeSecret(rng.randint(-12, 15), _pick_str(rng), use_z=True)
    if kind == "bump":
        return ref.ObjBumpSecret(_gen_secret(rng, depth - 1), rng.randint(-6, 9))
    if kind == "retag":
        return ref.ObjRetagSecret(_gen_secret(rng, depth - 1), rng.choice(ROW_SUFFIXES))
    if kind == "twice":
        return ref.ObjTwiceBumpSecret(_gen_secret(rng, depth - 1), rng.randint(-5, 7))
    # unseal from Vault(Secret)
    return ref.ObjUnsealVault(ref.ObjMakeVault(_gen_secret(rng, depth - 1), rng.randint(-5, 8)))


def _gen_token(rng: random.Random, depth: int = 1) -> ref.ObjExpr:
    if depth <= 0 or rng.random() < 0.4:
        if rng.random() < 0.35:
            return ref.ObjCtfeToken()
        return ref.ObjMakeToken(rng.choice([True, False]), rng.randint(-10, 12), _pick_str(rng), use_z=True)
    return ref.ObjShiftToken(_gen_token(rng, depth - 1), rng.randint(-5, 7))


def _gen_meter(rng: random.Random) -> ref.ObjExpr:
    if rng.random() < 0.3:
        return ref.ObjCtfeMeter()
    bonus = None if rng.random() < 0.55 else rng.randint(-6, 10)
    return ref.ObjMakeMeter(rng.randint(-10, 14), _pick_str(rng), bonus, use_z=True)


def _gen_lbox(rng: random.Random, depth: int = 1) -> ref.ObjExpr:
    if depth <= 0 or rng.random() < 0.35:
        return ref.ObjCtfeLBox() if rng.random() < 0.4 else ref.ObjMakeLBox(_gen_secret(rng, 1), rng.randint(-7, 9))
    return ref.ObjAdjustLBox(_gen_lbox(rng, depth - 1), rng.randint(-5, 6))


def _gen_rseal(rng: random.Random, depth: int = 1) -> ref.ObjExpr:
    if depth <= 0 or rng.random() < 0.35:
        return ref.ObjCtfeRSeal() if rng.random() < 0.4 else ref.ObjMakeRSeal(_gen_token(rng, 1), rng.randint(-7, 9))
    return ref.ObjAdjustRSeal(_gen_rseal(rng, depth - 1), rng.randint(-5, 6))


def _gen_branch_nom(rng: random.Random, branch: str) -> ref.ObjExpr:
    pad = None if rng.random() < 0.5 else rng.randint(-5, 9)
    return ref.ObjMakeBranchNom(branch, _gen_meter(rng), rng.randint(-6, 8), pad)


def _gen_app_item(rng: random.Random) -> ref.ObjExpr:
    return ref.ObjMakeAppItem(rng.randint(-10, 12), _pick_str(rng), use_z=True)


def _gen_bridge(rng: random.Random) -> ref.ObjExpr:
    if rng.random() < 0.4:
        return ref.ObjCtfeBridge()
    return ref.ObjMakeBridge(_gen_lbox(rng, 1), _gen_rseal(rng, 1), rng.randint(-8, 10))


def _gen_any_scorable(rng: random.Random, has_leaf: bool, depth: int = 2) -> tuple[str, ref.ObjExpr]:
    """Return `(type_key, ObjExpr)` for any scorable type in the DAG (including nested generic wrappers)."""
    base_kinds = ["Secret", "Token", "Meter", "LBox", "RSeal", "LRec", "RBox", "Bridge", "VaultPair", "AppItem"]
    if has_leaf:
        base_kinds.append("SealLeaf")
    if depth > 0:
        base_kinds.extend(["Vault", "WrapSecret", "WrapAppItem", "WrapAny"])
    kind = rng.choice(base_kinds)
    if kind == "Secret":
        return ("Secret", _gen_secret(rng, 1))
    if kind == "Token":
        return ("Token", _gen_token(rng, 1))
    if kind == "Meter":
        return ("Meter", _gen_meter(rng))
    if kind == "LBox":
        return ("LBox", _gen_lbox(rng, 1))
    if kind == "RSeal":
        return ("RSeal", _gen_rseal(rng, 1))
    if kind == "LRec":
        return ("LRec", _gen_branch_nom(rng, "Left"))
    if kind == "RBox":
        return ("RBox", _gen_branch_nom(rng, "Right"))
    if kind == "Bridge":
        return ("Bridge", _gen_bridge(rng))
    if kind == "VaultPair":
        return (
            "VaultPair",
            ref.ObjMakeVaultPair(
                _gen_lbox(rng, 0),
                _gen_branch_nom(rng, "Right"),
                rng.randint(-5, 7),
                rng.randint(-5, 7),
            ),
        )
    if kind == "SealLeaf":
        if rng.random() < 0.4:
            return ("SealLeaf", ref.ObjCtfeSealLeaf())
        return ("SealLeaf", ref.ObjMakeSealLeaf(_gen_bridge(rng), rng.randint(-6, 8)))
    if kind == "AppItem":
        return ("AppItem", _gen_app_item(rng))
    if kind == "Vault":
        inner_ty, inner = _gen_any_scorable(rng, has_leaf, depth - 1)
        v: ref.ObjExpr = ref.ObjMakeVault(inner, rng.randint(-6, 9))
        if rng.random() < 0.45:
            v = ref.ObjResaltVault(v, rng.randint(-4, 5))
        return (f"Vault({inner_ty})", v)
    if kind == "WrapSecret":
        if rng.random() < 0.3:
            w: ref.ObjExpr = ref.ObjCtfeWrap()
        elif rng.random() < 0.25:
            w = ref.ObjMakeWrapEmpty("Base.Secret")
        else:
            w = ref.ObjMakeWrapBox(_gen_secret(rng, 1))
        if rng.random() < 0.6:
            w = ref.ObjMapWrapSecret(w, rng.randint(-5, 6))
        return ("Wrap(Secret)", w)
    if kind == "WrapAppItem":
        w = ref.ObjMakeWrapEmpty("AppItem") if rng.random() < 0.25 else ref.ObjMakeWrapBox(_gen_app_item(rng))
        if rng.random() < 0.6:
            w = ref.ObjMapWrapAppItem(w, rng.randint(-5, 6))
        return ("Wrap(AppItem)", w)
    # WrapAny
    inner_ty, inner = _gen_any_scorable(rng, has_leaf, depth - 1)
    return (f"Wrap({inner_ty})", ref.ObjMakeWrapBox(inner))


def _gen_same_type_pair(rng: random.Random, has_leaf: bool) -> tuple[ref.ObjExpr, ref.ObjExpr]:
    """Generate two expressions of the exact same Roc type for `==` / `Base.same_eq`."""
    kinds = ["Secret", "Token", "Meter", "LBox", "RSeal", "LRec", "RBox", "Bridge", "VaultPair", "AppItem", "WrapSecret", "VaultSecret"]
    if has_leaf:
        kinds.append("SealLeaf")
    kind = rng.choice(kinds)
    make_equal = rng.random() < 0.5
    if kind == "Secret":
        v = rng.randint(-9, 12)
        tag = _pick_str(rng)
        a: ref.ObjExpr = ref.ObjBumpSecret(ref.ObjMakeSecret(v, tag), 3)
        b: ref.ObjExpr = ref.ObjMakeSecret(v + 3, tag) if make_equal else ref.ObjMakeSecret(v + 4, tag)
        return a, b
    if kind == "Token":
        n = rng.randint(-8, 10)
        tag = _pick_str(rng)
        a = ref.ObjShiftToken(ref.ObjMakeToken(True, n, tag), 2)
        b = ref.ObjMakeToken(True, n + 2, tag) if make_equal else ref.ObjMakeToken(False, n + 2, tag)
        return a, b
    if kind == "Meter":
        x = rng.randint(-8, 10)
        note = _pick_str(rng)
        # Compare omitted defaulted bonus vs explicit bonus or different x
        a = ref.ObjMakeMeter(x, note, None)
        b = ref.ObjMakeMeter(x, note, None) if make_equal else ref.ObjMakeMeter(x + 1, note, None)
        return a, b
    if kind == "LBox":
        s = _gen_secret(rng, 0)
        k = rng.randint(-5, 8)
        a = ref.ObjAdjustLBox(ref.ObjMakeLBox(s, k), 2)
        b = ref.ObjMakeLBox(s, k + 2) if make_equal else ref.ObjMakeLBox(s, k + 3)
        return a, b
    if kind == "RSeal":
        t = _gen_token(rng, 0)
        k = rng.randint(-5, 8)
        a = ref.ObjAdjustRSeal(ref.ObjMakeRSeal(t, k), 2)
        b = ref.ObjMakeRSeal(t, k + 2) if make_equal else ref.ObjMakeRSeal(t, k + 5)
        return a, b
    if kind in ("LRec", "RBox"):
        br = "Left" if kind == "LRec" else "Right"
        m = _gen_meter(rng)
        w = rng.randint(-4, 7)
        a = ref.ObjMakeBranchNom(br, m, w, None)
        b = ref.ObjMakeBranchNom(br, m, w if make_equal else w + 1, None)
        return a, b
    if kind == "Bridge":
        lb = _gen_lbox(rng, 0)
        rs = _gen_rseal(rng, 0)
        bias = rng.randint(-5, 7)
        a = ref.ObjMakeBridge(lb, rs, bias)
        b = ref.ObjMakeBridge(lb, rs, bias if make_equal else bias + 1)
        return a, b
    if kind == "VaultPair":
        lb = _gen_lbox(rng, 0)
        rb = _gen_branch_nom(rng, "Right")
        s1, s2 = rng.randint(-4, 6), rng.randint(-4, 6)
        a = ref.ObjMakeVaultPair(lb, rb, s1, s2)
        b = ref.ObjMakeVaultPair(lb, rb, s1, s2 if make_equal else s2 + 2)
        return a, b
    if kind == "SealLeaf":
        br = _gen_bridge(rng)
        ex = rng.randint(-5, 7)
        a = ref.ObjMakeSealLeaf(br, ex)
        b = ref.ObjMakeSealLeaf(br, ex if make_equal else ex + 1)
        return a, b
    if kind == "AppItem":
        n = rng.randint(-8, 10)
        tag = _pick_str(rng)
        a = ref.ObjMakeAppItem(n, tag)
        b = ref.ObjMakeAppItem(n if make_equal else n + 1, tag)
        return a, b
    if kind == "WrapSecret":
        s = _gen_secret(rng, 0)
        a = ref.ObjMapWrapSecret(ref.ObjMakeWrapBox(s), 2)
        b = ref.ObjMakeWrapBox(ref.ObjBumpSecret(s, 2)) if make_equal else ref.ObjMakeWrapEmpty("Base.Secret")
        return a, b
    # VaultSecret
    s = _gen_secret(rng, 0)
    salt = rng.randint(-5, 7)
    a = ref.ObjResaltVault(ref.ObjMakeVault(s, salt), 3)
    b = ref.ObjMakeVault(s, salt + 3 if make_equal else salt + 4)
    return a, b


def _gen_app_expr(rng: random.Random, has_leaf: bool, depth: int = 2) -> ref.AppExpr:
    if depth <= 0:
        leaf_choices = ["int", "ctfe", "step", "tag_val", "score"]
        k = rng.choice(leaf_choices)
        if k == "int":
            return ref.EInt(rng.randint(-12, 15), use_z=rng.random() < 0.5)
        if k == "ctfe":
            cands = [
                ("Base", "base_num"),
                ("Left", "branch_num"),
                ("Right", "branch_num"),
                ("Left", "branch_secret_score"),
                ("Right", "branch_secret_score"),
                ("Mid", "mid_num"),
            ]
            if has_leaf:
                cands.append(("Leaf", "leaf_num"))
            m, nm = rng.choice(cands)
            return ref.ECtfeNum(m, nm)
        if k == "step":
            return ref.EStep(rng.choice(["Left", "Right"]), ref.EInt(rng.randint(-8, 10), use_z=True))
        if k == "tag_val":
            return ref.ETagVal(rng.choice(["Left", "Right"]), _gen_secret(rng, 1))
        _, obj = _gen_any_scorable(rng, has_leaf, depth=1)
        via = rng.choice(["method", "base_eval", "left_map", "right_map"])
        return ref.EScore(obj, via=via, map_k=rng.randint(-5, 6))

    choices = [
        "bin",
        "combine",
        "adjuster",
        "score",
        "score_pair",
        "diamond",
        "branch_closures",
        "fold",
        "ifeq",
        "ctfe",
    ]
    if has_leaf:
        choices.append("leaf_combine")
    kind = rng.choice(choices)
    if kind == "bin":
        op = rng.choice(["add", "sub", "rem"])
        l = _gen_app_expr(rng, has_leaf, depth - 1)
        r = ref.EInt(rng.choice([5, 7, 11, 13]), use_z=False) if op == "rem" else _gen_app_expr(rng, has_leaf, depth - 1)
        return ref.EBin(op, l, r)
    if kind == "combine":
        return ref.ECombine(
            rng.choice(["Left", "Right"]),
            _gen_app_expr(rng, has_leaf, depth - 1),
            _gen_app_expr(rng, has_leaf, depth - 1),
        )
    if kind == "adjuster":
        return ref.EAdjusterCall(
            rng.choice(["Left", "Right"]),
            _gen_app_expr(rng, has_leaf, depth - 1),
            _gen_app_expr(rng, has_leaf, depth - 1),
            twice=rng.choice([False, True]),
        )
    if kind == "score":
        _, obj = _gen_any_scorable(rng, has_leaf, depth=2)
        via = rng.choice(["method", "base_eval", "left_map", "right_map"])
        return ref.EScore(obj, via=via, map_k=rng.randint(-5, 6))
    if kind == "score_pair":
        _, a = _gen_any_scorable(rng, has_leaf, depth=1)
        _, b = _gen_any_scorable(rng, has_leaf, depth=1)
        return ref.EScorePair(rng.choice(["Base", "Left", "Right"]), a, b)
    if kind == "diamond":
        return ref.EDiamondEval(
            _gen_secret(rng, 1),
            _gen_token(rng, 1),
            _gen_meter(rng),
            _gen_app_expr(rng, has_leaf, depth - 1),
        )
    if kind == "branch_closures":
        return ref.EApplyBranchClosures(
            ref.EInt(rng.randint(-7, 9), use_z=True),
            ref.EInt(rng.randint(-7, 9), use_z=True),
        )
    if kind == "fold":
        _, obj = _gen_any_scorable(rng, has_leaf, depth=1)
        xs = tuple(rng.randint(-6, 8) for _ in range(rng.randint(1, 4)))
        return ref.EFoldDiamond(obj, xs, rng.choice(["Left", "Right"]))
    if kind == "leaf_combine":
        _, a = _gen_any_scorable(rng, has_leaf, depth=1)
        _, b = _gen_any_scorable(rng, has_leaf, depth=1)
        return ref.ELeafCombine(a, b, rng.randint(-5, 7))
    if kind == "ifeq":
        a, b = _gen_same_type_pair(rng, has_leaf)
        return ref.EIfEqObj(
            a,
            b,
            via_base=rng.choice([True, False]),
            then_e=_gen_app_expr(rng, has_leaf, depth - 1),
            else_e=_gen_app_expr(rng, has_leaf, depth - 1),
        )
    # ctfe
    cands = [
        ("Base", "base_num"),
        ("Left", "branch_num"),
        ("Right", "branch_num"),
        ("Mid", "mid_num"),
    ]
    if has_leaf:
        cands.append(("Leaf", "leaf_num"))
    m, nm = rng.choice(cands)
    return ref.ECtfeNum(m, nm)


def _gen_row_case(rng: random.Random, label: str, has_leaf: bool) -> ref.CaseRow:
    mods = ["Left", "Right", "Mid"] + (["Leaf"] if has_leaf else [])
    n_ops = rng.randint(1, 3)
    ops = tuple((rng.choice(mods), rng.randint(-6, 9)) for _ in range(n_ops))
    return ref.CaseRow(
        label=label,
        schema=gen_row_schema(rng),
        init_k=rng.randint(-10, 15),
        init_tag=_pick_str(rng, allow_heap=True),
        ops=ops,
    )


def gen_program(seed: int, cases: int = 10, force_leaf: bool | None = None) -> ref.DagProgram:
    """Generate a complete compositional multi-module diamond DAG program for `seed`."""
    rng = random.Random(seed)
    has_leaf = rng.random() < 0.7 if force_leaf is None else force_leaf
    base = _gen_base_mod(rng)
    left = _gen_branch_mod(rng, "Left")
    right = _gen_branch_mod(rng, "Right")
    mid = _gen_mid_mod(rng)
    leaf = _gen_leaf_mod(rng) if has_leaf else None
    app_item_mul = rng.choice([-3, -2, 2, 3, 4])

    case_list: list[ref.CaseSpec] = []
    # Guarantee coverage of CTFE, diamond, shadowing, row-poly, equality, and opaque strings
    # while generating each case compositionally from the random AST grammar!
    for idx in range(cases):
        lbl = f"c{idx}"
        if idx == 0:
            # Always include a diamond + CTFE anchor case so M2 mutations in ANY module are observable!
            anchor = ref.EBin(
                "add",
                ref.EDiamondEval(
                    ref.ObjCtfeSecret(),
                    ref.ObjCtfeToken(),
                    ref.ObjCtfeMeter(),
                    ref.ECtfeNum("Leaf", "leaf_num") if has_leaf else ref.ECtfeNum("Mid", "mid_num"),
                ),
                ref.EScore(
                    ref.ObjCtfeSealLeaf() if has_leaf else ref.ObjCtfeBridge(),
                    via="base_eval",
                ),
            )
            case_list.append(ref.CaseI64(lbl, anchor))
            continue
        if idx == 1:
            # Anchor covering shadowed Left vs Right + Vault/Wrap/AppItem + Meter default
            anchor2 = ref.EBin(
                "add",
                ref.EScorePair(
                    "Left",
                    ref.ObjMakeWrapBox(ref.ObjMakeAppItem(rng.randint(1, 9), _pick_str(rng))),
                    ref.ObjMakeVault(ref.ObjMakeBranchNom("Left", ref.ObjMakeMeter(3, "m", None), 2, None), 4),
                ),
                ref.EScorePair(
                    "Right",
                    ref.ObjCtfeLBox(),
                    ref.ObjCtfeRSeal(),
                ),
            )
            case_list.append(ref.CaseI64(lbl, anchor2))
            continue
        if idx == 2:
            # Anchor covering cross-module row-polymorphic open-record update across diamond
            ops = (("Left", rng.randint(1, 5)), ("Right", rng.randint(1, 5)), ("Mid", rng.randint(1, 5)))
            if has_leaf:
                ops = ops + (("Leaf", rng.randint(1, 5)),)
            case_list.append(
                ref.CaseRow(
                    label=lbl,
                    schema=gen_row_schema(rng),
                    init_k=rng.randint(-5, 10),
                    init_tag=_pick_str(rng, allow_heap=True),
                    ops=ops,
                )
            )
            continue

        ck = rng.choices(["i64", "eq", "row", "secret_str"], weights=[55, 20, 15, 10], k=1)[0]
        if ck == "i64":
            case_list.append(ref.CaseI64(lbl, _gen_app_expr(rng, has_leaf, depth=2)))
        elif ck == "eq":
            a, b = _gen_same_type_pair(rng, has_leaf)
            case_list.append(ref.CaseEq(lbl, a, b, via_base=rng.choice([True, False])))
        elif ck == "row":
            case_list.append(_gen_row_case(rng, lbl, has_leaf))
        else:
            case_list.append(ref.CaseSecretStr(lbl, _gen_secret(rng, 2)))

    prog = ref.DagProgram(
        seed=seed,
        base=base,
        left=left,
        right=right,
        mid=mid,
        leaf=leaf,
        app_item_mul=app_item_mul,
        cases=tuple(case_list),
    )
    # Sanity check: ensure reference evaluator runs cleanly with no overflow
    ref.expected_lines(prog)
    return prog


# ---------------------------------------------------------------------------
# M2: Semantic single/multi-module edit mutator for warm-cache vs clean parity
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class EditInfo:
    kind: str
    changed_files: tuple[str, ...]
    description: str


def _mutate_privs(rng: random.Random, privs: tuple[ref.FieldSpec, ...]) -> tuple[ref.FieldSpec, ...]:
    """Add, remove, or change type/value of private fields to alter struct ABI layout."""
    lst = list(privs)
    used = {f.name for f in lst}
    op = rng.choice(["add", "swap_type", "drop_or_add"])
    if op == "drop_or_add" and len(lst) >= 2:
        lst.pop(rng.randrange(len(lst)))
        return tuple(lst)
    if op == "swap_type" and lst:
        idx = rng.randrange(len(lst))
        old = lst[idx]
        other_tys = [t for t in ("U8", "Bool", "I64", "Str") if t != old.ty]
        new_ty = rng.choice(other_tys)
        if new_ty == "U8":
            val: Any = rng.randint(1, 200)
        elif new_ty == "Bool":
            val = rng.choice([True, False])
        elif new_ty == "I64":
            val = rng.randint(5, 40)
        else:
            val = _pick_str(rng, allow_heap=True)
        lst[idx] = ref.FieldSpec(old.name, new_ty, val, weight=rng.choice([1, 2]))
        return tuple(lst)
    # add a fresh private field (sorting before or after existing fields)
    for pool in (PRIV_NAMES_PRE, PRIV_NAMES_MID, PRIV_NAMES_POST):
        for cand in pool:
            if cand not in used:
                nf = gen_priv_field(rng, cand)
                nf = replace(nf, weight=max(1, nf.weight))
                lst.append(nf)
                return tuple(lst)
    # fallback: flip first field value
    if lst:
        old = lst[0]
        lst[0] = replace(old, weight=old.weight + 1)
    return tuple(lst)


def apply_one_edit(prog: ref.DagProgram, rng: random.Random, kind: str | None = None) -> tuple[ref.DagProgram, EditInfo]:
    """Apply one semantic edit targeting a single module in the diamond DAG."""
    available = [
        "base_ctfe_const",
        "base_secret_layout",
        "base_token_layout",
        "base_vault_layout",
        "base_meter_default",
        "left_shadow_formula",
        "left_opaque_layout",
        "right_shadow_formula",
        "right_opaque_layout",
        "mid_ctfe_and_layout",
        "app_case_edit",
    ]
    if prog.leaf is not None:
        available.append("leaf_ctfe_and_layout")
    if kind is None:
        kind = rng.choice(available)

    if kind == "base_ctfe_const":
        delta = rng.choice([-7, -3, 4, 9, 13])
        new_base = replace(
            prog.base,
            base_num_expr=ref.FBin("add", prog.base.base_num_expr, ref.FInt(delta)),
            base_str=prog.base.base_str + "_v2",
            base_meter_x=prog.base.base_meter_x + delta,
        )
        return replace(prog, base=new_base), EditInfo(kind, ("Base.roc",), f"Base CTFE base_num +={delta}, base_str += '_v2'")

    if kind == "base_secret_layout":
        new_privs = _mutate_privs(rng, prog.base.secret_privs)
        new_score = ref.FBin("add", prog.base.secret_score, ref.FInt(rng.choice([3, 7, -5])))
        new_base = replace(prog.base, secret_privs=new_privs, secret_score=new_score)
        return replace(prog, base=new_base), EditInfo(kind, ("Base.roc",), f"Base.Secret private layout -> {[f'{f.name}:{f.ty}' for f in new_privs]}")

    if kind == "base_token_layout":
        # Toggle extra variants to change tag union discriminant/payload layout
        if prog.base.token_extras:
            new_extras: tuple[ref.ExtraTagSpec, ...] = ()
        else:
            new_extras = (ref.ExtraTagSpec("A0", None), ref.ExtraTagSpec("BigNote", "Str"))
        new_base = replace(
            prog.base,
            token_extras=new_extras,
            token_hidden_score=ref.FBin("add", prog.base.token_hidden_score, ref.FInt(5)),
            token_sealed_score=ref.FBin("add", prog.base.token_sealed_score, ref.FInt(4)),
        )
        return replace(prog, base=new_base), EditInfo(kind, ("Base.roc",), f"Base.Token extra variants -> {[e.name for e in new_extras]}")

    if kind == "base_vault_layout":
        new_privs = _mutate_privs(rng, prog.base.vault_privs)
        new_base = replace(
            prog.base,
            vault_privs=new_privs,
            vault_score=ref.FBin("add", prog.base.vault_score, ref.FInt(6)),
        )
        return replace(prog, base=new_base), EditInfo(kind, ("Base.roc",), f"Base.Vault private layout -> {[f'{f.name}:{f.ty}' for f in new_privs]}")

    if kind == "base_meter_default":
        new_bonus = prog.base.meter_default_bonus + rng.choice([5, -4, 9])
        new_base = replace(
            prog.base,
            meter_default_bonus=new_bonus,
            wrap_box_bias=prog.base.wrap_box_bias + 3,
        )
        return replace(prog, base=new_base), EditInfo(kind, ("Base.roc",), f"Base.Meter default bonus -> {new_bonus}, Wrap bias += 3")

    if kind == "left_shadow_formula":
        d = rng.choice([4, -3, 7])
        new_left = replace(
            prog.left,
            step_formula=ref.FBin("add", prog.left.step_formula, ref.FInt(d)),
            combine_formula=ref.FBin("add", prog.left.combine_formula, ref.FInt(2)),
            row_suffix=prog.left.row_suffix + "2",
        )
        return replace(prog, left=new_left), EditInfo(kind, ("Left.roc",), f"Left.step += {d}, Left.combine += 2, Left.row_suffix += '2'")

    if kind == "left_opaque_layout":
        new_privs = _mutate_privs(rng, prog.left.opaque_privs)
        new_left = replace(
            prog.left,
            opaque_privs=new_privs,
            opaque_score=ref.FBin("add", prog.left.opaque_score, ref.FInt(5)),
        )
        return replace(prog, left=new_left), EditInfo(kind, ("Left.roc",), f"Left.LBox private layout -> {[f'{f.name}:{f.ty}' for f in new_privs]}")

    if kind == "right_shadow_formula":
        d = rng.choice([5, -4, 8])
        new_right = replace(
            prog.right,
            step_formula=ref.FBin("add", prog.right.step_formula, ref.FInt(d)),
            tag_val_formula=ref.FBin("add", prog.right.tag_val_formula, ref.FInt(3)),
            row_suffix=prog.right.row_suffix + "2",
        )
        return replace(prog, right=new_right), EditInfo(kind, ("Right.roc",), f"Right.step += {d}, Right.tag_val += 3, Right.row_suffix += '2'")

    if kind == "right_opaque_layout":
        new_privs = _mutate_privs(rng, prog.right.opaque_privs)
        new_right = replace(
            prog.right,
            opaque_privs=new_privs,
            opaque_score=ref.FBin("add", prog.right.opaque_score, ref.FInt(4)),
        )
        return replace(prog, right=new_right), EditInfo(kind, ("Right.roc",), f"Right.RSeal private layout -> {[f'{f.name}:{f.ty}' for f in new_privs]}")

    if kind == "mid_ctfe_and_layout":
        new_privs = _mutate_privs(rng, prog.mid.vp_privs)
        new_mid = replace(
            prog.mid,
            vp_privs=new_privs,
            mid_bias=prog.mid.mid_bias + rng.choice([5, -3, 8]),
            diamond_outer_branch="Right" if prog.mid.diamond_outer_branch == "Left" else "Left",
            row_suffix=prog.mid.row_suffix + "2",
        )
        return replace(prog, mid=new_mid), EditInfo(kind, ("Mid.roc",), f"Mid CTFE mid_bias, VaultPair layout -> {[f'{f.name}:{f.ty}' for f in new_privs]}, swapped outer branch")

    if kind == "leaf_ctfe_and_layout" and prog.leaf is not None:
        new_privs = _mutate_privs(rng, prog.leaf.seal_privs)
        new_leaf = replace(
            prog.leaf,
            seal_privs=new_privs,
            leaf_bias=prog.leaf.leaf_bias + rng.choice([6, -4, 9]),
            combine_branch="Right" if prog.leaf.combine_branch == "Left" else "Left",
            row_suffix=prog.leaf.row_suffix + "2",
        )
        return replace(prog, leaf=new_leaf), EditInfo(kind, ("Leaf.roc",), f"Leaf CTFE leaf_bias & SealLeaf layout -> {[f'{f.name}:{f.ty}' for f in new_privs]}")

    # app_case_edit
    new_mul = prog.app_item_mul + (1 if prog.app_item_mul < 4 else -2)
    cases = list(prog.cases)
    if cases:
        last_lbl = cases[-1].label
        cases[-1] = ref.CaseI64(last_lbl, _gen_app_expr(rng, prog.leaf is not None, depth=2))
    return replace(prog, app_item_mul=new_mul, cases=tuple(cases)), EditInfo("app_case_edit", ("app.roc",), f"app.roc AppItem multiplier -> {new_mul} & regenerated last case")


def mutate_program(
    prog: ref.DagProgram,
    rng: random.Random,
    num_edits: int = 1,
    kinds: list[str] | None = None,
) -> tuple[ref.DagProgram, list[EditInfo]]:
    """Apply `num_edits` semantic edits (default 1-2 modules) and verify reference evaluation."""
    cur = prog
    edits: list[EditInfo] = []
    if kinds is not None:
        for k in kinds:
            cur, info = apply_one_edit(cur, rng, kind=k)
            edits.append(info)
    else:
        used_files: set[str] = set()
        for _ in range(num_edits):
            for _attempt in range(12):
                cand, info = apply_one_edit(cur, rng)
                if not any(f in used_files for f in info.changed_files) or _attempt == 11:
                    cur = cand
                    edits.append(info)
                    used_files.update(info.changed_files)
                    break
    # Verify mutated program evaluates cleanly in ref_eval
    ref.expected_lines(cur)
    return cur, edits


# ---------------------------------------------------------------------------
# Roc source code emitter
# ---------------------------------------------------------------------------

def _roc_i64(n: int) -> str:
    return f"({n}.I64)" if n < 0 else f"{n}.I64"


def _roc_str(s: str) -> str:
    escaped = s.replace("\\", "\\\\").replace('"', '\\"')
    return f'"{escaped}"'


def _roc_field_val(ty: str, val: Any) -> str:
    if ty == "U8":
        return f"{int(val)}.U8"
    if ty == "Bool":
        return "Bool.True" if val else "Bool.False"
    if ty == "I64":
        return _roc_i64(int(val))
    if ty == "Str":
        return _roc_str(str(val))
    raise ValueError(f"unknown field type: {ty}")


def _roc_field_score_expr(var_name: str, fs: ref.FieldSpec) -> str | None:
    if fs.weight == 0:
        return None
    if fs.ty == "U8":
        base = f"{var_name}.{fs.name}.to_i64()"
    elif fs.ty == "I64":
        base = f"{var_name}.{fs.name}"
    elif fs.ty == "Bool":
        base = f"(if {var_name}.{fs.name} 1.I64 else 0.I64)"
    elif fs.ty == "Str":
        base = f"{var_name}.{fs.name}.count_utf8_bytes().to_i64_wrap()"
    else:
        raise ValueError(f"unknown field type: {fs.ty}")
    if fs.weight == 1:
        return base
    return f"({base} * {_roc_i64(fs.weight)})"


def _roc_priv_sum_expr(var_name: str, privs: tuple[ref.FieldSpec, ...]) -> str:
    terms = [t for fs in privs if (t := _roc_field_score_expr(var_name, fs)) is not None]
    if not terms:
        return "0.I64"
    return "(" + " + ".join(terms) + ")"


def _emit_formula(f: ref.Formula, var_map: dict[str, str]) -> str:
    if isinstance(f, ref.FInt):
        return _roc_i64(f.val)
    if isinstance(f, ref.FVar):
        return var_map[f.name]
    if isinstance(f, ref.FBin):
        l = _emit_formula(f.left, var_map)
        r = _emit_formula(f.right, var_map)
        if f.op == "add":
            return f"({l} + {r})"
        if f.op == "sub":
            return f"({l} - {r})"
        if f.op == "mul":
            return f"({l} * {r})"
        if f.op == "rem":
            return f"I64.rem_by({l}, {r})"
        raise ValueError(f"unknown op: {f.op}")
    if isinstance(f, ref.FIfPos):
        c = _emit_formula(f.cond, var_map)
        t = _emit_formula(f.then_e, var_map)
        e = _emit_formula(f.else_e, var_map)
        return f"(if ({c} > 0.I64) {t} else {e})"
    raise TypeError(f"unknown Formula: {f!r}")


def _roc_record_type(fields: list[tuple[str, str]]) -> str:
    return "{ " + ", ".join(f"{n} : {t}" for n, t in fields) + " }"


def _roc_record_lit(fields: list[tuple[str, str]]) -> str:
    return "{ " + ", ".join(f"{n}: {v}" for n, v in fields) + " }"


def _emit_base(base: ref.BaseMod) -> str:
    sec_fields = [(fs.name, fs.ty) for fs in base.secret_privs] + [("v", "I64"), ("tag", "Str")]
    sec_init = [(fs.name, _roc_field_val(fs.ty, fs.val)) for fs in base.secret_privs] + [("v", "v"), ("tag", "tag")]
    sec_bump = [(fs.name, f"s.{fs.name}") for fs in base.secret_privs] + [("v", "s.v + dx"), ("tag", "s.tag")]
    sec_retag = [(fs.name, f"s.{fs.name}") for fs in base.secret_privs] + [("v", "s.v"), ("tag", "Str.concat(s.tag, suf)")]
    sec_score = _emit_formula(
        base.secret_score,
        {
            "v": "s.v",
            "tlen": "s.tag.count_utf8_bytes().to_i64_wrap()",
            "priv": _roc_priv_sum_expr("s", base.secret_privs),
        },
    )

    tok_variants = ["Hidden(I64, Str)", "Sealed(I64)"]
    for ex in base.token_extras:
        tok_variants.append(ex.name if ex.payload_ty is None else f"{ex.name}({ex.payload_ty})")
    tok_type = "[" + ", ".join(tok_variants) + "]"
    tok_h_score = _emit_formula(
        base.token_hidden_score,
        {"n": "n", "tlen": "s.count_utf8_bytes().to_i64_wrap()"},
    )
    tok_s_score = _emit_formula(base.token_sealed_score, {"n": "n"})
    tok_extra_shift = "\n\t\t\t_ => t" if base.token_extras else ""
    tok_extra_score = "\n\t\t\t_ => 0.I64" if base.token_extras else ""

    vlt_fields = [(fs.name, fs.ty) for fs in base.vault_privs] + [("payload", "a"), ("salt", "I64")]
    vlt_init = [(fs.name, _roc_field_val(fs.ty, fs.val)) for fs in base.vault_privs] + [("payload", "payload"), ("salt", "salt")]
    vlt_resalt = [(fs.name, f"v.{fs.name}") for fs in base.vault_privs] + [("payload", "v.payload"), ("salt", "v.salt + dx")]
    vlt_score = _emit_formula(
        base.vault_score,
        {
            "pscore": "v.payload.score()",
            "salt": "v.salt",
            "priv": _roc_priv_sum_expr("v", base.vault_privs),
        },
    )

    meter_score = _emit_formula(
        base.meter_score,
        {
            "x": "m.x",
            "bonus": "m.bonus",
            "nlen": "m.note.count_utf8_bytes().to_i64_wrap()",
        },
    )
    base_num = _emit_formula(base.base_num_expr, {})
    base_tok = (
        f"Token.mk_hidden({_roc_i64(base.base_token_n)}, base_str)"
        if base.base_token_is_hidden
        else f"Token.mk_sealed({_roc_i64(base.base_token_n)})"
    )

    return f"""# Root module in the diamond DAG: opaque (::), transparent (:=), alias (:), CTFE, where-generics

Base :: [].{{
\tSecret :: {_roc_record_type(sec_fields)}.{{
\t\tis_eq : _

\t\tmake : I64, Str -> Secret
\t\tmake = |v, tag| Secret.{_roc_record_lit(sec_init)}

\t\tval : Secret -> I64
\t\tval = |s| s.v

\t\tlabel : Secret -> Str
\t\tlabel = |s| s.tag

\t\tbump : Secret, I64 -> Secret
\t\tbump = |s, dx| Secret.{_roc_record_lit(sec_bump)}

\t\tretag : Secret, Str -> Secret
\t\tretag = |s, suf| Secret.{_roc_record_lit(sec_retag)}

\t\tscore : Secret -> I64
\t\tscore = |s| {sec_score}
\t}}

\tToken :: {tok_type}.{{
\t\tis_eq : _

\t\tmk_hidden : I64, Str -> Token
\t\tmk_hidden = |n, s| Token.Hidden(n, s)

\t\tmk_sealed : I64 -> Token
\t\tmk_sealed = |n| Token.Sealed(n)

\t\tshift : Token, I64 -> Token
\t\tshift = |t, dx| match t {{
\t\t\tHidden(n, s) => Token.Hidden(n + dx, s)
\t\t\tSealed(n) => Token.Sealed(n + dx){tok_extra_shift}
\t\t}}

\t\tscore : Token -> I64
\t\tscore = |t| match t {{
\t\t\tHidden(n, s) => {tok_h_score}
\t\t\tSealed(n) => {tok_s_score}{tok_extra_score}
\t\t}}
\t}}

\tVault(a) :: {_roc_record_type(vlt_fields)}.{{
\t\tis_eq : _

\t\tseal : a, I64 -> Vault(a)
\t\tseal = |payload, salt| Vault.{_roc_record_lit(vlt_init)}

\t\tunseal : Vault(a) -> a
\t\tunseal = |v| v.payload

\t\tresalt : Vault(a), I64 -> Vault(a)
\t\tresalt = |v, dx| Vault.{_roc_record_lit(vlt_resalt)}

\t\tscore : Vault(a) -> I64 where [a.score : a -> I64]
\t\tscore = |v| {vlt_score}
\t}}

\tMeter := {{ bonus : I64 ?? {_roc_i64(base.meter_default_bonus)}, x : I64, note : Str }}.{{
\t\tis_eq : _

\t\tscore : Meter -> I64
\t\tscore = |m| {meter_score}
\t}}

\tWrap(a) := [Box(a), Empty].{{
\t\tis_eq : _
\t\tmap : _

\t\tscore : Wrap(a) -> I64 where [a.score : a -> I64]
\t\tscore = |w| match w {{
\t\t\tBox(inner) => inner.score() + {_roc_i64(base.wrap_box_bias)}
\t\t\tEmpty => {_roc_i64(base.wrap_empty_score)}
\t\t}}
\t}}

\tMeta : {{ k : I64, tag : Str }}

\tbase_num : I64
\tbase_num = {base_num}

\tbase_str : Str
\tbase_str = {_roc_str(base.base_str)}

\tbase_secret : Secret
\tbase_secret = Secret.make(base_num, base_str)

\tbase_token : Token
\tbase_token = {base_tok}

\tbase_meter : Meter
\tbase_meter = Meter.{{ x: {_roc_i64(base.base_meter_x)}, note: {_roc_str(base.base_meter_note)} }}

\tbase_wrap : Wrap(Secret)
\tbase_wrap = Wrap.Box(base_secret)

\teval_score : a -> I64 where [a.score : a -> I64]
\teval_score = |x| x.score()

\tsum_scores : a, b -> I64 where [a.score : a -> I64, b.score : b -> I64]
\tsum_scores = |a, b| a.score() + b.score()

\tapply_twice : a, (a -> a) -> a
\tapply_twice = |x, f| f(f(x))

\tmap_score : a, (I64 -> I64) -> I64 where [a.score : a -> I64]
\tmap_score = |x, f| f(x.score())

\tsame_eq : a, a -> Bool where [a.is_eq : a, a -> Bool]
\tsame_eq = |a, b| a == b
}}
"""


def _emit_branch(bmod: ref.BranchMod) -> str:
    is_left = bmod.name == "Left"
    inner_field = "s" if is_left else "t"
    inner_ty = "Base.Secret" if is_left else "Base.Token"
    k_field = "bias" if is_left else "scale"
    ctfe_obj_name = "left_box" if is_left else "right_seal"
    ctfe_inner = "Base.base_secret" if is_left else "Base.base_token"

    op_fields = [(fs.name, fs.ty) for fs in bmod.opaque_privs] + [(inner_field, inner_ty), (k_field, "I64")]
    op_init = [(fs.name, _roc_field_val(fs.ty, fs.val)) for fs in bmod.opaque_privs] + [(inner_field, inner_field), (k_field, k_field)]
    op_adj = [(fs.name, f"b.{fs.name}") for fs in bmod.opaque_privs] + [(inner_field, f"b.{inner_field}"), (k_field, f"b.{k_field} + dx")]
    op_score = _emit_formula(
        bmod.opaque_score,
        {
            "iscore": f"b.{inner_field}.score()",
            "k": f"b.{k_field}",
            "priv": _roc_priv_sum_expr("b", bmod.opaque_privs),
        },
    )
    nom_score = _emit_formula(
        bmod.nominal_score,
        {
            "mscore": "r.m.score()",
            "w": "r.weight",
            "pad": "r.pad",
        },
    )
    step_body = _emit_formula(bmod.step_formula, {"x": "x"})
    comb_body = _emit_formula(bmod.combine_formula, {"a": "a", "b": "b"})
    tag_body = _emit_formula(
        bmod.tag_val_formula,
        {"v": "s.val()", "tlen": "s.label().count_utf8_bytes().to_i64_wrap()"},
    )
    adj_body = _emit_formula(bmod.adjuster_formula, {"k": "k", "x": "x", "sx": "sx"})

    return f"""# Diamond branch module `{bmod.name}`: re-exports Base types, defines own :: and := types, shadows helpers
import Base

{bmod.name} :: [].{{
\tReSecret : Base.Secret
\tReMeter : Base.Meter
\tReToken : Base.Token
\tReVault(a) : Base.Vault(a)
\tReWrap(a) : Base.Wrap(a)

\t{bmod.opaque_name} :: {_roc_record_type(op_fields)}.{{
\t\tis_eq : _

\t\tmake : {inner_ty}, I64 -> {bmod.opaque_name}
\t\tmake = |{inner_field}, {k_field}| {bmod.opaque_name}.{_roc_record_lit(op_init)}

\t\tadjust : {bmod.opaque_name}, I64 -> {bmod.opaque_name}
\t\tadjust = |b, dx| {bmod.opaque_name}.{_roc_record_lit(op_adj)}

\t\tscore : {bmod.opaque_name} -> I64
\t\tscore = |b| {op_score}
\t}}

\t{bmod.nominal_name} := {{ pad : I64 ?? {_roc_i64(bmod.nominal_default_pad)}, m : Base.Meter, weight : I64 }}.{{
\t\tis_eq : _

\t\tscore : {bmod.nominal_name} -> I64
\t\tscore = |r| {nom_score}
\t}}

\tstep : I64 -> I64
\tstep = |x| {step_body}

\tcombine : I64, I64 -> I64
\tcombine = |a, b| {comb_body}

\ttag_val : ReSecret -> I64
\ttag_val = |s| {tag_body}

\tmk_adjuster : I64 -> (I64 -> I64)
\tmk_adjuster = |k| |x| {{
\t\tsx = step(x)
\t\t{adj_body}
\t}}

\tupd_row : {{ k : I64, tag : Str, ..r }}, I64 -> {{ k : I64, tag : Str, ..r }}
\tupd_row = |rec, d| {{ ..rec, k: rec.k + step(d), tag: Str.concat(rec.tag, {_roc_str(bmod.row_suffix)}) }}

\tscore_pair : a, b -> I64 where [a.score : a -> I64, b.score : b -> I64]
\tscore_pair = |a, b| combine(a.score(), b.score())

\tbranch_num : I64
\tbranch_num = Base.base_num + step({_roc_i64(bmod.ctfe_step_arg)})

\tbranch_secret_score : I64
\tbranch_secret_score = tag_val(Base.base_secret)

\t{ctfe_obj_name} : {bmod.opaque_name}
\t{ctfe_obj_name} = {bmod.opaque_name}.make({ctfe_inner}, {_roc_i64(bmod.ctfe_opaque_k)})
}}
"""


def _emit_mid(mid: ref.MidMod) -> str:
    vp_fields = [(fs.name, fs.ty) for fs in mid.vp_privs] + [
        ("lv", "Left.ReVault(Left.LBox)"),
        ("rv", "Right.ReVault(Right.RBox)"),
    ]
    vp_init = [(fs.name, _roc_field_val(fs.ty, fs.val)) for fs in mid.vp_privs] + [
        ("lv", "lv"),
        ("rv", "rv"),
    ]
    vp_score = _emit_formula(
        mid.vp_score,
        {
            "ls": "vp.lv.score()",
            "rs": "vp.rv.score()",
            "priv": _roc_priv_sum_expr("vp", mid.vp_privs),
        },
    )
    br_score = _emit_formula(
        mid.bridge_score,
        {
            "ls": "br.left.score()",
            "rs": "br.right.score()",
            "bias": "br.bias",
        },
    )

    return f"""# Diamond join module `Mid`: imports Base, Left, and Right; combines branches & CTFE
import Base
import Left
import Right

Mid :: [].{{
\tMidSecret : Left.ReSecret
\tMidMeter : Right.ReMeter

\tBridge := {{ left : Left.LBox, right : Right.RSeal, bias : I64 }}.{{
\t\tis_eq : _

\t\tscore : Bridge -> I64
\t\tscore = |br| {br_score}
\t}}

\tVaultPair :: {_roc_record_type(vp_fields)}.{{
\t\tis_eq : _

\t\tmake : Left.ReVault(Left.LBox), Right.ReVault(Right.RBox) -> VaultPair
\t\tmake = |lv, rv| VaultPair.{_roc_record_lit(vp_init)}

\t\tscore : VaultPair -> I64
\t\tscore = |vp| {vp_score}
\t}}

\tmid_num : I64
\tmid_num = Left.combine(Base.base_num, Left.branch_num) + Right.combine(Right.branch_num, {_roc_i64(mid.mid_bias)})

\tmid_bridge : Bridge
\tmid_bridge = Bridge.{{ left: Left.left_box, right: Right.right_seal, bias: mid_num }}

\tdiamond_eval : MidSecret, Base.Token, MidMeter, I64 -> I64
\tdiamond_eval = |s, t, m, x| {{
\t\tlb = Left.LBox.make(s, Left.step(x))
\t\trs = Right.RSeal.make(t, Right.step(x))
\t\trb = Right.RBox.{{ m, weight: Right.step(2.I64) }}
\t\tvp = VaultPair.make(Base.Vault.seal(lb, Left.tag_val(s)), Base.Vault.seal(rb, Right.tag_val(s)))
\t\tbr = Bridge.{{ left: lb, right: rs, bias: mid_num }}
\t\tinner = {mid.diamond_inner_branch}.combine(Base.eval_score(vp), Base.eval_score(br))
\t\tadj_l = Left.mk_adjuster(Left.tag_val(s))
\t\tadj_r = Right.mk_adjuster(Right.tag_val(s))
\t\tadj_res = adj_l(x) + adj_r(x)
\t\t{mid.diamond_outer_branch}.combine(inner, adj_res)
\t}}

\tapply_branch_closures : I64, I64 -> I64
\tapply_branch_closures = |a, b| {{
\t\tfl = Left.mk_adjuster(a)
\t\tfr = Right.mk_adjuster(b)
\t\tvl = Base.apply_twice(a + b, fl)
\t\tvr = Base.apply_twice(a - b, fr)
\t\tLeft.combine(vl, Right.combine(vr, mid_num))
\t}}

\tdiamond_row : {{ k : I64, tag : Str, ..r }}, I64 -> {{ k : I64, tag : Str, ..r }}
\tdiamond_row = |rec, d| {{
\t\tr1 = Left.upd_row(rec, d)
\t\tr2 = Right.upd_row(r1, d)
\t\t{{ ..r2, k: r2.k + {_roc_i64(mid.mid_bias)}, tag: Str.concat(r2.tag, {_roc_str(mid.row_suffix)}) }}
\t}}

\tfold_diamond : a, List(I64), (I64, I64 -> I64) -> I64 where [a.score : a -> I64]
\tfold_diamond = |obj, xs, step| xs.fold(obj.score(), |acc, v| step(acc, v))
}}
"""


def _emit_leaf(leaf: ref.LeafMod) -> str:
    sl_fields = [(fs.name, fs.ty) for fs in leaf.seal_privs] + [
        ("bridge", "Mid.Bridge"),
        ("extra", "I64"),
    ]
    sl_init = [(fs.name, _roc_field_val(fs.ty, fs.val)) for fs in leaf.seal_privs] + [
        ("bridge", "bridge"),
        ("extra", "extra"),
    ]
    sl_score = _emit_formula(
        leaf.seal_score,
        {
            "bs": "sl.bridge.score()",
            "extra": "sl.extra",
            "priv": _roc_priv_sum_expr("sl", leaf.seal_privs),
        },
    )

    return f"""# Multi-path tail module `Leaf`: imports Base, Left, Right, and Mid
import Base
import Left
import Right
import Mid

Leaf :: [].{{
\tSealLeaf :: {_roc_record_type(sl_fields)}.{{
\t\tis_eq : _

\t\tmake : Mid.Bridge, I64 -> SealLeaf
\t\tmake = |bridge, extra| SealLeaf.{_roc_record_lit(sl_init)}

\t\tscore : SealLeaf -> I64
\t\tscore = |sl| {sl_score}
\t}}

\tleaf_num : I64
\tleaf_num = {leaf.combine_branch}.combine(Mid.mid_num, Left.branch_num + Right.branch_num) + {_roc_i64(leaf.leaf_bias)}

\tleaf_seal : SealLeaf
\tleaf_seal = SealLeaf.make(Mid.mid_bridge, leaf_num)

\tleaf_combine : a, b, I64 -> I64 where [a.score : a -> I64, b.score : b -> I64]
\tleaf_combine = |a, b, k| {{
\t\tfa = Left.mk_adjuster(k)
\t\tfb = Right.mk_adjuster(k)
\t\tva = Base.map_score(a, fa)
\t\tvb = Base.map_score(b, fb)
\t\t{leaf.combine_branch}.combine(va, vb) + leaf_num
\t}}

\tleaf_row : {{ k : I64, tag : Str, ..r }}, I64 -> {{ k : I64, tag : Str, ..r }}
\tleaf_row = |rec, d| {{
\t\tr1 = Mid.diamond_row(rec, d)
\t\t{{ ..r1, k: r1.k + {_roc_i64(leaf.leaf_bias)}, tag: Str.concat(r1.tag, {_roc_str(leaf.row_suffix)}) }}
\t}}
}}
"""


def _emit_obj(e: ref.ObjExpr) -> str:
    if isinstance(e, ref.ObjCtfeSecret):
        return "Base.base_secret"
    if isinstance(e, ref.ObjMakeSecret):
        v = f"({_roc_i64(e.v)} + z)" if e.use_z else _roc_i64(e.v)
        return f"Base.Secret.make({v}, {_roc_str(e.tag)})"
    if isinstance(e, ref.ObjBumpSecret):
        return f"({_emit_obj(e.inner)}).bump({_roc_i64(e.dx)})"
    if isinstance(e, ref.ObjRetagSecret):
        return f"({_emit_obj(e.inner)}).retag({_roc_str(e.suf)})"
    if isinstance(e, ref.ObjTwiceBumpSecret):
        return f"Base.apply_twice({_emit_obj(e.inner)}, |s| s.bump({_roc_i64(e.dx)}))"
    if isinstance(e, ref.ObjCtfeToken):
        return "Base.base_token"
    if isinstance(e, ref.ObjMakeToken):
        n = f"({_roc_i64(e.n)} + z)" if e.use_z else _roc_i64(e.n)
        if e.hidden:
            return f"Base.Token.mk_hidden({n}, {_roc_str(e.tag)})"
        return f"Base.Token.mk_sealed({n})"
    if isinstance(e, ref.ObjShiftToken):
        return f"({_emit_obj(e.inner)}).shift({_roc_i64(e.dx)})"
    if isinstance(e, ref.ObjCtfeMeter):
        return "Base.base_meter"
    if isinstance(e, ref.ObjMakeMeter):
        x = f"({_roc_i64(e.x)} + z)" if e.use_z else _roc_i64(e.x)
        if e.bonus is None:
            return f"Base.Meter.{{ x: {x}, note: {_roc_str(e.note)} }}"
        return f"Base.Meter.{{ bonus: {_roc_i64(e.bonus)}, x: {x}, note: {_roc_str(e.note)} }}"
    if isinstance(e, ref.ObjCtfeLBox):
        return "Left.left_box"
    if isinstance(e, ref.ObjMakeLBox):
        return f"Left.LBox.make({_emit_obj(e.secret)}, {_roc_i64(e.bias)})"
    if isinstance(e, ref.ObjAdjustLBox):
        return f"({_emit_obj(e.inner)}).adjust({_roc_i64(e.dx)})"
    if isinstance(e, ref.ObjCtfeRSeal):
        return "Right.right_seal"
    if isinstance(e, ref.ObjMakeRSeal):
        return f"Right.RSeal.make({_emit_obj(e.token)}, {_roc_i64(e.scale)})"
    if isinstance(e, ref.ObjAdjustRSeal):
        return f"({_emit_obj(e.inner)}).adjust({_roc_i64(e.dx)})"
    if isinstance(e, ref.ObjMakeBranchNom):
        tname = "Left.LRec" if e.branch == "Left" else "Right.RBox"
        m_s = _emit_obj(e.meter)
        if e.pad is None:
            return f"{tname}.{{ m: {m_s}, weight: {_roc_i64(e.weight)} }}"
        return f"{tname}.{{ pad: {_roc_i64(e.pad)}, m: {m_s}, weight: {_roc_i64(e.weight)} }}"
    if isinstance(e, ref.ObjMakeVault):
        return f"Base.Vault.seal({_emit_obj(e.inner)}, {_roc_i64(e.salt)})"
    if isinstance(e, ref.ObjResaltVault):
        return f"({_emit_obj(e.inner)}).resalt({_roc_i64(e.dx)})"
    if isinstance(e, ref.ObjUnsealVault):
        return f"({_emit_obj(e.inner)}).unseal()"
    if isinstance(e, ref.ObjMakeWrapBox):
        return f"Base.Wrap.Box({_emit_obj(e.inner)})"
    if isinstance(e, ref.ObjMakeWrapEmpty):
        return f"({{\n\t\tw_empty : Base.Wrap({e.inner_ty})\n\t\tw_empty = Base.Wrap.Empty\n\t\tw_empty\n\t}})"
    if isinstance(e, ref.ObjCtfeWrap):
        return "Base.base_wrap"
    if isinstance(e, ref.ObjMapWrapSecret):
        return f"({_emit_obj(e.inner)}).map(|s| s.bump({_roc_i64(e.dx)}))"
    if isinstance(e, ref.ObjMapWrapAppItem):
        return f"({_emit_obj(e.inner)}).map(|it| AppItem.{{ base: it.base + {_roc_i64(e.dx)}, tag: it.tag }})"
    if isinstance(e, ref.ObjMakeBridge):
        return f"Mid.Bridge.{{ left: {_emit_obj(e.lbox)}, right: {_emit_obj(e.rseal)}, bias: {_roc_i64(e.bias)} }}"
    if isinstance(e, ref.ObjCtfeBridge):
        return "Mid.mid_bridge"
    if isinstance(e, ref.ObjMakeVaultPair):
        lv = f"Base.Vault.seal({_emit_obj(e.lbox)}, {_roc_i64(e.salt1)})"
        rv = f"Base.Vault.seal({_emit_obj(e.rbox)}, {_roc_i64(e.salt2)})"
        return f"Mid.VaultPair.make({lv}, {rv})"
    if isinstance(e, ref.ObjMakeSealLeaf):
        return f"Leaf.SealLeaf.make({_emit_obj(e.bridge)}, {_roc_i64(e.extra)})"
    if isinstance(e, ref.ObjCtfeSealLeaf):
        return "Leaf.leaf_seal"
    if isinstance(e, ref.ObjMakeAppItem):
        b = f"({_roc_i64(e.base)} + z)" if e.use_z else _roc_i64(e.base)
        return f"AppItem.{{ base: {b}, tag: {_roc_str(e.tag)} }}"
    raise TypeError(f"unknown ObjExpr: {e!r}")


def _emit_app_expr(e: ref.AppExpr) -> str:
    if isinstance(e, ref.EInt):
        return f"({_roc_i64(e.val)} + z)" if e.use_z else _roc_i64(e.val)
    if isinstance(e, ref.EBin):
        l = _emit_app_expr(e.left)
        r = _emit_app_expr(e.right)
        if e.op == "add":
            return f"({l} + {r})"
        if e.op == "sub":
            return f"({l} - {r})"
        if e.op == "rem":
            return f"I64.rem_by({l}, {r})"
        raise ValueError(f"unknown op: {e.op}")
    if isinstance(e, ref.ECtfeNum):
        return f"{e.mod}.{e.name}"
    if isinstance(e, ref.EStep):
        return f"{e.branch}.step({_emit_app_expr(e.arg)})"
    if isinstance(e, ref.ECombine):
        return f"{e.branch}.combine({_emit_app_expr(e.a)}, {_emit_app_expr(e.b)})"
    if isinstance(e, ref.ETagVal):
        return f"{e.branch}.tag_val({_emit_obj(e.secret)})"
    if isinstance(e, ref.EAdjusterCall):
        fn = f"{e.branch}.mk_adjuster({_emit_app_expr(e.k)})"
        arg = _emit_app_expr(e.arg)
        if e.twice:
            return f"Base.apply_twice({arg}, {fn})"
        return f"({fn})({arg})"
    if isinstance(e, ref.EScore):
        o = _emit_obj(e.obj)
        if e.via == "method":
            return f"({o}).score()"
        if e.via == "base_eval":
            return f"Base.eval_score({o})"
        if e.via == "left_map":
            return f"Base.map_score({o}, Left.mk_adjuster({_roc_i64(e.map_k)}))"
        if e.via == "right_map":
            return f"Base.map_score({o}, Right.mk_adjuster({_roc_i64(e.map_k)}))"
        raise ValueError(f"unknown EScore via: {e.via}")
    if isinstance(e, ref.EScorePair):
        a = _emit_obj(e.a)
        b = _emit_obj(e.b)
        if e.mod == "Base":
            return f"Base.sum_scores({a}, {b})"
        return f"{e.mod}.score_pair({a}, {b})"
    if isinstance(e, ref.EDiamondEval):
        return f"Mid.diamond_eval({_emit_obj(e.secret)}, {_emit_obj(e.token)}, {_emit_obj(e.meter)}, {_emit_app_expr(e.x)})"
    if isinstance(e, ref.EApplyBranchClosures):
        return f"Mid.apply_branch_closures({_emit_app_expr(e.a)}, {_emit_app_expr(e.b)})"
    if isinstance(e, ref.EFoldDiamond):
        xs = "[" + ", ".join(_roc_i64(x) for x in e.xs) + "]"
        return f"Mid.fold_diamond({_emit_obj(e.obj)}, {xs}, |acc, v| {e.branch}.combine(acc, v))"
    if isinstance(e, ref.ELeafCombine):
        return f"Leaf.leaf_combine({_emit_obj(e.a)}, {_emit_obj(e.b)}, {_roc_i64(e.k)})"
    if isinstance(e, ref.EIfEqObj):
        a = _emit_obj(e.a)
        b = _emit_obj(e.b)
        cond = f"Base.same_eq({a}, {b})" if e.via_base else f"(({a}) == ({b}))"
        return f"(if {cond} {_emit_app_expr(e.then_e)} else {_emit_app_expr(e.else_e)})"
    raise TypeError(f"unknown AppExpr: {e!r}")


def _roc_fmt_field_access(rec_var: str, name: str, ty: str) -> str:
    if ty == "Bool":
        return f"fmt_bool({rec_var}.{name})"
    if ty == "Str":
        return f"{rec_var}.{name}"
    return f"{rec_var}.{name}.to_str()"


def _emit_case(c: ref.CaseSpec, idx: int) -> tuple[str, str]:
    var = f"line_{idx}"
    if isinstance(c, ref.CaseI64):
        expr_s = _emit_app_expr(c.expr)
        code = f'\t{var} = Str.concat({_roc_str(c.label + ":")}, ({expr_s}).to_str())'
        return var, code
    if isinstance(c, ref.CaseEq):
        a = _emit_obj(c.a)
        b = _emit_obj(c.b)
        cond = f"Base.same_eq({a}, {b})" if c.via_base else f"(({a}) == ({b}))"
        code = f'\t{var} = Str.concat({_roc_str(c.label + ":")}, fmt_bool({cond}))'
        return var, code
    if isinstance(c, ref.CaseRow):
        sc = c.schema
        rec_fields = [
            (sc.pre_name, _roc_field_val(sc.pre_ty, sc.pre_val)),
            ("k", f"({_roc_i64(c.init_k)} + z)"),
            (sc.mid_name, _roc_field_val(sc.mid_ty, sc.mid_val)),
            ("tag", _roc_str(c.init_tag)),
            (sc.post_name, _roc_field_val(sc.post_ty, sc.post_val)),
        ]
        lines = [f"\t{var} = {{", f"\t\tr0 = {_roc_record_lit(rec_fields)}"]
        prev = "r0"
        for step_i, (mod, delta) in enumerate(c.ops, start=1):
            nxt = f"r{step_i}"
            fn = {
                "Left": "Left.upd_row",
                "Right": "Right.upd_row",
                "Mid": "Mid.diamond_row",
                "Leaf": "Leaf.leaf_row",
            }[mod]
            lines.append(f"\t\t{nxt} = {fn}({prev}, {_roc_i64(delta)})")
            prev = nxt
        pre_s = _roc_fmt_field_access(prev, sc.pre_name, sc.pre_ty)
        mid_s = _roc_fmt_field_access(prev, sc.mid_name, sc.mid_ty)
        post_s = _roc_fmt_field_access(prev, sc.post_name, sc.post_ty)
        lines.append(
            f'\t\tStr.join_with([{_roc_str(c.label + ":snap=")}, r0.k.to_str(), "/", r0.tag, '
            f'"|upd=", {prev}.k.to_str(), "/", {prev}.tag, "|ext=", {pre_s}, ",", {mid_s}, ",", {post_s}], "")'
        )
        lines.append("\t}")
        return var, "\n".join(lines)
    if isinstance(c, ref.CaseSecretStr):
        s_expr = _emit_obj(c.secret)
        code = (
            f"\t{var} = {{\n"
            f"\t\ts_val = {s_expr}\n"
            f'\t\tStr.join_with([{_roc_str(c.label + ":")}, s_val.val().to_str(), "/", s_val.label(), "/", s_val.score().to_str()], "")\n'
            f"\t}}"
        )
        return var, code
    raise TypeError(f"unknown CaseSpec: {c!r}")


def _emit_app(prog: ref.DagProgram) -> str:
    imports = ["import Base", "import Left", "import Right", "import Mid"]
    if prog.leaf is not None:
        imports.append("import Leaf")
    import_block = "\n".join(imports)

    case_vars: list[str] = []
    case_blocks: list[str] = []
    for idx, c in enumerate(prog.cases):
        v, blk = _emit_case(c, idx)
        case_vars.append(v)
        case_blocks.append(blk)

    cases_src = "\n".join(case_blocks)
    lines_list = "[" + ", ".join(case_vars) + "]"

    return f"""# Diamond DAG entry point (seed={prog.seed})
{import_block}

AppItem := {{ base : I64, tag : Str }}.{{
\tis_eq : _

\tscore : AppItem -> I64
\tscore = |it| it.base * {_roc_i64(prog.app_item_mul)} + it.tag.count_utf8_bytes().to_i64_wrap()
}}

fmt_bool : Bool -> Str
fmt_bool = |b| if b "T" else "F"

main! = |args| {{
\tz = args.len().to_i64_wrap() * 0.I64
\ts_re : Left.ReSecret
\ts_re = Base.base_secret
\t_keep_alias = s_re.val() + z
{cases_src}
\techo!(Str.join_with({lines_list}, "\\n"))
\tOk({{}})
}}
"""


def emit_modules(prog: ref.DagProgram) -> dict[str, str]:
    """Emit all Roc module source files for `prog` as `{filename: source}`."""
    files: dict[str, str] = {
        "Base.roc": _emit_base(prog.base),
        "Left.roc": _emit_branch(prog.left),
        "Right.roc": _emit_branch(prog.right),
        "Mid.roc": _emit_mid(prog.mid),
        "app.roc": _emit_app(prog),
    }
    if prog.leaf is not None:
        files["Leaf.roc"] = _emit_leaf(prog.leaf)
    return files


# ---------------------------------------------------------------------------
# M3: Negative encapsulation probes (must be rejected by `roc check`, never panic)
# ---------------------------------------------------------------------------

def emit_encapsulation_probes(prog: ref.DagProgram) -> list[tuple[str, str]]:
    """Return `[(probe_filename, probe_source), ...]` testing opaque `::` encapsulation."""
    sec_ctor_fields = ", ".join(
        [f"{fs.name}: {_roc_field_val(fs.ty, fs.val)}" for fs in prog.base.secret_privs]
        + ['v: 1.I64', 'tag: "hack"']
    )
    rseal_ctor_fields = ", ".join(
        [f"{fs.name}: {_roc_field_val(fs.ty, fs.val)}" for fs in prog.right.opaque_privs]
        + ["t: Base.base_token", "scale: 2.I64"]
    )
    probes: list[tuple[str, str]] = [
        (
            "probe_secret_field.roc",
            """import Base

main! = |_| {
\ts = Base.base_secret
\techo!(s.v.to_str())
\tOk({})
}
""",
        ),
        (
            "probe_secret_ctor.roc",
            f"""import Base

main! = |_| {{
\ts = Base.Secret.{{ {sec_ctor_fields} }}
\techo!(s.val().to_str())
\tOk({{}})
}}
""",
        ),
        (
            "probe_secret_destruct.roc",
            """import Base

main! = |_| {
\t{ v, .. } = Base.base_secret
\techo!(v.to_str())
\tOk({})
}
""",
        ),
        (
            "probe_reexport_field.roc",
            """import Base
import Left
import Mid

main! = |_| {
\ts : Mid.MidSecret
\ts = Base.base_secret
\techo!(s.v.to_str())
\tOk({})
}
""",
        ),
        (
            "probe_reexport_ctor.roc",
            f"""import Base
import Left

main! = |_| {{
\ts = Left.ReSecret.{{ {sec_ctor_fields} }}
\techo!(s.val().to_str())
\tOk({{}})
}}
""",
        ),
        (
            "probe_token_ctor.roc",
            """import Base

main! = |_| {
\tt = Base.Token.Hidden(1.I64, "bad")
\techo!(t.score().to_str())
\tOk({})
}
""",
        ),
        (
            "probe_token_match.roc",
            """import Base

main! = |_| {
\tt = Base.base_token
\tn = match t {
\t\tHidden(x, _) => x
\t\tSealed(x) => x
\t}
\techo!(n.to_str())
\tOk({})
}
""",
        ),
        (
            "probe_vault_field.roc",
            """import Base

main! = |_| {
\tv = Base.Vault.seal(Base.base_secret, 3.I64)
\techo!(v.salt.to_str())
\tOk({})
}
""",
        ),
        (
            "probe_lbox_field.roc",
            """import Left

main! = |_| {
\tb = Left.left_box
\techo!(b.bias.to_str())
\tOk({})
}
""",
        ),
        (
            "probe_rseal_ctor.roc",
            f"""import Base
import Right

main! = |_| {{
\tr = Right.RSeal.{{ {rseal_ctor_fields} }}
\techo!(r.score().to_str())
\tOk({{}})
}}
""",
        ),
        (
            "probe_vp_field.roc",
            """import Base
import Left
import Right
import Mid

main! = |_| {
\trb = Right.RBox.{ m: Base.base_meter, weight: 2.I64 }
\tvp = Mid.VaultPair.make(Base.Vault.seal(Left.left_box, 1.I64), Base.Vault.seal(rb, 2.I64))
\techo!(vp.lv.score().to_str())
\tOk({})
}
""",
        ),
    ]
    if prog.leaf is not None:
        probes.append(
            (
                "probe_leaf_field.roc",
                """import Leaf

main! = |_| {
\tsl = Leaf.leaf_seal
\techo!(sl.extra.to_str())
\tOk({})
}
""",
            )
        )
    return probes
