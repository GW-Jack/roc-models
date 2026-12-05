"""Pure-Python typed AST and exact reference evaluator for `module-graph-contract`.

Models a 4-to-6 module Roc diamond DAG:
  Base.roc  (root: opaque `::` record/tag/generic, transparent `:=` record/generic,
             alias `:`, CTFE constants, `where`-constrained polymorphic helpers)
  Left.roc  (branch A: imports Base, re-exports Base types, defines own `::` and `:=`
             types, shadowed helpers `step`/`combine`/`tag_val`/`mk_adjuster`/`upd_row`/
             `score_pair`, and CTFE constants)
  Right.roc (branch B: imports Base, re-exports Base types, defines own `::` and `:=`
             types, identically-named shadowed helpers with distinct formulas, and CTFE constants)
  Mid.roc   (diamond join: imports Base, Left, Right; chained re-exports, Bridge `:=`,
             VaultPair `::`, cross-module HOFs/closures/open-record updates, CTFE constants)
  Leaf.roc  (optional tail/multi-path module: imports Base, Left, Right, Mid;
             SealLeaf `::`, cross-module HOF/row helper, CTFE constants)
  app.roc   (entry point: defines local `AppItem :=`, runs compositional cases with runtime
             zero `z` to prevent constant folding while also exercising CTFE constants)

Every value and operation here has exact, deterministic semantics matching Roc's I64/U8/Bool/Str
arithmetic (`I64.rem_by` truncating toward zero), opaque/nominal structural equality,
derived `map`, closure environment snapshots, row-polymorphic open-record updates, and
cross-module static `where` dispatch.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Union


# ---------------------------------------------------------------------------
# Exact scalar helpers matching Roc
# ---------------------------------------------------------------------------

I64_MIN = -(1 << 63)
I64_MAX = (1 << 63) - 1


def check_i64(n: int) -> int:
    if n < I64_MIN or n > I64_MAX:
        raise OverflowError(f"I64 overflow in reference model: {n}")
    return n


def i64_rem_by(a: int, b: int) -> int:
    """Exact Roc I64.rem_by (truncating remainder toward zero)."""
    if b == 0:
        raise ZeroDivisionError("I64.rem_by divisor is zero")
    q = (abs(a) // abs(b)) * (-1 if (a < 0) ^ (b < 0) else 1)
    return check_i64(a - q * b)


def utf8_len(s: str) -> int:
    return len(s.encode("utf-8"))


def fmt_bool(b: bool) -> str:
    return "T" if b else "F"


# ---------------------------------------------------------------------------
# Private/extra field specifications (used for layout diversity & M2 layout edits)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FieldSpec:
    """A private or extra record field with a deterministic value and optional score weight."""
    name: str
    ty: str  # "U8" | "Bool" | "I64" | "Str"
    val: Any
    weight: int = 0  # contribution multiplier into `.score()` (0 means layout-only)

    def score_contrib(self) -> int:
        if self.weight == 0:
            return 0
        if self.ty == "U8" or self.ty == "I64":
            return check_i64(int(self.val) * self.weight)
        if self.ty == "Bool":
            return check_i64((1 if self.val else 0) * self.weight)
        if self.ty == "Str":
            return check_i64(utf8_len(str(self.val)) * self.weight)
        raise ValueError(f"unknown field type: {self.ty}")


@dataclass(frozen=True)
class ExtraTagSpec:
    """An optional extra variant inside opaque `Base.Token` (for M2 discriminant layout edits)."""
    name: str
    payload_ty: str | None = None  # None | "U8" | "I64" | "Str"


# ---------------------------------------------------------------------------
# Compositional scalar formula AST (for module methods, shadowed helpers, CTFE)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FInt:
    val: int


@dataclass(frozen=True)
class FVar:
    name: str


@dataclass(frozen=True)
class FBin:
    op: str  # "add" | "sub" | "mul" | "rem"
    left: Formula
    right: Formula


@dataclass(frozen=True)
class FIfPos:
    """if cond > 0 then_e else else_e."""
    cond: Formula
    then_e: Formula
    else_e: Formula


Formula = Union[FInt, FVar, FBin, FIfPos]


def eval_formula(f: Formula, env: dict[str, int]) -> int:
    if isinstance(f, FInt):
        return check_i64(f.val)
    if isinstance(f, FVar):
        return check_i64(env[f.name])
    if isinstance(f, FBin):
        l = eval_formula(f.left, env)
        r = eval_formula(f.right, env)
        if f.op == "add":
            return check_i64(l + r)
        if f.op == "sub":
            return check_i64(l - r)
        if f.op == "mul":
            return check_i64(l * r)
        if f.op == "rem":
            return i64_rem_by(l, r)
        raise ValueError(f"unknown formula op: {f.op}")
    if isinstance(f, FIfPos):
        c = eval_formula(f.cond, env)
        return eval_formula(f.then_e if c > 0 else f.else_e, env)
    raise TypeError(f"unexpected formula node: {f!r}")


# ---------------------------------------------------------------------------
# Module definitions in the DAG
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BaseMod:
    # Private fields of `Base.Secret :: { <secret_privs...>, v : I64, tag : Str }`
    secret_privs: tuple[FieldSpec, ...]
    secret_score: Formula  # env: {"v": v, "tlen": utf8_len(tag), "priv": priv_sum}

    # Extra variants of `Base.Token :: [Hidden(I64, Str), Sealed(I64), <token_extras...>]`
    token_extras: tuple[ExtraTagSpec, ...]
    token_hidden_score: Formula  # env: {"n": n, "tlen": utf8_len(s)}
    token_sealed_score: Formula  # env: {"n": n}

    # Private fields of `Base.Vault(a) :: { <vault_privs...>, payload : a, salt : I64 }`
    vault_privs: tuple[FieldSpec, ...]
    vault_score: Formula  # env: {"pscore": payload.score(), "salt": salt, "priv": priv_sum}

    # Defaulted field of `Base.Meter := { bonus : I64 ?? <meter_default_bonus>, x : I64, note : Str }`
    meter_default_bonus: int
    meter_score: Formula  # env: {"x": x, "bonus": bonus, "nlen": utf8_len(note)}

    # Wrap(a) := [Box(a), Empty] score parameters
    wrap_box_bias: int
    wrap_empty_score: int

    # Top-level CTFE constants in Base
    base_num_expr: Formula  # env: {}
    base_str: str
    base_token_is_hidden: bool
    base_token_n: int
    base_meter_x: int
    base_meter_note: str


@dataclass(frozen=True)
class BranchMod:
    """Shared structure for `Left` and `Right` branches of the diamond."""
    name: str  # "Left" | "Right"
    # Opaque type: Left.LBox (wraps Base.Secret) or Right.RSeal (wraps Base.Token)
    opaque_name: str  # "LBox" | "RSeal"
    opaque_privs: tuple[FieldSpec, ...]
    opaque_score: Formula  # env: {"iscore": inner.score(), "k": bias_or_scale, "priv": priv_sum}

    # Transparent type: Left.LRec or Right.RBox (wraps Base.Meter + weight : I64)
    nominal_name: str  # "LRec" | "RBox"
    nominal_default_pad: int
    nominal_score: Formula  # env: {"mscore": m.score(), "w": weight, "pad": pad}

    # Shadowed helpers (identical names in Left and Right, distinct formulas!)
    step_formula: Formula  # env: {"x": x}
    combine_formula: Formula  # env: {"a": a, "b": b}
    tag_val_formula: Formula  # env: {"v": s.v, "tlen": utf8_len(s.tag)}
    adjuster_formula: Formula  # env: {"k": k, "x": x, "sx": step(x)}
    row_suffix: str  # appended to `.tag` by `upd_row`

    # Top-level CTFE constants in this branch
    ctfe_step_arg: int
    ctfe_opaque_k: int


@dataclass(frozen=True)
class MidMod:
    # Private fields of `Mid.VaultPair :: { <vp_privs...>, lv : Base.Vault(Left.LBox), rv : Base.Vault(Right.RBox) }`
    vp_privs: tuple[FieldSpec, ...]
    vp_score: Formula  # env: {"ls": lv.score(), "rs": rv.score(), "priv": priv_sum}

    # Bridge := { left : Left.LBox, right : Right.RSeal, bias : I64 }
    bridge_score: Formula  # env: {"ls": left.score(), "rs": right.score(), "bias": bias}

    # CTFE constant bias
    mid_bias: int

    # `diamond_eval` combines Left & Right scores using this outer branch ("Left" | "Right")
    diamond_outer_branch: str
    diamond_inner_branch: str
    row_suffix: str


@dataclass(frozen=True)
class LeafMod:
    # Private fields of `Leaf.SealLeaf :: { <seal_privs...>, bridge : Mid.Bridge, extra : I64 }`
    seal_privs: tuple[FieldSpec, ...]
    seal_score: Formula  # env: {"bs": bridge.score(), "extra": extra, "priv": priv_sum}
    leaf_bias: int
    combine_branch: str  # "Left" | "Right"
    row_suffix: str


# ---------------------------------------------------------------------------
# Compositional expression AST for `app.roc` cases
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RowSchema:
    """Open-record extra fields sorting before, between, and after core fields `k : I64, tag : Str`."""
    pre_name: str
    pre_ty: str  # "U8" | "Bool" | "I64" | "Str"
    pre_val: Any
    mid_name: str
    mid_ty: str
    mid_val: Any
    post_name: str
    post_ty: str
    post_val: Any


# Object expression AST (evaluates to typed nominal/opaque runtime values)
@dataclass(frozen=True)
class ObjCtfeSecret:
    pass


@dataclass(frozen=True)
class ObjMakeSecret:
    v: int
    tag: str
    use_z: bool = True


@dataclass(frozen=True)
class ObjBumpSecret:
    inner: ObjExpr
    dx: int


@dataclass(frozen=True)
class ObjRetagSecret:
    inner: ObjExpr
    suf: str


@dataclass(frozen=True)
class ObjTwiceBumpSecret:
    inner: ObjExpr
    dx: int


@dataclass(frozen=True)
class ObjCtfeToken:
    pass


@dataclass(frozen=True)
class ObjMakeToken:
    hidden: bool
    n: int
    tag: str
    use_z: bool = True


@dataclass(frozen=True)
class ObjShiftToken:
    inner: ObjExpr
    dx: int


@dataclass(frozen=True)
class ObjCtfeMeter:
    pass


@dataclass(frozen=True)
class ObjMakeMeter:
    x: int
    note: str
    bonus: int | None  # None => omit defaulted field!
    use_z: bool = True


@dataclass(frozen=True)
class ObjCtfeLBox:
    pass


@dataclass(frozen=True)
class ObjMakeLBox:
    secret: ObjExpr
    bias: int


@dataclass(frozen=True)
class ObjAdjustLBox:
    inner: ObjExpr
    dx: int


@dataclass(frozen=True)
class ObjCtfeRSeal:
    pass


@dataclass(frozen=True)
class ObjMakeRSeal:
    token: ObjExpr
    scale: int


@dataclass(frozen=True)
class ObjAdjustRSeal:
    inner: ObjExpr
    dx: int


@dataclass(frozen=True)
class ObjMakeBranchNom:
    branch: str  # "Left" (LRec) | "Right" (RBox)
    meter: ObjExpr
    weight: int
    pad: int | None  # None => omit defaulted field


@dataclass(frozen=True)
class ObjMakeVault:
    inner: ObjExpr
    salt: int


@dataclass(frozen=True)
class ObjResaltVault:
    inner: ObjExpr
    dx: int


@dataclass(frozen=True)
class ObjUnsealVault:
    inner: ObjExpr


@dataclass(frozen=True)
class ObjMakeWrapBox:
    inner: ObjExpr


@dataclass(frozen=True)
class ObjMakeWrapEmpty:
    inner_ty: str  # Roc type annotation for element type, e.g. "Base.Secret", "AppItem"


@dataclass(frozen=True)
class ObjCtfeWrap:
    pass


@dataclass(frozen=True)
class ObjMapWrapSecret:
    """Applies derived `.map(|s| s.bump(dx))` to a `Base.Wrap(Base.Secret)`."""
    inner: ObjExpr
    dx: int


@dataclass(frozen=True)
class ObjMapWrapAppItem:
    """Applies derived `.map(|it| AppItem.{ base: it.base + dx, tag: it.tag })` to `Base.Wrap(AppItem)`."""
    inner: ObjExpr
    dx: int


@dataclass(frozen=True)
class ObjMakeBridge:
    lbox: ObjExpr
    rseal: ObjExpr
    bias: int


@dataclass(frozen=True)
class ObjCtfeBridge:
    pass


@dataclass(frozen=True)
class ObjMakeVaultPair:
    lbox: ObjExpr
    rbox: ObjExpr
    salt1: int
    salt2: int


@dataclass(frozen=True)
class ObjMakeSealLeaf:
    bridge: ObjExpr
    extra: int


@dataclass(frozen=True)
class ObjCtfeSealLeaf:
    pass


@dataclass(frozen=True)
class ObjMakeAppItem:
    base: int
    tag: str
    use_z: bool = True


ObjExpr = Union[
    ObjCtfeSecret,
    ObjMakeSecret,
    ObjBumpSecret,
    ObjRetagSecret,
    ObjTwiceBumpSecret,
    ObjCtfeToken,
    ObjMakeToken,
    ObjShiftToken,
    ObjCtfeMeter,
    ObjMakeMeter,
    ObjCtfeLBox,
    ObjMakeLBox,
    ObjAdjustLBox,
    ObjCtfeRSeal,
    ObjMakeRSeal,
    ObjAdjustRSeal,
    ObjMakeBranchNom,
    ObjMakeVault,
    ObjResaltVault,
    ObjUnsealVault,
    ObjMakeWrapBox,
    ObjMakeWrapEmpty,
    ObjCtfeWrap,
    ObjMapWrapSecret,
    ObjMapWrapAppItem,
    ObjMakeBridge,
    ObjCtfeBridge,
    ObjMakeVaultPair,
    ObjMakeSealLeaf,
    ObjCtfeSealLeaf,
    ObjMakeAppItem,
]


# Scalar I64 expression AST for `app.roc` cases
@dataclass(frozen=True)
class EInt:
    val: int
    use_z: bool = False


@dataclass(frozen=True)
class EBin:
    op: str  # "add" | "sub" | "rem"
    left: AppExpr
    right: AppExpr


@dataclass(frozen=True)
class ECtfeNum:
    mod: str  # "Base" | "Left" | "Right" | "Mid" | "Leaf"
    name: str  # "base_num" | "branch_num" | "branch_secret_score" | "mid_num" | "leaf_num"


@dataclass(frozen=True)
class EStep:
    branch: str  # "Left" | "Right"
    arg: AppExpr


@dataclass(frozen=True)
class ECombine:
    branch: str  # "Left" | "Right"
    a: AppExpr
    b: AppExpr


@dataclass(frozen=True)
class ETagVal:
    branch: str  # "Left" | "Right"
    secret: ObjExpr


@dataclass(frozen=True)
class EAdjusterCall:
    branch: str  # "Left" | "Right"
    k: AppExpr
    arg: AppExpr
    twice: bool = False  # if True, runs Base.apply_twice(arg, <branch>.mk_adjuster(k))


@dataclass(frozen=True)
class EScore:
    obj: ObjExpr
    via: str  # "method" | "base_eval" | "left_map" | "right_map"
    map_k: int = 0


@dataclass(frozen=True)
class EScorePair:
    mod: str  # "Base" | "Left" | "Right"
    a: ObjExpr
    b: ObjExpr


@dataclass(frozen=True)
class EDiamondEval:
    secret: ObjExpr
    token: ObjExpr
    meter: ObjExpr
    x: AppExpr


@dataclass(frozen=True)
class EApplyBranchClosures:
    a: AppExpr
    b: AppExpr


@dataclass(frozen=True)
class EFoldDiamond:
    obj: ObjExpr
    xs: tuple[int, ...]
    branch: str  # "Left" | "Right"


@dataclass(frozen=True)
class ELeafCombine:
    a: ObjExpr
    b: ObjExpr
    k: int


@dataclass(frozen=True)
class EIfEqObj:
    a: ObjExpr
    b: ObjExpr
    via_base: bool  # True => Base.same_eq(a, b), False => a == b
    then_e: AppExpr
    else_e: AppExpr


AppExpr = Union[
    EInt,
    EBin,
    ECtfeNum,
    EStep,
    ECombine,
    ETagVal,
    EAdjusterCall,
    EScore,
    EScorePair,
    EDiamondEval,
    EApplyBranchClosures,
    EFoldDiamond,
    ELeafCombine,
    EIfEqObj,
]


# Case specifications in `app.roc` (each emits one deterministic output line)
@dataclass(frozen=True)
class CaseI64:
    label: str
    expr: AppExpr


@dataclass(frozen=True)
class CaseEq:
    label: str
    a: ObjExpr
    b: ObjExpr
    via_base: bool


@dataclass(frozen=True)
class CaseRow:
    """Tests cross-module row-polymorphic record updates while preserving snapshot & extra fields."""
    label: str
    schema: RowSchema
    init_k: int
    init_tag: str
    ops: tuple[tuple[str, int], ...]  # sequence of (mod in {"Left","Right","Mid","Leaf"}, delta)


@dataclass(frozen=True)
class CaseSecretStr:
    label: str
    secret: ObjExpr


CaseSpec = Union[CaseI64, CaseEq, CaseRow, CaseSecretStr]


@dataclass(frozen=True)
class DagProgram:
    seed: int
    base: BaseMod
    left: BranchMod
    right: BranchMod
    mid: MidMod
    leaf: LeafMod | None  # None => 5-file DAG (Base,Left,Right,Mid,app); else 6-file DAG (+Leaf)
    app_item_mul: int
    cases: tuple[CaseSpec, ...]


# ---------------------------------------------------------------------------
# Runtime values in reference evaluator
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SecretVal:
    privs: tuple[tuple[str, Any], ...]
    v: int
    tag: str


@dataclass(frozen=True)
class TokenVal:
    kind: str  # "Hidden" | "Sealed"
    n: int
    s: str = ""


@dataclass(frozen=True)
class MeterVal:
    bonus: int
    x: int
    note: str


@dataclass(frozen=True)
class VaultVal:
    privs: tuple[tuple[str, Any], ...]
    payload: Any
    salt: int


@dataclass(frozen=True)
class WrapVal:
    is_box: bool
    inner: Any = None


@dataclass(frozen=True)
class LBoxVal:
    privs: tuple[tuple[str, Any], ...]
    s: SecretVal
    bias: int


@dataclass(frozen=True)
class RSealVal:
    privs: tuple[tuple[str, Any], ...]
    t: TokenVal
    scale: int


@dataclass(frozen=True)
class BranchNomVal:
    branch: str  # "Left" | "Right"
    pad: int
    m: MeterVal
    weight: int


@dataclass(frozen=True)
class BridgeVal:
    left: LBoxVal
    right: RSealVal
    bias: int


@dataclass(frozen=True)
class VaultPairVal:
    privs: tuple[tuple[str, Any], ...]
    lv: VaultVal
    rv: VaultVal


@dataclass(frozen=True)
class SealLeafVal:
    privs: tuple[tuple[str, Any], ...]
    bridge: BridgeVal
    extra: int


@dataclass(frozen=True)
class AppItemVal:
    base: int
    tag: str


# ---------------------------------------------------------------------------
# Evaluator
# ---------------------------------------------------------------------------

class DagEvaluator:
    def __init__(self, prog: DagProgram) -> None:
        self.prog = prog
        self._ctfe: dict[tuple[str, str], Any] = {}
        self._eval_all_ctfe()

    # -- helpers for private fields --
    @staticmethod
    def _priv_tuple(specs: tuple[FieldSpec, ...]) -> tuple[tuple[str, Any], ...]:
        return tuple((fs.name, fs.val) for fs in specs)

    @staticmethod
    def _priv_sum(specs: tuple[FieldSpec, ...]) -> int:
        acc = 0
        for fs in specs:
            acc = check_i64(acc + fs.score_contrib())
        return acc

    # -- constructors --
    def make_secret(self, v: int, tag: str) -> SecretVal:
        return SecretVal(self._priv_tuple(self.prog.base.secret_privs), check_i64(v), tag)

    def make_token_hidden(self, n: int, s: str) -> TokenVal:
        return TokenVal("Hidden", check_i64(n), s)

    def make_token_sealed(self, n: int) -> TokenVal:
        return TokenVal("Sealed", check_i64(n), "")

    def make_meter(self, x: int, note: str, bonus: int | None) -> MeterVal:
        b = self.prog.base.meter_default_bonus if bonus is None else bonus
        return MeterVal(check_i64(b), check_i64(x), note)

    def make_vault(self, payload: Any, salt: int) -> VaultVal:
        return VaultVal(self._priv_tuple(self.prog.base.vault_privs), payload, check_i64(salt))

    def make_lbox(self, s: SecretVal, bias: int) -> LBoxVal:
        return LBoxVal(self._priv_tuple(self.prog.left.opaque_privs), s, check_i64(bias))

    def make_rseal(self, t: TokenVal, scale: int) -> RSealVal:
        return RSealVal(self._priv_tuple(self.prog.right.opaque_privs), t, check_i64(scale))

    def make_branch_nom(self, branch: str, m: MeterVal, weight: int, pad: int | None) -> BranchNomVal:
        bmod = self.branch(branch)
        p = bmod.nominal_default_pad if pad is None else pad
        return BranchNomVal(branch, check_i64(p), m, check_i64(weight))

    def make_bridge(self, lb: LBoxVal, rs: RSealVal, bias: int) -> BridgeVal:
        return BridgeVal(lb, rs, check_i64(bias))

    def make_vault_pair(self, lv: VaultVal, rv: VaultVal) -> VaultPairVal:
        return VaultPairVal(self._priv_tuple(self.prog.mid.vp_privs), lv, rv)

    def make_seal_leaf(self, bridge: BridgeVal, extra: int) -> SealLeafVal:
        assert self.prog.leaf is not None
        return SealLeafVal(self._priv_tuple(self.prog.leaf.seal_privs), bridge, check_i64(extra))

    def branch(self, name: str) -> BranchMod:
        if name == "Left":
            return self.prog.left
        if name == "Right":
            return self.prog.right
        raise ValueError(f"unknown branch: {name}")

    # -- static dispatch `.score()` --
    def score(self, val: Any) -> int:
        if isinstance(val, SecretVal):
            priv = self._priv_sum(self.prog.base.secret_privs)
            return eval_formula(
                self.prog.base.secret_score,
                {"v": val.v, "tlen": utf8_len(val.tag), "priv": priv},
            )
        if isinstance(val, TokenVal):
            if val.kind == "Hidden":
                return eval_formula(
                    self.prog.base.token_hidden_score,
                    {"n": val.n, "tlen": utf8_len(val.s)},
                )
            return eval_formula(self.prog.base.token_sealed_score, {"n": val.n})
        if isinstance(val, MeterVal):
            return eval_formula(
                self.prog.base.meter_score,
                {"x": val.x, "bonus": val.bonus, "nlen": utf8_len(val.note)},
            )
        if isinstance(val, VaultVal):
            priv = self._priv_sum(self.prog.base.vault_privs)
            return eval_formula(
                self.prog.base.vault_score,
                {"pscore": self.score(val.payload), "salt": val.salt, "priv": priv},
            )
        if isinstance(val, WrapVal):
            if val.is_box:
                return check_i64(self.score(val.inner) + self.prog.base.wrap_box_bias)
            return check_i64(self.prog.base.wrap_empty_score)
        if isinstance(val, LBoxVal):
            priv = self._priv_sum(self.prog.left.opaque_privs)
            return eval_formula(
                self.prog.left.opaque_score,
                {"iscore": self.score(val.s), "k": val.bias, "priv": priv},
            )
        if isinstance(val, RSealVal):
            priv = self._priv_sum(self.prog.right.opaque_privs)
            return eval_formula(
                self.prog.right.opaque_score,
                {"iscore": self.score(val.t), "k": val.scale, "priv": priv},
            )
        if isinstance(val, BranchNomVal):
            bmod = self.branch(val.branch)
            return eval_formula(
                bmod.nominal_score,
                {"mscore": self.score(val.m), "w": val.weight, "pad": val.pad},
            )
        if isinstance(val, BridgeVal):
            return eval_formula(
                self.prog.mid.bridge_score,
                {"ls": self.score(val.left), "rs": self.score(val.right), "bias": val.bias},
            )
        if isinstance(val, VaultPairVal):
            priv = self._priv_sum(self.prog.mid.vp_privs)
            return eval_formula(
                self.prog.mid.vp_score,
                {"ls": self.score(val.lv), "rs": self.score(val.rv), "priv": priv},
            )
        if isinstance(val, SealLeafVal):
            assert self.prog.leaf is not None
            priv = self._priv_sum(self.prog.leaf.seal_privs)
            return eval_formula(
                self.prog.leaf.seal_score,
                {"bs": self.score(val.bridge), "extra": val.extra, "priv": priv},
            )
        if isinstance(val, AppItemVal):
            return check_i64(val.base * self.prog.app_item_mul + utf8_len(val.tag))
        raise TypeError(f"cannot compute .score() of {val!r}")

    # -- shadowed branch functions --
    def call_step(self, branch: str, x: int) -> int:
        bmod = self.branch(branch)
        return eval_formula(bmod.step_formula, {"x": check_i64(x)})

    def call_combine(self, branch: str, a: int, b: int) -> int:
        bmod = self.branch(branch)
        return eval_formula(bmod.combine_formula, {"a": check_i64(a), "b": check_i64(b)})

    def call_tag_val(self, branch: str, s: SecretVal) -> int:
        bmod = self.branch(branch)
        return eval_formula(bmod.tag_val_formula, {"v": s.v, "tlen": utf8_len(s.tag)})

    def mk_adjuster(self, branch: str, k: int) -> Callable[[int], int]:
        bmod = self.branch(branch)
        k_val = check_i64(k)

        def fn(x: int) -> int:
            sx = self.call_step(branch, x)
            return eval_formula(bmod.adjuster_formula, {"k": k_val, "x": check_i64(x), "sx": sx})

        return fn

    def call_score_pair(self, mod: str, a: Any, b: Any) -> int:
        sa = self.score(a)
        sb = self.score(b)
        if mod == "Base":
            return check_i64(sa + sb)
        return self.call_combine(mod, sa, sb)

    # -- Mid & Leaf functions --
    def call_diamond_eval(self, s: SecretVal, t: TokenVal, m: MeterVal, x: int) -> int:
        lb = self.make_lbox(s, self.call_step("Left", x))
        rs = self.make_rseal(t, self.call_step("Right", x))
        rb = self.make_branch_nom("Right", m, self.call_step("Right", 2), None)
        vp = self.make_vault_pair(self.make_vault(lb, self.call_tag_val("Left", s)), self.make_vault(rb, self.call_tag_val("Right", s)))
        br = self.make_bridge(lb, rs, self._ctfe[("Mid", "mid_num")])
        inner = self.call_combine(self.prog.mid.diamond_inner_branch, self.score(vp), self.score(br))
        adj_l = self.mk_adjuster("Left", self.call_tag_val("Left", s))
        adj_r = self.mk_adjuster("Right", self.call_tag_val("Right", s))
        adj_res = check_i64(adj_l(x) + adj_r(x))
        return self.call_combine(self.prog.mid.diamond_outer_branch, inner, adj_res)

    def call_apply_branch_closures(self, a: int, b: int) -> int:
        fl = self.mk_adjuster("Left", a)
        fr = self.mk_adjuster("Right", b)
        vl = fl(fl(check_i64(a + b)))
        vr = fr(fr(check_i64(a - b)))
        return self.call_combine("Left", vl, self.call_combine("Right", vr, self._ctfe[("Mid", "mid_num")]))

    def call_fold_diamond(self, obj: Any, xs: tuple[int, ...], branch: str) -> int:
        acc = self.score(obj)
        for v in xs:
            acc = self.call_combine(branch, acc, v)
        return acc

    def call_leaf_combine(self, a: Any, b: Any, k: int) -> int:
        assert self.prog.leaf is not None
        fa = self.mk_adjuster("Left", k)
        fb = self.mk_adjuster("Right", k)
        va = fa(self.score(a))
        vb = fb(self.score(b))
        combined = self.call_combine(self.prog.leaf.combine_branch, va, vb)
        return check_i64(combined + self._ctfe[("Leaf", "leaf_num")])

    # -- Row-polymorphic updates --
    def call_upd_row(self, mod: str, k: int, tag: str, delta: int) -> tuple[int, str]:
        if mod in ("Left", "Right"):
            bmod = self.branch(mod)
            nk = check_i64(k + self.call_step(mod, delta))
            return nk, tag + bmod.row_suffix
        if mod == "Mid":
            k1, t1 = self.call_upd_row("Left", k, tag, delta)
            k2, t2 = self.call_upd_row("Right", k1, t1, delta)
            return check_i64(k2 + self.prog.mid.mid_bias), t2 + self.prog.mid.row_suffix
        if mod == "Leaf":
            assert self.prog.leaf is not None
            k1, t1 = self.call_upd_row("Mid", k, tag, delta)
            return check_i64(k1 + self.prog.leaf.leaf_bias), t1 + self.prog.leaf.row_suffix
        raise ValueError(f"unknown row updater module: {mod}")

    # -- CTFE constants in exact topological order: Base -> {Left, Right} -> Mid -> Leaf --
    def _eval_all_ctfe(self) -> None:
        b = self.prog.base
        base_num = eval_formula(b.base_num_expr, {})
        base_secret = self.make_secret(base_num, b.base_str)
        base_token = (
            self.make_token_hidden(b.base_token_n, b.base_str)
            if b.base_token_is_hidden
            else self.make_token_sealed(b.base_token_n)
        )
        base_meter = self.make_meter(b.base_meter_x, b.base_meter_note, None)
        base_wrap = WrapVal(True, base_secret)
        self._ctfe[("Base", "base_num")] = base_num
        self._ctfe[("Base", "base_secret")] = base_secret
        self._ctfe[("Base", "base_token")] = base_token
        self._ctfe[("Base", "base_meter")] = base_meter
        self._ctfe[("Base", "base_wrap")] = base_wrap

        # Left
        left_num = check_i64(base_num + self.call_step("Left", self.prog.left.ctfe_step_arg))
        left_secret_score = self.call_tag_val("Left", base_secret)
        left_box = self.make_lbox(base_secret, self.prog.left.ctfe_opaque_k)
        self._ctfe[("Left", "branch_num")] = left_num
        self._ctfe[("Left", "branch_secret_score")] = left_secret_score
        self._ctfe[("Left", "left_box")] = left_box

        # Right
        right_num = check_i64(base_num + self.call_step("Right", self.prog.right.ctfe_step_arg))
        right_secret_score = self.call_tag_val("Right", base_secret)
        right_seal = self.make_rseal(base_token, self.prog.right.ctfe_opaque_k)
        self._ctfe[("Right", "branch_num")] = right_num
        self._ctfe[("Right", "branch_secret_score")] = right_secret_score
        self._ctfe[("Right", "right_seal")] = right_seal

        # Mid
        mid_num = check_i64(
            self.call_combine("Left", base_num, left_num)
            + self.call_combine("Right", right_num, self.prog.mid.mid_bias)
        )
        mid_bridge = self.make_bridge(left_box, right_seal, mid_num)
        self._ctfe[("Mid", "mid_num")] = mid_num
        self._ctfe[("Mid", "mid_bridge")] = mid_bridge

        # Leaf (optional)
        if self.prog.leaf is not None:
            lf = self.prog.leaf
            leaf_num = check_i64(
                self.call_combine(lf.combine_branch, mid_num, check_i64(left_num + right_num))
                + lf.leaf_bias
            )
            leaf_seal = self.make_seal_leaf(mid_bridge, leaf_num)
            self._ctfe[("Leaf", "leaf_num")] = leaf_num
            self._ctfe[("Leaf", "leaf_seal")] = leaf_seal

    # -- Evaluate app expressions --
    def eval_obj(self, e: ObjExpr) -> Any:
        if isinstance(e, ObjCtfeSecret):
            return self._ctfe[("Base", "base_secret")]
        if isinstance(e, ObjMakeSecret):
            return self.make_secret(e.v, e.tag)
        if isinstance(e, ObjBumpSecret):
            s: SecretVal = self.eval_obj(e.inner)
            return self.make_secret(check_i64(s.v + e.dx), s.tag)
        if isinstance(e, ObjRetagSecret):
            s = self.eval_obj(e.inner)
            return self.make_secret(s.v, s.tag + e.suf)
        if isinstance(e, ObjTwiceBumpSecret):
            s = self.eval_obj(e.inner)
            s1 = self.make_secret(check_i64(s.v + e.dx), s.tag)
            return self.make_secret(check_i64(s1.v + e.dx), s1.tag)
        if isinstance(e, ObjCtfeToken):
            return self._ctfe[("Base", "base_token")]
        if isinstance(e, ObjMakeToken):
            return self.make_token_hidden(e.n, e.tag) if e.hidden else self.make_token_sealed(e.n)
        if isinstance(e, ObjShiftToken):
            t: TokenVal = self.eval_obj(e.inner)
            if t.kind == "Hidden":
                return self.make_token_hidden(check_i64(t.n + e.dx), t.s)
            return self.make_token_sealed(check_i64(t.n + e.dx))
        if isinstance(e, ObjCtfeMeter):
            return self._ctfe[("Base", "base_meter")]
        if isinstance(e, ObjMakeMeter):
            return self.make_meter(e.x, e.note, e.bonus)
        if isinstance(e, ObjCtfeLBox):
            return self._ctfe[("Left", "left_box")]
        if isinstance(e, ObjMakeLBox):
            return self.make_lbox(self.eval_obj(e.secret), e.bias)
        if isinstance(e, ObjAdjustLBox):
            lb: LBoxVal = self.eval_obj(e.inner)
            return self.make_lbox(lb.s, check_i64(lb.bias + e.dx))
        if isinstance(e, ObjCtfeRSeal):
            return self._ctfe[("Right", "right_seal")]
        if isinstance(e, ObjMakeRSeal):
            return self.make_rseal(self.eval_obj(e.token), e.scale)
        if isinstance(e, ObjAdjustRSeal):
            rs: RSealVal = self.eval_obj(e.inner)
            return self.make_rseal(rs.t, check_i64(rs.scale + e.dx))
        if isinstance(e, ObjMakeBranchNom):
            return self.make_branch_nom(e.branch, self.eval_obj(e.meter), e.weight, e.pad)
        if isinstance(e, ObjMakeVault):
            return self.make_vault(self.eval_obj(e.inner), e.salt)
        if isinstance(e, ObjResaltVault):
            vv: VaultVal = self.eval_obj(e.inner)
            return self.make_vault(vv.payload, check_i64(vv.salt + e.dx))
        if isinstance(e, ObjUnsealVault):
            vv = self.eval_obj(e.inner)
            return vv.payload
        if isinstance(e, ObjMakeWrapBox):
            return WrapVal(True, self.eval_obj(e.inner))
        if isinstance(e, ObjMakeWrapEmpty):
            return WrapVal(False, None)
        if isinstance(e, ObjCtfeWrap):
            return self._ctfe[("Base", "base_wrap")]
        if isinstance(e, ObjMapWrapSecret):
            w: WrapVal = self.eval_obj(e.inner)
            if not w.is_box:
                return WrapVal(False, None)
            s = w.inner
            return WrapVal(True, self.make_secret(check_i64(s.v + e.dx), s.tag))
        if isinstance(e, ObjMapWrapAppItem):
            w = self.eval_obj(e.inner)
            if not w.is_box:
                return WrapVal(False, None)
            it: AppItemVal = w.inner
            return WrapVal(True, AppItemVal(check_i64(it.base + e.dx), it.tag))
        if isinstance(e, ObjMakeBridge):
            return self.make_bridge(self.eval_obj(e.lbox), self.eval_obj(e.rseal), e.bias)
        if isinstance(e, ObjCtfeBridge):
            return self._ctfe[("Mid", "mid_bridge")]
        if isinstance(e, ObjMakeVaultPair):
            lv = self.make_vault(self.eval_obj(e.lbox), e.salt1)
            rv = self.make_vault(self.eval_obj(e.rbox), e.salt2)
            return self.make_vault_pair(lv, rv)
        if isinstance(e, ObjMakeSealLeaf):
            return self.make_seal_leaf(self.eval_obj(e.bridge), e.extra)
        if isinstance(e, ObjCtfeSealLeaf):
            return self._ctfe[("Leaf", "leaf_seal")]
        if isinstance(e, ObjMakeAppItem):
            return AppItemVal(check_i64(e.base), e.tag)
        raise TypeError(f"unknown ObjExpr: {e!r}")

    def eval_expr(self, e: AppExpr) -> int:
        if isinstance(e, EInt):
            return check_i64(e.val)
        if isinstance(e, EBin):
            l = self.eval_expr(e.left)
            r = self.eval_expr(e.right)
            if e.op == "add":
                return check_i64(l + r)
            if e.op == "sub":
                return check_i64(l - r)
            if e.op == "rem":
                return i64_rem_by(l, r)
            raise ValueError(f"unknown EBin op: {e.op}")
        if isinstance(e, ECtfeNum):
            return int(self._ctfe[(e.mod, e.name)])
        if isinstance(e, EStep):
            return self.call_step(e.branch, self.eval_expr(e.arg))
        if isinstance(e, ECombine):
            return self.call_combine(e.branch, self.eval_expr(e.a), self.eval_expr(e.b))
        if isinstance(e, ETagVal):
            return self.call_tag_val(e.branch, self.eval_obj(e.secret))
        if isinstance(e, EAdjusterCall):
            fn = self.mk_adjuster(e.branch, self.eval_expr(e.k))
            x = self.eval_expr(e.arg)
            return fn(fn(x)) if e.twice else fn(x)
        if isinstance(e, EScore):
            obj = self.eval_obj(e.obj)
            if e.via in ("method", "base_eval"):
                return self.score(obj)
            if e.via == "left_map":
                fn = self.mk_adjuster("Left", e.map_k)
                return fn(self.score(obj))
            if e.via == "right_map":
                fn = self.mk_adjuster("Right", e.map_k)
                return fn(self.score(obj))
            raise ValueError(f"unknown EScore via: {e.via}")
        if isinstance(e, EScorePair):
            return self.call_score_pair(e.mod, self.eval_obj(e.a), self.eval_obj(e.b))
        if isinstance(e, EDiamondEval):
            return self.call_diamond_eval(
                self.eval_obj(e.secret),
                self.eval_obj(e.token),
                self.eval_obj(e.meter),
                self.eval_expr(e.x),
            )
        if isinstance(e, EApplyBranchClosures):
            return self.call_apply_branch_closures(self.eval_expr(e.a), self.eval_expr(e.b))
        if isinstance(e, EFoldDiamond):
            return self.call_fold_diamond(self.eval_obj(e.obj), e.xs, e.branch)
        if isinstance(e, ELeafCombine):
            return self.call_leaf_combine(self.eval_obj(e.a), self.eval_obj(e.b), e.k)
        if isinstance(e, EIfEqObj):
            va = self.eval_obj(e.a)
            vb = self.eval_obj(e.b)
            return self.eval_expr(e.then_e if va == vb else e.else_e)
        raise TypeError(f"unknown AppExpr: {e!r}")

    @staticmethod
    def _fmt_field_val(ty: str, val: Any) -> str:
        if ty == "Bool":
            return fmt_bool(bool(val))
        return str(val)

    def eval_case(self, c: CaseSpec) -> str:
        if isinstance(c, CaseI64):
            return f"{c.label}:{self.eval_expr(c.expr)}"
        if isinstance(c, CaseEq):
            va = self.eval_obj(c.a)
            vb = self.eval_obj(c.b)
            return f"{c.label}:{fmt_bool(va == vb)}"
        if isinstance(c, CaseRow):
            k = check_i64(c.init_k)
            tag = c.init_tag
            for mod, delta in c.ops:
                k, tag = self.call_upd_row(mod, k, tag, delta)
            sc = c.schema
            # Both snapshot (init_k, init_tag) and final (k, tag) plus untouched extra fields
            pre_s = self._fmt_field_val(sc.pre_ty, sc.pre_val)
            mid_s = self._fmt_field_val(sc.mid_ty, sc.mid_val)
            post_s = self._fmt_field_val(sc.post_ty, sc.post_val)
            return (
                f"{c.label}:snap={c.init_k}/{c.init_tag}"
                f"|upd={k}/{tag}"
                f"|ext={pre_s},{mid_s},{post_s}"
            )
        if isinstance(c, CaseSecretStr):
            s: SecretVal = self.eval_obj(c.secret)
            return f"{c.label}:{s.v}/{s.tag}/{self.score(s)}"
        raise TypeError(f"unknown CaseSpec: {c!r}")


def expected_lines(prog: DagProgram) -> list[str]:
    ev = DagEvaluator(prog)
    return [ev.eval_case(c) for c in prog.cases]


# ---------------------------------------------------------------------------
# Self-contained unit checks for the reference evaluator
# ---------------------------------------------------------------------------

def self_test() -> None:
    assert i64_rem_by(-7, 5) == -2
    assert i64_rem_by(7, 5) == 2
    assert i64_rem_by(-7, -5) == -2
    assert i64_rem_by(7, -5) == 2
    assert i64_rem_by(0, 5) == 0
    assert utf8_len("abc") == 3
    f = FBin("add", FBin("mul", FVar("x"), FInt(3)), FIfPos(FVar("x"), FInt(2), FInt(-1)))
    assert eval_formula(f, {"x": 4}) == 14
    assert eval_formula(f, {"x": -2}) == -7
