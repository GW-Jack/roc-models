/-
  RocArc.Structural: direct parser from `ROC_OBSERVE` structural S-expr streams
  (`lir.final`) into `List RocArc.Program`.

  Reads `(roc-obs 1 (point "lir.final") ... (data ...))` directly without going
  through `ROC_LIR_DUMP` text formatting, preserving explicit program boundaries
  (G8), DAG-shared statement tails (G5), and exact `contains_refcounted` layout
  metadata (G2).
-/
import Std.Data.HashMap
import RocArc.Syntax

namespace RocArc
namespace Structural

inductive SExpr where
  | atom (s : String)
  | str (s : String)
  | bytes (hex : String)
  | list (xs : Array SExpr)
  deriving Inhabited

/-- Iterative S-expression parser for `ROC_OBSERVE` streams (linear time, constant stack). -/
def parseSExprs (src : String) : Except String (Array SExpr) := Id.run do
  let bytes := src.toUTF8
  let n := bytes.size
  let mut i : Nat := 0
  let mut stack : Array (Array SExpr) := #[#[]]
  while i < n do
    let b := bytes[i]!
    if b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d then
      i := i + 1
    else if b == 0x28 then -- '('
      stack := stack.push #[]
      i := i + 1
    else if b == 0x29 then -- ')'
      if stack.size ≤ 1 then
        return .error s!"unexpected ')' at byte {i}"
      let finished := stack.back!
      stack := stack.pop
      let top := stack.back!
      stack := stack.set! (stack.size - 1) (top.push (.list finished))
      i := i + 1
    else if b == 0x22 then -- '"'
      i := i + 1
      let mut out : ByteArray := ByteArray.empty
      let mut closed := false
      while i < n do
        let c := bytes[i]!
        if c == 0x22 then
          i := i + 1
          closed := true
          break
        else if c == 0x5c then -- '\\'
          i := i + 1
          if i ≥ n then return .error "unterminated escape in string"
          let e := bytes[i]!
          if e == 0x22 || e == 0x5c then
            out := out.push e; i := i + 1
          else if e == 0x6e then
            out := out.push 0x0a; i := i + 1
          else if e == 0x72 then
            out := out.push 0x0d; i := i + 1
          else if e == 0x74 then
            out := out.push 0x09; i := i + 1
          else if e == 0x78 && i + 2 < n then
            let hexVal (x : UInt8) : UInt8 :=
              if 0x30 ≤ x && x ≤ 0x39 then x - 0x30
              else if 0x61 ≤ x && x ≤ 0x66 then x - 0x61 + 10
              else if 0x41 ≤ x && x ≤ 0x46 then x - 0x41 + 10
              else 0
            let v := (hexVal bytes[i + 1]!) * 16 + hexVal bytes[i + 2]!
            out := out.push v; i := i + 3
          else
            out := out.push e; i := i + 1
        else
          out := out.push c; i := i + 1
      if !closed then return .error "unterminated string literal"
      let s := String.fromUTF8? out |>.getD ""
      let top := stack.back!
      stack := stack.set! (stack.size - 1) (top.push (.str s))
    else if b == 0x23 && i + 2 < n && bytes[i + 1]! == 0x78 && bytes[i + 2]! == 0x22 then -- #x"..."
      i := i + 3
      let start := i
      while i < n && bytes[i]! != 0x22 do
        i := i + 1
      if i ≥ n then return .error "unterminated bytes literal"
      let hex := String.fromUTF8? (bytes.extract start i) |>.getD ""
      i := i + 1
      let top := stack.back!
      stack := stack.set! (stack.size - 1) (top.push (.bytes hex))
    else
      let start := i
      while i < n do
        let c := bytes[i]!
        if c == 0x20 || c == 0x09 || c == 0x0a || c == 0x0d || c == 0x28 || c == 0x29 || c == 0x22 then
          break
        i := i + 1
      let tok := String.fromUTF8? (bytes.extract start i) |>.getD ""
      let top := stack.back!
      stack := stack.set! (stack.size - 1) (top.push (.atom tok))
  if stack.size != 1 then
    return .error "unclosed '(' in S-expression stream"
  return .ok stack[0]!

def SExpr.asAtom? : SExpr → Option String
  | .atom s => some s
  | _ => none

def SExpr.asStr? : SExpr → Option String
  | .str s => some s
  | _ => none

def SExpr.asList? : SExpr → Option (Array SExpr)
  | .list xs => some xs
  | _ => none

def SExpr.asNat? : SExpr → Option Nat
  | .atom s => s.toNat?
  | _ => none

def SExpr.asInt? : SExpr → Option Int
  | .atom s => s.toInt?
  | _ => none

def SExpr.asBool? : SExpr → Option Bool
  | .atom "true" => some true
  | .atom "false" => some false
  | _ => none

/-- Look up `(name value)` inside a struct S-expr `((f1 v1) (f2 v2) ...)`. -/
def SExpr.field? (e : SExpr) (name : String) : Option SExpr :=
  match e with
  | .list xs =>
    xs.findSome? fun item =>
      match item with
      | .list #[.atom k, v] => if k == name then some v else none
      | _ => none
  | _ => none

/-- Decode `(some x)` / `none`. -/
def SExpr.asOpt? : SExpr → Option (Option SExpr)
  | .atom "none" => some none
  | .list #[.atom "some", v] => some (some v)
  | _ => none

/-- Decode a tagged union `(tag)` or `(tag payload)`. -/
def SExpr.asUnion? : SExpr → Option (String × Option SExpr)
  | .list #[.atom tag] => some (tag, none)
  | .list #[.atom tag, v] => some (tag, some v)
  | _ => none

/-- Convert a `LayoutEntry` struct into `RocArc.Ty` and whether it contains refcounted values. -/
def decodeLayoutEntry (entry : SExpr) : Option (Nat × Ty × Bool) := do
  let id ← (entry.field? "id").bind (·.asNat?)
  if id == 0 then
    return (0, { kind := .scalar, idx := none, text := "bool" }, false)
  let tag ← (entry.field? "tag").bind (·.asAtom?)
  let rc ← (entry.field? "contains_refcounted").bind (·.asBool?)
  let detail ← entry.field? "detail"
  let (dtag, _) ← detail.asUnion?
  let kind : LayoutKind :=
    if tag == "scalar" then
      if dtag == "str" then .str else .scalar
    else match tag with
      | "list" | "list_of_zst" => .list
      | "box" | "box_of_zst" => .box
      | "struct_" => .struct_
      | "tag_union" => .tagUnion
      | "erased_callable" => .erased
      | "closure" => .closure
      | "zst" => .zst
      | "ptr" => .ptr
      | "dynamic" => .dyn
      | _ => .other
  let text :=
    if kind == .str then "str"
    else if kind == .zst then "zst"
    else if kind == .scalar then dtag
    else s!"{tag}#{id}"
  let idx := match kind with
    | .str | .zst | .scalar => none
    | _ => some id
  pure (id, { kind, idx, text }, rc)

def decodeLocalTy (layouts : Std.HashMap Nat Ty) (entry : SExpr) : Option (Nat × Ty) := do
  let id ← (entry.field? "id").bind (·.asNat?)
  let loc ← entry.field? "local"
  let isDyn := match (loc.field? "dyn").bind (·.asOpt?) with
    | some (some _) => true
    | _ => false
  if isDyn then
    pure (id, { kind := .dyn, idx := none, text := "dyn" })
  else
    let lay ← (loc.field? "layout_idx").bind (·.asNat?)
    let ty := layouts.getD lay { kind := .other, idx := some lay, text := s!"layout#{lay}" }
    pure (id, ty)

def decodeNatList (e : SExpr) : List Nat :=
  match e.asList? with
  | some xs => xs.toList.filterMap (·.asNat?)
  | none => []

def decodeRefOp (op : SExpr) (take : Bool) : Expr :=
  match (op.field? "kind").bind (·.asAtom?), (op.field? "source").bind (·.asNat?) with
  | some k, some src =>
    let idx := ((op.field? "index").bind (·.asNat?)).getD 0
    let v := ((op.field? "variant_index").bind (·.asNat?)).getD 0
    match k with
    | "local" => .ref .local_ src take
    | "discriminant" => .ref .discriminant src take
    | "field" => .ref (.field idx) src take
    | "tag_payload" => .ref (.tagPayload v idx) src take
    | "tag_payload_struct" => .ref (.tagPayloadStruct v) src take
    | "list_reinterpret" => .ref .listReinterpret src take
    | "nominal" => .ref .nominal src take
    | _ => .unsupported s!"ref.{k}"
  | _, _ => .unsupported "ref"

def decodeLiteral (val : SExpr) : Expr :=
  match val.asUnion? with
  | some ("i64_literal", some p) =>
    match (p.field? "value").bind (·.asInt?) with
    | some n => .lit (.int n) none
    | none => .lit .float none
  | some ("i128_literal", some optRow) =>
    match optRow.asOpt? with
    | some (some row) =>
      match (row.field? "value").bind (·.asInt?) with
      | some n => .lit (.int n) none
      | none => .lit .float none
    | _ => .lit .float none
  | some ("f64_literal", _) | some ("f32_literal", _) | some ("dec_literal", _) => .lit .float none
  | some ("str_literal", _) => .lit .str none
  | some ("bytes_literal", some p) =>
    let len := (p.field? "len").bind (·.asNat?)
    .lit .bytes len
  | some ("static_data", some p) =>
    match (p.field? "id").bind (·.asNat?) with
    | some sid => .lit (.staticData sid) none
    | none => .unsupported "static_data"
  | some ("proc_ref", some p) =>
    match p.asNat? with
    | some pid => .lit (.procRef pid) none
    | none => .unsupported "proc_ref"
  | _ => .unsupported "literal"

/-- Build a `RocArc.Stmt` tree from the `CFStmtId -> SExpr` map.
    DAG-shared suffixes are unfolded cleanly (up to `fuel` depth). -/
partial def buildStmt
    (stmts : Std.HashMap Nat SExpr)
    (localTys : Std.HashMap Nat Ty)
    (sid : Nat)
    (fuel : Nat := 20000) : Stmt :=
  if fuel == 0 then .unsupported "stmt-depth-limit" else
  let go (nxt : Nat) : Stmt := buildStmt stmts localTys nxt (fuel - 1)
  let tyOf (x : Nat) : Ty := localTys.getD x { kind := .other, text := "unknown" }
  match stmts.get? sid with
  | none => .unsupported s!"missing stmt s{sid}"
  | some stmtExpr =>
    match stmtExpr.asUnion? with
    | some ("init_uninitialized", some s) =>
      match (s.field? "target").bind (·.asNat?), (s.field? "next").bind (·.asNat?) with
      | some t, some nxt => .initUninit t (go nxt)
      | _, _ => .unsupported "init_uninitialized"
    | some ("assign_ref", some s) =>
      match (s.field? "target").bind (·.asNat?), s.field? "op", (s.field? "next").bind (·.asNat?) with
      | some t, some op, some nxt =>
        let take := match (s.field? "extra").bind (·.asOpt?) with
          | some (some row) => ((row.field? "take_kind").bind (·.asAtom?)) == some "take"
          | _ => false
        .assign t (tyOf t) (decodeRefOp op take) (go nxt)
      | _, _, _ => .unsupported "assign_ref"
    | some ("assign_literal", some s) =>
      match (s.field? "target").bind (·.asNat?), s.field? "value", (s.field? "next").bind (·.asNat?) with
      | some t, some val, some nxt => .assign t (tyOf t) (decodeLiteral val) (go nxt)
      | _, _, _ => .unsupported "assign_literal"
    | some ("assign_call", some s) =>
      match (s.field? "target").bind (·.asNat?), (s.field? "proc").bind (·.asNat?),
            s.field? "args", (s.field? "next").bind (·.asNat?) with
      | some t, some p, some args, some nxt => .assign t (tyOf t) (.call p (decodeNatList args)) (go nxt)
      | _, _, _, _ => .unsupported "assign_call"
    | some ("assign_low_level", some s) =>
      match (s.field? "target").bind (·.asNat?), (s.field? "op").bind (·.asAtom?),
            s.field? "args", (s.field? "next").bind (·.asNat?) with
      | some t, some op, some args, some nxt =>
        let uniq := match (s.field? "extra").bind (·.asOpt?) with
          | some (some row) => ((row.field? "unique_args").bind (·.asNat?)).getD 0
          | _ => 0
        .assign t (tyOf t) (.lowLevel op (decodeNatList args) uniq) (go nxt)
      | _, _, _, _ => .unsupported "assign_low_level"
    | some ("assign_list", some s) =>
      match (s.field? "target").bind (·.asNat?), s.field? "elems", (s.field? "next").bind (·.asNat?) with
      | some t, some elems, some nxt => .assign t (tyOf t) (.list (decodeNatList elems)) (go nxt)
      | _, _, _ => .unsupported "assign_list"
    | some ("assign_struct", some s) =>
      match (s.field? "target").bind (·.asNat?), s.field? "fields", (s.field? "next").bind (·.asNat?) with
      | some t, some fields, some nxt => .assign t (tyOf t) (.struct_ (decodeNatList fields)) (go nxt)
      | _, _, _ => .unsupported "assign_struct"
    | some ("assign_tag", some s) =>
      match (s.field? "target").bind (·.asNat?), (s.field? "variant_index").bind (·.asNat?),
            (s.field? "discriminant").bind (·.asNat?), (s.field? "next").bind (·.asNat?) with
      | some t, some v, some d, some nxt =>
        let payload := match (s.field? "payload").bind (·.asOpt?) with
          | some (some p) => p.asNat?
          | _ => none
        .assign t (tyOf t) (.tag v d payload) (go nxt)
      | _, _, _, _ => .unsupported "assign_tag"
    | some ("set_local", some s) =>
      match (s.field? "target").bind (·.asNat?), (s.field? "value").bind (·.asNat?),
            (s.field? "next").bind (·.asNat?) with
      | some x, some y, some nxt => .set x y (go nxt)
      | _, _, _ => .unsupported "set_local"
    | some ("incref", some s) =>
      match (s.field? "value").bind (·.asNat?), (s.field? "next").bind (·.asNat?) with
      | some x, some nxt =>
        let cnt := ((s.field? "count").bind (·.asNat?)).getD 1
        .inc x cnt (go nxt)
      | _, _ => .unsupported "incref"
    | some ("decref", some s) =>
      match (s.field? "value").bind (·.asNat?), (s.field? "next").bind (·.asNat?) with
      | some x, some nxt => .dec x (go nxt)
      | _, _ => .unsupported "decref"
    | some ("free", some s) =>
      match (s.field? "value").bind (·.asNat?), (s.field? "next").bind (·.asNat?) with
      | some x, some nxt => .free x (go nxt)
      | _, _ => .unsupported "free"
    | some ("decref_if_initialized", some s) =>
      match (s.field? "cond").bind (·.asNat?), (s.field? "value").bind (·.asNat?),
            (s.field? "next").bind (·.asNat?) with
      | some c, some v, some nxt =>
        let mask := match (s.field? "data").bind (·.asOpt?) with
          | some (some row) => ((row.field? "cond_mask").bind (·.asNat?)).getD 1
          | _ => 1
        .decIfInit c mask v (go nxt)
      | _, _, _ => .unsupported "decref_if_initialized"
    | some ("debug", some s) =>
      match (s.field? "message").bind (·.asNat?), (s.field? "next").bind (·.asNat?) with
      | some x, some nxt => .use x (go nxt)
      | _, _ => .unsupported "debug"
    | some ("expect", some s) =>
      match (s.field? "condition").bind (·.asNat?), (s.field? "next").bind (·.asNat?) with
      | some x, some nxt => .use x (go nxt)
      | _, _ => .unsupported "expect"
    | some ("switch_stmt", some s) =>
      match (s.field? "cond").bind (·.asNat?), s.field? "branches",
            (s.field? "default_branch").bind (·.asNat?) with
      | some cond, some brs, some dflt =>
        let cases := match brs.asList? with
          | some arr => arr.toList.filterMap fun br => do
              let v ← (br.field? "value").bind (·.asInt?)
              let b ← (br.field? "body").bind (·.asNat?)
              pure (v, go b)
          | none => []
        .switch cond cases (go dflt) none
      | _, _, _ => .unsupported "switch_stmt"
    | some ("switch_initialized_payload", some s) =>
      match (s.field? "cond").bind (·.asNat?), (s.field? "payload").bind (·.asNat?),
            (s.field? "initialized_branch").bind (·.asNat?),
            (s.field? "uninitialized_branch").bind (·.asNat?) with
      | some c, some p, some ib, some ub =>
        let mask := ((s.field? "cond_mask").bind (·.asNat?)).getD 1
        .switchInit c mask p (go ib) (go ub)
      | _, _, _, _ => .unsupported "switch_initialized_payload"
    | some ("join", some s) =>
      match (s.field? "id").bind (·.asNat?), s.field? "params",
            (s.field? "remainder").bind (·.asNat?), (s.field? "body").bind (·.asNat?) with
      | some jid, some ps, some rem, some body =>
        .join jid (decodeNatList ps) (go rem) (go body)
      | _, _, _, _ => .unsupported "join"
    | some ("jump", some s) =>
      match (s.field? "target").bind (·.asNat?) with
      | some jid => .jump jid
      | none => .unsupported "jump"
    | some ("ret", some s) =>
      match (s.field? "value").bind (·.asNat?) with
      | some x => .ret x
      | none => .unsupported "ret"
    | some ("crash", some s) =>
      let msgLocal := match (s.field? "msg").bind (·.asUnion?) with
        | some ("local", some p) => p.asNat?
        | _ => none
      .crash msgLocal
    | some ("expect_err", some s) =>
      .crash ((s.field? "message").bind (·.asNat?))
    | some ("runtime_error", _) => .runtimeError
    | some ("comptime_exhaustiveness_failed", _) => .crash none
    | some ("assign_call_erased", some s) =>
      match (s.field? "target").bind (·.asNat?), (s.field? "next").bind (·.asNat?) with
      | some t, some nxt => .assign t (tyOf t) (.unsupported "call_erased") (go nxt)
      | _, _ => .unsupported "assign_call_erased"
    | some ("assign_packed_erased_fn", some s) =>
      match (s.field? "target").bind (·.asNat?), (s.field? "next").bind (·.asNat?) with
      | some t, some nxt => .assign t (tyOf t) (.unsupported "packed_erased_fn") (go nxt)
      | _, _ => .unsupported "assign_packed_erased_fn"
    | some (other, _) => .unsupported other
    | none => .unsupported "malformed-stmt"

def decodeProgram (data : SExpr) : Except String Program := do
  let mut layouts : Std.HashMap Nat Ty := {}
  let mut rcLayouts : Array Nat := #[]
  match (data.field? "layouts").bind (·.asList?) with
  | some xs =>
    for e in xs do
      if let some (id, ty, isRc) := decodeLayoutEntry e then
        layouts := layouts.insert id ty
        if isRc then rcLayouts := rcLayouts.push id
  | none => throw "lir.final missing layouts"

  let mut localTys : Std.HashMap Nat Ty := {}
  match (data.field? "locals").bind (·.asList?) with
  | some xs =>
    for e in xs do
      if let some (id, ty) := decodeLocalTy layouts e then
        localTys := localTys.insert id ty
  | none => throw "lir.final missing locals"

  let rcList := rcLayouts.toList
  let mut procs : Array Proc := #[]
  match (data.field? "procedures").bind (·.asList?) with
  | some xs =>
    for ps in xs do
      let some pid := (ps.field? "id").bind (·.asNat?) | throw "proc missing id"
      let name := match (ps.field? "debug_name").bind (·.asOpt?) with
        | some (some (.str s)) => s
        | _ => "<unnamed>"
      let some spec := ps.field? "spec" | throw s!"proc p{pid} missing spec"
      let argIds := match spec.field? "args" with
        | some a => decodeNatList a
        | none => []
      let params := argIds.map fun x => (x, localTys.getD x { kind := .other, text := "unknown" })
      let retLay := ((spec.field? "ret_layout").bind (·.asNat?)).getD 0
      let retTy := layouts.getD retLay { kind := .other, idx := some retLay, text := s!"layout#{retLay}" }
      let borrowedMask := ((spec.field? "rc_borrowed_params").bind (·.asNat?)).getD 0
      let retBorrowed := ((spec.field? "rc_ret_borrowed").bind (·.asBool?)).getD false
      let retUnique := ((spec.field? "rc_ret_unique").bind (·.asBool?)).getD false
      let mut stmtMap : Std.HashMap Nat SExpr := {}
      match (ps.field? "stmts").bind (·.asList?) with
      | some stmts =>
        for se in stmts do
          if let (some sid, some st) := ((se.field? "id").bind (·.asNat?), se.field? "stmt") then
            stmtMap := stmtMap.insert sid st
      | none => pure ()
      let body := match (spec.field? "body").bind (·.asOpt?) with
        | some (some b) =>
          match b.asNat? with
          | some entry => buildStmt stmtMap localTys entry
          | none => .unsupported "no body"
        | _ => .unsupported "no body"
      procs := procs.push {
        id := pid, name, params, retTy,
        borrowedMask, retBorrowed, retUnique, body,
        rcHelperLayouts := rcList
      }
  | none => throw "lir.final missing procedures"
  return { procs := procs.toList }

end Structural

/-- Parse all `lir.final` programs from a `ROC_OBSERVE` structural stream. -/
def parseStructural (text : String) : Except String (List Program) := do
  let forms ← Structural.parseSExprs text
  let mut progs : Array Program := #[]
  for form in forms do
    match form with
    | .list xs =>
      if xs.size ≥ 2 then
        if let some kind := xs[0]!.asAtom? then
          if kind == "roc-obs" || kind == "roc-observe" then
            let mut pt : Option String := none
            let mut data : Option Structural.SExpr := none
            for sec in xs.extract 2 xs.size do
              match sec with
              | .list #[.atom "point", .str p] => pt := some p
              | .list #[.atom "data", d] => data := some d
              | _ => pure ()
            if pt == some "lir.final" then
              if let some d := data then
                progs := progs.push (← Structural.decodeProgram d)
    | _ => pure ()
  return progs.toList

end RocArc
