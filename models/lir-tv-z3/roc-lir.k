// Executable K Framework operational semantics for Roc statement-only LIR (CFStmt).
//
// Models:
//   - Statement-only control flow (assign_lit, assign_ref, assign_ll, switch, join/jump, ret)
//   - 3-region uniqueness memory model:
//       * Immortal (rc = -1): static compile-time data, immutable, zero RC traffic
//       * Shared   (rc >= 2): deeply immutable heap allocations
//       * Unique   (rc == 1): uniquely owned heap allocations mutable via store_struct/store_tag
//   - Explicit initialization state (init_uninitialized / switch_initialized_payload / decref_if_initialized)
//   - Deterministic Trap vs compiler-invariant UB separation
//   - Suspendable effects (suspend_save / suspend_return)

module ROC-LIR-SYNTAX
  imports INT-SYNTAX
  imports BOOL-SYNTAX
  imports ID-SYNTAX

  syntax LocalId ::= Id
  syntax StmtId  ::= Id
  syntax JoinId  ::= Id

  syntax Atomicity ::= "atomic" | "single_thread"
  syntax Region    ::= "immortal" | "shared" | "unique" | "freed"

  syntax LowLevelOp ::= "add_wrap" | "add_crash" | "add_proven"
                      | "sub_wrap" | "sub_crash" | "sub_proven"
                      | "mul_wrap" | "mul_crash" | "mul_proven"
                      | "lt_u" | "lte_u" | "eq"

  syntax Stmt ::= "init_uninit" LocalId ";" StmtId
                | LocalId ":=" "lit" Int ";" StmtId
                | LocalId ":=" "local" LocalId ";" StmtId
                | LocalId ":=" "field" LocalId "[" Int "]" ";" StmtId
                | LocalId ":=" LowLevelOp "(" LocalId "," LocalId ")" ";" StmtId
                | "store_field" LocalId "[" Int "]" ":=" LocalId ";" StmtId
                | "incref" LocalId Int Atomicity ";" StmtId
                | "decref" LocalId Atomicity ";" StmtId
                | "free" LocalId Atomicity ";" StmtId
                | "switch" LocalId Int "=>" StmtId "else" StmtId
                | "join" JoinId "rem" StmtId "body" StmtId
                | "jump" JoinId
                | "suspend_save" LocalId ";" StmtId
                | "suspend_return"
                | "ret" LocalId
                | "crash"
                | "runtime_error"
endmodule

module ROC-LIR
  imports ROC-LIR-SYNTAX
  imports INT
  imports BOOL
  imports MAP
  imports LIST

  syntax Val ::= intVal(Int) | ptrVal(Int) | uninitVal()
  syntax Block ::= block(Region, Int, Map)  // region, rc (-1 for immortal), field_idx -> Val
  syntax Outcome ::= "running" | retOutcome(Val) | "trap" | "suspended" | "ub"

  configuration
    <T>
      <k> $PGM:StmtId </k>
      <stmts> .Map </stmts>
      <env> .Map </env>
      <heap> .Map </heap>
      <joins> .Map </joins>
      <tasks> .List </tasks>
      <outcome> running </outcome>
    </T>

  // Dispatch next statement id from statement table
  rule <k> S:StmtId => Stmt </k>
       <stmts> ... S |-> Stmt ... </stmts>
       <outcome> running </outcome>

  // Uninitialized local
  rule <k> init_uninit L ; Next => Next </k>
       <env> E => E[L <- uninitVal()] </env>

  // Literal assignment
  rule <k> L := lit V ; Next => Next </k>
       <env> E => E[L <- intVal(V)] </env>

  // Local copy (reading uninit is UB)
  rule <k> Dst := local Src ; Next => Next </k>
       <env> ... Src |-> V ... </env>
       <env> E => E[Dst <- V] </env>
       requires V =/=K uninitVal()

  // Immutable/Unique field load (freed block read is UB)
  rule <k> Dst := field Src [ Idx ] ; Next => Next </k>
       <env> ... Src |-> ptrVal(P) ... </env>
       <heap> ... P |-> block(Reg, _, Fields) ... </heap>
       <env> E => E[Dst <- {Fields[Idx]}:>Val] </env>
       requires Reg =/=K freed

  // In-place field mutation: ONLY legal on Unique blocks (rc == 1)
  rule <k> store_field Dst [ Idx ] := ValL ; Next => Next </k>
       <env> ... Dst |-> ptrVal(P) ValL |-> V ... </env>
       <heap> ... P |-> block(unique, 1, Fields => Fields[Idx <- V]) ... </heap>
       requires V =/=K uninitVal()

  rule <k> store_field Dst [ _ ] := _ ; _ => . </k>
       <env> ... Dst |-> ptrVal(P) ... </env>
       <heap> ... P |-> block(Reg, _, _) ... </heap>
       <outcome> running => ub </outcome>
       requires Reg =/=K unique

  // Reference counting: updates RC metadata ONLY, never payload bytes
  rule <k> incref L _ _ ; Next => Next </k>
       <env> ... L |-> ptrVal(P) ... </env>
       <heap> ... P |-> block(immortal, -1, _) ... </heap>

  rule <k> incref L C _ ; Next => Next </k>
       <env> ... L |-> ptrVal(P) ... </env>
       <heap> ... P |-> block((unique => shared), (RC => RC +Int C), _) ... </heap>
       requires RC >=Int 1 andBool C >=Int 1

  rule <k> incref L C _ ; Next => Next </k>
       <env> ... L |-> ptrVal(P) ... </env>
       <heap> ... P |-> block(shared, (RC => RC +Int C), _) ... </heap>
       requires RC >=Int 2 andBool C >=Int 1

  rule <k> decref L _ ; Next => Next </k>
       <env> ... L |-> ptrVal(P) ... </env>
       <heap> ... P |-> block(immortal, -1, _) ... </heap>

  rule <k> decref L _ ; Next => Next </k>
       <env> ... L |-> ptrVal(P) ... </env>
       <heap> ... P |-> block((unique => freed), (1 => 0), _) ... </heap>

  rule <k> decref L _ ; Next => Next </k>
       <env> ... L |-> ptrVal(P) ... </env>
       <heap> ... P |-> block((shared => unique), (2 => 1), _) ... </heap>

  rule <k> decref L _ ; Next => Next </k>
       <env> ... L |-> ptrVal(P) ... </env>
       <heap> ... P |-> block(shared, (RC => RC -Int 1), _) ... </heap>
       requires RC >Int 2

  // Checked 64-bit unsigned addition: deterministic Trap on overflow
  rule <k> Dst := add_crash ( A , B ) ; Next => Next </k>
       <env> ... A |-> intVal(VA) B |-> intVal(VB) ... </env>
       <env> E => E[Dst <- intVal(VA +Int VB)] </env>
       requires VA +Int VB <Int 18446744073709551616

  rule <k> _ := add_crash ( A , B ) ; _ => . </k>
       <env> ... A |-> intVal(VA) B |-> intVal(VB) ... </env>
       <outcome> running => trap </outcome>
       requires VA +Int VB >=Int 18446744073709551616

  // Structured joins, switches, suspension, and terminals
  rule <k> join J rem Rem body Body => Rem </k>
       <joins> Js => Js[J <- Body] </joins>

  rule <k> jump J => Body </k>
       <joins> ... J |-> Body ... </joins>

  rule <k> switch C MatchVal => Taken else _ => Taken </k>
       <env> ... C |-> intVal(V) ... </env>
       requires V ==Int MatchVal

  rule <k> switch C MatchVal => _ else Default => Default </k>
       <env> ... C |-> intVal(V) ... </env>
       requires V =/=Int MatchVal

  rule <k> suspend_save TaskL ; Next => Next </k>
       <env> ... TaskL |-> V ... </env>
       <tasks> Ts => Ts ListItem(V) </tasks>

  rule <k> suspend_return => . </k>
       <outcome> running => suspended </outcome>

  rule <k> ret L => . </k>
       <env> ... L |-> V ... </env>
       <outcome> running => retOutcome(V) </outcome>
       requires V =/=K uninitVal()

  rule <k> crash => . </k>
       <outcome> running => trap </outcome>

  rule <k> runtime_error => . </k>
       <outcome> running => ub </outcome>
endmodule
