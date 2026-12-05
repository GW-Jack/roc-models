# Rules

Each rule is checked by `trmc-tailcall` on generated programs and `check` targets, mapped to `design.md` and compiler source files in the `roc` repository.

## Differential & Execution Rules

### REF-AGREE: exact agreement with the independent Python reference evaluator

Every generated `TestCase` must produce the exact canonical output computed by `gen.RefEvaluator` across all five execution configurations:
- `run-interp` (`--opt=interpreter --specialize=no`)
- `dev` (`--opt=dev --specialize=no`)
- `dev-spec` (`--opt=dev --specialize=yes`)
- `speed` (`--opt=speed --specialize=yes`)
- `speed-boxy` (`--opt=speed --specialize=no`)

This covers TRMC construction, self/mutual tail recursion, polymorphic mutual tail calls, `==`/`!=`/`and`/`or` tail combinators, recursive nominal `is_eq`, nested `while`/`for` loops with `$var` mutations, closures capturing loop variables, `break`, early `return`, `dbg`, and `Str.inspect`.

- `src/lir/trmc.zig`, `src/lir/arc.zig`, `src/lir/tail_drive.zig`, `src/backend/`, `src/eval/`.
- Motivated by roc-lang/roc#13635 (miscompile on `==` with self tail calls), #13639 (segfault on `dbg` of captured value in `for` loop), #13629 (TRMC `ptr_store` hole RC bugs), and #13087 (tail-call copying).

### NOPANIC: zero compiler panics, invariant failures, or runtime crashes

`roc check --no-cache`, `roc build`, and executing the resulting binary (or interpreter) must never panic, trigger a debug invariant assertion, or crash (SIGSEGV / SIGABRT / stack overflow).

- `design.md` "Every Rejection Is Explicit Recovery" and `AGENTS.md`.

### DEEP-STACK: constant-stack execution for tail recursion and TRMC

Every generated program executes deep inputs (`n = 2000` in standard fuzz runs; `n = 50000` in `selftest` on native configs) for TRMC builders/transformers, self-tail loops, monomorphic mutual tail cycles, and polymorphic mutual tail pairs without blowing the stack.

- `design.md` "Frame-Replacing Calls" ("a cycle of calls that are all in tail position runs in constant stack space in every execution mode") and `src/lir/trmc.zig` ("Without this pass, list builders like `repeat`, `map`, and `filter` grow a stack frame per element and overflow on large inputs—a correctness issue, not just performance").

## White-Box Structural Rules (`ROC_OBSERVE="lir.final@..."`)

Checked by `driver.py:verify_lir_snapshot` on decoded `ProgramSnapshot` records from `../../transport/structural.py`. Every rule is pinned by a synthetic negative mutation test in `selftest`.

### TC-CONSUMED-SITES: no unconsumed self-tail sites remain after TRMC/TCE

In `lir.final`, every Roc-ABI non-hosted procedure with a body must have `spec.tail_calls == None`: all producer-authored self-tail sites must have been consumed by `trmc.zig`.

- `src/lir/trmc.zig:181` (`store.getProcSpecPtr(proc_id).tail_calls = .none`).
- `src/lir/LIR.zig` (`LirProcSpec.tail_calls`).

### TC-LOOP-STRUCTURE: transformed procedures contain a join loop and no residual self-tail calls

Every procedure with `tail_transform in ("tce", "trmc")` must contain at least one active join loop (`join` whose `id` is targeted by a reachable `jump`). In addition, a `tail_transform == "tce"` procedure must contain no remaining direct self-tail `assign_call` immediately followed by `ret(target)`.

- `src/lir/trmc.zig` (`applyTce`, `applyTrmc`).

### TRMC-HOLE-OPS: TRMC hole operations and `RcEffect` discipline

Every procedure with `tail_transform == "trmc"` must emit the full TRMC hole op set (`ptr_alloca`, `box_alloc_zeroed`, `ptr_store`, `ptr_cast`, `ptr_load`). In addition:
- Every `ptr(T)` layout local must have `contains_refcounted == False` and must never appear in `incref`, `decref`, `decref_if_initialized`, or `free`.
- Every `ptr_store(hole, val)` must carry `args_stored_into == 1` (bit 0 = destination pointer), `consume_args == 2` (bit 1 = stored value moved into hole), and `retain_result == False`.
- Every `box_alloc_zeroed` must carry `result_unique == True` and `consume_args == 0`.
- Every `ptr_alloca`, `ptr_cast`, and `ptr_load` must carry `consume_args == 0` and `retain_args == 0`.

- `src/lir/trmc.zig` ("Value holes", "ARC contract", `applyTrmc`).
- `src/base/LowLevel.zig` (`ptr_store.rcEffect()`, `box_alloc_zeroed.rcEffect()`).
- Motivated by roc-lang/roc#13629 (`ptr_store` hole RC bugs).

### TRMC-HOLE-INIT: head stack slot initialized before load

In every `tail_transform == "trmc"` procedure, forward CFG dataflow verifies that every reachable path from `ptr_alloca(head)` to `ptr_load(head)` executes at least one `ptr_store` before reading `head`.

- `src/lir/trmc.zig` ("The base case fills the final hole and returns `ptr_load(head)`").

### FC-DIRECT-RETURN: frame-replacing call structural contract

On every `assign_call` with `extra.frame_call != "ordinary"` (`forward`, `transfer`, or `relocate`):
- `stmt.next` must immediately be `ret(stmt.target)` with zero intervening statements (not even RC statements).
- `extra.drive` must not be `"always"` or `"unless_caller_drives"`.
- Both caller and callee must have `abi == "roc"`, `hosted == None`, and the same non-null `tail_group`.

- `design.md` "Frame-Replacing Calls".
- `src/lir/LIR.zig` (`CallExtra.frame_call`), `src/lir/tail_drive.zig:126`.

### FC-CARRY-ABI: `.boxy` `tail_carry` and dynamic argument forwarding contract

Let `takes_tail_carry(p) = (p.abi == "roc" and p.tail_carry)`. On every `assign_call` with `plan = extra.frame_call != "ordinary"`:
- `takes_tail_carry(callee) == (plan != "forward")`.
- If `plan == "transfer"`, `takes_tail_carry(caller)` must be `True`.
- If `plan in ("forward", "transfer")`, every dynamic parameter `i` of `callee` must receive a dynamic argument with `storage == "param"`, and if `takes_tail_carry(caller)` is `True`, `plan` must be `"transfer"`.

- `design.md` "Frame-Replacing Calls" (`.boxy` storage plan `forward` / `transfer` / `relocate`).
- `src/lir/arc_certify.zig` (`Certifier.checkFrameCall`).

### TD-PENDING-COHERENCE: `tail_drive` pending-cell and `may_leave_pending` coherence

- Any procedure containing a deferred erased call (`assign_call_erased.deferred` or `dyn.call_erased.deferred`) or a direct call with `extra.drive != "none"` must have `uses_pending_cell == True`.
- Any statement with `drive == "unless_caller_drives"` requires `reads_caller_drives == True` on its enclosing procedure.
- Any statement with `drive in ("handed_up", "unless_caller_drives")` requires `may_leave_pending == True` on its enclosing procedure.
- Any direct `assign_call` with `drive != "none"` requires `may_leave_pending == True` on its callee.

- `design.md` "Deferred Erased Calls" and "Pending Cells".
- `src/lir/tail_drive.zig` (`run`).

### OPT-WITNESS: generated TRMC / TCE / mutual-tail functions trigger the expected LIR transform

On generated programs observed under `dev` (`--specialize=no`), procedures marked `expected_tail == "trmc"` must actually be rewritten with `tail_transform == "trmc"`, `"tce"` procedures must get `tail_transform in ("tce", "trmc")`, and `"mutual"` procedures must join a `tail_group` (or `tce`/`trmc`), confirming the fuzzer exercises real compiler optimizations rather than dead/untransformed paths.
