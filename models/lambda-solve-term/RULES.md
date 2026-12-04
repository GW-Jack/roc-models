# Rules

Each rule is a judgment about one well-typed higher-order polymorphic Roc program,
checked across five compiler invocations (`roc check`, `--opt=dev --specialize=yes`,
`--opt=speed`, `--opt=dev --specialize=no`, and `--opt=interpreter`) and, when
supported by the compiler binary, against the `lambda_sets.solved` structural
observation stream.

## Convergence and crash-freedom

### T1. Monotype instantiation and lambda solving converge without crashing

Every well-typed higher-order polymorphic program must finish:

- `roc check --no-cache`
- `roc test --no-cache --opt=dev --specialize=yes` (`dev-lss`)
- `roc test --no-cache --opt=speed` (`speed-lss`)
- `roc test --no-cache --opt=dev --specialize=no` (`dev-boxy`)
- `roc test --no-cache --opt=interpreter` (`interpreter`)

within the configured wall-clock termination budget (guarding against non-termination
and hangs, never used as a performance benchmark) without panicking, segfaulting,
hitting a compiler or runtime invariant violation, or failing to compile.

Mapped to `design.md`:

- "Monotype Instantiation" (every reachable monomorphic specialization has a finite,
  independently sealed instantiation graph and terminates without infinite growth)
- "Lambda Solving", "Lambda Set Generalization", and "Lambda Set Instances" (callee-first
  binding-group solving, lazy-leaf identity proofs, and coinductive bisimulation of
  occurrences must terminate in bounded work)
- "`.boxy` Runtime Lowering" (compile-time evaluation and Boxy descriptor adaptation)

Compiler code: `src/postcheck/monotype/lower.zig`, `src/postcheck/monotype/specialize.zig`,
`src/postcheck/monotype/solve.zig`, `src/postcheck/lambda_solved/solve.zig`,
`src/postcheck/lambda_solved/instances.zig`, `src/lir/boxy_lower.zig`.

Checked by `driver.py` (`evaluate_file`).

## Semantic equivalence

### S1. Cross-strategy semantic equivalence

All four execution strategies (`dev-lss`, `speed-lss`, `dev-boxy`, `interpreter`)
must agree on the test pass/fail verdict (`passed`, `failed`) and produce identical
`[dbg]` outputs (compared as sorted multisets, because test execution order is
unconstrained).

Mapped to `design.md`:

- "Lambda Solved IR" and "Lambda Mono Decisions" (`.lss` finite callable tag-union
  dispatch and erased callable ABI)
- "`.boxy` Runtime Lowering" (`.boxy` erased callable representation and dictionaries)

Compiler code: `src/postcheck/lambda_solved/`, `src/lir/solved_lir_lower.zig`,
`src/lir/boxy_lower.zig`, `src/eval/`.

Checked by `driver.py` (`evaluate_file`).

### S2. Reference evaluator agreement

For every generated program (and every test fixture with a `.expected` sidecar),
every strategy's runtime `[dbg]` output must equal the expected output computed by
the model's pure-Python call-by-value reference evaluator (`gen.eval_program`) over
the same typed AST.

This catches simultaneous miscompilations where all compiler strategies agree on a
wrong value. Checked by `driver.py` (`evaluate_file`).

## White-box `lambda_sets.solved` sanity

Checked automatically whenever the `roc` binary emits `lambda_sets.solved` records
under `ROC_OBSERVE="lambda_sets.solved@..."` (captured via `transport/hooks.py`
and decoded/validated via `transport/structural.py`).

### W1a. Observation schema and `FnId` integrity

The `lambda_sets.solved` stream must parse and strictly validate against its
declared schema with no unstable anonymous compiler type names (`__struct_`,
`__union_`, `__enum_`), and every `FnId` listed in a `finite` `ValueCallDecision`
must satisfy `0 <= fn_id < len(program.fns)`.

Compiler code: `src/postcheck/monotype_lifted/observe.zig`,
`src/lir/solved_lir_lower.zig`.

### W1b. Bounded lambda-set size and specialization fan-out

For every `lambda_sets.solved` snapshot:

- `len(program.fns) <= max_lifted_fns` (default `2048`)
- `len(value_calls) <= max_value_calls` (default `4096`)
- per-callee lowered specialization count `<= max_callee_specs` (default `256`)
- every `finite` lambda set has cardinality `<= max_lambda_set_size` (default `128`)

Flags exponential curried-lambda or closure-specialization blowups before they hit
the hard termination timeout.

Mapped to `design.md`: "Lambda Solving" (constant-work lazy-leaf sharing across
nested lambda chains), "Lambda Set Instances" (deduplicating bisimilar occurrences
into one instance), and "Lambda Mono Decisions".

Compiler code: `src/postcheck/lambda_solved/solve.zig`,
`src/postcheck/lambda_solved/instances.zig`, `src/postcheck/monotype_lifted/spec_constr.zig`.

### W1c. No unexpected erased fallback

In programs containing no explicit erasure boundary (`Box`, hosted/platform ABI,
or effectful `=>` signatures), every `ValueCallDecision` in `lambda_sets.solved`
must have target `finite`, never `erased`.

Mapped to `design.md`: "Erased Callable Requirements" ("No ordinary source
expression becomes erased because direct lowering finds finite dispatch
inconvenient. Erasure is introduced only by explicit checked boundary data.").

Compiler code: `src/postcheck/lambda_solved/solve.zig`, `src/lir/solved_lir_lower.zig`.
