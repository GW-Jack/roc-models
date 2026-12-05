# Rules

Each rule is a black-box judgment checked by `static-dispatch-methods` on every generated multi-module program (`Lib.roc` + `app.roc`) and every fixture in `tests/`. Paths are relative to the `roc` repository root; `design.md` sections are named rather than numbered.

Every program is checked with `roc check --no-cache` and executed across five compiler configurations:
`run-interp` (`--opt=interpreter --specialize=no`), `dev` (`--opt=dev --specialize=no`), `dev-spec` (`--opt=dev --specialize=yes`), `speed` (`--opt=speed --specialize=yes`), and `speed-boxy` (`--opt=speed --specialize=no`).

## SD-WHERE: `where` clause resolution, inference, and alias expansion

Every static method call—whether through an explicit single-method `where [a.m : ...]`, a multi-method or multi-variable `where` clause, a `where` alias (`a.Scorable : where [...]`), an unannotated polymorphic helper whose constraints are inferred and generalized, or an open-record rest constraint (`{ req : I64, ..others } ... where [others.m : ...]`)—must resolve to the exact concrete method of the receiver type at each instantiation site and produce the value computed by `gen.evaluate_program`.

- `design.md`: "Where Method Annotations", "Static Dispatch At The Checked Boundary", "Pending Dispatch Requirements In Type Schemes", "Methods On Open Rows".
- Compiler code: `src/check/static_dispatch_registry.zig`, `src/check/dispatch_evidence.zig`, `src/check/requirement_solution.zig`, `src/check/Check.zig`.

## SD-HO-CLOSURE: higher-order method-forwarding closures and multi-instantiation

Polymorphic method-calling functions passed as first-class values (`apply1(poly_score, x)`), method-forwarding lambdas (`|x| x.score()`, `|x, y| x == y`, `|x| Str.inspect(x)`), closures stored in records (`ops = { run: |x| x.score() }; f = ops.run; f(x)`), closure-returning factories (`make_scorer = |bias| |x| x.score() + bias`), composed method closures (`compose(|y| y.score(), |x| x.combine(x))`), and a single polymorphic local closure instantiated at multiple distinct concrete types in one scope must preserve exact receiver-specific dispatch in both `.lss` specialized and `.boxy` erased lowering.

- `design.md`: "RECORD FIELDS AND METHODS ARE ABSOLUTELY DISJOINT", "Pending Dispatch Requirements In Type Schemes", "`.lss` Runtime Lowering", "`.boxy` Runtime Lowering".
- Compiler code: `src/postcheck/monotype/lower.zig`, `src/postcheck/monotype/specialize.zig`, `src/postcheck/boxy/`, `src/postcheck/solved_lir_lower.zig`.

## SD-INSPECT-OVERRIDE: `to_inspect` overrides and polymorphic callable bindings

When a nominal type declares `to_inspect` (as a direct lambda, a generic override `Boxed(a) -> Str`, an alias to a constrained or unconstrained polymorphic function `to_inspect = poly_show_override` / `to_inspect = poly_const_inspect`, or a computed callable `to_inspect = make_show_override(...)`), both explicit `.to_inspect()` / `where [a.to_inspect : a -> Str]` calls and implicit `Str.inspect` calls (including inside generic helpers and nested generic wrappers) must invoke the concrete override at the receiver's actual type. When a type omits `to_inspect`, `Str.inspect` must render its concrete non-empty structure. No non-empty value may ever inspect as `"{}"` (preventing polymorphic callable bindings from running at default `{}` as in roc-lang/roc#13613), and all five compiler configurations must agree byte-for-byte on every `Str.inspect` result.

- `design.md`: "Inspect Overrides", "Static Dispatch At The Checked Boundary".
- Compiler code: `src/check/static_dispatch_registry.zig`, `src/check/dispatch_evidence.zig`, `src/postcheck/monotype/lower.zig`, `src/postcheck/boxy/`.

## SD-DERIVED: compiler-derived `is_eq`, `to_hash`, and `map` (including large tag unions)

Compiler-derived methods (`is_eq : _`, `to_hash : _`, `map : _`) on monomorphic nominals, generic nominals (`Boxed(a)`, `Pair(a, b)`, `Tagged(a)`), and large 256+ tag unions (U16 discriminants, motivated by roc-lang/roc#13653) must match structural equality and single-payload mapping semantics exactly, with zero miscompilations or segfaults under `--opt=speed`, `--opt=dev`, and `--opt=interpreter`. Likewise, polymorphic callable bindings on `is_eq` (`is_eq = poly_eq_by_score`, `is_eq = make_eq_by_score(...)`) must dispatch to the receiver's `score` method rather than defaulting or diverging.

- `design.md`: "Static Dispatch At The Checked Boundary", "`.lss` Runtime Lowering", "`.boxy` Runtime Lowering".
- Compiler code: `src/check/Check.zig`, `src/postcheck/monotype/lower.zig`, `src/postcheck/boxy/`.

## SD-DEFAULTS-OPT: nominal defaulted fields (`??`) and structural optional fields (`?:`)

Nominal records declaring defaulted fields (`field : T ?? default_val`) must materialize the exact default value whenever construction omits the field, preserve overridden values when supplied, compare equal to an explicitly constructed record with the same field values via derived or custom `is_eq`, and dispatch methods cleanly through `where` clauses and open-record constraints. Structural records with optional fields (`field ?: T`) must evaluate `.?field ?? fallback` accurately for both present and omitted fields, compare accurately with `==`, and render consistently across backends under `Str.inspect`.

- `design.md`: "Defaulted Fields (Construction-Optional Required Fields)", "Field Kinds (All-Dynamic Optional Fields)".
- Compiler code: `src/check/Check.zig`, `src/postcheck/record_fields.zig`, `src/postcheck/monotype/lower.zig`, `src/postcheck/boxy/`.

## SD-XMOD: cross-module static dispatch (`Lib.roc` <-> `app.roc`)

Nominal types, generic nominals, optional-record aliases, and polymorphic `where`-constrained or unannotated helpers split across `Lib.roc` and `app.roc` must dispatch identically whether the nominal type and polymorphic helper live in the same module or in opposite modules, including when a generic nominal from `Lib` wraps a local nominal from `app` (and vice versa).

- `design.md`: "Module Completion Boundary", "Static Dispatch At The Checked Boundary", "Runtime Lowering Strategy".
- Compiler code: `src/check/copy_import.zig`, `src/check/static_dispatch_registry.zig`, `src/postcheck/monotype/specialize.zig`.

## SD-BACKEND-AGREE and SD-NOPANIC

Every well-typed generated program must pass `roc check --no-cache` with zero errors, finish all five execution configurations (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`) within the termination budget with zero compiler panics, invariant violations, or runtime crashes, agree with the pure-Python reference evaluator on every exact case and inspect invariant, and agree byte-for-byte across all five compiler configurations.

- `design.md`: "Every Rejection Is Explicit Recovery", "Runtime Lowering Strategy".
