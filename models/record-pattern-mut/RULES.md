# Rules

Each rule is a black-box judgment checked by `record-pattern-mut` on every generated 2-module program (`Helper.roc` + `app.roc`) and regression fixture, mapped to `design.md` and the compiler implementation in the `roc` repository. Paths are relative to the `roc` repository root; `design.md` sections are named rather than numbered.

Every program is checked with `roc check --no-cache` and executed across five compiler configurations:
`run-interp` (`--opt=interpreter --specialize=no`), `dev` (`--opt=dev --specialize=no`), `dev-spec` (`--opt=dev --specialize=yes`), `speed` (`--opt=speed --specialize=yes`), and `speed-boxy` (`--opt=speed --specialize=no`).

## REC-UPDATE: pure value semantics for local, nested, and chained record updates

Every record update `{ ..base, f1: e1, ... }` (including nested updates `{ ..r, c_sub: { ..r.c_sub, ... } }` and chained updates `{ ..({ ..r, ... }), ... }`) must evaluate `base` and updated fields cleanly, produce a new record with updated fields and intact untouched fields (including padding-sensitive `U8`/`Bool` fields and refcounted `Str`/`List`/record/tag fields), and never mutate or corrupt any earlier live snapshot `r`.

- `design.md` "Dynamic Values In LIR", "RcEffect", and "Uniqueness Inference".
- `src/postcheck/boxy/`, `src/postcheck/monotype/`, `src/lir/arc_solve.zig`.

## ROW-POLY: cross-module open-record row polymorphism and rest extraction

Row-polymorphic functions exported by `Helper.roc` (`{ k : U64, ..r } -> { k : U64, ..r }`, `{ b : U8, flag : Bool, k : U64, lbl : Str, ..r } -> ...`, `{ k: _, ..rest } -> r`, `{ k, lbl, ..rest } -> (U64, Str, r)`, `fold_rec`, `apply_rec`, `apply_twice`, `make_updater`) must preserve every field in the unknown row `..r` — including fields sorting before, between, and after the named fields, mixed alignment/padding widths, and refcounted payloads — across multiple distinct concrete record layouts and across both specialized (`--specialize=yes`) and boxy dynamic (`--specialize=no`) lowering.

- `design.md` "Dynamic Values In LIR", "Specialization", and "Checked Modules".
- `src/postcheck/boxy/body.zig`, `src/postcheck/monotype/lower.zig`, `src/layout/`.
- Motivated by open-record row bugs such as roc-lang/roc#11850 and padded-record descriptor bugs.

## PAT-NESTED: nested destructuring, list rest patterns, `as`-bindings, and `|` or-patterns

Nested `match` expressions and destructuring bindings combining closed/open records (`{ a, .. }` and `{ a, ..rest }`), tuples, closed tag unions, list exact and rest patterns (`[]`, `[x]`, `[first, .. as rest]`, `[.. as init, last]`, `[a, .. as mid, b]`), `as`-patterns (`pat as whole`), and top-level `|` or-patterns (binding identical variable sets across disjoint alternatives) must match the exact reference pattern semantics in `ref_eval.py`.

- `design.md` "Pattern Matching" / match compilation and ARC ownership for sliced list rests.
- `src/canonicalize/Can.zig`, `src/postcheck/`, `src/lir/arc_solve.zig`.

## GUARD-CLEANUP: `if` guards failing after binding refcounted values

When a match arm binds refcounted values (`Str`, `List`, records, tags, list-rest slices, or `as`-bindings) and its `if` guard evaluates to `False`, the runtime must fall through to the next matching arm without leaking, double-freeing, or corrupting any scrutinee or outer live value.

- `design.md` "Ownership" and "ARC".
- `src/lir/arc_solve.zig`, `src/postcheck/`.

## MUT-LOOP-CTRL: mutable `var $x`, mixed structural reassignment, `while`/`for`, `break`, and `return`

Mutable `var $x` bindings, mixed structural reassignments (`{ k: $vk, lbl: snap, .. } = $vrec`, `($x, y) = ...`), `while` and `for` loops (including `for` destructuring binders `{ k, b, lbl, ..rest }`), and nested `if`/`match` statements executing `break` or early `return` must update loop state identically to `ref_eval.py` and properly release intermediate refcounted values overwritten across iterations or abandoned on early exit.

- `design.md` "LIR" and "ARC".
- `src/canonicalize/Can.zig`, `src/lir/arc_solve.zig`, `src/backend/`.

## CLOSURE-SNAP: closure capture-by-snapshot of `$var` and destructured heap values

A closure constructed inside a block or loop that references a mutable `$var` (`$i`, `$k`, `$rec`) or destructured heap value (`snap_s`, `frest`) must capture a value snapshot at closure creation time. Subsequent mutations of `$var` inside or after the loop must not alter the value observed when the closure is later invoked (including closures stored in a `List(U64 -> Str)` or passed through generic cross-module higher-order functions like `Helper.apply_twice` and `Helper.fold_rec`).

- `design.md` "Closures" and "Ownership".
- `src/canonicalize/Can.zig`, `src/postcheck/`, `src/lir/arc_solve.zig`.

## BACKEND-AGREE and NOPANIC

Every configuration (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`) must agree line-for-line with `ref_eval.py` and with every other configuration, with zero type-checking errors on well-typed generated programs, zero compiler panics or invariant violations, and zero runtime crashes.

- `design.md` "Every Rejection Is Explicit Recovery".
