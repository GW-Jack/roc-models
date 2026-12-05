# `static-dispatch-methods` model

Compositional differential fuzzer and pure-Python reference oracle for Roc's static method dispatch, `where` clauses, polymorphic/derived methods (`is_eq`, `to_inspect`, `to_str`, `score`, `combine`, `map`), polymorphic-callable method aliases, record defaulted (`??`) and optional (`?:`) fields, higher-order method-forwarding closures, generic nominals (`Boxed(a)`, `Pair(a, b)`, `Tagged(a)`), large 256+ tag unions, and cross-module dispatch (`Lib.roc` + `app.roc`). Checks `roc check` plus five execution configurations (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`) against an independent pure-Python evaluator and against each other.

## Requirements

- Python 3.11+ (standard library only; no external packages).
- A `roc` compiler binary (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`, or override with `ROC=/path/to/roc`).

## Quick start

```bash
./run.sh selftest
```

```bash
./run.sh check path/to/program.roc
```

```bash
./run.sh fuzz 50 --seed 1
```

```bash
./run.sh gen 1
```

`ROC` selects the compiler (resolved via `../../transport/env.sh`, defaulting to `../roc/zig-out/bin/roc`). Output goes to `out/`.

## How it works

1. `gen.py` builds a random well-typed multi-module Roc program compositionally from seed `S`:
   - 4–6 monomorphic nominal types (records, records with defaulted fields `??`, tuples, small tag unions, and ~35% of seeds a 258–268-tag union with derived `is_eq : _`), randomly split across `Lib.roc` and `app.roc`, with random combinations of custom, derived (`is_eq : _`, `to_hash : _`), polymorphic-alias (`to_inspect = poly_show_override`, `is_eq = poly_eq_by_score`), and computed-callable-alias (`to_inspect = make_show_override(...)`, `is_eq = make_eq_by_score(...)`) methods.
   - Generic nominals `Boxed(a)`, `Pair(a, b)`, and `Tagged(a)` (with derived `is_eq : _`, derived/custom `map`, and `where`-constrained methods), randomly placed in `Lib.roc` or `app.roc`, and nested up to depth 2 alongside primitives, structural records, optional-field record aliases (`?:`), and structural tag unions.
   - Polymorphic helpers with explicit `where` clauses, multi-method/multi-variable `where` clauses, `where` aliases (`a.Scorable`, `a.Describable`), open-record rest `where` clauses (`..others`), unannotated polymorphic helpers, and higher-order combinators (`apply1`, `apply2`, `compose`, `make_scorer`, `sum_scores`, `join_strs`), randomly split across `Lib.roc` and `app.roc`.
   - Compositional typed expression trees (`combine`, `if`, `let`, `Boxed.map`, `Tagged.map`) observed through diverse dispatch paths (direct method, qualified call, `where` helper, `where` alias, unannotated helper, method-forwarding closure, first-class polymorphic function value, closure stored in a record, closure factory, composed closures, multi-instantiation of one closure at 2–3 distinct types, and `Str.inspect` / `.to_inspect()`).
2. `gen.evaluate_program` evaluates every case independently in pure Python, producing exact expected outputs for `score`, `combine`, `to_str`, `is_eq` / `==` / `!=`, defaulted/optional record reads, `map`, and exact `to_inspect` overrides, plus structural invariants (`forbid_empty_record=True` catching `{}` bugs, and required concrete tokens) for default structural `Str.inspect`.
3. `driver.py` runs `roc check --no-cache` and all five compiler configurations (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`), verifying zero crashes/panics, exact agreement with the reference evaluator, structural inspect invariants, and byte-for-byte cross-backend agreement.
4. On any disagreement or crash, `driver.py` automatically isolates a minimal failing case, prunes unused declarations, shrinks expression trees, and saves the minimal reproducer to `out/fuzz/<seed>/min/`.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | executable entry point (`selftest`, `check`, `fuzz`, `gen`, `reduce`) |
| `gen.py` | compositional random typed generator, pure-Python reference evaluator, and multi-module Roc emitter |
| `driver.py` | 5-config + `roc check` differential oracle, inspect invariant checker, unit tests, and automatic reducer |
| `RULES.md` | formal rules mapped to `design.md` and `roc` compiler code |
| `tests/` | focused regression fixtures checked by `selftest` |

## Rules

- `RULES.md`: the rules the model checks (`SD-WHERE`, `SD-HO-CLOSURE`, `SD-INSPECT-OVERRIDE`, `SD-DERIVED`, `SD-DEFAULTS-OPT`, `SD-XMOD`, `SD-BACKEND-AGREE`, `SD-NOPANIC`), each mapped to `design.md` and to the compiler code that enforces it.

## Limits

- Does not generate ill-typed programs (negative type-checker diagnostics / error-recovery paths belong to `models/error-recovery/`).
- Does not generate effectful methods (`map!`) or codec derivations (`parser_for`, `encoder_for` — covered by `models/codec-roundtrip/`).
- Does not model exact formatting whitespace/field-ordering of compiler-default structural `Str.inspect` in Python; instead it checks exact byte-for-byte agreement across all 5 compiler backends plus non-`{}` concrete token presence.

## Bugs found

During the initial 15-seed fuzz sweep (`fuzz 15 --seed 1`, 6/15 seeds failed: 3, 6, 10, 12, 13, 14), `static-dispatch-methods` uncovered three compiler panics/invariant violations when a nominal type in an imported module (`Lib.roc`) binds a method such as `is_eq` or `to_inspect` to a computed polymorphic callable (`is_eq = make_eq_by_score(1.I64)` where `make_eq_by_score : I64 -> (a, a -> Bool) where [a.score : a -> I64]`):

1. **Boxy lowering invariant violation** (`run-interp`, `dev`, `speed-boxy`, and `roc check` when CTFE runs):
   `src/postcheck/boxy/body.zig:3692` (`step` via `callableEvalValueAt` / `lowerCallableEvalEntry`):
   `Boxy lowering invariant violated: a callable-eval binding whose entry wrapper takes requirements was read without a use site`
   (reproduced on seeds 3, 6, 10, 12, 13, 14; pinned in `tests/boxy-callable-eval-known/`).
2. **Monotype `.lss` lowering assertion failure** (`dev-spec`, `speed`):
   `src/postcheck/monotype/lower.zig:41522` (`lowerPendingCallableEvalBindingValueAtNode`):
   `std.debug.assert(evidence.len == entry_template.evidence_params.len)` -> `panic: reached unreachable code`
   (reproduced on seed 3 case 5 and pinned in `tests/boxy-callable-eval-known/`).
3. **Monotype `.lss` nested evidence length invariant violation** (`dev-spec`, `speed`):
   `src/postcheck/monotype/lower.zig:56936` (`enterEvidenceTarget`):
   `postcheck invariant violated: checked target nested evidence length differed from its requirement schema`
   (reproduced on seed 3 case 9 when calling a multi-method `where`-constrained function on an imported nominal whose `is_eq`/`to_inspect` is a computed polymorphic callable).

With `--no-computed-alias`, all 15 seeds (`seeds 1..15`) pass 100% across `roc check` and all five execution configurations (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`).
