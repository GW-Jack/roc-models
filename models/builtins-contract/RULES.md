# Rules

Each rule is a black-box judgment checked by `builtins-contract` on every generated case and fixture, mapped to `design.md` and the compiler/builtin implementation in the `roc` repository. Paths are relative to the `roc` repository root; `design.md` sections are named rather than numbered.

Every program is checked with `roc check` and executed across five compiler configurations:
`run-interp` (`--opt=interpreter --specialize=no`), `dev` (`--opt=dev --specialize=no`), `dev-spec` (`--opt=dev --specialize=yes`), `speed` (`--opt=speed --specialize=yes`), and `speed-boxy` (`--opt=speed --specialize=no`).

## ALIAS-VALUE: pure value semantics across List and Str builtins

Every `List` and `Str` builtin operation computes the exact pure value specified by `ref_eval.py`, independent of reference count, aliasing, SSO vs heap representation, or prior mutations.

- `src/build/roc/Builtin.roc`: `List` (`set`, `replace`, `swap`, `append`, `prepend`, `concat`, `drop_first`, `drop_last`, `drop_at`, `drop_swap`, `sublist`, `take_first`, `take_last`, `rev`, `insert`, `update`, `keep_if`, `drop_if`, `map`, `reserve`, `release_excess_capacity`, `clear`, `append_sublist`, `append_range_within`, `copy_range_within`, `sort`) and `Str` (`concat`, `trim`, `trim_start`, `trim_end`, `drop_prefix`, `drop_suffix`, `with_prefix`, `repeat`, `with_ascii_lowercased`, `with_ascii_uppercased`, `reserve`, `release_excess_capacity`, `replace_each`, `replace_first`, `replace_last`).
- `src/builtins/list.zig` and `src/builtins/str.zig` (including `isWhitespace` for Unicode whitespace trimming).

## ALIAS-UNIQUE: `result_unique` and copy-on-write safety

Whenever a builtin claims `RcEffect.result_unique = true` (including on no-op or early-return paths such as `List.rev` on empty/singleton lists, `List.swap` with `i == j`, `List.reserve(_, 0)`, `List.concat` with an empty operand, `List.release_excess_capacity`, `List.clear`, `Str.concat` with `""`, `Str.with_ascii_lowercased`/`uppercased`, `Str.reserve`), its returned outer allocation must actually be unique (refcount 1) or never mutated in place through an existing alias. Mutating the returned container afterward (`set`, `replace`, `append`, `rev`, `update`, `map`, `Str.concat`, `Str.with_ascii_uppercased`) must leave every live alias (`v0`, intermediate bindings, and nested inner elements) unchanged and must never crash or double-free.

- `design.md` "RcEffect" and "Uniqueness Inference" (`result_unique` allows ARC to record a birth and emit `.InPlace` updates on subsequent ops).
- `src/base/LowLevel.zig` (`RcEffect.result_unique` table), `src/lir/arc_solve.zig` (`result_unique` birth tracking), `src/base/rc_effect_rules.zig`, `src/eval/rc_conformance.zig`.
- Motivated by roc-lang/roc#13532 (5 `RocList` builtins returned shared/immortal inputs unchanged while claiming `result_unique = true`).

## ALIAS-IMMORTAL: static / immortal constants are never mutated

Top-level constant `List` and `Str` values (placed in read-only / immortal storage) passed through any chain of builtin operations followed by aggressive in-place mutation probes must retain their exact original value and must never fault on write or corrupt static memory.

- `src/builtins/list.zig` and `src/builtins/str.zig` (immortal / seamless-slice uniqueness checks before in-place writes).

## CAP-BOUND: capacity lower-bound contract

`List.reserve(xs, extra)` produces a list with `List.capacity(res) >= List.len(xs) + extra`, and `List.release_excess_capacity(xs)` preserves `List.capacity(res) >= List.len(res)`.

- `src/build/roc/Builtin.roc` (`List.reserve`, `List.capacity`, `List.release_excess_capacity`), `src/builtins/list.zig`.
- Motivated by roc-lang/roc#13607 (capacity drops on list builtins).

## DEC-ARITH: exact fixed-point rational arithmetic at 18 decimal places

`Dec` represents `num / 10^18` for `num : I128` in `[-2^127, 2^127 - 1]`. For every crash-free expression:
- `+` / `Dec.plus` and `-` / `Dec.minus` are exact in attos; `plus_try` / `minus_try` return `Err(Overflow)` iff the exact sum/difference leaves `[-2^127, 2^127 - 1]`.
- `*` / `Dec.times` equals `trunc_toward_zero((a * b) / 10^18)` in attos.
- `/` / `Dec.div_by` equals `trunc_toward_zero((a * 10^18) / b)` in attos.
- `Dec.div_trunc_by(a, b)` equals `trunc_toward_zero(a / b) * 10^18` in attos (exact rational quotient truncated toward zero).
- `Dec.div_floor_by(a, b)` equals `floor(a / b) * 10^18` in attos (exact rational quotient rounded toward negative infinity — open issue roc-lang/roc#13689).
- `Dec.rem_by(a, b)` equals `sign(a) * (|a| mod |b|)` in attos.
- `Dec.negate`, `Dec.abs`, `Dec.abs_diff`, `Dec.min`, `Dec.max`, and `Dec.from_attos(Dec.to_attos(x))` match exact integer atto arithmetic.

- `src/build/roc/Builtin.roc` (`Dec`), `src/builtins/dec.zig`.

## DEC-SAT: saturated arithmetic clamping

`Dec.plus_saturated`, `Dec.minus_saturated`, and `Dec.times_saturated` compute the exact (unbounded, rescaled toward zero for multiplication) atto result and clamp to `[Dec.lowest, Dec.highest]`, including boundary pairs such as `Dec.lowest * -1.0 == Dec.highest`.

- `src/builtins/dec.zig` (`RocDec.mulWithOverflow`, `RocDec.mulSaturated`), motivated by commit `78da49a62f` / PR #13166.

## DEC-ROUND: whole-number rounding

`Dec.trunc` rounds toward zero (never overflows); `Dec.floor` / `floor_try` round toward negative infinity; `Dec.ceiling` / `ceiling_try` round toward positive infinity; `Dec.round` / `round_try` round half away from zero.

- `src/build/roc/Builtin.roc` (`Dec.trunc`, `Dec.floor`, `Dec.ceiling`, `Dec.round` and `_try` variants), `src/builtins/dec.zig`.

## DEC-STR: `Dec.to_str` and `Dec.from_str`

- `Dec.to_str(d)` formats `0` as `"0.0"`, whole values as `"<whole>.0"`, and fractional values without trailing zeros.
- `Dec.from_str(s)` accepts the exact decimal grammar `sign? (D+ | D+ . D* | . D+) ([eE] sign? D+)?` with single `_` strictly between digits, rejecting hex (`0x...`), binary, octal, `inf`, `nan`, whitespace, and non-exact values beyond 18 decimal places or out of `[-2^127, 2^127 - 1]` attos.
- `Dec.from_str(Dec.to_str(d)) == Ok(d)` for every representable `Dec`.

- `src/builtins/dec.zig` (`format_to_buf`, `fromStr`), `src/builtins/decimal_parse.zig` (`scan`, `parseScaledI128`).
- Motivated by roc-lang/roc#13614 (`Dec.from_str` hex acceptance bug).

## DEC-CMP: total ordering and predicates

`==`, `!=`, `<`, `<=`, `>`, `>=`, `Dec.order_relative_to`, `Dec.is_zero`, `Dec.is_negative`, and `Dec.is_positive` agree with the exact signed ordering of attos.

- `src/build/roc/Builtin.roc` (`Dec` comparisons).

## BACKEND-AGREE and NOPANIC

Every configuration (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`) must agree with `ref_eval.py` and with every other configuration, with zero compiler panics, zero invariant failures, and zero runtime crashes/UB.

- `design.md` "Every Rejection Is Explicit Recovery" and `AGENTS.md` (compiler invariants are debug assertions).
