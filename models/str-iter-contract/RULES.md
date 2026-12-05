# Rules

Each rule is a black-box judgment checked by `str-iter-contract` on every generated DAG program and fixture, mapped to `design.md` and the compiler/builtin implementation in the `roc` repository. Paths are relative to the `roc` repository root; `design.md` sections are named rather than numbered.

Every program is checked with `roc check --no-cache` and executed across five compiler configurations:
`run-interp` (`--opt=interpreter --specialize=no`), `dev` (`--opt=dev --specialize=no`), `dev-spec` (`--opt=dev --specialize=yes`), `speed` (`--opt=speed --specialize=yes`), and `speed-boxy` (`--opt=speed --specialize=no`).

## STR-VALUE: exact pure UTF-8 value semantics for `Str`

Every `Str` operation (`concat`, `join_with`, `repeat`, `with_prefix`, `drop_prefix`, `drop_prefix_caseless_ascii`, `drop_suffix`, `starts_with`, `ends_with`, `contains`, `trim`, `trim_start`, `trim_end`, `caseless_ascii_equals`, `with_ascii_lowercased`, `with_ascii_uppercased`, `split_on`, `split_first`, `split_last`, `replace_each`, `replace_first`, `replace_last`, `drop_first_bytes`, `drop_last_bytes`, `to_utf8`, `from_utf8`, `from_utf8_lossy`, `count_utf8_bytes`, `is_empty`, `with_capacity`, `reserve`, `release_excess_capacity`, `is_eq`, and string interpolation) must compute the exact pure UTF-8 string value modeled by `ref_eval.py`.

- `src/build/roc/Builtin.roc`: `Str` module definitions (`from_interpolation`, `replace_*`, `drop_first_bytes`, `drop_last_bytes`, `iter_utf8`).
- `src/builtins/str.zig`: `RocStr` small-string/big-string/seamless-slice operations, `isWhitespace`, `fromUtf8`, `fromUtf8Lossy`.

## STR-UTF8-INVARIANT: UTF-8 validity, byte-length coherence, and error precedence

Every watched `Str` value `s` must satisfy:
- `Str.count_utf8_bytes(s) == List.len(Str.to_utf8(s))`
- `Str.is_empty(s) == (Str.count_utf8_bytes(s) == 0)`
- `Str.from_utf8(Str.to_utf8(s)) == Ok(s)` (bidirectional `Str.is_eq`)
- `Str.from_utf8_lossy(Str.to_utf8(s)) == s`

And `Str.from_utf8` on arbitrary byte sequences must report the exact first ill-formed sequence's zero-based byte `index` and `Str.Utf8Problem` variant (`InvalidStartByte`, `UnexpectedEndOfSequence`, `ExpectedContinuation`, `OverlongEncoding`, `EncodesSurrogateHalf`, `CodepointTooLarge`), while `Str.from_utf8_lossy` must replace ill-formed sequences with `U+FFFD` following `str.zig:fromUtf8Lossy`.

- `src/builtins/utf8.zig`: `validate`, `Utf8ByteProblem`, SIMD/DFA kernels.
- `src/builtins/str.zig`: `fromUtf8`, `fromUtf8Lossy`.

## STR-BOUNDARY-SLICE-ALIAS: SSO/heap boundary, seamless slices, and unique-reuse safety

Operations crossing the 23/24-byte small-string vs heap-string boundary (lengths `0, 1, 22, 23, 24, 25, 47, 48`), producing seamless slices (`trim`, `trim_start`, `trim_end`, `drop_prefix`, `drop_suffix`, `split_on`, `split_first`, `split_last`, `drop_first_bytes`, `drop_last_bytes`), converting slices back via `release_excess_capacity`, and running unique in-place mutation chains (`reserve`, `concat`, `trim_*`, `with_ascii_*`) must preserve every earlier aliased snapshot and top-level immortal static `Str` constant without corruption, use-after-free, or double-free.

- `design.md` "RcEffect", "Uniqueness Inference", and "Dynamic Values In LIR".
- `src/builtins/str.zig`: `RocStr.isSmallStr`, `RocStr.isSeamlessSlice`, `RocStr.canReuseAllocation`, `reallocateForAppend`.

## STR-PATTERN: exact non-backtracking string pattern matching

String `match` expressions mixing exact string literal arms and string interpolation pattern arms (`"pre${rest}"`, `"${head}suf"`, `"pre${mid}suf"`, `"${a}d1${b}d2"`, `"pre${_}d1${tail}"`) must match arms in source order using first-occurrence delimiter scanning with `.exact` vs `.tail` end checks, and must safely materialize borrowed capture views when they escape into returned strings and downstream operations.

- `src/canonicalize/Can.zig`: `canonicalizeStringPattern`.
- `src/lir/LIR.zig`: `strMatchPrefixMatches`, `strMatchStep`, `strMatchEndMatches`.
- `src/eval/interpreter.zig`: `makeStrCaptureValue`.

## ITER-LAZY-SEMANTICS: exact lazy `Iter` combinators, `len_if_known`, and short-circuiting

Every `Iter` pipeline over `List.iter`, `List.iter_rev`, `Str.iter_utf8`, `Dict.iter`, `Dict.iter_rev`, `Set.iter`, `Set.iter_rev`, `Iter.single`, `Iter.custom`, and `Range.iter` / `Range.iter_rev`, composed through arbitrary adapters (`map`, `keep_if`, `drop_if`, `keep_oks`, `keep_errs`, `take_first`, `drop_first`, `step_by`, `with_index`, `prepended`, `append`, `concat`, `iter`) and consumed by `List.from_iter`, `Iter.collect`, `Dict.from_iter`, `Set.from_iter`, `Iter.fold`, `Iter.first`, `Iter.next`, `Iter.sum`, `Iter.product`, `Iter.min`, `Iter.max`, `Iter.len_if_known`, and short-circuiting `for` loops, must match `ref_eval.py` in both yielded sequence and `len_if_known`.

- `src/build/roc/Builtin.roc`: `Iter(item)`, `List.iter`, `List.iter_rev`, `List.from_iter`, `Str.iter_utf8`, `Dict.iter`, `Dict.iter_rev`, `Dict.from_iter`, `Set.iter`, `Set.iter_rev`, `Set.from_iter`, `Num.Range`.

## ITER-DAG-CAPTURE-RC: multi-use branching iterators and heap-capturing closures

Because `Iter` values are immutable pure values whose `step` thunks capture backing containers and closure environments (including runtime heap `Str` and `List` values), branching a single `Iter` binding into multiple downstream pipelines and consuming both intermediate and tip bindings (including `Iter.next` `rest` continuations) must yield identical pure results without corrupting backing containers or captured heap values.

- `design.md` "Closures", "Dynamic Values In LIR", and "Specialization".

## BACKEND-AGREE and NOPANIC

Every configuration (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`) must agree with `ref_eval.py` and with every other configuration, with zero compiler panics, zero invariant failures, and zero runtime crashes/UB.

- `design.md` "Every Rejection Is Explicit Recovery".
