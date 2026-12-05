# Rules

Each rule is a black-box judgment checked by `dict-set-contract` on every generated DAG program and fixture, mapped to `design.md` and the compiler/builtin implementation in the `roc` repository. Paths are relative to the `roc` repository root; `design.md` sections are named rather than numbered.

Every program is checked with `roc check --no-cache` and executed across five compiler configurations:
`run-interp` (`--opt=interpreter --specialize=no`), `dev` (`--opt=dev --specialize=no`), `dev-spec` (`--opt=dev --specialize=yes`), `speed` (`--opt=speed --specialize=yes`), and `speed-boxy` (`--opt=speed --specialize=no`).

## DICT-VALUE: exact pure value semantics for `Dict`

Every `Dict` operation (`empty`, `with_capacity`, `single`, `from_list`, `insert`, `remove`, `update`, `get`, `contains`, `len`, `is_empty`, `capacity`, `clear`, `reserve`, `release_excess_capacity`, `insert_all`, `remove_all`, `keep_shared`, `keep_if`, `drop_if`, `map`, `fold`, `keys`, `values`, `to_list`, `is_eq`) must compute the exact pure finite-map result modeled by Python's `dict`, compared order-independently via canonical UTF-8 sorted entry/key/value renderings and commutative weighted folds.

- `src/build/roc/Builtin.roc`: `Dict(k, v)` methods and Robin Hood bucket helpers (`dict_find`, `dict_find_for_insert`, `dict_insert_absent_data`, `dict_remove_bucket_data`, `dict_ensure_capacity`, `dict_fill_buckets_from_entries`).

## SET-VALUE: exact pure value semantics for `Set`

Every `Set` operation (`empty`, `with_capacity`, `single`, `from_list`, `insert`, `remove`, `contains`, `len`, `is_empty`, `capacity`, `clear`, `reserve`, `release_excess_capacity`, `union`, `intersection`, `difference`, `keep_if`, `drop_if`, `map`, `fold`, `to_list`, `is_eq`) must compute the exact pure finite-set result modeled by Python's `set`, compared order-independently via canonical UTF-8 sorted element renderings and commutative weighted folds.

- `src/build/roc/Builtin.roc`: `Set(item)` wrapper over `Dict(item, {})`.

## SNAPSHOT-ISOLATION: aliasing, sharing, and `result_unique` / CoW safety

Because generated programs are branching DAGs (not linear chains), earlier snapshots (`d0`, `d1`, ...; `s0`, `s1`, ...) remain live across subsequent mutating operations (`insert`, `remove`, `update`, `clear`, `reserve`, `release_excess_capacity`, `insert_all`, `remove_all`, `churn`, etc.) on derived bindings, including no-op early-return paths (`Dict.remove` / `Set.remove` of a missing key, `Dict.update` returning `Err(Missing)` on a missing key, `Set.insert` of an existing element, `Dict.insert_all` with an empty dict, `Dict.clear` on an empty or shared dict).

Every watched earlier snapshot must retain its exact pre-mutation entries, buckets, length, probes, and nested refcounted key/value payloads without silent corruption, use-after-free, or double-free.

- `design.md` "RcEffect", "Uniqueness Inference", and "Dynamic Values In LIR".
- `src/base/LowLevel.zig`, `src/lir/arc_solve.zig`, `src/builtins/list.zig`, `src/builtins/str.zig`.
- Motivated by aliasing, `result_unique`, and nested RC bugs such as roc-lang/roc#13587, #13532, #13377, #13087, #13020.

## STATIC-SEED: compile-time seed-0 constants and runtime reseeding

Top-level constant `Dict` and `Set` values (evaluated at compile time with seed 0 in immortal static memory, including constants larger than the 6-entry initial bucket threshold) must remain completely unmodified when branched into runtime insertions, updates, removals, clears, reserves, and rehashes, and derived runtime dicts/sets must reseed cleanly without losing or corrupting entries.

- `src/build/roc/Builtin.roc`: `Dict` internal seed-domain representation invariant (`shifts` high bit, `dict_prepare_for_insert`, `dict_seed_for_shifts`).

## BUCKET-ENTRY-COHERENCE: Robin Hood buckets match dense entries under churn and collisions

After arbitrary sequences of growth/rehash, swap-remove, backward-shift deletion, and overlapping reinsertions — including intentionally colliding custom keys (`CollKey`, where `to_hash` hashes `id % 3` to force long probe chains) — every watched `Dict` and `Set` must satisfy:

- `Dict.to_list(w)` / `Set.to_list(w)` matches the exact expected entries with no missing or duplicated keys.
- `Dict.contains(w, k)` and `Dict.get(w, k)` (or `Set.contains(w, k)`) match the exact reference on present, recently-removed, and never-inserted keys.
- Bidirectional round-trip equality holds: `Dict.is_eq(w, Dict.from_list(Dict.to_list(w)))` and `Dict.is_eq(Dict.from_list(Dict.to_list(w)), w)` (and the `Set` equivalent).

- `src/build/roc/Builtin.roc`: `dict_place_and_shift_up`, `dict_remove_bucket_from_probe`, `dict_scan_for_entry_index`, `dict_remove_bucket_data`.

## CAP-CONTRACT: capacity bounds and `clear` preservation

- `Dict.with_capacity(n)` / `Set.with_capacity(n)` yields `capacity >= n`.
- `Dict.reserve(x, extra)` / `Set.reserve(x, extra)` yields `capacity >= len(x) + extra`.
- `Dict.clear(x)` / `Set.clear(x)` yields an empty container with `capacity(clear(x)) == capacity(x)`.
- `Dict.release_excess_capacity(x)` / `Set.release_excess_capacity(x)` and every watched snapshot satisfy `capacity >= len`.

- `src/build/roc/Builtin.roc`: `with_capacity`, `capacity`, `reserve`, `release_excess_capacity`, `clear`.

## KEY-TYPE-ABI: polymorphic, derived, structural, and nested refcounted key/value types

`Dict` and `Set` must behave identically across scalar (`U64`), heap/SSO string (`Str`), refcounted list (`List(U64)`), derived nominal (`DerKey` with `is_eq : _` and `to_hash : _`), custom colliding nominal (`CollKey`), structural tuple (`(U64, Str)`), and structural record (`{ id : U64, tag : Str }`) key/value types under both specialized (`--specialize=yes`) and boxy dynamic (`--specialize=no`) compilation.

- `design.md` "Dynamic Values In LIR" and "Specialization".

## BACKEND-AGREE and NOPANIC

Every configuration (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`) must agree with `ref_eval.py` and with every other configuration, with zero compiler panics, zero invariant failures, and zero runtime crashes/UB.

- `design.md` "Every Rejection Is Explicit Recovery".
