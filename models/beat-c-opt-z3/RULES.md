# Rules — `beat-c-opt-z3`

This model checks four Beat-C LIR optimization suites with non-vacuous Z3 proofs (each theorem is paired with explicit `sat` mutation / `breaks` counterexample checks so vacuous or contradictory premises cannot pass):

## 1. Scoped Arena & Escape Analysis (`verify_arena.py`)

- **Part 1 (`scoped_arena.zig` address arithmetic, 32-bit Wasm32 & 64-bit native `usize`)**: bump-pointer alignment, overflow-checked capacity bounds, reset/rewind safety, and non-overlap invariants.
- **Part 2 (`escape_arena.zig` symbolic operational semantics)**: escape propagation, `ptr_store`, `frame_call`, bidirectional `heap_tainted` storage-class isolation, loop backedge + exit liveness, and caller-arena callee purity.
- **Mutation self-checks (`expect_mutant_caught`)**: weakening each guard (`C1`, `C2`, `C3`, `C5`, `C6`, `C7`, `C8`) must produce a concrete Z3 `sat` counterexample.

## 2. Runtime Storage Rules (`verify_storage_rules.py`)

Models a runtime storage machine with `HEAP`, `FRAME`, `ARENA`, and `ROOT` objects in nested regions, checking three classes of obligations:

- **`holds`**: first verifies premises are satisfiable (`sat`), then proves the target safety property (`unsat` of negation).
- **`breaks`**: removes or weakens one storage rule (`S1` holder lifetime, `S2` innermost allocation, etc.) and confirms Z3 finds a reachable bad state (`sat`).
- **`witness`**: confirms the rules still admit the intended stack-promotion and scoped-arena optimizations.

## 3. Counted-Loop Auto-Vectorization (`verify_vectorize.py`)

Lemma suite for `src/lir/loop_vectorize.zig` (tagged `today` vs `future`, reporting both full solver proofs and `z3.simplify`-only closures):

- **`V1`**: trip count, entry guard, `vec_end = end - ((end - start) & (W - 1))`, and byte offsets (paired with guard mutations `M1`, `M11`, `M12`).
- **`V2` / `N1`**: 128-bit elementwise map batching and arbitrary-trip inductive loop invariant (base case, vector step, scalar epilogue).
- **`V3` / `N3`**: associative/commutative integer reductions (`add_wrap`, `xor`, `or`, `and`) across emitted lane-parallel accumulation order.
- **`V4` / `V5`**: future checked-overflow and floating-point map lemmas.

## 4. 2–3 Level Perfect-Nest Loop Interchange (`verify_interchange.py`)

Proves bit-exact equivalence over Z3 Array memory and IEEE-754 `Float32`/`Float64` (`RNE`):

- **`I0`**: `O(1)` zero-trip guard equivalence over arbitrary unsigned 64-bit bounds.
- **`I1`**: 2D row-major and column-major affine address injectivity.
- **`I2`**: distinct-cell 2D elementwise map & matrix transpose equivalence (`u8`/`u32`/`u64` and IEEE-754 `f32`/`f64`).
- **`I3`**: per-outer-slice accumulation equivalence (`C[base + o] += A[r + i] * B[i*S + o]`) for integers and strict IEEE-754 `Float32`/`Float64` (exact rounding order preserved, zero reassociation).
- **`I4`**: 2D associative+commutative integer reductions (`add_wrap`, `bit_xor`, `bit_or`, `bit_and` across `8`/`16`/`32`/`64`-bit widths).
- **Mandatory `sat` mutation self-checks (`M1`–`M9`)**: triangular bounds, non-injective stride, loop-carried dependence, IEEE-754 scalar reduction reassociation, non-associative subtraction, signed checked `i8` overflow reordering, aliased transpose, constant target, and signed `add nsw` poison UB.
