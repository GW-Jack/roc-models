# `beat-c-opt-z3` model

Non-vacuous Z3 formal verification suites for four Beat-C LIR optimization passes:

1. **Scoped static arena & stack promotion** (`verify_arena.py`): 32-bit (Wasm32) and 64-bit (native) `scoped_arena.zig` bitvector arithmetic + `escape_arena.zig` symbolic escape/lifetime/taint equations.
2. **Runtime storage rules** (`verify_storage_rules.py`): region-nested `HEAP`/`FRAME`/`ARENA`/`ROOT` runtime storage machine with `holds` (satisfiable premises + `unsat` proof), `breaks` (weakened rule produces reachable bad state), and `witness` checks.
3. **Counted-loop auto-vectorization** (`verify_vectorize.py`): `loop_vectorize.zig` trip-count, alignment/offset, 128-bit elementwise map, arbitrary-trip inductive loop invariant, and lane-parallel reduction lemmas (tagged `today` vs `future`, with mutation checks).
4. **2–3 level perfect-nest loop interchange** (`verify_interchange.py`): 2D affine injectivity, elementwise/transpose equivalence, strict IEEE-754 `Float32`/`Float64` (`RNE`) per-outer-slice accumulation (zero reassociation), associative+commutative integer reductions, and 9 mandatory `sat` mutation self-checks (`M1`–`M9`).

## Requirements

- Python 3.10+
- `z3-solver` (`pip install z3-solver`; verified with Z3 5.1.0)
- No `roc` binary required.

## Quick start

```bash
./run.sh selftest
```

Run individual suites:

```bash
./run.sh arena
./run.sh storage
./run.sh vectorize
./run.sh interchange
```

## How it works

Every suite is designed to be non-vacuous: safety theorems (`unsat`) are paired with explicit negative mutation checks (`sat`) that drop or weaken one precondition at a time (e.g., removing an escape-analysis taint rule, relaxing a loop-interchange injectivity bound, or reassociating IEEE-754 float reductions) and assert that Z3 synthesizes a concrete counterexample.

## Layout

| Path | What it is |
|---|---|
| `run.sh` | Entry point (`selftest`, `arena`, `storage`, `vectorize`, `interchange`) |
| `verify_arena.py` | Z3 proofs + mutation checks for `scoped_arena.zig` & `escape_arena.zig` |
| `verify_storage_rules.py` | Runtime storage-machine `holds` / `breaks` / `witness` Z3 checks |
| `verify_vectorize.py` | Counted-loop auto-vectorization Z3 lemma & mutation suite |
| `verify_interchange.py` | 2–3 level perfect-nest loop interchange Z3 proofs & `M1`–`M9` mutation checks |
| `RULES.md` | Summary of verified rules and mutation classes |

## Limits

- These scripts verify the mathematical, bitvector, memory, and IEEE-754 lemmas behind the optimization passes rather than parsing the Zig implementation directly; correspondence with the compiler passes is validated by the passes' own fuzz/differential test suites.
