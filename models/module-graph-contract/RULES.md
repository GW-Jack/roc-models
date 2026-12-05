# Rules

Each rule is a black-box judgment checked by `module-graph-contract` on every generated multi-module diamond DAG (`Base.roc`, `Left.roc`, `Right.roc`, `Mid.roc`, optional `Leaf.roc`, `app.roc`) and every fixture in `tests/`. Paths are relative to the `roc` repository root; `design.md` sections are named rather than numbered.

Clean semantics (`M1`) are verified with `roc check --no-cache` and all five execution configurations:
`run-interp` (`--opt=interpreter --specialize=no`), `dev` (`--opt=dev --specialize=no`), `dev-spec` (`--opt=dev --specialize=yes`), `speed` (`--opt=speed --specialize=yes`), and `speed-boxy` (`--opt=speed --specialize=no`).
Incremental cache parity (`M2`) is verified across `roc check`, `dev`, and `speed` (configurable via `--m2-configs`).
Encapsulation (`M3`) is verified with `roc check --no-cache`.

## M1-DIAMOND-SHADOW: multi-module diamond DAG & shadowed symbol disambiguation

In a 5-to-6-module diamond DAG (`Base` -> `{Left, Right}` -> `Mid` -> optional `Leaf` -> `app`, with direct transitive edges across levels), identically-named helpers exported by sibling modules `Left` and `Right` (`step`, `combine`, `tag_val`, `mk_adjuster`, `upd_row`, `score_pair`, `branch_num`, `branch_secret_score`) must resolve strictly to their qualifying module across direct calls, closure factories, generic `where`-constrained callers, and downstream CTFE constants, matching `ref_eval.py` byte-for-byte across all five configurations.

- `design.md`: "Module Completion Boundary", "Checked Modules", "Static Dispatch At The Checked Boundary".
- Compiler code: `src/canonicalize/Can.zig`, `src/check/copy_import.zig`, `src/check/Check.zig`, `src/compile/compile_package.zig`.

## M1-XMOD-GENERICS-CTFE: cross-module generics, `where` clauses, closures, derived methods, row polymorphism, and CTFE

Cross-module generic nominals (`Base.Wrap(a)`, `Base.Vault(a)`), chained type re-export aliases (`Left.ReSecret : Base.Secret`, `Mid.MidSecret : Left.ReSecret`), `where`-constrained polymorphic helpers (`Base.eval_score`, `Base.sum_scores`, `Base.map_score`, `Base.same_eq`, `Left.score_pair`, `Right.score_pair`, `Mid.fold_diamond`, `Leaf.leaf_combine`), compiler-derived `is_eq : _` and `map : _`, defaulted nominal fields (`Base.Meter`, `Left.LRec`, `Right.RBox`), cross-module closure factories passed to `Base.apply_twice`, open-record row-polymorphic updates (`Left.upd_row` -> `Right.upd_row` -> `Mid.diamond_row` -> `Leaf.leaf_row`) preserving pre/mid/post fields of mixed alignment and refcounted types, and multi-hop top-level CTFE constants (`Base` -> `{Left, Right}` -> `Mid` -> `Leaf` -> `app`) — including upstream generics instantiated at downstream `app`-local nominal `AppItem` — must agree with `ref_eval.py` and across all five configurations (`run-interp`, `dev`, `dev-spec`, `speed`, `speed-boxy`) with zero panics or type errors.

- `design.md`: "Checked Modules", "Static Dispatch At The Checked Boundary", "Dynamic Values In LIR", "Specialization", "Compile-Time Evaluation (CTFE)".
- Compiler code: `src/check/static_dispatch_registry.zig`, `src/check/dispatch_evidence.zig`, `src/postcheck/monotype/`, `src/postcheck/boxy/`, `src/lir/`.

## M2-WARM-CACHE-PARITY: incremental rebuild parity across semantic, CTFE, and opaque layout edits

Given a workspace and isolated warm cache (`ROC_CACHE_DIR` + `XDG_CACHE_HOME`) populated by building `before`, applying a 1-to-2-module semantic mutation (`Base.roc`, `Left.roc`, `Right.roc`, `Mid.roc`, `Leaf.roc`, or `app.roc`) — including:
- changing private fields of an opaque record (`Base.Secret`, `Base.Vault`, `Left.LBox`, `Right.RSeal`, `Mid.VaultPair`, `Leaf.SealLeaf`) while leaving every downstream module's source untouched,
- adding or removing private tag variants of an opaque tag union (`Base.Token`),
- modifying a defaulted field value (`Base.Meter`),
- changing an upstream CTFE constant (`Base.base_num`, `Base.base_str`, `Mid.mid_num`, `Leaf.leaf_num`),
- or changing a shadowed branch helper (`Left.step`/`Left.combine`, `Right.step`/`Right.tag_val`) —

and overwriting only the modified `.roc` file(s) while preserving untouched files' mtimes must produce the **exact same** `roc check` status and runtime stdout under the warm cache as under a clean `--no-cache` build (and must equal `ref_eval.expected_lines(mutated_prog)`) across both `dev` and `speed`.

- `design.md`: "Checked Modules", "LirImage", "Caching / Incremental Compilation".
- Compiler code: `src/cache/`, `src/compile/compile_build.zig`, `src/compile/compile_package.zig`.

## M3-OPAQUE-ENCAPSULATION: rejection of direct access to opaque `::` internals

Every unauthorized access to an opaque `::` type's representation from outside its defining module — direct field access (`s.v`, `v.salt`, `b.bias`, `vp.lv`, `sl.extra`), direct record construction (`Base.Secret.{ ... }`, `Right.RSeal.{ ... }`), record destructuring (`{ v, .. } = s`), direct opaque tag construction (`Base.Token.Hidden(...)`), direct pattern matching on an opaque tag (`match t { Hidden(...) => ... }`), and direct field access or construction through a cross-module re-export alias (`Left.ReSecret`, `Mid.MidSecret`) — must be rejected by `roc check --no-cache` with a type/encapsulation error and must **never** be silently accepted or cause a compiler panic or crash.

- `design.md`: "Every Rejection Is Explicit Recovery", "Nominal and Opaque Types".
- Compiler code: `src/canonicalize/Can.zig`, `src/check/Check.zig`, `src/check/copy_import.zig`.
