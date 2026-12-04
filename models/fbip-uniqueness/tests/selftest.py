"""Offline unit tests for `fbip-uniqueness` (`analyze.py` + `gen.py`).

Synthesizes minimal, schema-valid `lir.final` S-expression streams (parsed and
validated through `../../transport/structural.py`) for every `U-*` rule, proving
both zero false positives on clean/intentionally-shared IR and exact detection
of every FBIP / uniqueness violation.
"""

from __future__ import annotations

import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MODEL_DIR = os.path.dirname(HERE)
sys.path.insert(0, MODEL_DIR)
sys.path.insert(0, os.path.abspath(os.path.join(MODEL_DIR, "..", "..", "transport")))

import analyze  # noqa: E402
import gen  # noqa: E402
import structural  # noqa: E402


# Minimal schema matching the exact subset of `lir.final` fields `analyze.py` reads.
SYNTH_SCHEMA = r'''
(roc-schema 1
  (hash "synth-fbip-v1")
  (type "LayoutField" (struct (field "index" u32) (field "layout" u32)))
  (type "TagUnionDetail" (struct (field "discriminant_size" u8) (field "variants" (list u32))))
  (type "LayoutDetail" (union
    (case "str" void)
    (case "int" (enum "u64" "u32" "u8"))
    (case "list" u32)
    (case "struct_" (list (ref "LayoutField")))
    (case "tag_union" (ref "TagUnionDetail"))
    (case "zst" void)))
  (type "LayoutEntry" (struct
    (field "id" u32)
    (field "tag" (enum "scalar" "list" "struct_" "tag_union" "zst" "dynamic"))
    (field "contains_refcounted" bool)
    (field "detail" (ref "LayoutDetail"))))
  (type "Local" (struct (field "layout_idx" u32)))
  (type "LocalEntry" (struct (field "id" u32) (field "local" (ref "Local"))))
  (type "RefOp" (struct
    (field "kind" (enum "local" "discriminant" "field" "tag_payload" "tag_payload_struct" "list_reinterpret" "nominal"))
    (field "source" u32)
    (field "index" u32)))
  (type "RefExtra" (struct (field "take_kind" (enum "none" "take"))))
  (type "RcEffect" (struct
    (field "may_allocate" bool)
    (field "may_runtime_uniqueness_check_args" u64)
    (field "consume_args" u64)
    (field "result_aliases_consumed_args" u64)
    (field "retain_args" u64)
    (field "result_borrows_args" u64)
    (field "result_shares_args" u64)
    (field "result_unique" bool)))
  (type "LowLevelExtra" (struct (field "unique_args" u64)))
  (type "LitVal" (union
    (case "i64_literal" (struct (field "value" i64)))
    (case "static_data" (struct (field "id" u32)))))
  (type "CFStmt" (union
    (case "assign_ref" (struct (field "target" u32) (field "op" (ref "RefOp")) (field "extra" (opt (ref "RefExtra"))) (field "next" u32)))
    (case "assign_literal" (struct (field "target" u32) (field "value" (ref "LitVal")) (field "next" u32)))
    (case "assign_list" (struct (field "target" u32) (field "elems" (list u32)) (field "next" u32)))
    (case "assign_struct" (struct (field "target" u32) (field "fields" (list u32)) (field "next" u32)))
    (case "assign_tag" (struct (field "target" u32) (field "variant_index" u32) (field "discriminant" u32) (field "payload" (opt u32)) (field "next" u32)))
    (case "assign_call" (struct (field "target" u32) (field "proc" u32) (field "args" (list u32)) (field "next" u32)))
    (case "assign_low_level" (struct
      (field "target" u32)
      (field "op" (enum "list_set" "list_reserve_for_append" "list_len" "list_with_capacity"))
      (field "rc_effect" (opt (ref "RcEffect")))
      (field "extra" (opt (ref "LowLevelExtra")))
      (field "args" (list u32))
      (field "next" u32)))
    (case "incref" (struct (field "value" u32) (field "count" (opt u32)) (field "next" u32)))
    (case "decref" (struct (field "value" u32) (field "next" u32)))
    (case "ret" (struct (field "value" u32)))))
  (type "StmtEntry" (struct (field "id" u32) (field "stmt" (ref "CFStmt"))))
  (type "ProcSpec" (struct
    (field "args" (list u32))
    (field "body" (opt u32))
    (field "ret_layout" u32)
    (field "rc_borrowed_params" u64)
    (field "rc_ret_borrowed" bool)
    (field "rc_ret_unique" bool)
    (field "rc_ret_unique_fields" u64)))
  (type "ProcSnapshot" (struct
    (field "id" u32)
    (field "debug_name" (opt str))
    (field "spec" (ref "ProcSpec"))
    (field "stmts" (list (ref "StmtEntry")))))
  (type "ProgramSnapshot" (struct
    (field "label" str)
    (field "procedures" (list (ref "ProcSnapshot")))
    (field "locals" (list (ref "LocalEntry")))
    (field "layouts" (list (ref "LayoutEntry")))
    (field "static_data" (list (struct (field "slot" u32))))
    (field "root_procs" (list u32))
    (field "exported_procs" (list u32))))
  (root (ref "ProgramSnapshot")))
'''

# Shared layouts:
#   0: u64 (scalar, non-rc)
#   1: List(U64) (list, rc)
#   2: { a: List(U64), b: U64 } (struct_, rc)
#   3: Try(struct_2, zst) (tag_union, rc)
#   4: zst (non-rc)
STD_LAYOUTS = """
  ((id 0) (tag scalar) (contains_refcounted false) (detail (int u64)))
  ((id 1) (tag list) (contains_refcounted true) (detail (list 0)))
  ((id 2) (tag struct_) (contains_refcounted true) (detail (struct_ (((index 0) (layout 1)) ((index 1) (layout 0))))))
  ((id 3) (tag tag_union) (contains_refcounted true) (detail (tag_union ((discriminant_size 1) (variants (4 2))))))
  ((id 4) (tag zst) (contains_refcounted false) (detail (zst)))
"""

RCE_LIST_SET = (
    "((may_allocate true) (may_runtime_uniqueness_check_args 1) "
    "(consume_args 1) (result_aliases_consumed_args 1) (retain_args 0) "
    "(result_borrows_args 0) (result_shares_args 0) (result_unique true))"
)
RCE_LIST_LEN = (
    "((may_allocate false) (may_runtime_uniqueness_check_args 0) "
    "(consume_args 0) (result_aliases_consumed_args 0) (retain_args 0) "
    "(result_borrows_args 0) (result_shares_args 0) (result_unique false))"
)


def make_obs(locals_sexpr: str, procs_sexpr: str, roots: str = "(0)") -> str:
    return (
        SYNTH_SCHEMA
        + f"""
(roc-obs 1
  (point "lir.final")
  (meta (run 1) (stage 0))
  (schema "synth-fbip-v1")
  (data (
    (label "final")
    (procedures ({procs_sexpr}))
    (locals ({locals_sexpr}))
    (layouts ({STD_LAYOUTS}))
    (static_data ())
    (root_procs {roots})
    (exported_procs ())
  )))
"""
    )


def run_obs(text: str, **kwargs):
    with tempfile.NamedTemporaryFile("w", suffix=".obs", delete=False, encoding="utf-8") as f:
        f.write(text)
        p = f.name
    try:
        # Must strictly validate through structural.py first!
        stream = structural.load_stream(p)
        assert len(stream.by_point("lir.final")) == 1
        return analyze.analyze_obs_file(p, **kwargs)
    finally:
        os.unlink(p)


def test_clean_dismantle_and_unique_stamp() -> None:
    """Positive fixture: dying struct dismantled via `take`, `list_set` stamped unique."""
    locs = "((id 0) (local ((layout_idx 2)))) ((id 1) (local ((layout_idx 1)))) ((id 2) (local ((layout_idx 0)))) ((id 3) (local ((layout_idx 1)))) ((id 4) (local ((layout_idx 2))))"
    stmts = f"""
      ((id 1) (stmt (assign_ref ((target 1) (op ((kind field) (source 0) (index 0))) (extra (some ((take_kind take)))) (next 2)))))
      ((id 2) (stmt (assign_ref ((target 2) (op ((kind field) (source 0) (index 1))) (extra none) (next 3)))))
      ((id 3) (stmt (assign_low_level ((target 3) (op list_set) (rc_effect (some {RCE_LIST_SET})) (extra (some ((unique_args 1)))) (args (1 2 2)) (next 4)))))
      ((id 4) (stmt (assign_struct ((target 4) (fields (3 2)) (next 5)))))
      ((id 5) (stmt (ret ((value 4)))))
    """
    proc = f"""((id 0) (debug_name (some "clean_step")) (spec ((args (0)) (body (some 1)) (ret_layout 2) (rc_borrowed_params 0) (rc_ret_borrowed false) (rc_ret_unique true) (rc_ret_unique_fields 1))) (stmts ({stmts})))"""
    findings, stats = run_obs(make_obs(locs, proc), opt="speed", linear=True, strict_speed_proofs=True)
    assert not findings, f"expected 0 findings, got {findings}"
    assert stats.mut_ops_unique_runtime == 1
    assert stats.mut_ops_unique_stamped == 1
    assert stats.takes_observed == 1


def test_legit_semantic_sharing_not_flagged() -> None:
    """Positive fixture: list incref'd because BOTH original and updated are returned."""
    locs = "((id 0) (local ((layout_idx 1)))) ((id 1) (local ((layout_idx 0)))) ((id 2) (local ((layout_idx 1)))) ((id 3) (local ((layout_idx 2))))"
    stmts = f"""
      ((id 1) (stmt (assign_literal ((target 1) (value (i64_literal ((value 0)))) (next 2)))))
      ((id 2) (stmt (incref ((value 0) (count (some 1)) (next 3)))))
      ((id 3) (stmt (assign_low_level ((target 2) (op list_set) (rc_effect (some {RCE_LIST_SET})) (extra none) (args (0 1 1)) (next 4)))))
      ((id 4) (stmt (assign_low_level ((target 1) (op list_len) (rc_effect (some {RCE_LIST_LEN})) (extra none) (args (0)) (next 5)))))
      ((id 5) (stmt (decref ((value 0) (next 6)))))
      ((id 6) (stmt (assign_struct ((target 3) (fields (2 1)) (next 7)))))
      ((id 7) (stmt (ret ((value 3)))))
    """
    proc = f"""((id 0) (debug_name (some "share_legit")) (spec ((args (0)) (body (some 1)) (ret_layout 2) (rc_borrowed_params 0) (rc_ret_borrowed false) (rc_ret_unique false) (rc_ret_unique_fields 0))) (stmts ({stmts})))"""
    findings, stats = run_obs(make_obs(locs, proc), opt="dev", linear=False)
    assert not findings, f"expected 0 findings for legitimate sharing, got {findings}"
    assert stats.mut_ops_shared_semantic == 1
    assert stats.mut_ops_shared_spurious == 0


def test_negative_no_dismantle_and_shared_mut() -> None:
    """Negative fixture: dying struct projected with take=none + incref before list_set, decref after."""
    locs = "((id 0) (local ((layout_idx 2)))) ((id 1) (local ((layout_idx 1)))) ((id 2) (local ((layout_idx 0)))) ((id 3) (local ((layout_idx 1)))) ((id 4) (local ((layout_idx 2))))"
    stmts = f"""
      ((id 1) (stmt (assign_ref ((target 1) (op ((kind field) (source 0) (index 0))) (extra none) (next 2)))))
      ((id 2) (stmt (incref ((value 1) (count (some 1)) (next 3)))))
      ((id 3) (stmt (assign_ref ((target 2) (op ((kind field) (source 0) (index 1))) (extra none) (next 4)))))
      ((id 4) (stmt (assign_low_level ((target 3) (op list_set) (rc_effect (some {RCE_LIST_SET})) (extra none) (args (1 2 2)) (next 5)))))
      ((id 5) (stmt (decref ((value 0) (next 6)))))
      ((id 6) (stmt (assign_struct ((target 4) (fields (3 2)) (next 7)))))
      ((id 7) (stmt (ret ((value 4)))))
    """
    proc = f"""((id 0) (debug_name (some "bad_step")) (spec ((args (0)) (body (some 1)) (ret_layout 2) (rc_borrowed_params 0) (rc_ret_borrowed false) (rc_ret_unique false) (rc_ret_unique_fields 0))) (stmts ({stmts})))"""
    findings, _ = run_obs(make_obs(locs, proc), opt="dev")
    rules = {f.rule for f in findings}
    assert "U-NO-DISMANTLE" in rules, f"expected U-NO-DISMANTLE, got {findings}"
    assert "U-SHARED-MUT" in rules, f"expected U-SHARED-MUT, got {findings}"


def test_negative_redundant_rc_unpack() -> None:
    """Negative fixture: dying Ok(record) tag union unpacked with take=none + incref + decref."""
    locs = "((id 0) (local ((layout_idx 3)))) ((id 1) (local ((layout_idx 2)))) ((id 2) (local ((layout_idx 1)))) ((id 3) (local ((layout_idx 0)))) ((id 4) (local ((layout_idx 1))))"
    stmts = f"""
      ((id 1) (stmt (assign_ref ((target 1) (op ((kind tag_payload_struct) (source 0) (index 0))) (extra none) (next 2)))))
      ((id 2) (stmt (assign_ref ((target 2) (op ((kind field) (source 1) (index 0))) (extra none) (next 3)))))
      ((id 3) (stmt (incref ((value 2) (count (some 1)) (next 4)))))
      ((id 4) (stmt (decref ((value 0) (next 5)))))
      ((id 5) (stmt (assign_literal ((target 3) (value (i64_literal ((value 0)))) (next 6)))))
      ((id 6) (stmt (assign_low_level ((target 4) (op list_set) (rc_effect (some {RCE_LIST_SET})) (extra none) (args (2 3 3)) (next 7)))))
      ((id 7) (stmt (ret ((value 4)))))
    """
    proc = f"""((id 0) (debug_name (some "bad_unpack")) (spec ((args (0)) (body (some 1)) (ret_layout 1) (rc_borrowed_params 0) (rc_ret_borrowed false) (rc_ret_unique false) (rc_ret_unique_fields 0))) (stmts ({stmts})))"""
    findings, _ = run_obs(make_obs(locs, proc), opt="dev")
    rules = {f.rule for f in findings}
    assert "U-REDUNDANT-RC-UNPACK" in rules, f"expected U-REDUNDANT-RC-UNPACK, got {findings}"


def test_negative_borrow_blocks_mut() -> None:
    """Negative fixture: caller passes dying list to borrowed param that increfs+mutates it."""
    locs = (
        "((id 0) (local ((layout_idx 1)))) ((id 1) (local ((layout_idx 1)))) "
        "((id 2) (local ((layout_idx 1)))) ((id 3) (local ((layout_idx 0)))) ((id 4) (local ((layout_idx 1))))"
    )
    caller_stmts = """
      ((id 1) (stmt (assign_list ((target 0) (elems ()) (next 2)))))
      ((id 2) (stmt (assign_call ((target 1) (proc 1) (args (0)) (next 3)))))
      ((id 3) (stmt (decref ((value 0) (next 4)))))
      ((id 4) (stmt (ret ((value 1)))))
    """
    callee_stmts = f"""
      ((id 10) (stmt (incref ((value 2) (count (some 1)) (next 11)))))
      ((id 11) (stmt (assign_literal ((target 3) (value (i64_literal ((value 0)))) (next 12)))))
      ((id 12) (stmt (assign_low_level ((target 4) (op list_set) (rc_effect (some {RCE_LIST_SET})) (extra none) (args (2 3 3)) (next 13)))))
      ((id 13) (stmt (ret ((value 4)))))
    """
    procs = f"""
      ((id 0) (debug_name (some "caller")) (spec ((args ()) (body (some 1)) (ret_layout 1) (rc_borrowed_params 0) (rc_ret_borrowed false) (rc_ret_unique false) (rc_ret_unique_fields 0))) (stmts ({caller_stmts})))
      ((id 1) (debug_name (some "borrowed_mutator")) (spec ((args (2)) (body (some 10)) (ret_layout 1) (rc_borrowed_params 1) (rc_ret_borrowed false) (rc_ret_unique false) (rc_ret_unique_fields 0))) (stmts ({callee_stmts})))
    """
    findings, _ = run_obs(make_obs(locs, procs), opt="dev")
    rules = {f.rule for f in findings}
    assert "U-BORROW-BLOCKS-MUT" in rules, f"expected U-BORROW-BLOCKS-MUT, got {findings}"
    assert "U-SHARED-MUT" in rules, f"expected U-SHARED-MUT, got {findings}"


def test_negative_unsound_unique_stamp_shared_and_static() -> None:
    """Negative fixture: unique_args stamped on count=2 list and on static_data list."""
    locs = "((id 0) (local ((layout_idx 1)))) ((id 1) (local ((layout_idx 0)))) ((id 2) (local ((layout_idx 1)))) ((id 3) (local ((layout_idx 1)))) ((id 4) (local ((layout_idx 1))))"
    stmts = f"""
      ((id 1) (stmt (assign_literal ((target 1) (value (i64_literal ((value 0)))) (next 2)))))
      ((id 2) (stmt (incref ((value 0) (count (some 1)) (next 3)))))
      ((id 3) (stmt (assign_low_level ((target 2) (op list_set) (rc_effect (some {RCE_LIST_SET})) (extra (some ((unique_args 1)))) (args (0 1 1)) (next 4)))))
      ((id 4) (stmt (assign_literal ((target 3) (value (static_data ((id 0)))) (next 5)))))
      ((id 5) (stmt (assign_low_level ((target 4) (op list_set) (rc_effect (some {RCE_LIST_SET})) (extra (some ((unique_args 1)))) (args (3 1 1)) (next 6)))))
      ((id 6) (stmt (decref ((value 0) (next 7)))))
      ((id 7) (stmt (decref ((value 2) (next 8)))))
      ((id 8) (stmt (ret ((value 4)))))
    """
    proc = f"""((id 0) (debug_name (some "unsound_stamp")) (spec ((args (0)) (body (some 1)) (ret_layout 1) (rc_borrowed_params 0) (rc_ret_borrowed false) (rc_ret_unique false) (rc_ret_unique_fields 0))) (stmts ({stmts})))"""
    findings, _ = run_obs(make_obs(locs, proc), opt="speed")
    stamps = [f for f in findings if f.rule == "U-UNSOUND-UNIQUE-STAMP"]
    assert len(stamps) >= 2, f"expected >=2 U-UNSOUND-UNIQUE-STAMP findings, got {findings}"


def test_negative_spurious_incref_and_unproven_speed() -> None:
    """Negative fixtures: non-escaping incref/decref pair and unproven speed op."""
    locs = "((id 0) (local ((layout_idx 1)))) ((id 1) (local ((layout_idx 0)))) ((id 2) (local ((layout_idx 1))))"
    stmts = f"""
      ((id 1) (stmt (incref ((value 0) (count (some 1)) (next 2)))))
      ((id 2) (stmt (assign_low_level ((target 1) (op list_len) (rc_effect (some {RCE_LIST_LEN})) (extra none) (args (0)) (next 3)))))
      ((id 3) (stmt (decref ((value 0) (next 4)))))
      ((id 4) (stmt (assign_low_level ((target 2) (op list_set) (rc_effect (some {RCE_LIST_SET})) (extra none) (args (0 1 1)) (next 5)))))
      ((id 5) (stmt (ret ((value 2)))))
    """
    proc = f"""((id 0) (debug_name (some "spurious_rc")) (spec ((args (0)) (body (some 1)) (ret_layout 1) (rc_borrowed_params 0) (rc_ret_borrowed false) (rc_ret_unique false) (rc_ret_unique_fields 0))) (stmts ({stmts})))"""
    findings, _ = run_obs(make_obs(locs, proc), opt="speed", strict_rc=True)
    rules = {f.rule for f in findings}
    assert "U-SPURIOUS-INCREF" in rules, f"expected U-SPURIOUS-INCREF, got {findings}"

    # Fresh born-unique list with unique_args=0 at --opt=speed
    stmts2 = f"""
      ((id 1) (stmt (assign_list ((target 0) (elems ()) (next 2)))))
      ((id 2) (stmt (assign_literal ((target 1) (value (i64_literal ((value 0)))) (next 3)))))
      ((id 3) (stmt (assign_low_level ((target 2) (op list_set) (rc_effect (some {RCE_LIST_SET})) (extra none) (args (0 1 1)) (next 4)))))
      ((id 4) (stmt (ret ((value 2)))))
    """
    proc2 = f"""((id 0) (debug_name (some "unproven_speed")) (spec ((args ()) (body (some 1)) (ret_layout 1) (rc_borrowed_params 0) (rc_ret_borrowed false) (rc_ret_unique false) (rc_ret_unique_fields 0))) (stmts ({stmts2})))"""
    findings2, stats2 = run_obs(make_obs(locs, proc2), opt="speed", strict_speed_proofs=True)
    rules2 = {f.rule for f in findings2}
    assert "U-UNPROVEN-UNIQUE-SPEED" in rules2, f"expected U-UNPROVEN-UNIQUE-SPEED, got {findings2}"
    assert stats2.unproven_speed_ops == 1


def test_generator_compositional_determinism() -> None:
    """Verify `gen.py` deterministically builds diverse typed Roc + Python reference oracles."""
    seen_schemas = set()
    for seed in range(1, 8):
        g1 = gen.Gen(seed=seed, depth=3, cross_module=True)
        h1, m1, e1 = g1.build_program(n_iters=5)
        g2 = gen.Gen(seed=seed, depth=3, cross_module=True)
        h2, m2, e2 = g2.build_program(n_iters=5)
        assert h1 == h2 and m1 == m2 and e1 == e2, f"non-deterministic generation for seed {seed}"
        assert h1 is not None and f"Helper_s{seed}" in h1
        assert f"expect run(5) == {e1}" in m1
        seen_schemas.add(g1.schema)
    assert len(seen_schemas) >= 2, "expected compositional variation across seeds"


def main() -> int:
    tests = [
        test_clean_dismantle_and_unique_stamp,
        test_legit_semantic_sharing_not_flagged,
        test_negative_no_dismantle_and_shared_mut,
        test_negative_redundant_rc_unpack,
        test_negative_borrow_blocks_mut,
        test_negative_unsound_unique_stamp_shared_and_static,
        test_negative_spurious_incref_and_unproven_speed,
        test_generator_compositional_determinism,
    ]
    for fn in tests:
        fn()
        print(f"ok   {fn.__name__}")
    print(f"offline selftest: {len(tests)}/{len(tests)} passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
