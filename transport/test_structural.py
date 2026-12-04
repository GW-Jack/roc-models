"""Unit tests and live legacy-vs-structural parity tests for `transport/structural.py`.

Usage:
    python3 transport/test_structural.py              # pure unit tests
    ROC=/path/to/roc python3 transport/test_structural.py --live-parity
"""

from __future__ import annotations

import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
MODELS_ROOT = os.path.abspath(os.path.join(HERE, ".."))
sys.path.insert(0, HERE)
import hooks  # noqa: E402
import structural  # noqa: E402


SAMPLE_STREAM = """
(roc-schema 1
  (hash "deadbeef")
    (type "demo.Tag" (enum "alpha" "beta"))
    (type "demo.Payload" (union (case "empty" void) (case "num" i64)))
    (type "demo.Root" (struct
      (field "tag" (ref "demo.Tag"))
      (field "name" str)
      (field "raw" bytes)
      (field "opt" (opt u32))
      (field "val" (ref "demo.Payload"))
      (field "fp" f64)
      (field "xs" (list bool))
    ))
    (root (ref "demo.Root"))
)
(roc-obs 1
  (point "demo.first")
  (meta (run 1) (stage 1))
  (schema "deadbeef")
  (data ((tag alpha) (name "hi\\n\\x00") (raw #x"0a0b") (opt (some 42)) (val (num -7)) (fp 0x3ff0000000000000) (xs (true false))))
)
(roc-obs 1
  (point "demo.second")
  (meta (run 1) (stage 2))
  (schema "deadbeef")
  (data ((tag beta) (name "") (raw #x"") (opt none) (val (empty)) (fp 0x0000000000000000) (xs ())))
)
"""


class StructuralDecoderTests(unittest.TestCase):
    def test_stream_decode_and_validate(self) -> None:
        stream = structural.parse_stream(SAMPLE_STREAM)
        self.assertEqual(len(stream.schemas), 1)
        self.assertEqual(stream.points(), ["demo.first", "demo.second"])

        r0, r1 = stream.records
        self.assertEqual((r0.point, r0.run, r0.stage), ("demo.first", 1, 1))
        self.assertEqual(r0.data["tag"], "alpha")
        self.assertEqual(r0.data["name"], "hi\n\x00")
        self.assertEqual(r0.data["raw"], b"\x0a\x0b")
        self.assertEqual(r0.data["opt"], 42)
        self.assertEqual(r0.data["val"], structural.Tagged("num", -7))
        self.assertEqual(r0.data["fp"].to_float(), 1.0)
        self.assertEqual(r0.data["xs"], [True, False])

        self.assertEqual((r1.point, r1.run, r1.stage), ("demo.second", 1, 2))
        self.assertIsNone(r1.data["opt"])
        self.assertEqual(r1.data["val"], structural.Tagged("empty", None))
        self.assertEqual(r1.data["xs"], [])

    def test_rejects_schema_mismatch(self) -> None:
        bad = SAMPLE_STREAM.replace("(tag alpha)", "(tag gamma)")
        with self.assertRaises(TypeError):
            structural.parse_stream(bad)

    def test_standalone_frame(self) -> None:
        frame = """
        (roc-observe 1
          (point "standalone.test")
          (schema-hash "0123")
          (schema
            (type "S" (struct (field "a" u32)))
            (root (ref "S"))
          )
          (data ((a 9)))
        )
        """
        stream = structural.parse_stream(frame)
        self.assertEqual(len(stream.records), 1)
        self.assertEqual(stream.records[0].data, {"a": 9})


def run_live_parity(roc_bin: str) -> None:
    lifted_dir = os.path.join(MODELS_ROOT, "models", "lifted-semantics")
    sys.path.insert(0, lifted_dir)
    import check  # noqa: E402
    import gen  # noqa: E402
    import lsets  # noqa: E402

    with tempfile.TemporaryDirectory(prefix="roc-structural-parity-") as tmp:
        sources = [os.path.join(lifted_dir, "tests", "closures.roc")]
        for seed in (1, 2, 3):
            p = os.path.join(tmp, f"fuzz_{seed}.roc")
            with open(p, "w", encoding="utf-8") as f:
                f.write(gen.program(seed))
            sources.append(p)

        for idx, src in enumerate(sources):
            leg_dir = os.path.join(tmp, f"leg_{idx}")
            str_dir = os.path.join(tmp, f"str_{idx}")
            st_leg, _ = hooks.observe_lifted_ir(roc_bin, src, leg_dir, transport="legacy")
            st_str, _ = hooks.observe_lifted_ir(roc_bin, src, str_dir, transport="structural")
            assert st_leg == st_str, f"{src}: status mismatch legacy={st_leg} structural={st_str}"

            a_leg, b_leg = check.check_dir(leg_dir), lsets.check_dir(leg_dir)
            a_str, b_str = check.check_dir(str_dir), lsets.check_dir(str_dir)

            leg_sig = (
                a_leg.programs,
                a_leg.roots,
                a_leg.runs,
                a_leg.compared,
                a_leg.test_dbg,
                a_leg.test_failed,
                a_leg.findings,
                b_leg.programs,
                b_leg.runs,
                b_leg.calls_checked,
                b_leg.erased,
                b_leg.unlowered,
                b_leg.findings,
            )
            str_sig = (
                a_str.programs,
                a_str.roots,
                a_str.runs,
                a_str.compared,
                a_str.test_dbg,
                a_str.test_failed,
                a_str.findings,
                b_str.programs,
                b_str.runs,
                b_str.calls_checked,
                b_str.erased,
                b_str.unlowered,
                b_str.findings,
            )
            assert leg_sig == str_sig, f"{src}: verdict mismatch\n  legacy:     {leg_sig}\n  structural: {str_sig}"
            assert a_str.programs > 0 and b_str.programs > 0, f"{src}: expected non-empty observations"
            print(
                f"PARITY OK {os.path.basename(src)}: status={st_str} "
                f"compared={a_str.compared} calls_checked={b_str.calls_checked} "
                f"erased={b_str.erased} findings={len(a_str.findings) + len(b_str.findings)}"
            )


def main(argv: list[str]) -> int:
    live = "--live-parity" in argv
    unit_argv = [argv[0], *[a for a in argv[1:] if a != "--live-parity"]]
    res = unittest.main(argv=unit_argv, exit=False)
    if not res.result.wasSuccessful():
        return 1
    if live:
        roc_bin = os.environ.get("ROC")
        if not roc_bin:
            print("error: set ROC=/path/to/roc for --live-parity", file=sys.stderr)
            return 2
        run_live_parity(roc_bin)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
