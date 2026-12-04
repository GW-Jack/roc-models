"""Unit tests and live legacy-vs-structural parity tests for `transport/structural.py`.

Usage:
    python3 transport/test_structural.py              # pure unit tests
    ROC=/path/to/roc python3 transport/test_structural.py --live-parity
"""

from __future__ import annotations

import os
import subprocess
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
    import check as lifted_check  # noqa: E402
    import gen as lifted_gen  # noqa: E402
    import lsets  # noqa: E402

    with tempfile.TemporaryDirectory(prefix="roc-structural-parity-") as tmp:
        # 1. lifted-semantics parity (lifted.after_lift, lifted.after_spec_constr, lambda_sets.solved)
        sources = [os.path.join(lifted_dir, "tests", "closures.roc")]
        for seed in (1, 2, 3):
            p = os.path.join(tmp, f"fuzz_{seed}.roc")
            with open(p, "w", encoding="utf-8") as f:
                f.write(lifted_gen.program(seed))
            sources.append(p)

        for idx, src in enumerate(sources):
            leg_dir = os.path.join(tmp, f"leg_{idx}")
            str_dir = os.path.join(tmp, f"str_{idx}")
            st_leg, _ = hooks.observe_lifted_ir(roc_bin, src, leg_dir, transport="legacy")
            st_str, _ = hooks.observe_lifted_ir(roc_bin, src, str_dir, transport="structural")
            assert st_leg == st_str, f"{src}: status mismatch legacy={st_leg} structural={st_str}"

            a_leg, b_leg = lifted_check.check_dir(leg_dir), lsets.check_dir(leg_dir)
            a_str, b_str = lifted_check.check_dir(str_dir), lsets.check_dir(str_dir)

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
                f"PARITY OK lifted-semantics/{os.path.basename(src)}: status={st_str} "
                f"compared={a_str.compared} calls_checked={b_str.calls_checked} "
                f"erased={b_str.erased} findings={len(a_str.findings) + len(b_str.findings)}"
            )

        # 2. lir-passes parity (lir.checkpoint, lir.pass)
        lp_dir = os.path.join(MODELS_ROOT, "models", "lir-passes")
        lp_sources = [os.path.join(lp_dir, "tests", "tce.roc")]
        gen1 = os.path.join(tmp, "lp_gen1.roc")
        subprocess.run([sys.executable, "-I", os.path.join(lp_dir, "gen.py"), "--seed", "1", "--groups", "1", gen1], check=True)
        lp_sources.append(gen1)

        for idx, src in enumerate(lp_sources):
            leg_dump = os.path.join(tmp, f"lp_leg_{idx}.dump")
            str_obs = os.path.join(tmp, f"lp_str_{idx}.obs")
            env_leg = dict(os.environ, ROC_LIR_PASS_DUMP=leg_dump)
            env_str = dict(os.environ, ROC_OBSERVE=f"lir.checkpoint,lir.pass@{str_obs}")
            cwd = os.path.dirname(os.path.abspath(src))
            p_leg = subprocess.run([roc_bin, "test", "--no-cache", "--opt=speed", src], env=env_leg, cwd=cwd, capture_output=True)
            p_str = subprocess.run([roc_bin, "test", "--no-cache", "--opt=speed", src], env=env_str, cwd=cwd, capture_output=True)
            assert p_leg.returncode in (0, 2) and p_str.returncode == p_leg.returncode, (
                f"lir-passes/{os.path.basename(src)}: roc exit leg={p_leg.returncode} str={p_str.returncode}"
            )

            # Strictly validate structural .obs schema
            stream = structural.load_stream(str_obs)
            assert len(stream.records) > 0

            chk = os.path.join(lp_dir, "check.py")
            r_leg = subprocess.run([sys.executable, "-I", chk, leg_dump, "--all-stages"], capture_output=True, text=True, check=True)
            r_str = subprocess.run([sys.executable, "-I", chk, str_obs, "--all-stages"], capture_output=True, text=True, check=True)
            assert r_leg.stdout == r_str.stdout, f"lir-passes/{os.path.basename(src)} mismatch:\n  legacy:     {r_leg.stdout!r}\n  structural: {r_str.stdout!r}"
            print(f"PARITY OK lir-passes/{os.path.basename(src)}: {r_str.stdout.strip().splitlines()[-1]}")

        # 3. arc parity (lir.final) when rocarc Lean binary is built
        arc_dir = os.path.join(MODELS_ROOT, "models", "arc")
        rocarc = os.path.join(arc_dir, "lean", ".lake", "build", "bin", "rocarc")
        if os.path.isfile(rocarc):
            smoke = os.path.join(arc_dir, "tests", "smoke.roc")
            leg_log = os.path.join(tmp, "arc_leg.log")
            str_obs = os.path.join(tmp, "arc_str.obs")
            cwd = os.path.dirname(smoke)
            p_leg = subprocess.run(
                [roc_bin, "test", "--no-cache", "--opt=speed", smoke],
                env=dict(os.environ, ROC_VERIFY_ARC="1", ROC_LIR_DUMP=""),
                cwd=cwd,
                capture_output=True,
                text=True,
                check=True,
            )
            with open(leg_log, "w", encoding="utf-8") as f:
                f.write(p_leg.stdout + p_leg.stderr)
            subprocess.run(
                [roc_bin, "test", "--no-cache", "--opt=speed", smoke],
                env=dict(os.environ, ROC_VERIFY_ARC="1", ROC_OBSERVE=f"lir.final@{str_obs}"),
                cwd=cwd,
                capture_output=True,
                text=True,
                check=True,
            )
            stream = structural.load_stream(str_obs)
            assert len(stream.records) > 0

            for subcmd in (
                ["oracle", "--verbose", "--steps", "40000", "--paths", "200", "--forks", "4"],
                ["equiv", "--steps", "40000", "--paths", "200", "--forks", "3"],
                ["certify", "--verbose"],
            ):
                o_leg = subprocess.run([rocarc, subcmd[0], leg_log, *subcmd[1:]], capture_output=True, text=True, check=True).stdout.replace(leg_log, "<dump>")
                o_str = subprocess.run([rocarc, subcmd[0], str_obs, *subcmd[1:]], capture_output=True, text=True, check=True).stdout.replace(str_obs, "<dump>")
                assert o_leg == o_str, f"arc/{subcmd[0]} mismatch:\n  legacy:\n{o_leg}\n  structural:\n{o_str}"
            print("PARITY OK arc/smoke.roc: oracle, equiv, certify identical")

        # 4. range-prove structural validation (range.round) when z3 + FX_PLATFORM are available
        fx_platform = os.environ.get("FX_PLATFORM")
        if fx_platform and os.path.isfile(fx_platform):
            try:
                import z3  # noqa: F401
            except ImportError:
                z3 = None
            if z3 is not None:
                rp_dir = os.path.join(MODELS_ROOT, "models", "range-prove")
                rp_out = os.path.join(tmp, "rp_out")
                subprocess.run(
                    [sys.executable, os.path.join(rp_dir, "driver.py"), "fuzz", roc_bin, rp_out, fx_platform, "1", "--seed", "1", "--domain", "u8"],
                    env=dict(os.environ, ROC_TRANSPORT="structural"),
                    check=True,
                )
                print("STRUCTURAL OK range-prove/u8-1")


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
