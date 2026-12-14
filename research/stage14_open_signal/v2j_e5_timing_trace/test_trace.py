"""Synthetic only. Run python3 -ISB test_trace.py."""
import itertools
import json
import math
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import timing_trace as e
import witnesses as w


def small():
    rows = []
    for i in range(2*e.N):
        a = i % e.N + (256 if i < e.N else 3840)
        t = [a, a+1920]
        rows.append(dict(index=i, target=t, **{q: [v/e.PAGE for v in t] for q in e.PREC}))
    cell = dict(seed=e.SEEDS[0], split="H", source_receipt_sha256=None, rows=rows)
    return dict(schema="v2j_e5_timing_full116_v1", provenance="synthetic",
                scale="targets_samples_outputs_page8192", cells=[cell])


class Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.d, cls.p = e.reviewers()
        cls.docs, cls.digests = e.sources()
        cls.refs = e.public(cls.docs, cls.digests)["cells"]

    def setUp(self):
        self.packet = small()
        self.rows = self.packet["cells"][0]["rows"]

    def stats(self):
        return e.replay(self.packet, self.d, self.p, self.docs, self.digests)["cells"][0]

    def perturb(self, i, c, h, q="fp32"):
        l, r = self.rows[i]["target"]
        self.rows[i][q] = [(l+c-h)/e.PAGE, (r+c+h)/e.PAGE]

    def test_center_shift(self):
        for i in range(2*e.N):
            self.perturb(i, -129, 0)
        s = self.stats()["fp32"]
        self.assertEqual((s["mean_signed_center_samples"], s[e.S], s["W"]), (-129, 0, 0))
        self.assertEqual(s["failed_instance_counts"]["center_only_above_128"], 1024)

    def test_width_shrink(self):
        self.perturb(1, 0, -129)
        self.perturb(513, 0, -129)
        s = self.stats()["fp32"]
        self.assertEqual((s["W"], s[e.S], s["failed_instance_counts"]["halfwidth_only_above_128"]),
                         (511, -258/1024, 2))
        self.assertIsNone(s["D4"]["width_secant"])

    def test_joint_and_both(self):
        self.perturb(0, 29, -100)
        self.perturb(1, 129, -129)
        self.perturb(513, -70, 59)
        s = self.stats()["fp32"]
        self.assertEqual(s["failed_instance_counts"][e.J], 2)
        self.assertEqual(s["failed_instance_counts"]["both_above_128"], 1)
        self.assertEqual((s["W"], s["all_failures_joint_pairs"]), (510, 1))

    def test_inclusive_endpoint_no_output_rerounding(self):
        self.perturb(0, 28, -100)
        self.perturb(1, -128, 0)
        self.assertEqual(self.stats()["fp32"]["W"], 512)
        x = self.rows[0]["fp32"][0]
        one_ulp = struct.unpack(">f", struct.pack(">I", struct.unpack(">I", struct.pack(">f", x))[0]+1))[0]
        self.rows[0]["bf16"][0] = one_ulp
        self.assertEqual(self.stats()["bf16"]["W"], 511)
        self.assertEqual(e.synthetic_bf16(one_ulp), x)

    def test_no_sort_or_clip(self):
        self.rows[0]["fp32"].reverse()
        self.rows[1]["fp32"][1] = 1.25
        s = self.stats()["fp32"]
        self.assertEqual((s["W"], s["D4"]["reversed_endpoints"]), (510, 1))
        self.assertEqual(s["D4"]["hypothetical_sort_mean_delta"], 1920/1024)

    def test_missing(self):
        del self.rows[12]["bf16"]
        self.assertRaises(ValueError, self.stats)

    def test_duplicate(self):
        self.rows[1] = self.rows[0]
        self.assertRaises(ValueError, self.stats)

    def test_duplicate_cell(self):
        self.packet["cells"] *= 2
        self.assertRaises(ValueError, self.stats)

    def test_twins(self):
        self.rows[512]["target"][1] += 1
        self.assertRaises(ValueError, self.stats)

    def test_wrong_scale_and_provenance(self):
        for field in ("scale", "provenance"):
            with self.subTest(field):
                self.packet = small()
                self.packet[field] = "guessed"
                self.assertRaises(ValueError, self.stats)

    def test_no_unchecked_promotion(self):
        self.packet["provenance"] = "approved_projection"
        self.assertRaises(ValueError, self.stats)
        self.packet["cells"][0]["source_receipt_sha256"] = self.digests[0]
        self.assertRaisesRegex(ValueError, "historical moment mismatch", self.stats)

    def test_bad_values(self):
        for value in (False, math.nan, math.inf, 1/3):
            self.rows[0]["fp32"][0] = value
            self.assertRaises(ValueError, self.stats)
        self.assertRaises(ValueError, self.d.strict, b'{"x":1,"x":1}')

    def test_trace_switch_and_clip(self):
        for case, expected in (("preserved", None), ("encoder", "Z"), ("reader", "R"),
                               ("clip", "Y"), ("input_rounding", "Z")):
            out, info = e.fixture(case, True)
            plain, off = e.fixture(case, False)
            self.assertEqual((out, off, info["first_equal"]), (plain, None, expected))
            if case != "preserved":
                self.assertEqual(out, [(1024, 3072)]*2)

    def test_round_ties_to_even(self):
        self.assertEqual(e.synthetic_bf16(1+1/256), 1)
        self.assertEqual(e.synthetic_bf16(1+3/256), 1+2/128)

    def test_reappearance_and_stage_call_count(self):
        calls = []
        def stage(y):
            calls.append(1)
            return y
        x = [(1, 4), (2, 3)]
        y, t = e.forward_pair(x, stage, stage, stage, capture=True,
                              view=lambda k, v: [(0,), (0,)] if k == "Z" else v)
        self.assertIs(x, y)
        self.assertEqual((len(calls), t["first_equal"], t["contrast_reappears"]), (3, "Z", True))

    def test_public(self):
        self.assertEqual(len(self.refs), 10)
        for q in e.PREC:
            self.assertEqual(self.refs[7][q]["all_failures_joint_pairs_bounds"], [130, 138])
            self.assertEqual(self.refs[9][q]["both_narrow_passed_pairs_bounds"], [477, 497])
            self.assertTrue(all(r[q]["mean_signed_center_samples"] is None for r in self.refs))
            self.assertTrue(all(r[q]["nominal_common_clip_distance_lower_samples"] > 0 for r in self.refs))

    def test_exhaustive_small_pair_bounds(self):
        for n in range(1, 5):
            bounds = {}
            for x in itertools.product(range(3), repeat=2*n):  # pass, joint, other
                f = sum(max(x[i:i+2]) > 0 for i in range(0, 2*n, 2))
                j = sum(max(x[i:i+2]) == 1 for i in range(0, 2*n, 2))
                k = f, 2*n-x.count(0), x.count(1)
                bounds.setdefault(k, []).append(j)
            for k, v in bounds.items():
                self.assertEqual(e.joint_bounds(*k), [min(v), max(v)])

    def test_cli(self):
        cli = [sys.executable, "-ISB", str(HERE / "timing_trace.py")]
        with tempfile.TemporaryDirectory() as work:
            def run(*args):
                return subprocess.run(cli+list(args), cwd=work, capture_output=True, timeout=20)
            for mode in ("public", "demo"):
                self.assertEqual(run(mode).stdout, (HERE / (mode+".json")).read_bytes())
            path = Path(work) / "synthetic.json"
            for upper in (False, True):
                raw = json.dumps(w.packet(self.refs, upper), allow_nan=False).encode()
                path.write_bytes(raw)
                result = run("rows", str(path), "--sha256", e.sha(raw), "--compare-synthetic")
                self.assertEqual(result.returncode, 0, result.stderr)
                out = json.loads(result.stdout)
                self.assertEqual((out["provenance"], out["missing_cells"]), ("synthetic", []))
                self.assertNotIn(b'"target"', result.stdout)
            for raw, digest in ((raw, "0"*64), (b'{"x":1,"x":2}', None)):
                path.write_bytes(raw)
                bad = run("rows", str(path), "--sha256", digest or e.sha(raw))
                self.assertEqual((bad.returncode, bad.stdout), (1, b""))
                self.assertNotIn(path.name.encode(), bad.stderr)

    def test_two_worlds(self):
        self.assertEqual(w.verify(), json.loads((HERE / "witnesses.json").read_bytes()))


if __name__ == "__main__":
    unittest.main(verbosity=2)

