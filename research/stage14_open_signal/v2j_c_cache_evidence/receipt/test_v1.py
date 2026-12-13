"""Focused in-memory negatives. No numerical library or model."""
import sys, unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_v1 as v
from toy import fixture


class TestV1(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = v.canonical(fixture()) + b"\n"

    def setUp(self):
        self.d = v.parse(self.raw)
        self.arms = self.d["profiles"][0]["arms"]
        self.ab = self.arms["AB"]["events"]

    def test_toy_not_an_acceptance(self):
        out = v.verify(self.d)
        self.assertEqual([out[k] for k in ("primary_positions","independent_schedule_roots",
                          "fresh_reference_roots","checked_state_rows","argmax_equal",
                          "logit_bytes_equal","strict_margin")], [16,12,48,384,16,12,8])
        self.assertEqual(out["local_alerts"], [])
        self.assertEqual(out["stage_C"], "NOT_EVALUATED")
        self.assertEqual([r["certified"] for r in out["primary"][:4]], [True,False,False,True])

    def test_first_last_boundaries_each_question_and_arm(self):
        rows = 0
        for p in self.d["profiles"]:
            for arm in p["arms"].values():
                for event in arm["events"]:
                    if event["phase"] == "text": continue
                    # No missing initial/final branch or step accepted, even on the last page.
                    token = event.pop("tokens")
                    with self.assertRaisesRegex(ValueError, "missing"):
                        v.verify(self.d)
                    event["tokens"] = token
                    rows += 1
        self.assertEqual(rows, 48)

    def test_cancelled_root_corruption(self):
        # A changes the root, B restores it. Initial and terminal snapshots alone agree.
        self.ab[1]["after"]["root"] = self.ab[2]["before"]["root"] = "a"*64
        self.assertEqual(self.ab[0]["before"]["root"], self.ab[-1]["after"]["root"])
        with self.assertRaisesRegex(ValueError, "contaminated"): v.verify(self.d)

    def test_cancelled_sibling_corruption(self):
        ba = self.arms["BA"]["events"]
        ba[2]["after"]["B"] = ba[3]["before"]["B"] = "b"*64
        self.assertEqual(ba[2]["before"]["B"], ba[3]["after"]["B"])
        with self.assertRaisesRegex(ValueError, "sibling"): v.verify(self.d)

    def test_orders_cannot_share_root(self):
        self.arms["BA"]["root_id"] = self.arms["AB"]["root_id"]
        with self.assertRaisesRegex(ValueError, "allocation reused"): v.verify(self.d)

    def test_text_control_is_independent(self):
        self.arms["A_text_B"]["events"][2]["parent"] = self.ab[0]["parent"]
        with self.assertRaisesRegex(ValueError, "clean text"): v.verify(self.d)

    def test_missing_kv_recurrent_cursor_or_statistics(self):
        state = self.d["profiles"][-1]["arms"]["BA"]["events"][-1]["states"]
        for key in ("3.keys","3.values","2.recurrent","0.conv"):
            row = state.pop(key)
            with self.assertRaisesRegex(ValueError, "missing"): v.verify(self.d)
            state[key] = row
        for i, bad in ((0,None),(0,True),(3,None),(5,None),(5,[1.,1.,False,0.])):
            row = state["2.recurrent"]
            old, row[i] = row[i], bad
            with self.assertRaises(ValueError): v.verify(self.d)
            row[i] = old

    def test_shared_or_untested_cache(self):
        for key, value in (("checked",7), ("shared_storage",1), ("shared_objects",False)):
            self.ab[0]["isolation"].update(checked=8,shared_storage=0,shared_objects=0)
            self.ab[0]["isolation"][key] = value
            with self.assertRaisesRegex(ValueError, "shared or untested"): v.verify(self.d)

    def test_same_split_signed_zero_not_numerical(self):
        l = self.ab[0]["logits"]
        l["fresh"] = l["inc"][:12] + "8000" + l["inc"][16:]
        self.assertEqual(v.values(l["fresh"]), v.values(l["inc"]))
        with self.assertRaisesRegex(ValueError, "same-partition"): v.verify(self.d)

    def test_cross_partition_alarm_not_missing_evidence(self):
        for arm in self.arms.values():
            a = next(row for row in arm["events"] if row["q"]=="A" and row["phase"]=="ask")
            a["logits"]["whole"] = a["logits"]["cacheless"] = "0000"*8
        out = v.verify(self.d)
        self.assertEqual(len(out["local_alerts"]), 3)
        self.assertEqual(out["stage_C"], "NOT_EVALUATED")

    def test_declared_success_and_substituted_threshold_rejected(self):
        for key, value in (("real_4b",True),("stage_C","PASSED"),("threshold_scope","PREREGISTERED")):
            self.d["header"] = dict(v.HEADER, **{key:value})
            with self.assertRaisesRegex(ValueError, "wrong synthetic scope"): v.verify(self.d)
        self.d["header"] = dict(v.HEADER)
        self.ab[2]["logits"].update(margin_certified=True,relative=0.)
        with self.assertRaisesRegex(ValueError, "extra field"): v.verify(self.d)

    def test_strict_margin_not_weak_inequality(self):
        # Reference gap 0.0625, max error 0.03125 exactly.
        a = self.ab[0]["logits"]
        a["inc"] = a["fresh"] = a["inc"][:12]+"3d00"+a["inc"][16:]
        point = v.logits(a)
        self.assertEqual(point["margin"], 2*point["peak"])
        self.assertFalse(point["certified"])


if __name__ == "__main__": unittest.main(verbosity=2)
