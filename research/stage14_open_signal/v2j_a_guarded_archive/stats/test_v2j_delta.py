"""Offline tests: python -B test_v2j_delta.py HISTORY. No fitted results are produced."""
import copy
import math
import sys
import unittest
from collections import Counter
from pathlib import Path
from unittest.mock import patch
import v2j_delta as a

HIST = Path(sys.argv.pop(1)) if len(sys.argv) > 1 else Path("results_phase2_v2")


def record(outputs, member_hits):
    bits = [int(member_hits[i] and member_hits[i+a.N]) for i in range(a.N)]
    return dict(outputs=outputs, member_count=sum(member_hits), pair_pass=bits,
                both_correct_count=sum(bits), pair_count=a.N)


class Arithmetic(unittest.TestCase):
    def test_intersection_and_union_are_not_minima_or_net(self):
        sets = [frozenset(z) for z in ([0, 1], [0, 2], [0, 2], [0, 1])]
        rows = {s: tuple(sets[2*i:2*i+2]) for i, s in enumerate(a.SEEDS[:2])}
        stats, both, loss = a.wbl(rows, a.SEEDS[:2])
        self.assertEqual((both, loss), ({0}, {1, 2}))
        self.assertEqual(stats["worst_W"], dict(fp32=2, bf16=2))
        self.assertEqual((stats["B"], stats["L"]), (1, 2))
        with self.assertRaisesRegex(ValueError, "unmatched"):
            a.wbl(rows, a.SEEDS)

    def test_integer_thresholds(self):
        self.assertTrue(a.gate(a.T, 465, 475))
        self.assertFalse(a.gate(a.T, 464, 475))
        self.assertTrue(a.gate(a.F, 512, 512))
        self.assertFalse(a.gate(a.F, 511, 512))

    def test_bad_json(self):
        for raw in ('{"x":0,"x":1}', '{"x":NaN}', '{"x":1e999}'):
            with self.assertRaises(ValueError):
                a.strict(raw)
        for b in ([True]*512, [1]*511, [0]*511+[2]):
            with self.assertRaises(ValueError):
                a.bitset(b)

    def test_boundary_scoring_both_members(self):
        for ep, y, t, bad in [
            (a.T, [128/8192, 0.75], [0, 6144], [129/8192, 0.75]),
            (a.F, [0.03125], 1/64, [0.0]),
            (a.AMP, [0.0], 1, [-0.001]),
            (a.C5, [1., 1.], 0., [1., 1.00001]),
            (a.C5, [-1., -1e-8], math.pi-1e-8, [1., 0.]),
        ]:
            v = record([y]*1023+[bad], [True]*1023+[False])
            self.assertEqual(a.decode(ep, v, [t]*1024), set(range(511)))
            v["pair_pass"][511] = 1
            with self.assertRaisesRegex(ValueError, "pair summary"):
                a.decode(ep, v, [t]*1024)

    def test_nonfinite_or_dropped_member(self):
        for bad in ([math.nan], [math.inf], [True], []):
            with self.assertRaises(ValueError):
                a.decode(a.F, record([bad]*1024, [False]*1024), [1.0]*1024)
        with self.assertRaisesRegex(ValueError, "missing member"):
            a.decode(a.T, {"outputs":[]}, [[1.,2.]]*1024)

    def test_valid_zero_not_dropped(self):
        fail = record([[-1.]]*1024, [False]*1024)
        self.assertEqual(a.decode(a.AMP, fail, [1]*1024), frozenset())
        empty = {s:(frozenset(), frozenset()) for s in a.SEEDS}
        summary, _, _ = a.wbl(empty, a.SEEDS)
        self.assertEqual((summary["B"], summary["L"]), (0,0))

    def test_incomplete_matrix(self):
        self.assertEqual(Counter(a.ledger().values()), {"new":35, "reused_confirm5":10})
        self.assertEqual(len(a.missing({})), 45)
        t = a.tag(a.FULL, a.SEEDS[0])
        j = dict(endpoints={a.T: {a.FULL: {t: {"fit":{"total_steps":1280}}}}})
        self.assertEqual(len(a.missing(j)[a.T+"/"+t]), 6)


class History(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.docs, cls.files = a.load(HIST)
        cls.frozen = a.freeze(cls.docs, cls.files)

    def test_role_orientation_and_floors(self):
        x = self.frozen["C25_retrospective_roles"]
        amp, c5 = x[a.AMP+"/"+a.H], x[a.C5+"/"+a.H]
        self.assertTrue(all(z["absolute_floor"] for z in x.values()))
        self.assertEqual(amp["comparisons"][a.S3]["B"]["delta"], -24)
        self.assertEqual(amp["comparisons"][a.E]["B"]["delta"], -23)
        self.assertEqual(c5["comparisons"][a.S3]["B"],
                         dict(n=512, candidate=470, reference=320, won=156, lost=6, delta=150))
        self.assertEqual(c5["comparisons"][a.S3]["deficits"], ["L"])
        self.assertEqual(c5["L_pair_indices"], [461])
        self.assertTrue(c5["strict_old_panel_pass"])
        self.assertFalse(c5["host_role_guard_pass"])
        self.assertEqual(len(self.frozen["original_v2i"]["failed_cells"]), 11)

    def test_reject_bad_receipt_before_scoring(self):
        base = dict(**a.POLICY, schema="phase2_v2j_a_v1", status="COMPLETE", baseline_head=a.BASE)
        for overrides, error in (({"phase3a_admitted":True},"policy"), ({"status":"INCOMPLETE"},"unsealed"),
                                 ({"gpu_spend_usd":0.1},"policy"), ({"failed_fits":["test"]},"run errors"),
                                 ({"protocol":{"new_fits":25}},"budget"),
                                 ({"baseline_head":a.AUX},"wrong run")):
            with self.assertRaisesRegex(ValueError,error):
                a.receipt({**base, **overrides}, self.docs, self.frozen)

    def test_frozen_digest_roundtrip(self):
        frozen = Path(__file__).with_name("frozen.json")
        self.assertEqual(a.digest(a.strict(frozen.read_bytes())), a.digest(self.frozen))

    def test_live_reference_shape(self):
        self.assertEqual(len(self.frozen["ordered_slice_identity"]), 13)
        rf = self.frozen["C25_retrospective_mixed"]
        self.assertEqual((len(rf), sum(v["strong"] for v in rf.values())), (42, 14))
        self.assertTrue(all(x["passed"] for x in rf.values()))
        for key, val in (("clean", (113, 0)), ("20", (82, 1)), ("10", (12, 0))):
            p = rf["edge/"+key+"/band/R"]["comparisons"][a.S1]
            self.assertEqual((p["won"], p["lost"]), val)
        self.assertEqual([v["floor"] for v in self.frozen["frozen_scalar_anchors"].values()],
                         [400,402,502,502,392,389,465,465,502,502,444,444,512,512])
        with self.assertRaisesRegex(ValueError, "no historical"):
            a.historic_vectors(self.docs, a.F, a.FULL, a.ID, a.Q[0])

    def test_immutable_slice_identity(self):
        ep, sp = a.AMP, a.H
        sl = copy.deepcopy(self.docs["confirm5"]["endpoints"][ep]["slices"][sp])
        before = a.slice_identity(ep, sp, sl)
        self.assertEqual(self.frozen["ordered_slice_identity"][ep+"/"+sp], before)
        sl["targets"][0] *= -1
        self.assertNotEqual(a.slice_identity(ep, sp, sl), before)
        sl["seed"] = a.DATA[a.ID]
        with self.assertRaisesRegex(ValueError, "slice"):
            a.slice_identity(ep, sp, sl)

    def test_duplicate_or_mutated_archived_role_blocked(self):
        ep, seed = a.C5, a.SEEDS[-1]
        old = self.docs["confirm5"]["endpoints"][ep]
        run = old[a.FULL][a.tag(a.FULL, seed)]
        result = a.evaluate_record(ep, a.FULL, seed, run, old, old)
        self.assertEqual(result[a.H][0]-result[a.H][1], {461})
        with self.assertRaisesRegex(ValueError, "reuse mismatch"):
            a.evaluate_record(ep, a.FULL, seed, {**run, "failed":True}, old, old)
        with self.assertRaisesRegex(ValueError, "reuse mismatch"):
            a.evaluate_record(ep, a.FULL, a.SEEDS[0], run, old, old)

    def test_only_first_seed_is_matched_to_history(self):
        ids = frozenset(range(465))
        rows = {s:(ids, ids) for s in a.SEEDS}
        rows[a.SEEDS[-1]] = (ids, ids-{0})
        panel = a.scalar_panel(self.docs, self.frozen, a.T, a.FULL, a.P, rows)
        by_seed = panel["/".join([a.T, a.FULL, a.P, "bf16"])]
        self.assertEqual(sum(x["matched_fit_seed"] for x in by_seed.values()), 1)
        self.assertEqual(sum(x["passed"] for x in by_seed.values()), 4)
        self.assertFalse(by_seed[str(a.SEEDS[-1])]["passed"])

    def test_mock_aggregation_no_real_run(self):
        # Use already exposed V2-I arrays as a shape fixture, not evidence of a new fit.
        # No synthetic sealed receipt is constructed; the receipt check is mocked here only.
        ep_raw = {}
        for ep, splits in a.SPLITS.items():
            src = self.docs["confirm5" if ep in a.ROLES else "screen"]["endpoints"][ep]
            row = ep_raw[ep] = {"slices":src["slices"]}
            if ep in a.ROLES:
                row["reused_confirm5"] = [a.tag(a.FULL, s) for s in a.SEEDS]
            for view in a.views(ep):
                view_data = row[view] = {}
                for seed in a.SEEDS:
                    tag = a.tag(view, seed)
                    if ep in a.ROLES:
                        run = src[a.FULL][a.tag(a.FULL, seed)]
                    elif view == a.DIRECT:
                        run = src[view][a.S3]
                    else:
                        run = src[a.FULL][a.tag(a.FULL, a.SEEDS[0], a.S3)]
                    if ep in a.ROLES and view == a.FULL:
                        view_data[tag] = run
                        continue
                    f = {**run["fit"], "seed":seed}
                    if view == a.DIRECT:
                        f.update(config="legacy_external_alpha", train_final_loss=f["final_loss"])
                    view_data[tag] = {**run, "seed":seed, "variant":a.C25, "fit":f,
                                      "design":"LEGACY_DIRECT" if view==a.DIRECT else run["design"]}
        mock = {"endpoints":ep_raw, "head":"NOT_AN_EXECUTION"}
        self.assertEqual(a.missing(mock), {})
        with self.assertRaises((ValueError,KeyError)):
            a.score(mock, self.docs, self.frozen)
        with patch.object(a, "receipt"):
            out = a.score(mock, self.docs, self.frozen)
            self.assertEqual((len(out["WBL"]), len(out["comparison_116_relative_to_92"])), (21,9))
            self.assertIsNone(out["freq_ID_historical_comparator"])
            self.assertEqual(len(out["C25_strict_old_panel_failures"]["timing_frequency_seed1"]),8)
            self.assertEqual(len(out["C25_host_primary_failures"]["full116"]), 20)
            self.assertEqual(len(out["direct_diagnostic_threshold_misses"]), 20)
            self.assertEqual(out["decision"], "NO_GO")
            first = ep_raw[a.T][a.FULL][a.tag(a.FULL, a.SEEDS[0])]
            first["failed"] = True
            with self.assertRaisesRegex(ValueError, "failed or dropped"):
                a.score(mock, self.docs, self.frozen)
            del first["failed"]
            del ep_raw[a.T][a.FULL][a.tag(a.FULL, a.SEEDS[0])]
            self.assertEqual(len(a.missing(mock)),1)
            with self.assertRaisesRegex(ValueError,"run inventory"):
                a.score(mock, self.docs, self.frozen)


if __name__ == "__main__":
    unittest.main(verbosity=2)

