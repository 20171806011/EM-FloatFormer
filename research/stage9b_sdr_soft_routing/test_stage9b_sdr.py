"""Behavior unit tests for Stage 9B SDR soft routing & physical emit/truth isolation."""
from __future__ import annotations

import copy
import json
import math
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np

PKG_DIR = Path(__file__).resolve().parent
if str(PKG_DIR) not in sys.path:
    sys.path.insert(0, str(PKG_DIR))

import blind_score  # noqa: E402
import host_replay  # noqa: E402
import soft_features  # noqa: E402
import verify_protocol  # noqa: E402


class TestQ1SoftEstimators(unittest.TestCase):
    def test_model_a_and_b_blind_spot_and_tau2_recovery(self) -> None:
        z = np.array([[1.1 - 0.2j, 0.9 + 0.4j, -0.3 + 1.2j, 0.7 - 0.5j, -0.4 - 0.9j]])
        times = np.array([1.0, 2.0, 1.0, 2.0])
        qa = soft_features.a_posterior(z, 1.0, 0.65, times, math.pi)
        mub = soft_features.b_posterior(z, 1.0, 0.65, times, math.pi, order=64)
        self.assertLess(float(np.max(np.abs(qa))), 1e-14)
        self.assertLess(float(np.max(np.abs(mub[0, [0, 2]]))), 1e-12)
        self.assertGreater(float(np.min(np.abs(mub[0, [1, 3]]))), 0.01)

    def test_m2m4_cfo_invariance_and_train_isolation(self) -> None:
        rng = np.random.default_rng(123)
        n = 3000
        theta = rng.uniform(-math.pi, math.pi, size=n)
        omega = rng.uniform(-2.5, 2.5, size=n)
        times = np.array([0.0, 1.0, 2.0, 3.0, 4.0])
        sig = np.array([math.sqrt(2.0), 1.0, 1.0, 1.0, 1.0])
        w = (rng.normal(size=(n, 5)) + 1j * rng.normal(size=(n, 5))) / math.sqrt(2.0)
        z = sig[None, :] * np.exp(1j * (theta[:, None] + omega[:, None] * times[None, :])) + w
        # Multiply noise scale on col 0 by 2.0 to verify variance estimation
        z[:, 0] *= 2.0
        sig_hat, g0, g = soft_features.fit_m2m4_train(z)
        self.assertAlmostEqual(float(sig_hat[0]), 2.0, delta=0.2)
        self.assertAlmostEqual(g0, 2.0, delta=0.4)
        self.assertAlmostEqual(float(np.mean(g)), 1.0, delta=0.25)

        # Scale invariance at raw ADC scale (~1e-4)
        sig_scaled, g0_scaled, g_scaled = soft_features.fit_m2m4_train(z * 1e-4)
        self.assertAlmostEqual(g0_scaled, g0, delta=1e-9)
        self.assertAlmostEqual(float(np.mean(g_scaled)), float(np.mean(g)), delta=1e-9)
        self.assertAlmostEqual(float(sig_scaled[0]), float(sig_hat[0]) * 1e-4, delta=1e-9)

    def test_codebook_cardinality_never_exceeds_budget(self) -> None:
        rng = np.random.default_rng(77)
        d_tr = rng.uniform(-0.8, 0.8, size=(200, 4))
        d_te = rng.uniform(-0.8, 0.8, size=(100, 4))
        for bits in (1, 2, 4):
            qa = soft_features.fit_predict_model_a_codebook(d_tr, d_te, bits)
            qb = soft_features.fit_predict_model_b_codebook(d_tr, d_te, bits)
            self.assertLessEqual(len({tuple(r) for r in qa.tolist()}), 1 << bits)
            self.assertLessEqual(len({tuple(r) for r in qb.tolist()}), 1 << bits)


class TestHostReplayAndIsolation(unittest.TestCase):
    def _build_minimal_bundle(self, d: Path) -> None:
        (d / "streams").mkdir(parents=True, exist_ok=True)
        rows_h = []
        rows_t = []
        rids = []
        for i in range(4):
            rid = f"{i:016x}"
            rids.append(rid)
            rows_h.append(
                {
                    "id": rid,
                    "arm": "arm1_natural",
                    "stratum": "a" * 12,
                    "soft_by_policy": {"1bit_model_b": [0.5, -0.5, 0.5, -0.5]},
                }
            )
            rows_t.append(
                {
                    "id": rid,
                    "arm": "arm1_natural",
                    "corpus": "cttc",
                    "capture_group": "f433_snr10_QPSK",
                    "acquisition_id": "f433_snr10_QPSK/loop_04",
                    "cfo_regime": None,
                    "tti_pair": None,
                    "correct": [[0, 1], [1, 0], [0, 1], [1, 0]],
                    "train_fixed_action": [0, 0, 0, 0],
                }
            )
        streams = [
            {
                "stream_id": "s00",
                "arm": "arm1_natural",
                "policy": "1bit_model_b",
                "condition": "matched",
                "emit_file": "streams/s00_emit.jsonl",
                "actions_file": "streams/s00_actions.jsonl",
                "row_ids": rids,
            },
            {
                "stream_id": "s01",
                "arm": "arm1_natural",
                "policy": "1bit_model_b",
                "condition": "swap",
                "emit_file": "streams/s01_emit.jsonl",
                "actions_file": "streams/s01_actions.jsonl",
                "row_ids": rids,
            },
        ]
        host_obj = {
            "protocol_version": "stage9b_sdr_soft_routing_v1",
            "queries": ["q0", "q1", "q2", "q3"],
            "policies": ["1bit_model_b"],
            "streams": streams,
            "rows": rows_h,
        }
        truth_obj = {
            "protocol_version": "stage9b_sdr_soft_routing_v1",
            "window_order": ["minus", "plus"],
            "questions": ["q0", "q1", "q2", "q3"],
            "streams": streams,
            "rows": rows_t,
        }
        (d / "routing_host.json").write_text(json.dumps(host_obj), encoding="utf-8")
        (d / "routing_truth.json").write_text(json.dumps(truth_obj), encoding="utf-8")
        for s in streams:
            ep = host_replay.schedule_stream(host_obj, s["stream_id"])
            host_replay.write_jsonl(d / s["emit_file"], ep)
            ap = host_replay.run_host_on_emit(ep)
            host_replay.write_jsonl(d / s["actions_file"], ap)

    def test_swap_derangement_and_blind_score_rejects_leaks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            self._build_minimal_bundle(d)
            rep = blind_score.score_stage9b_directory(d)
            self.assertEqual(rep["status"], "ok")
            self.assertAlmostEqual(rep["streams"]["s00"]["accuracy"], 1.0)

            # Inject forbidden key into host manifest -> must fail
            host_obj = json.loads((d / "routing_host.json").read_text(encoding="utf-8"))
            bad_host = copy.deepcopy(host_obj)
            bad_host["codebooks"] = [[0, 1]]
            (d / "routing_host.json").write_text(json.dumps(bad_host), encoding="utf-8")
            with self.assertRaises(ValueError):
                blind_score.score_stage9b_directory(d)
            (d / "routing_host.json").write_text(json.dumps(host_obj), encoding="utf-8")

            # Inject forbidden leak key into emit -> must fail
            emit_p = d / "streams/s00_emit.jsonl"
            orig_emit = emit_p.read_text(encoding="utf-8")
            lines = orig_emit.splitlines()
            row0 = json.loads(lines[0])
            row0["fold"] = "f433"
            lines[0] = json.dumps(row0)
            emit_p.write_text("\n".join(lines) + "\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                blind_score.score_stage9b_directory(d)
            emit_p.write_text(orig_emit, encoding="utf-8")

            # Duplicate action row -> must fail
            act_p = d / "streams/s00_actions.jsonl"
            orig_act = act_p.read_text(encoding="utf-8")
            alines = orig_act.splitlines()
            alines[-1] = alines[0]
            act_p.write_text("\n".join(alines) + "\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                blind_score.score_stage9b_directory(d)

    def test_frozen_bundle_on_disk_passes_protocol_checks(self) -> None:
        if not (PKG_DIR / "routing_host.json").is_file():
            self.skipTest("Frozen bundle not yet generated")
        self.assertGreater(verify_protocol.verify_sha256sums(PKG_DIR), 0)
        verify_protocol.verify_q2_independence(PKG_DIR)
        verify_protocol.verify_bundle_bit_budgets(PKG_DIR)
        rep = blind_score.score_stage9b_directory(PKG_DIR)
        self.assertEqual(rep["status"], "ok")


if __name__ == "__main__":
    unittest.main()
