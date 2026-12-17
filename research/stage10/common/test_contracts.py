"""Unit tests for Stage 10 canonical contracts, codecs, and integrity guards."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage10.common import contracts  # noqa: E402


class TestStage10Contracts(unittest.TestCase):
    def test_packet_codec_roundtrip_and_bounds(self) -> None:
        # Exact dyadic grid values (multiples of 1/32) must round-trip losslessly.
        q_old = np.array(
            [
                1.0 + 0.0j,
                -3.96875 + 3.96875j,
                0.5 - 0.25j,
                -1.125 + 2.03125j,
                0.0 + 0.0j,
                0.03125 - 0.03125j,
                2.5 - 1.75j,
                -0.625 + 0.875j,
            ],
            dtype=np.complex128,
        )
        q_safe = np.array(
            [
                1.0 + 0.0j,
                10.0 - 10.0j,  # clips to +3.96875 - 3.96875j
                -0.5 + 0.75j,
                0.125 - 0.375j,
                1.5 + 1.5j,
                -2.0 - 2.0j,
                0.25 + 0.0j,
                0.0 - 0.5j,
            ],
            dtype=np.complex128,
        )
        f0 = contracts.encode_flags_0(
            valid_old=True,
            valid_new=True,
            cone_pass=True,
            residual_pass=True,
            update_accepted=True,
            fallback_used=False,
            low_anchor_flag=False,
        )
        f1 = contracts.encode_flags_1(alpha_safe=0.8, mode=contracts.MODE_SHAPE_UPDATE)

        pkt = contracts.pack_record_packet(q_old, q_safe, f0, f1)
        self.assertEqual(len(pkt), contracts.PACKET_BYTES)
        self.assertEqual(len(pkt), 34)

        dec = contracts.unpack_record_packet(pkt, strict=True)
        np.testing.assert_allclose(dec["q_old"], q_old, atol=0.0, rtol=0.0)
        self.assertAlmostEqual(dec["q_safe"][1].real, contracts.QUANT_FLOAT_MAX, places=12)
        self.assertAlmostEqual(dec["q_safe"][1].imag, -contracts.QUANT_FLOAT_MAX, places=12)
        self.assertEqual(dec["flags_0"], f0)
        self.assertEqual(dec["flags_1"], f1)
        self.assertTrue(dec["flags"]["valid_old"])
        self.assertTrue(dec["flags"]["update_accepted"])
        self.assertFalse(dec["flags"]["fallback_used"])
        self.assertEqual(dec["alpha_level"], 12)
        self.assertAlmostEqual(dec["alpha_safe"], 12.0 / 15.0, places=12)
        self.assertEqual(dec["mode"], contracts.MODE_SHAPE_UPDATE)

        # Exact idempotence after quantization
        pkt2 = contracts.pack_record_packet(dec["q_old"], dec["q_safe"], dec["flags_0"], dec["flags_1"])
        self.assertEqual(pkt, pkt2)

        # Strict rejection of -128 int8 or reserved bit 7
        bad_int8_pkt = bytes([0x80]) + pkt[1:]
        with self.assertRaises(ValueError):
            contracts.unpack_record_packet(bad_int8_pkt, strict=True)
        bad_reserved_pkt = pkt[:32] + bytes([f0 | contracts.FLAG_RESERVED, f1])
        with self.assertRaises(ValueError):
            contracts.unpack_record_packet(bad_reserved_pkt, strict=True)

        # Non-finite input rejection
        q_nan = q_old.copy()
        q_nan[3] = np.nan + 0j
        with self.assertRaises(ValueError):
            contracts.pack_record_packet(q_nan, q_safe, f0, f1)

    def test_erase_and_diagonal_operator(self) -> None:
        q_old = np.ones(8, dtype=np.complex128) * (1.0 + 0.5j)
        q_safe = np.ones(8, dtype=np.complex128) * (0.5 - 0.25j)
        f0 = contracts.encode_flags_0(valid_old=True, fallback_used=True)
        f1 = contracts.encode_flags_1(alpha_safe=0.0, mode=contracts.MODE_FALLBACK_ONLY)
        pkt = contracts.pack_record_packet(q_old, q_safe, f0, f1)

        erased_full = contracts.erase_record_packet(pkt, keep_public_flags=False)
        self.assertEqual(erased_full, bytes(34))
        erased_keep = contracts.erase_record_packet(pkt, keep_public_flags=True)
        self.assertEqual(erased_keep[:32], bytes(32))
        self.assertEqual(erased_keep[32:34], pkt[32:34])

        q_query = np.arange(1, 9, dtype=np.float64) + 1j * np.arange(0, 8, dtype=np.float64) * 0.25
        op_out = contracts.apply_diagonal_operator(pkt, q_query)
        np.testing.assert_allclose(op_out["u_old"], q_old * q_query, atol=1e-12)
        np.testing.assert_allclose(op_out["u_safe"], q_safe * q_query, atol=1e-12)
        self.assertEqual(op_out["u_real_32"].shape, (32,))
        self.assertEqual(op_out["gate_input_34"].shape, (34,))
        self.assertAlmostEqual(op_out["gate_input_34"][32], f0 / 255.0, places=12)
        self.assertAlmostEqual(op_out["gate_input_34"][33], f1 / 255.0, places=12)

    def test_u3_quotient_gauge_invariance_and_low_anchor(self) -> None:
        h = np.array([2.0 + 1.0j, -1.0 + 3.0j, 0.5 - 0.5j, 4.0 + 0.0j], dtype=np.complex128)
        q1, ok1 = contracts.compute_u3_quotient(h, anchor_idx=0, eps_anchor=1e-3)
        self.assertTrue(ok1)
        self.assertEqual(q1[0], 1.0 + 0.0j)

        # Nonzero complex gauge scaling leaves quotient invariant
        gauge = -0.3 + 2.7j
        q2, ok2 = contracts.compute_u3_quotient(gauge * h, anchor_idx=0, eps_anchor=1e-3)
        self.assertTrue(ok2)
        np.testing.assert_allclose(q1, q2, atol=1e-12)

        # Low anchor returns invalid and zeros
        h_low = np.array([1e-5 + 0j, 1.0 + 0j, 2.0 - 1.0j], dtype=np.complex128)
        q_low, ok_low = contracts.compute_u3_quotient(h_low, anchor_idx=0, eps_anchor=1e-3)
        self.assertFalse(ok_low)
        np.testing.assert_array_equal(q_low, np.zeros(3, dtype=np.complex128))

        # Non-finite input returns invalid and zeros
        h_inf = np.array([1.0 + 0j, np.inf + 0j], dtype=np.complex128)
        q_inf, ok_inf = contracts.compute_u3_quotient(h_inf, anchor_idx=0, eps_anchor=1e-3)
        self.assertFalse(ok_inf)
        np.testing.assert_array_equal(q_inf, np.zeros(2, dtype=np.complex128))

    def test_canonical_sha256_and_emit_manifest(self) -> None:
        self.assertEqual(
            contracts.canonical_sha256({"b": 1, "a": 2}),
            contracts.canonical_sha256({"a": 2, "b": 1}),
        )
        with self.assertRaises(ValueError):
            contracts.canonical_sha256({"x": float("nan")})

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            pred_file = tmp_path / "preds.json"
            pred_file.write_text(json.dumps({"n": 2, "preds": [0, 1]}) + "\n", encoding="utf-8")
            self.assertEqual(contracts.canonical_sha256(pred_file), contracts.file_sha256(pred_file))

            lock_sha = contracts.file_sha256(REPO_ROOT / contracts.STAGE10_LOCKFILE_REL)
            manifest = contracts.build_emit_manifest(
                track="csi",
                run_id="smoke-001",
                artifacts=[
                    {
                        "path": "preds.json",
                        "sha256": contracts.file_sha256(pred_file),
                        "bytes": pred_file.stat().st_size,
                        "role": "predictions",
                    }
                ],
                repo_root=REPO_ROOT,
                lockfile_sha256=lock_sha,
            )
            res = contracts.validate_emit_manifest(
                manifest,
                base_dir=tmp_path,
                check_hashes=True,
                expected_lockfile_sha256=lock_sha,
            )
            self.assertTrue(res["ok"])
            self.assertEqual(res["artifact_count"], 1)

            # Forbidden truth key must be rejected
            leaky = dict(manifest)
            leaky["truth"] = [0, 1]
            with self.assertRaises(ValueError):
                contracts.validate_emit_manifest(leaky)

            # Forbidden truth artifact role must be rejected
            bad_role = dict(manifest)
            bad_role.pop("emit_digest_sha256", None)
            bad_role["artifacts"] = [dict(manifest["artifacts"][0], role="truth")]
            with self.assertRaises(ValueError):
                contracts.validate_emit_manifest(bad_role)

    def test_verify_stage9a_frozen(self) -> None:
        res = contracts.verify_stage9a_frozen(REPO_ROOT)
        self.assertTrue(res["ok"])
        self.assertEqual(res["head_tree_oid"], contracts.STAGE9A_FROZEN_TREE_OID)
        self.assertEqual(res["base_tree_oid"], contracts.STAGE9A_FROZEN_TREE_OID)
        self.assertTrue(res["working_tree_clean"])

    def test_check_hygiene_clean_and_dirty(self) -> None:
        # Stage 10 directory itself must have 0 hygiene hits
        report = contracts.check_hygiene(REPO_ROOT / "research/stage10", repo_root=REPO_ROOT)
        self.assertEqual(report["hygiene_hits"], 0, msg=f"Unexpected hygiene hits: {report['hits']}")
        self.assertGreaterEqual(report["files_scanned"], 4)

        # Synthetic dirty inputs built dynamically so this test file stays 100% clean
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            dirty_drive = tmp_path / "dirty_drive.txt"
            dirty_drive.write_text("bad = " + "D" + ":/" + "secret/file.txt\n", encoding="utf-8")
            rep1 = contracts.check_hygiene([dirty_drive], repo_root=tmp_path)
            self.assertGreaterEqual(rep1["hygiene_hits"], 1)

            dirty_tok = tmp_path / "dirty_tok.txt"
            dirty_tok.write_text("tok = " + "gh" + "p_" + "A" * 24 + "\n", encoding="utf-8")
            rep2 = contracts.check_hygiene([dirty_tok], repo_root=tmp_path)
            self.assertGreaterEqual(rep2["hygiene_hits"], 1)

            dirty_json = tmp_path / "dirty_nan.json"
            dirty_json.write_text('{"x": NaN}\n', encoding="utf-8")
            rep3 = contracts.check_hygiene([dirty_json], repo_root=tmp_path)
            self.assertGreaterEqual(rep3["hygiene_hits"], 1)


if __name__ == "__main__":
    unittest.main()
