"""Comprehensive unittest suite for Stage 20C (EMFF_STAGE20_PAIR_CPU_V1)."""
from __future__ import annotations

import os

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

import json
import math
import re
import unittest
from pathlib import Path

import numpy as np
import torch

from research.stage20_pairformer_cpu.data_s20c import (
    ADC_MAX_I16,
    ADC_MIN_I16,
    BURST_LEN,
    DOMAIN_PREFIX,
    G_GRID_RAD,
    NEIGHBOR_SPACINGS,
    PAGE_LEN,
    PAIR_INDICES_4,
    SNR_GRID_DB,
    adc_i16_to_c128,
    adc_i16_to_c64,
    build_c1_root,
    build_c2_root,
    build_cab_root,
    derive_rng,
    derive_seed,
    make_null_page,
    make_power0_page,
    make_powerr_page,
    quantize_f64_to_adc_i16,
    rot_q4_i16,
    verify_c4_invariance,
)
from research.stage20_pairformer_cpu.negatives_and_host_iface_s20c import (
    EMBED_C_LOCKED,
    HOST_HIDDEN_DIM,
    HOST_NUM_ROWS,
    HOST_QOP_SEED,
    HOST_ROW_DIM,
    Stage20CHostAdapter,
    run_host_adapter_tensor_audit,
    run_numerical_invariance_and_autograd_audit,
    run_suite1_algebra_gauge,
    run_suite2_edge_defect_01i,
    run_suite3_abstention,
    run_suite4_cfo_alias_clock_twin,
)
from research.stage20_pairformer_cpu.operators_s20c import (
    Stage20COperatorPipeline,
    audit_parseval_dft_equivalence,
    detect_loop_defect,
    localize_full_page,
    readout_c1_sign,
    readout_c2_comp,
    readout_c2_jump_continuous,
    readout_c2_jump_discrete,
    readout_cab_axis,
    run_em2_single_branch,
    run_loop_only_single_branch,
    run_singer_single_branch,
)
from research.stage20_pairformer_cpu.run_stage20c import assert_all_finite, exact_mcnemar_2x2

PKG_ROOT = Path(__file__).resolve().parents[1]


class TestSeedingADCAndOracles(unittest.TestCase):
    def test_deterministic_seeding_and_stream_disjointness(self) -> None:
        s1 = derive_seed("grid:0:0", "C1", 0, "layout")
        s2 = derive_seed("grid:0:0", "C1", 0, "layout")
        s3 = derive_seed("grid:0:0", "C1", 0, "pilot")
        s4 = derive_seed("grid:0:1", "C1", 0, "layout")
        self.assertEqual(s1, s2)
        self.assertNotEqual(s1, s3)
        self.assertNotEqual(s1, s4)
        self.assertEqual(DOMAIN_PREFIX, "EMFF_STAGE20_PAIR_CPU_V1")

    def test_exact_adc_min_int_guard_and_c4_power(self) -> None:
        rng = derive_rng("test:adc", "C2", 0, "noise")
        z = rng.normal(0.0, 1.0, size=1024) + 1j * rng.normal(0.0, 1.0, size=1024)
        iq = quantize_f64_to_adc_i16(z)
        self.assertEqual(iq.dtype, np.int16)
        self.assertGreaterEqual(int(iq.min()), ADC_MIN_I16)
        self.assertLessEqual(int(iq.max()), ADC_MAX_I16)

        for k in range(4):
            rot = rot_q4_i16(iq, k)
            verify_c4_invariance(iq, rot, k=k, target_slice=slice(0, 1024))

        # Overflow guard: -32768 must fail closed
        bad_min = np.array([[-32768, 12], [34, 56]], dtype=np.int16)
        with self.assertRaises(OverflowError):
            rot_q4_i16(bad_min, 2)
        with self.assertRaises(OverflowError):
            quantize_f64_to_adc_i16(np.array([20.0 + 0.0j], dtype=np.complex128))

    def test_c1_cab_c2_geometry_cfo_split_and_dual_oracles(self) -> None:
        for g_idx, g_rad in ((0, 0.0), (3, 1.0), (5, 4.0)):
            for snr_idx, snr_db in ((0, 0.0), (1, 10.0)):
                split = f"grid:{g_idx}:{snr_idx}"
                r1 = build_c1_root(split, 0, g_rad, snr_db, verify_oracle=True)
                rab = build_cab_root(split, 0, g_rad, snr_db, verify_oracle=True)
                r2 = build_c2_root(split, 0, g_rad, snr_db, verify_oracle=True)

                for root, nslot in ((r1, 3), (rab, 3), (r2, 4)):
                    self.assertEqual(len(root.starts), nslot)
                    diffs = [root.starts[i + 1] - root.starts[i] for i in range(nslot - 1)]
                    for d in diffs:
                        self.assertIn(d, NEIGHBOR_SPACINGS)
                    self.assertGreaterEqual(root.starts[0], 0)
                    self.assertLessEqual(root.starts[-1], 60)
                    if g_rad > 0.0:
                        neg_cnt = sum(1 for w in root.omegas if w < 0.0)
                        pos_cnt = sum(1 for w in root.omegas if w > 0.0)
                        self.assertEqual(neg_cnt, nslot // 2)
                        self.assertEqual(pos_cnt, nslot - nslot // 2)
                        self.assertAlmostEqual(
                            max(abs(a - b) for a in root.omegas for b in root.omegas) * BURST_LEN,
                            g_rad,
                            places=12,
                        )
                self.assertEqual(len(r1.queries), 6)
                self.assertEqual(len(rab.queries), 4)
                self.assertEqual(len(r2.jump_tags), 5)
                self.assertEqual(len(r2.base_comp_queries), 2)
                self.assertEqual(len(r2.cf_queries), 11)


class TestOperatorsAndGraphArms(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)
        self.pipe = Stage20COperatorPipeline()

    def test_parseval_hermitian_and_high_cfo_recovery(self) -> None:
        root = build_c2_root("grid:5:0", 0, g_rad=4.0, snr_db=0.0, verify_oracle=True)
        c128_cl = adc_i16_to_c128(root.pages_i16["CLEAN"])
        loc = localize_full_page(c128_cl)
        self.assertLessEqual(audit_parseval_dft_equivalence(loc.frames), 1e-12)
        self.assertEqual(tuple(int(c) for c in loc.slot_centers[0] if c >= 0), root.starts)

        for jt in root.jump_tags:
            out = self.pipe.run_page(adc_i16_to_c128(root.pages_i16[jt]), mode="F")
            # Hermitian check on MF derotator and EM2 arm
            for mat in (out.derots["MF"].g_h0, out.derots["MF"].g_h1, out.arms[("MF", "EM2")].G_h0):
                assert mat is not None
                self.assertLessEqual(float((mat - torch.conj(mat.transpose(-1, -2))).abs().max().item()), 1e-14)
            self.assertEqual(readout_c2_jump_discrete(out.arms[("MF", "EM2")]), jt)
            self.assertEqual(readout_c2_jump_continuous(out.arms[("MF", "EM2")]), jt)
            self.assertEqual(readout_c2_jump_discrete(out.arms[("MF", "LOOP_ONLY")]), "ABSTAIN")

        out_cl = self.pipe.run_page(c128_cl, mode="F")
        for cq in root.base_comp_queries:
            pred = readout_c2_comp(out_cl.arms[("MF", "EM2")], cq)
            self.assertEqual(pred, (cq.truth_a, cq.truth_b, cq.truth_s, cq.truth_r, cq.truth_letter))
            self.assertIsNone(readout_c2_comp(out_cl.arms[("MF", "LOOP_ONLY")], cq))

    def test_singer_degenerate_eigengap_abstention_and_em2_covariance(self) -> None:
        # Degenerate eigengap: 4-cycle with alternating -1 edge creating repeated top eigenvalue
        G_deg = torch.zeros((1, 4, 4), dtype=torch.complex128)
        M_deg = torch.zeros((1, 4, 4), dtype=torch.bool)
        for u, v, val in ((0, 1, 1.0), (1, 2, 1.0), (2, 3, 1.0), (3, 0, -1.0)):
            G_deg[0, u, v] = val
            G_deg[0, v, u] = val
            M_deg[0, u, v] = True
            M_deg[0, v, u] = True
        # Top eigenvalue of frustrated 4-cycle is +1/sqrt(2) with multiplicity 2 -> gap == 0 -> MUST ABSTAIN
        _, s_valid = run_singer_single_branch(G_deg, M_deg)
        self.assertFalse(bool(s_valid.any().item()))

        # EM2 gauge covariance under D* G D
        rng = derive_rng("test:cov", "ALG", 0, "phase")
        raw = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        raw = 0.5 * (raw + raw.conj().T)
        np.fill_diagonal(raw, 0.0)
        G_t = torch.from_numpy(raw).unsqueeze(0)
        M_all = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
        thetas = rng.uniform(-math.pi, math.pi, size=4)
        D = torch.diag(torch.from_numpy(np.exp(1j * thetas))).unsqueeze(0)
        G_rot = torch.matmul(torch.matmul(torch.conj(D), G_t), D)
        e_base, _, tr_base = run_em2_single_branch(G_t, M_all)
        e_rot, _, tr_rot = run_em2_single_branch(G_rot, M_all)
        e_exp = torch.matmul(torch.matmul(torch.conj(D), e_base), D)
        self.assertLessEqual(float((e_rot - e_exp).abs().max().item()), 1e-12)
        for ell in range(3):
            self.assertAlmostEqual(float(tr_base.C_vals[ell][0]), float(tr_rot.C_vals[ell][0]), places=12)

    def test_power0_powerr_null_bit_identity_and_zero_pass(self) -> None:
        r1 = build_c1_root("grid:0:1", 0, 0.0, 10.0, verify_oracle=True)
        p0_a = make_power0_page(adc_i16_to_c64(r1.pages_i16["base"]))
        p0_b = make_power0_page(adc_i16_to_c64(r1.pages_i16["flip_b"]))
        pr_a = make_powerr_page(adc_i16_to_c64(r1.pages_i16["base"]), r1.powerr_psi_t)
        pr_b = make_powerr_page(adc_i16_to_c64(r1.pages_i16["flip_b"]), r1.powerr_psi_t)
        self.assertTrue(np.array_equal(p0_a, p0_b))
        self.assertTrue(np.array_equal(pr_a, pr_b))

        oa = self.pipe.run_page(p0_a, mode="F", derotators=("MF",), graph_arms=("EM2",))
        ob = self.pipe.run_page(p0_b, mode="F", derotators=("MF",), graph_arms=("EM2",))
        self.assertTrue(torch.equal(oa.arms[("MF", "EM2")].R_h0, ob.arms[("MF", "EM2")].R_h0))
        self.assertFalse(all(readout_c1_sign(oa.arms[("MF", "EM2")], q.u, q.v) == q.truth for q in r1.queries))

        on = self.pipe.run_page(make_null_page(PAGE_LEN), mode="F", derotators=("MF",), graph_arms=("EM2",))
        self.assertEqual(readout_c1_sign(on.arms[("MF", "EM2")], r1.anchor, r1.leaf_b), "ABSTAIN")

    def test_exact_mcnemar(self) -> None:
        a = [True] * 50 + [False] * 14
        b = [True] * 61 + [False] * 3
        res = exact_mcnemar_2x2(a, b)
        self.assertEqual(res["table_n00_n01_n10_n11"], [3, 11, 0, 50])
        self.assertAlmostEqual(res["exact_mcnemar_p"], 2.0 / (2 ** 11), places=15)


class TestNegativesInvarianceAndHostAdapter(unittest.TestCase):
    def test_mandatory_suites_and_host_adapter(self) -> None:
        torch.set_num_threads(1)
        s1 = run_suite1_algebra_gauge(n_roots=8)
        s2 = run_suite2_edge_defect_01i(n_roots=8)
        s3 = run_suite3_abstention(n_roots=4)
        s4 = run_suite4_cfo_alias_clock_twin(n_roots=4)
        self.assertTrue(s1["passed"], f"Suite 1 failed: {s1}")
        self.assertTrue(s2["passed"], f"Suite 2 failed: {s2}")
        self.assertTrue(s3["passed"], f"Suite 3 failed: {s3}")
        self.assertTrue(s4["passed"], f"Suite 4 failed: {s4}")

        num = run_numerical_invariance_and_autograd_audit(n_roots=4)
        self.assertTrue(num["passed"], f"Numerical/autograd audit failed: {num}")

        host = run_host_adapter_tensor_audit(n_roots=4)
        self.assertTrue(host["passed"], f"Host adapter audit failed: {host}")
        self.assertEqual(host["trainable_params"], 0)
        self.assertEqual(host["z_shape"], [1, HOST_NUM_ROWS, HOST_ROW_DIM])
        self.assertEqual(host["x_shape"], [1, HOST_NUM_ROWS, HOST_HIDDEN_DIM])
        self.assertEqual(host["qop_seed"], HOST_QOP_SEED)
        self.assertAlmostEqual(host["embed_c_locked"], EMBED_C_LOCKED, places=15)

        adapter = Stage20CHostAdapter()
        self.assertEqual(sum(p.numel() for p in adapter.parameters()), 0)


class TestRepoHygieneAndResultsArtifact(unittest.TestCase):
    HYGIENE_PATTERNS = {
        "drive path": re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/"),
        "private directory": re.compile(r"(?i)/(?:users|home|private/var|mnt/data|windows/temp)/"),
        "network share": re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
        "email": re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}"),
        "credential": re.compile(r"(?:gh[pousr]_|github_pat_|sk-proj-)[A-Za-z0-9_]{16,}"),
        "chat archive": re.compile(r"<(?:USER_REQUEST|conversation_history)>"),
    }

    def test_zero_hygiene_violations_in_package(self) -> None:
        local_user = os.environ.get("USERNAME", "")
        files = [
            p
            for p in PKG_ROOT.rglob("*")
            if p.is_file() and "__pycache__" not in p.parts and not p.name.endswith(".pyc")
        ]
        self.assertGreater(len(files), 0)
        for path in files:
            rel = path.relative_to(PKG_ROOT).as_posix()
            self.assertFalse(path.is_symlink(), f"Symlink forbidden: {rel}")
            raw = path.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM forbidden: {rel}")
            self.assertNotIn(b"\r\n", raw, f"CRLF forbidden (pure LF required): {rel}")
            text = raw.decode("utf-8")
            normalized = text.replace("\\", "/")
            for label, pat in self.HYGIENE_PATTERNS.items():
                self.assertIsNone(pat.search(normalized), f"Hygiene violation ({label}) in {rel}")
            if len(local_user) >= 4 or (local_user and not local_user.isascii()):
                self.assertIsNone(
                    re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", text, re.I),
                    f"Machine username found in {rel}",
                )
            if rel.endswith(".json"):
                def _uniq(pairs: list[tuple[str, object]]) -> dict[str, object]:
                    d = dict(pairs)
                    if len(d) != len(pairs):
                        raise ValueError(f"Duplicate JSON key in {rel}")
                    return d

                parsed = json.loads(text, object_pairs_hook=_uniq)
                assert_all_finite(parsed, rel)
            elif rel.endswith(".md"):
                for target in re.findall(r"\[[^\]\n]+\]\(([^()\s]+)\)", text):
                    if target.startswith(("https://", "http://", "#")):
                        continue
                    t_path = target.partition("#")[0]
                    if not t_path:
                        continue
                    linked = (path.parent / t_path).resolve()
                    self.assertTrue(linked.exists(), f"Missing relative link `{target}` in {rel}")

    def test_full_results_json_if_present(self) -> None:
        res_path = PKG_ROOT / "results" / "stage20c_results.json"
        if not res_path.exists():
            self.skipTest("results/stage20c_results.json not generated yet")
        data = json.loads(res_path.read_text(encoding="utf-8"))
        assert_all_finite(data, "stage20c_results.json")
        self.assertEqual(data["domain_prefix"], DOMAIN_PREFIX)
        self.assertIn(data["verdict"], ("C_READY", "STOP_C"))
        self.assertEqual(data["summary"]["total_grid_cells"], len(G_GRID_RAD) * len(SNR_GRID_DB))
        self.assertEqual(data["summary"]["total_roots_evaluated"], 3456)
        self.assertEqual(len(data["grid_cells"]), 18)


if __name__ == "__main__":
    unittest.main()
