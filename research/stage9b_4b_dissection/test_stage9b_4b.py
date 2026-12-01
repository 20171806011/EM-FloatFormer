"""CPU unit and protocol tests for Stage 9B-0 & Stage 9B-1 (runs with or without torch)."""
from __future__ import annotations

import json
import math
import os
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
import sys
import unittest
from pathlib import Path

import numpy as np

PKG_DIR = Path(__file__).resolve().parent
REPO_ROOT = PKG_DIR.parents[1]
if str(PKG_DIR) not in sys.path:
    sys.path.insert(0, str(PKG_DIR))

import clean_task_a  # noqa: E402
import deltanet_dissection as dd  # noqa: E402


class TestDeltaNetDissectionMath(unittest.TestCase):
    def test_rowwise_vs_hf_column_isomorphism_fp64(self) -> None:
        rng = np.random.default_rng(20260901)
        bsz, seq_len, h_k, h_v, d_k, d_v = 3, 18, 4, 8, 16, 16
        k_raw = rng.standard_normal((bsz, seq_len, h_k, d_k))
        q_raw = rng.standard_normal((bsz, seq_len, h_k, d_k))
        k_seq = k_raw / np.linalg.norm(k_raw, axis=-1, keepdims=True)
        q_seq = (q_raw / np.linalg.norm(q_raw, axis=-1, keepdims=True)) / math.sqrt(d_k)
        v_seq = rng.standard_normal((bsz, seq_len, h_v, d_v))
        alpha_seq = rng.uniform(0.75, 0.995, size=(bsz, seq_len, h_v))
        beta_seq = rng.uniform(0.05, 0.65, size=(bsz, seq_len, h_v))

        row = dd.replay_deltanet_np(k_seq, alpha_seq, beta_seq, v_seq, q_seq, return_states=True)
        col = dd.hf_column_deltanet_np(k_seq, alpha_seq, beta_seq, v_seq, q_seq)

        self.assertLess(float(np.max(np.abs(row["y"] - col["y"]))), 1e-12)
        self.assertLess(float(np.max(np.abs(row["s_final"] - np.swapaxes(col["m_final"], -1, -2)))), 1e-12)

    def test_dissipation_matrix_telescoping_and_subspace_erasure(self) -> None:
        rng = np.random.default_rng(20260902)
        seq_len, d_k = 24, 16
        k_raw = rng.standard_normal((seq_len, d_k))
        k_base = k_raw / np.linalg.norm(k_raw, axis=-1, keepdims=True)
        alpha_base = rng.uniform(0.85, 0.98, size=seq_len)
        beta_base = rng.uniform(0.05, 0.35, size=seq_len)

        # Perturb keys/alphas on suffix [8..23] (simulating un-gated S3 perturbation)
        k_pert = k_base.copy()
        k_pert[8:] = k_pert[8:] + 0.35 * rng.standard_normal((seq_len - 8, d_k))
        k_pert = k_pert / np.linalg.norm(k_pert, axis=-1, keepdims=True)
        alpha_pert = alpha_base.copy()
        alpha_pert[8:] = np.clip(alpha_pert[8:] - 0.12, 0.4, 0.99)

        w0 = dd.compute_dissipation_matrix_fp64(k_base, alpha_base, beta_base, 8, 23)
        w1 = dd.compute_dissipation_matrix_fp64(k_pert, alpha_pert, beta_base, 8, 23)
        self.assertLess(w0["identity_frob_err"], 1e-10)
        self.assertLess(w1["identity_frob_err"], 1e-10)

        e_basis = np.linalg.qr(rng.standard_normal((d_k, 4)))[0]
        diff = dd.summarize_dissipation_diff(w1["W"], w0["W"], e_basis=e_basis)
        self.assertGreater(diff["lambda_max"], 0.0)
        self.assertTrue(diff["accelerated_erasure_flag"])

        # Under prefix hard-gating, suffix [8..23] has zero perturbation -> Delta W == 0
        diff_gated = dd.summarize_dissipation_diff(w0["W"], w0["W"], e_basis=e_basis)
        self.assertEqual(diff_gated["frob_norm"], 0.0)
        self.assertFalse(diff_gated["accelerated_erasure_flag"])

    def test_single_factor_counterfactual_identifiability(self) -> None:
        rng = np.random.default_rng(20260903)
        bsz, seq_len, h_k, h_v, d_k, d_v = 2, 12, 2, 4, 8, 8
        def _rand_traj(scale: float = 1.0):
            kr = rng.standard_normal((bsz, seq_len, h_k, d_k))
            qr = rng.standard_normal((bsz, seq_len, h_k, d_k))
            return {
                "k": kr / np.linalg.norm(kr, axis=-1, keepdims=True),
                "q": (qr / np.linalg.norm(qr, axis=-1, keepdims=True)) / math.sqrt(d_k),
                "v": scale * rng.standard_normal((bsz, seq_len, h_v, d_v)),
                "alpha": rng.uniform(0.8, 0.98, size=(bsz, seq_len, h_v)),
                "beta": rng.uniform(0.1, 0.5, size=(bsz, seq_len, h_v)),
            }

        t0 = _rand_traj(1.0)
        t1 = _rand_traj(1.5)
        r0 = dd.replay_deltanet_np(t0["k"], t0["alpha"], t0["beta"], t0["v"], t0["q"])
        # Replacing ONLY q_t changes y_t while leaving S_T bit-identical
        r_q = dd.replay_deltanet_np(t0["k"], t0["alpha"], t0["beta"], t0["v"], t1["q"])
        self.assertEqual(float(np.max(np.abs(r_q["s_final"] - r0["s_final"]))), 0.0)
        self.assertGreater(float(np.max(np.abs(r_q["y"] - r0["y"]))), 1e-3)

    def test_chunked_vocab_kl_exact_and_zero_on_identical(self) -> None:
        rng = np.random.default_rng(20260904)
        hb = rng.standard_normal((2, 5, 16))
        hp = hb + 0.25 * rng.standard_normal((2, 5, 16))
        w = rng.standard_normal((97, 16))
        attn = np.array([[1, 1, 1, 1, 0], [1, 1, 1, 1, 1]], dtype=bool)

        chunked = dd.chunked_vocab_kl_np(hb, hp, w, attn_mask=attn, vocab_chunk=19)
        lb = hb[attn] @ w.T
        lp = hp[attn] @ w.T
        pb = np.exp(lb - np.max(lb, axis=-1, keepdims=True))
        pb /= np.sum(pb, axis=-1, keepdims=True)
        pp = np.exp(lp - np.max(lp, axis=-1, keepdims=True))
        pp /= np.sum(pp, axis=-1, keepdims=True)
        exact_mean_tok = float(np.mean(np.sum(pb * (np.log(pb) - np.log(pp)), axis=-1)))
        self.assertLess(abs(chunked["mean_token_kl_nat"] - exact_mean_tok), 1e-12)

        zero_res = dd.chunked_vocab_kl_np(hb, hb, w, attn_mask=attn, vocab_chunk=19)
        self.assertEqual(zero_res["mean_seq_kl_nat"], 0.0)
        self.assertEqual(zero_res["max_abs_logit_diff"], 0.0)


@unittest.skipUnless(dd.HAS_TORCH, "PyTorch not installed")
class TestTorchShortcutAndKL(unittest.TestCase):
    def test_prefix_hard_gated_shortcut_exact_zero_on_pure_text(self) -> None:
        import torch

        sc = dd.PreCliffBF16Shortcut(hidden_size=64, r_tap=8)
        self.assertEqual(sc.param_count(), 2 * 8 * 64 + 1)
        with torch.no_grad():
            sc.w_up.weight.normal_(0.0, 0.2)
            sc.alpha_gate.fill_(0.5)

        h_inj = torch.randn(2, 12, 64, dtype=torch.bfloat16)
        h_early = torch.randn(2, 12, 64, dtype=torch.bfloat16)
        em_mask = torch.zeros(2, 12, dtype=torch.float32)
        em_mask[:, :4] = 1.0

        out_em = sc(h_inj, h_early, em_mask=em_mask)
        # Prefix differs, suffix is bit-identical
        self.assertGreater(float((out_em[:, :4] - h_inj[:, :4]).detach().abs().max()), 1e-3)
        self.assertEqual(float((out_em[:, 4:] - h_inj[:, 4:]).detach().abs().max()), 0.0)

        # Pure text (em_mask all zero) -> bit-identical everywhere & KL == 0.0
        out_nl = sc(h_inj, h_early, em_mask=torch.zeros_like(em_mask))
        self.assertEqual(float((out_nl - h_inj).detach().abs().max()), 0.0)

        w_vocab = torch.randn(128, 64, dtype=torch.float32)
        ids = torch.randint(0, 128, (2, 12))
        attn = torch.ones(2, 12, dtype=torch.long)
        kl = dd.compute_chunked_vocab_kl_torch(
            [(h_inj, ids, attn)],
            [(out_nl, ids, attn)],
            w_vocab,
            torch.device("cpu"),
            vocab_chunk=32,
        )
        self.assertEqual(kl["mean_seq_kl_nat"], 0.0)
        self.assertEqual(kl["max_abs_logit_diff"], 0.0)

    def test_torch_vs_numpy_replay_equivalence(self) -> None:
        import torch

        rng = np.random.default_rng(77)
        kr = rng.standard_normal((2, 10, 4, 16))
        qr = rng.standard_normal((2, 10, 4, 16))
        k_np = kr / np.linalg.norm(kr, axis=-1, keepdims=True)
        q_np = (qr / np.linalg.norm(qr, axis=-1, keepdims=True)) / math.sqrt(16)
        v_np = rng.standard_normal((2, 10, 8, 16))
        a_np = rng.uniform(0.8, 0.99, size=(2, 10, 8))
        b_np = rng.uniform(0.1, 0.5, size=(2, 10, 8))

        r_np = dd.replay_deltanet_np(k_np, a_np, b_np, v_np, q_np)
        r_th = dd.replay_deltanet_torch(
            torch.from_numpy(k_np),
            torch.from_numpy(a_np),
            torch.from_numpy(b_np),
            torch.from_numpy(v_np),
            torch.from_numpy(q_np),
            compute_dtype=torch.float64,
        )
        self.assertLess(float(np.max(np.abs(r_np["y"] - r_th["y"].numpy()))), 1e-12)


class TestCleanTaskAAndGate(unittest.TestCase):
    def test_noncomm_order_separation_and_zero_leaks(self) -> None:
        panel = clean_task_a.build_clean_task_a_panel()
        self.assertEqual(panel["total_packets"], 2816)

        # Verify zero ROUTE= or SCHEMA_V1 leaks and zero template overlap
        seen_tids = {t["tid"] for t in panel["seen_templates"]}
        unseen_tids = {t["tid"] for t in panel["unseen_templates"]}
        self.assertEqual(len(seen_tids & unseen_tids), 0)
        for q in panel["queries_all"]:
            self.assertNotIn("ROUTE=", q)
            self.assertNotIn("SCHEMA_V1", q)
            self.assertNotIn("positive ", q)
            self.assertNotIn("negative ", q)

        # Verify exact AB != BA order flip on 100% of bit configurations
        psi = np.array([1, 0, 1, 1, 0, 1], dtype=np.int64)
        for a in range(6):
            for b in range(6):
                if a == b:
                    continue
                y_ab = clean_task_a.eval_noncomm_sequence(psi, ((a, clean_task_a.OP_SHEAR), (b, clean_task_a.OP_SWAP)), 0)
                y_ba = clean_task_a.eval_noncomm_sequence(psi, ((b, clean_task_a.OP_SWAP), (a, clean_task_a.OP_SHEAR)), 0)
                self.assertEqual(y_ab ^ y_ba, 1)

        # Verify A3 order-blind parser gives identical vector on AB vs BA
        q_ab = clean_task_a.render_clean_query("test", ((0, 0), (2, 1)), 0, 1, False, 0)
        q_ba = clean_task_a.render_clean_query("test", ((2, 1), (0, 0)), 0, 1, False, 0)
        p_ab = clean_task_a.parse_fixed_rule_a3_clean(q_ab)["schema_vec"]
        p_ba = clean_task_a.parse_fixed_rule_a3_clean(q_ba)["schema_vec"]
        self.assertTrue(np.array_equal(p_ab, p_ba))

        # Verify Same-Query Waveform-Swap pairs share identical Q and flip label
        te = panel["splits"]["test"]
        self.assertGreater(len(te["same_query_pairs"]), 200)
        for i0, i1 in te["same_query_pairs"][:50]:
            self.assertEqual(te["queries"][i0], te["queries"][i1])
            self.assertNotEqual(te["y_1a"][i0], te["y_1a"][i1])
            self.assertFalse(np.allclose(te["h_joint"][i0], te["h_joint"][i1]))

    def test_task_c_loader_and_task_b_minimax(self) -> None:
        m1_dir = REPO_ROOT / "research" / "stage9b_sdr_soft_routing"
        tc = clean_task_a.load_task_c_from_m1(m1_dir)
        self.assertEqual(len(tc["host_rows"]), 8940)
        self.assertEqual(len(tc["truth_by_id"]), 8940)

        tb = clean_task_a.run_exploratory_task_b_panel(prefix_1shot_acc=1.0)
        self.assertTrue(tb["exploratory_only"])
        self.assertTrue(tb["excluded_from_gate"])
        self.assertAlmostEqual(tb["minimax_curve"][6]["terminal_minimax_error"], 0.0889892578125, places=12)

    def test_tolerance_relaxed_gate_branches(self) -> None:
        n = 400
        rng = np.random.default_rng(11)
        base_acc = np.ones(n, dtype=np.float64)
        base_acc[:80] = 0.0  # 80%
        base_nll = np.full(n, 0.45, dtype=np.float64)
        er_acc = rng.integers(0, 2, size=n).astype(np.float64)
        er_nll = np.full(n, 0.70, dtype=np.float64)

        baselines = {"L8_last_prose": {"acc": base_acc, "nll": base_nll}}

        # 1. Strict beat -> PASS
        s3_win_acc = base_acc.copy()
        s3_win_acc[:20] = 1.0  # 85%
        g_beat = clean_task_a.evaluate_tolerance_relaxed_gate(0.0, 0.0, s3_win_acc, base_nll - 0.05, er_acc, er_nll, baselines)
        self.assertEqual(g_beat["gate_decision"], "PASS")
        self.assertEqual(g_beat["triggered_branch"], "PASS_STRICT_BEAT")

        # 2. Small-margin tolerance (-1.0 pp, -0.01 nat) -> PASS
        s3_small_acc = base_acc.copy()
        s3_small_acc[80:84] = 0.0  # 79%
        g_small = clean_task_a.evaluate_tolerance_relaxed_gate(0.0, 0.0, s3_small_acc, base_nll + 0.01, er_acc, er_nll, baselines)
        self.assertEqual(g_small["gate_decision"], "PASS")
        self.assertEqual(g_small["triggered_branch"], "PASS_TOLERANCE_SMALL_MARGIN")

        # 3. Clear deficit (-10 pp, +0.15 nat) -> STOP
        s3_bad_acc = base_acc.copy()
        s3_bad_acc[80:120] = 0.0  # 70%
        g_stop = clean_task_a.evaluate_tolerance_relaxed_gate(0.0, 0.0, s3_bad_acc, base_nll + 0.15, er_acc, er_nll, baselines)
        self.assertEqual(g_stop["gate_decision"], "STOP")
        self.assertEqual(g_stop["triggered_branch"], "STOP_CLEAR_SUBSTANTIAL_DEFICIT")

        # 4. Non-zero KL -> STOP_INTEGRITY_PRECONDITION_FAILED
        g_kl = clean_task_a.evaluate_tolerance_relaxed_gate(1e-4, 0.0, s3_win_acc, base_nll - 0.05, er_acc, er_nll, baselines)
        self.assertEqual(g_kl["gate_decision"], "STOP")
        self.assertEqual(g_kl["triggered_branch"], "STOP_INTEGRITY_PRECONDITION_FAILED")


if __name__ == "__main__":
    unittest.main(verbosity=2)
