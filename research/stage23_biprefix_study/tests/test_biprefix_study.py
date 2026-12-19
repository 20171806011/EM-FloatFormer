"""Unit tests for Stage 23 BiPrefix-GDN & Symplectic Attention study.

Runs single-threaded (`torch.set_num_threads(1)`), zero GPU/network/Lean.
Enforces pure LF, UTF-8 without BOM, finite JSON, exact symplectic geometry,
conjugation odd parity, parallel DeltaNet equivalence, and reproducibility
against the committed `study_results.json`.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import unittest

import torch

torch.set_num_threads(1)

from research.stage23_biprefix_study import (
    STUDY_SCHEMA_VERSION,
    STUDY_TAG,
    BiPrefixSymplecticGDN,
    RealLinearGDNModel,
    StandardRealAttentionModel,
    TaskBConfig,
    build_canonical_symplectic_j,
    build_task_a_3blk_qpsk_batch,
    build_task_b_pool,
    complex_conjugate_task_a_embeddings,
    complex_conjugate_task_b_tokens,
    parallel_delta_net_solve,
    run_task_a_benchmark,
    sequential_delta_net_recurrence,
)
from research.stage23_biprefix_study.symplectic_chirality_bench import (
    _compute_gradient_snr,
    count_trainable_params,
)
from research.stage23_nextgen_proto import build_symplectic_j_matrix
from scripts.ci.verify_manifests_and_hygiene import (
    check_finite_json,
    scan_file_hygiene,
    unique_object_hook,
)

PKG_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = PKG_DIR.parents[1]
RESULTS_PATH = PKG_DIR / "study_results.json"


class TestStage23BiPrefixStudy(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_01_symplectic_j_skew_symmetry_and_proto_sign(self) -> None:
        for dim in (2, 6, 16, 64):
            j_mat = build_canonical_symplectic_j(dim, dtype=torch.float64)
            j_proto = build_symplectic_j_matrix(dim, dtype=torch.float64)
            eye = torch.eye(dim, dtype=torch.float64)
            self.assertEqual(tuple(j_mat.shape), (dim, dim))
            # J = [[0, -I], [I, 0]] = -J_proto
            self.assertEqual(float((j_mat + j_proto).abs().max().item()), 0.0)
            self.assertEqual(float((j_mat + j_mat.T).abs().max().item()), 0.0)
            self.assertEqual(float((j_mat @ j_mat + eye).abs().max().item()), 0.0)

            half = dim // 2
            self.assertEqual(float(j_mat[:half, :half].abs().max().item()), 0.0)
            self.assertEqual(float((j_mat[:half, half:] + torch.eye(half, dtype=torch.float64)).abs().max().item()), 0.0)
            self.assertEqual(float((j_mat[half:, :half] - torch.eye(half, dtype=torch.float64)).abs().max().item()), 0.0)

        # Exact q^T J q == 0 and -(q^T J k) == Im(z_i^* z_j).
        torch.manual_seed(23111)
        q = torch.randn(16, 16, dtype=torch.float64)
        k = torch.randn(16, 16, dtype=torch.float64)
        j16 = build_canonical_symplectic_j(16, dtype=torch.float64)
        self_quad = torch.einsum("ni,ij,nj->n", q, j16, q)
        self.assertLess(float(self_quad.abs().max().item()), 1e-14)

        zq = torch.complex(q[:, :8], q[:, 8:])
        zk = torch.complex(k[:, :8], k[:, 8:])
        im_inner = (zq.conj() * zk).sum(dim=-1).imag
        neg_qjk = -torch.einsum("ni,ij,nj->n", q, j16, k)
        self.assertLess(float((neg_qjk - im_inner).abs().max().item()), 1e-13)

    def test_02_conjugation_sign_flip_invariance(self) -> None:
        torch.manual_seed(23222)
        for dim in (2, 6, 16):
            half = dim // 2
            j_mat = build_canonical_symplectic_j(dim, dtype=torch.float64)
            c_mat = torch.diag(torch.cat([torch.ones(half), -torch.ones(half)])).to(torch.float64)
            self.assertEqual(float((c_mat.T @ j_mat @ c_mat + j_mat).abs().max().item()), 0.0)

            q = torch.randn(12, dim, dtype=torch.float64)
            k = torch.randn(12, dim, dtype=torch.float64)
            qc = complex_conjugate_task_a_embeddings(q)
            kc = complex_conjugate_task_a_embeddings(k)
            s_orig = torch.einsum("ni,ij,nj->n", q, j_mat, k)
            s_conj = torch.einsum("ni,ij,nj->n", qc, j_mat, kc)
            self.assertLess(float((s_orig + s_conj).abs().max().item()), 1e-13)

        # Global U(1) CFO gauge invariance: R(theta)^T J R(theta) = J.
        j2 = build_canonical_symplectic_j(2, dtype=torch.float64)
        for theta in (0.0, 0.73, math.pi / 2.0, 2.41, 5.19):
            c, s = math.cos(theta), math.sin(theta)
            rot = torch.tensor([[c, -s], [s, c]], dtype=torch.float64)
            self.assertLess(float((rot.T @ j2 @ rot - j2).abs().max().item()), 1e-15)

    def test_03_parallel_deltanet_matches_sequential_recurrence(self) -> None:
        torch.manual_seed(23333)
        for seq_len in (5, 9, 12):
            q = torch.nn.functional.normalize(torch.randn(4, 3, seq_len, 8), dim=-1)
            k = torch.nn.functional.normalize(torch.randn(4, 3, seq_len, 8), dim=-1)
            v = torch.randn(4, 3, seq_len, 8)
            alpha = torch.sigmoid(torch.randn(4, 3, seq_len) + 1.5)
            beta = torch.sigmoid(torch.randn(4, 3, seq_len))
            o_seq = sequential_delta_net_recurrence(q, k, v, alpha, beta)
            o_par = parallel_delta_net_solve(q, k, v, alpha, beta)
            self.assertLess(float((o_seq - o_par).abs().max().item()), 1e-5)

    def test_04_task_a_haar_u3_invariants_and_wilson_loop(self) -> None:
        x_raw, y_raw, s_raw = build_task_a_3blk_qpsk_batch(32, seed=23101, representation="raw_blocks")
        self.assertEqual(tuple(x_raw.shape), (64, 3, 6))
        self.assertEqual(int(y_raw.sum().item()), 32)
        self.assertLess(s_raw["wc_abs_max_err"], 1e-14)
        self.assertAlmostEqual(s_raw["wc_abs_target"], 5.0 / 27.0, places=14)
        self.assertLess(s_raw["wc_pos_neg_re_max_diff"], 1e-14)
        self.assertLess(s_raw["wc_pos_neg_im_sum_max_abs"], 1e-14)
        self.assertLess(s_raw["paired_real_gram_max_diff"], 1e-13)

        x_edge, y_edge, s_edge = build_task_a_3blk_qpsk_batch(32, seed=23301, representation="edge_pair")
        self.assertEqual(tuple(x_edge.shape), (64, 2, 2))
        self.assertEqual(int(y_edge.sum().item()), 32)
        self.assertLess(s_edge["wc_abs_max_err"], 1e-14)
        j2 = build_canonical_symplectic_j(2, dtype=torch.float64)
        z_neg = x_edge[0::2].to(torch.float64)
        z_pos = x_edge[1::2].to(torch.float64)
        im_pos = -torch.einsum("ni,ij,nj->n", z_pos[:, 0], j2, z_pos[:, 1])
        im_neg = -torch.einsum("ni,ij,nj->n", z_neg[:, 0], j2, z_neg[:, 1])
        self.assertLess(float((im_pos - 4.0 / 27.0).abs().max().item()), 1e-6)
        self.assertLess(float((im_neg + 4.0 / 27.0).abs().max().item()), 1e-6)

    def test_05_task_b_derangement_conjugation_and_param_parity(self) -> None:
        x, y, s1, s2, _ = build_task_b_pool(128, seed=23500)
        self.assertEqual(tuple(x.shape), (128, 5, 11))
        self.assertTrue(bool(((y >= 0) & (y < 4)).all().item()))
        self.assertTrue(bool(((s1 + s2) % 4 == y).all().item()))

        # Strict derangement: no table record has self_oh == next_oh.
        self_id = x[:, :3, :3].argmax(dim=-1)
        next_id = x[:, :3, 3:6].argmax(dim=-1)
        self.assertFalse(bool((self_id == next_id).any().item()))
        # Distinct queries: u1 != u2.
        u1 = x[:, 4, :3].argmax(dim=-1)
        u2 = x[:, 4, 3:6].argmax(dim=-1)
        self.assertFalse(bool((u1 == u2).any().item()))

        # Conjugation flips imaginary component of QPSK payload & pilot (col 7),
        # mapping s -> (-s) mod 4 and y -> (-y) mod 4.
        xc = complex_conjugate_task_b_tokens(x)
        self.assertEqual(float((xc[..., 7] + x[..., 7]).abs().max().item()), 0.0)
        self.assertEqual(float((xc[..., 6] - x[..., 6]).abs().max().item()), 0.0)
        re_rel = xc[:, :3, 6] * xc[:, 3:4, 6] + xc[:, :3, 7] * xc[:, 3:4, 7]
        im_rel = xc[:, 3:4, 6] * xc[:, :3, 7] - xc[:, 3:4, 7] * xc[:, :3, 6]
        re_orig = x[:, :3, 6] * x[:, 3:4, 6] + x[:, :3, 7] * x[:, 3:4, 7]
        im_orig = x[:, 3:4, 6] * x[:, :3, 7] - x[:, 3:4, 7] * x[:, :3, 6]
        self.assertLess(float((re_rel - re_orig).abs().max().item()), 1e-6)
        self.assertLess(float((im_rel + im_orig).abs().max().item()), 1e-6)

        # Tight parameter parity (< 1% across all 3 models at d_model=64).
        m_attn = StandardRealAttentionModel(d_model=64, n_heads=4)
        m_gdn = RealLinearGDNModel(d_model=64, n_heads=4)
        m_symp = BiPrefixSymplecticGDN(d_model=64, n_heads=4, n_pause_tokens=4)
        p_attn = count_trainable_params(m_attn)
        p_gdn = count_trainable_params(m_gdn)
        p_symp = count_trainable_params(m_symp)
        self.assertLess(abs(p_gdn - p_attn) / float(p_attn), 0.01)
        self.assertLess(abs(p_symp - p_attn) / float(p_attn), 0.01)

    def test_06_study_results_json_reproducibility_and_finiteness(self) -> None:
        self.assertTrue(RESULTS_PATH.is_file())
        raw = RESULTS_PATH.read_bytes()
        self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
        self.assertNotIn(b"\r\n", raw)
        text = raw.decode("utf-8")
        data = json.loads(text, object_pairs_hook=unique_object_hook)
        check_finite_json(data, "study_results.json")

        self.assertEqual(data["study_tag"], STUDY_TAG)
        self.assertEqual(data["schema_version"], STUDY_SCHEMA_VERSION)
        self.assertEqual(data["runtime"]["torch_num_threads"], 1)

        # Exact reproducibility check on Task A (deterministic seeded CPU).
        ta_rerun = run_task_a_benchmark(seeds=(11, 22, 33), steps=80)
        ta_saved = data["task_a"]
        self.assertEqual(
            ta_rerun["algebraic_theorem_checks"],
            ta_saved["algebraic_theorem_checks"],
        )
        for mode in ("sym_dot_equivariant", "sym_dot_tied", "unconstrained_dot", "symplectic_skew"):
            self.assertAlmostEqual(
                ta_rerun["one_layer_raw_blocks_haar_u3"][mode]["mean_test_acc"],
                ta_saved["one_layer_raw_blocks_haar_u3"][mode]["mean_test_acc"],
                places=12,
            )
            self.assertAlmostEqual(
                ta_rerun["one_layer_raw_blocks_haar_u3"][mode]["mean_conjugation_flip_rate"],
                ta_saved["one_layer_raw_blocks_haar_u3"][mode]["mean_conjugation_flip_rate"],
                places=12,
            )

        # Exact step-1 gradient SNR & alpha-saddle-escape reproducibility for Task B seed 101.
        cfg = TaskBConfig()
        snr_batch = build_task_b_pool(cfg.batch_size, seed=cfg.base_data_seed + 888881)
        torch.manual_seed(101)
        m_symp = BiPrefixSymplecticGDN(d_model=cfg.d_model, n_heads=cfg.n_heads, n_pause_tokens=cfg.n_pause_tokens)
        snr_got = _compute_gradient_snr(
            m_symp,
            snr_batch[0],
            snr_batch[1],
            snr_batch[2],
            snr_batch[3],
            cfg.aux_hop_weight,
            cfg.grad_snr_microbatches,
        )
        saved_s101 = data["task_b"]["models"]["biprefix_symplectic_gdn"]["per_seed"][0]
        self.assertAlmostEqual(snr_got, saved_s101["step1_grad_snr"], places=7)
        self.assertGreater(saved_s101["step1_alpha_grad_norm"], 0.0)
        self.assertEqual(len(data["task_b"]["parameter_parity_table"]), 3)

    def test_07_pure_lf_hygiene_and_sha256sums_format(self) -> None:
        double_bs = chr(92) * 2
        files = sorted(
            p for p in PKG_DIR.rglob("*") if p.is_file() and "__pycache__" not in p.parts
        )
        self.assertGreaterEqual(len(files), 7)
        for path in files:
            raw = path.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM found in {path.name}")
            self.assertNotIn(b"\r\n", raw, f"CRLF found in {path.name}")
            text = raw.decode("utf-8")
            self.assertNotIn(double_bs, text, f"Double backslash found in {path.name}")
            rel = path.relative_to(REPO_ROOT).as_posix()
            scan_file_hygiene(REPO_ROOT, rel)

        sums_path = PKG_DIR / "SHA256SUMS"
        if sums_path.is_file():
            lines = sums_path.read_text(encoding="utf-8").splitlines()
            expected_rels = sorted(
                p.relative_to(PKG_DIR).as_posix()
                for p in files
                if p.name != "SHA256SUMS"
            )
            seen_rels: list[str] = []
            for line in lines:
                digest, rel = line.split("  ", 1)
                self.assertEqual(len(digest), 64)
                got = hashlib.sha256((PKG_DIR / rel).read_bytes()).hexdigest()
                self.assertEqual(got, digest, f"SHA-256 mismatch for {rel}")
                seen_rels.append(rel)
            self.assertEqual(seen_rels, expected_rels)


if __name__ == "__main__":
    unittest.main()
