"""Fast deterministic unit tests for C5 byte-exact panel, frontend collision, and binomial gates."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

import numpy as np
import torch

REPO_ROOT = Path(__file__).resolve().parents[3]
PKG_ROOT = Path(__file__).resolve().parents[1]
for p in (str(REPO_ROOT), str(PKG_ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

from research.stage14_open_signal.iq_frontend import AcquisitionMetadata, ReversibleIQFrontend  # noqa: E402
from c5_blind.c5_host_runner import (  # noqa: E402
    canon_zero_f32,
    exact_binom_lower_tail,
    exact_binom_upper_tail,
    exact_one_sided_95_fail_upper,
)
from c5_blind.c5_panel import (  # noqa: E402
    PAGE_SAMPLES,
    build_all_panels,
    exact_pointwise_power_equal,
    make_global_phase_rotated_copy,
    raw_cross_burst_im,
)


class TestC5BlindContract(unittest.TestCase):
    def test_panels_disjoint_and_pointwise_power_exact(self) -> None:
        panels = build_all_panels(n_clean_dev=2, n_icl_calib=2, n_blind_main=8, snr_db=10.0)
        for split_name, roots in panels.items():
            for r in roots:
                self.assertTrue(r.pointwise_power_exact_equal, f"{split_name}/{r.root_id}")
                self.assertTrue(exact_pointwise_power_equal(r.page_pos, r.page_neg))
                self.assertGreater(r.raw_im_pos, 0.0)
                self.assertLess(r.raw_im_neg, 0.0)
                rot_p = make_global_phase_rotated_copy(r.page_pos, 1.234)
                rot_n = make_global_phase_rotated_copy(r.page_neg, 1.234)
                self.assertGreater(raw_cross_burst_im(rot_p, r.start_a, r.start_b, r.burst_len), 0.0)
                self.assertLess(raw_cross_burst_im(rot_n, r.start_a, r.start_b, r.burst_len), 0.0)

    def test_power_only_frontend_byte_identical_and_full_inverse_exact(self) -> None:
        panels = build_all_panels(n_clean_dev=1, n_icl_calib=1, n_blind_main=3, snr_db=10.0)
        roots = panels["blind_main"]
        fe_full = ReversibleIQFrontend(hidden_size=896, beta_init=0.5, learn_beta=False, ablation_mode="full", seed=14001).eval()
        fe_pow = ReversibleIQFrontend(hidden_size=896, beta_init=0.5, learn_beta=False, ablation_mode="power_only", seed=14001).eval()
        meta = AcquisitionMetadata(sample_rate_hz=8e6, valid_samples=PAGE_SAMPLES, is_calibrated=False)

        pos_batch = np.stack([r.page_pos for r in roots], axis=0)
        neg_batch = np.stack([r.page_neg for r in roots], axis=0)
        with torch.no_grad():
            ep_p = canon_zero_f32(fe_pow(pos_batch, meta))
            ep_n = canon_zero_f32(fe_pow(neg_batch, meta))
            self.assertEqual(ep_p.numpy().tobytes(), ep_n.numpy().tobytes())

            ef_p = canon_zero_f32(fe_full(pos_batch, meta))
            ef_n = canon_zero_f32(fe_full(neg_batch, meta))
            self.assertNotEqual(ef_p.numpy().tobytes(), ef_n.numpy().tobytes())
            rec_p = fe_full.reconstruct_raw_from_embeddings(ef_p).numpy()
            rec_n = fe_full.reconstruct_raw_from_embeddings(ef_n).numpy()
            for i, r in enumerate(roots):
                self.assertGreater(raw_cross_burst_im(rec_p[i], r.start_a, r.start_b, r.burst_len), 0.0)
                self.assertLess(raw_cross_burst_im(rec_n[i], r.start_a, r.start_b, r.burst_len), 0.0)

    def test_exact_binomial_gates_match_dot_contract(self) -> None:
        self.assertAlmostEqual(exact_binom_upper_tail(30, 32, 0.80), 0.03169, places=4)
        self.assertAlmostEqual(exact_binom_lower_tail(21, 32, 0.80), 0.04109, places=4)
        self.assertAlmostEqual(exact_one_sided_95_fail_upper(32, 32), 0.08939, places=4)


if __name__ == "__main__":
    unittest.main()
