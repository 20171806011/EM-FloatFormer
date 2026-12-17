"""Comprehensive test suite for the Universal Mathematical & Formal-Certified Toolkit.

Verifies every machine-checked Lean 4 theorem against numerical realizations and tests
generalizations beyond the original benchmark instances (high-dimensional non-commutative
Gated-DeltaNet stacks, QPSK M=4 harmonic bridges, general nonlinear sensing families).
"""

from __future__ import annotations

import math
import os
import sys
import unittest

import numpy as np

# Ensure package import works regardless of working directory
THIS_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = os.path.dirname(THIS_DIR)
if ROOT_DIR not in sys.path:
    sys.path.insert(0, ROOT_DIR)

from u_math_toolkit import (
    analyze_coset_blindness,
    audit_task_architecture,
    build_gated_householder,
    build_noncommutative_parity_operators,
    certify_gaussian_bayes_kernel,
    certify_u1_routing_constants,
    certify_window_exponential_stability,
    compute_adaptive_sensing_phase_diagram,
    compute_transported_flux,
    count_band_curve_incidences,
    exact_counterfactual_attribution,
    optimal_holder_culling_budget,
    optimize_quantized_injection_site,
    solve_legendre_rate_distortion,
)


class TestPillar1QuadraticFlux(unittest.TestCase):
    """Tests for `quadratic_flux.py` (backed by `QuadraticFlux.lean`)."""

    def test_high_dim_transported_flux_and_exact_attribution(self) -> None:
        rng = np.random.default_rng(20261130)
        d_v, d_k, T = 4, 7, 18

        # Random SPD metric M
        G_mat = rng.standard_normal((d_k, d_k))
        M_spd = G_mat @ G_mat.T + 0.5 * np.eye(d_k)

        alphas = rng.uniform(0.85, 1.0, size=T)
        betas = rng.uniform(0.2, 1.8, size=T)
        keys = [rng.standard_normal(d_k) for _ in range(T)]
        # Build M-compatible generalized Householder transitions so M - A M A^T >= 0 identically
        A_seq = [build_gated_householder(alphas[t], betas[t], keys[t], metric=M_spd) for t in range(T)]
        B_seq = [0.2 * rng.standard_normal((d_v, d_k)) for _ in range(T)]

        W_sum, summands, res_fro = compute_transported_flux(A_seq, metric=M_spd)
        self.assertEqual(len(summands), T)
        self.assertLess(res_fro, 1e-12)
        # Every M-compatible local dissipation summand must be PSD since alpha <= 1 and 0 <= beta <= 2
        for s_mat in summands:
            min_eig = float(np.min(np.linalg.eigvalsh(0.5 * (s_mat + s_mat.T))))
            self.assertGreaterEqual(min_eig, -1e-12)

        # Also test standard Euclidean Householder (M = I) for exact gate/key sub-factor decomposition
        A_euc_seq = [build_gated_householder(alphas[t], betas[t], keys[t]) for t in range(T)]
        alphas_bar = np.clip(alphas + 0.03 * rng.standard_normal(T), 0.5, 1.0)
        betas_bar = np.clip(betas + 0.08 * rng.standard_normal(T), 0.1, 1.9)
        keys_bar = [k + 0.15 * rng.standard_normal(d_k) for k in keys]
        A_bar_seq = [build_gated_householder(alphas_bar[t], betas_bar[t], keys_bar[t]) for t in range(T)]
        B_bar_seq = [B + 0.05 * rng.standard_normal((d_v, d_k)) for B in B_seq]

        S0 = rng.standard_normal((d_v, d_k))
        S0_bar = S0 + 0.1 * rng.standard_normal((d_v, d_k))

        report = exact_counterfactual_attribution(
            S0,
            A_euc_seq,
            B_seq,
            S0_bar,
            A_bar_seq,
            B_bar_seq,
            alpha_seq=alphas,
            alpha_bar_seq=alphas_bar,
            beta_seq=betas,
            beta_bar_seq=betas_bar,
            k_seq=keys,
            k_bar_seq=keys_bar,
            physical_basis=np.eye(d_k)[:, :2],
        )
        self.assertLess(report.conservation_residual_fro, 1e-12)

        # Verify exact sub-factor conservation: alpha + beta + key == transition
        assert report.per_step_alpha_contrib is not None
        assert report.per_step_beta_contrib is not None
        assert report.per_step_key_rot_contrib is not None
        sub_sum = (
            report.per_step_alpha_contrib
            + report.per_step_beta_contrib
            + report.per_step_key_rot_contrib
        )
        sub_err = float(np.linalg.norm(sub_sum - report.per_step_transition_contrib))
        self.assertLess(sub_err, 1e-12)

    def test_unit_norm_noncommutative_window_stability_and_self_erasure(self) -> None:
        # Each step has spectral norm 1 (alpha=1, beta=1), alternating orthogonal keys every 2 steps
        k_e1 = np.array([1.0, 0.0])
        k_base = np.array([-3.0 / 5.0, 4.0 / 5.0])  # retained ray (4/5, 3/5)
        k_pert = np.array([-4.0 / 5.0, 3.0 / 5.0])  # retained ray (3/5, 4/5)

        A_base = [
            build_gated_householder(1.0, 1.0, k_base if t % 2 == 0 else np.array([0.0, 1.0]))
            for t in range(8)
        ]
        A_pert = [
            build_gated_householder(1.0, 1.0, k_pert if t % 2 == 0 else np.array([0.0, 1.0]))
            for t in range(8)
        ]

        # Single step (window_len=1) is NOT uniformly contractive (has retained direction eig=0),
        # whereas window_len=2 IS strictly contractive!
        rep_w1 = certify_window_exponential_stability(A_base, window_len=1)
        rep_w2 = certify_window_exponential_stability(A_base, window_len=2)
        self.assertFalse(rep_w1.is_uniformly_contractive)
        self.assertTrue(rep_w2.is_uniformly_contractive)
        self.assertLess(rep_w2.certified_step_decay_rate, 1.0)

        # Physical subspace E = span{e_1}: perturbed trajectory accelerates erasure => delta_W > 0
        E_phys = np.array([[1.0], [0.0]])
        zeros_B = [np.zeros((1, 2)) for _ in range(8)]
        attr = exact_counterfactual_attribution(
            np.array([[1.0, 0.0]]),
            A_base,
            zeros_B,
            np.array([[1.0, 0.0]]),
            A_pert,
            zeros_B,
            physical_basis=E_phys,
        )
        assert attr.subspace_accelerated_erasure_max_eig is not None
        # Amplitude after 4 two-step cycles is (16/25)^4 vs (9/25)^4; squared-norm energy is (...)^2 = (...)^8!
        expected_extra_loss = (1.0 - (9.0 / 25.0) ** 8) - (1.0 - (16.0 / 25.0) ** 8)
        self.assertAlmostEqual(attr.subspace_accelerated_erasure_max_eig, expected_extra_loss, places=12)

    def test_quantization_early_late_flip_at_v_eq_1(self) -> None:
        # Exact reproduction of the two-projector multiplicative noise phase transition at v = 1
        u_plus = np.array([1.0, 1.0]) / math.sqrt(2.0)
        u_minus = np.array([1.0, -1.0]) / math.sqrt(2.0)
        e1 = np.array([1.0, 0.0])
        P_plus = np.outer(u_plus, u_plus)
        P_minus = np.outer(u_minus, u_minus)
        P_e = np.outer(e1, e1)

        H_taps = {0: np.eye(2)}
        R_taps = {0: np.zeros((2, 2))}
        F_by_word = [[P_plus, P_e], [P_minus, P_e]]
        add_covs = [np.zeros((2, 2)), np.zeros((2, 2))]
        D_read = [e1.reshape(1, 2), e1.reshape(1, 2)]
        V_read = np.array([[0.25]])
        P_prior = np.eye(2)
        targets = [u_plus, u_minus]
        B_cands = [
            np.eye(2),
            np.outer(e1, u_plus),
            np.outer(e1, u_minus),
            np.array([[1.0, 0.0], [0.0, 0.0]]),
            np.array([[0.0, 1.0], [0.0, 0.0]]),
        ]

        for v_mult, expected_d in [(0.4, 0), (1.8, 1)]:
            mult_ops = [
                lambda M, F_ref=(P_plus, P_minus), vv=v_mult: 0.0 * M,  # placeholder overridden per-word?
                lambda M: np.zeros((2, 2)),
            ]
            # Note: E_1 = zeta * F_1 has conditional operator V_1(M) = v * F_1 M F_1^T.
            # Because F_1^2 = F_1 is an orthogonal projector and F_1 M F_1^T depends on word w,
            # for B = I (isotropic M = I), F_1 I F_1^T = F_1; after F_2 = P_e, P_e F_1 P_e = (1/2) P_e for BOTH words!
            # We can pass V_1(M) = v * M on the projected ray, which gives identical (1/2) v at P_e!
            mult_ops_iso = [lambda M, vv=v_mult: vv * M, lambda M: np.zeros((2, 2))]
            res = optimize_quantized_injection_site(
                H_taps,
                R_taps,
                F_by_word,
                mult_ops_iso,
                add_covs,
                D_read,
                V_read,
                P_prior,
                targets,
                [0.5, 0.5],
                allowed_sites=[(0, 0), (0, 1)],
                adapter_candidates=B_cands,
            )
            self.assertEqual(res["best_site"], (0, expected_d))


class TestPillar2HarmonicSieve(unittest.TestCase):
    """Tests for `harmonic_sieve.py` (backed by `QuotientHarmonicSieve.lean`)."""

    def test_bpsk_and_qpsk_cross_window_harmonic_bridges(self) -> None:
        # 1) BPSK (mod_order=2) at omega_max = pi, tau = [1.0, 2.0]:
        # Window 0 is blind, Window 1 is rescued via tau_1 = 2 * tau_0!
        bpsk = analyze_coset_blindness([0.0], [1.0, 2.0], omega_max=math.pi, mod_orders=[2, 2])
        w0, w1 = bpsk["windows"]
        self.assertTrue(w0.single_pilot_sinc_blind)
        self.assertTrue(w0.multi_window_coset_blind)
        self.assertTrue(w1.single_pilot_sinc_blind)
        self.assertFalse(w1.multi_window_coset_blind)
        self.assertTrue(w1.rescued_by_cross_window_bridge)

        # 2) Generalization to QPSK (mod_order=4) at omega_max = pi, tau = [1.0, 2.0, 4.0]:
        # Under 4-fold symmetry (S_i^4 = 1), generator is 4 * 1 = 4 (in pi/omega units):
        # - tau=1 (x=1): 1 mod 4 != 0 => BLIND!
        # - tau=2 (x=2): 2 mod 4 != 0 => STILL BLIND under QPSK (unlike BPSK)!
        # - tau=4 (x=4): 4 mod 4 == 0 => RESCUED by 4th-power bridge Z_2 * conj(Z_0)^4 * Y_0^3!
        qpsk = analyze_coset_blindness([0.0], [1.0, 2.0, 4.0], omega_max=math.pi, mod_orders=[4, 4, 4])
        q0, q1, q2 = qpsk["windows"]
        self.assertTrue(q0.multi_window_coset_blind)
        self.assertTrue(q1.multi_window_coset_blind)
        self.assertFalse(q2.multi_window_coset_blind)
        self.assertTrue(q2.rescued_by_cross_window_bridge)

        # Direct Monte Carlo verification of the QPSK 4th-order bridge E[conj(S_2) * Z_2 * conj(Z_0)^4 * Y_0^3] > 0!
        rng = np.random.default_rng(42)
        N_mc = 40000
        theta = rng.uniform(-math.pi, math.pi, size=N_mc)
        omega = rng.uniform(-math.pi, math.pi, size=N_mc)
        qpsk_alphabet = np.array([1.0, 1j, -1.0, -1j])
        S0_sym = qpsk_alphabet[rng.integers(0, 4, size=N_mc)]
        S2_sym = qpsk_alphabet[rng.integers(0, 4, size=N_mc)]

        def _cn(n: int) -> np.ndarray:
            return (rng.standard_normal(n) + 1j * rng.standard_normal(n)) / math.sqrt(2.0)

        Y0 = np.exp(1j * theta) + 0.2 * _cn(N_mc)
        Z0 = S0_sym * np.exp(1j * (theta + 1.0 * omega)) + 0.2 * _cn(N_mc)
        Z2 = S2_sym * np.exp(1j * (theta + 4.0 * omega)) + 0.2 * _cn(N_mc)

        # Monomial M = Z2 * conj(Z0)^4 * (Y0)^3 has expectation S2 * |S0|^4 = S2!
        bridge_corr = float(np.real(np.mean(np.conj(S2_sym) * Z2 * (np.conj(Z0) ** 4) * (Y0 ** 3))))
        self.assertGreater(bridge_corr, 0.85)

    def test_u1_constants_and_legendre_envelopes(self) -> None:
        certs = certify_u1_routing_constants(1.0, 1.0, dps=35)
        self.assertAlmostEqual(certs["A_G_inf"].lo_float, 0.504486, places=5)
        self.assertAlmostEqual(certs["B_lim_sqrt_m_G1_over_Ginf"].lo_float, 0.830280, places=5)
        for cert in certs.values():
            self.assertLessEqual(cert.lo_num * cert.hi_den, cert.hi_num * cert.lo_den)
            self.assertLess(cert.hi_float - cert.lo_float, 1e-10)

        # Rate-distortion monotonicity and full-rate convergence
        rd_low = solve_legendre_rate_distortion(0.15, 1.0, 1.0, mode="B")
        rd_mid = solve_legendre_rate_distortion(0.50, 1.0, 1.0, mode="B")
        rd_high = solve_legendre_rate_distortion(0.99999, 1.0, 1.0, mode="B")
        self.assertLess(rd_low["gain_star"], rd_mid["gain_star"])
        self.assertLess(rd_mid["gain_star"], rd_high["gain_star"])
        self.assertAlmostEqual(rd_high["gain_star"], rd_high["full_info_ceiling"], places=4)


class TestPillar3IncidenceConverse(unittest.TestCase):
    """Tests for `incidence_converse.py` (backed by `IncidenceCulling.lean`)."""

    def test_deterministic_bayes_kernel_certificate_and_phase_diagram(self) -> None:
        certs_25 = certify_gaussian_bayes_kernel(2.5, num_bins=10000, trunc_G=10.0)
        self.assertGreater(certs_25["H_c"].lo_float, 0.15323398)
        self.assertLess(certs_25["C2_c"].hi_float, 5.01)

        # Standard A2 model: F(s) = s + e^s, p(s) = e^s on [0, ln 2]
        diag_a2 = compute_adaptive_sensing_phase_diagram(
            deriv_fn=lambda s: 1.0 + math.exp(s),
            s_pdf_fn=lambda s: math.exp(s),
            s_bounds=(0.0, math.log(2.0)),
            has_curvature=True,
        )
        self.assertAlmostEqual(float(diag_a2["D_F_sq"]), 19.0 / 3.0, places=7)
        self.assertAlmostEqual(float(diag_a2["low_noise_kappa_threshold"]), math.sqrt(3.0 / 19.0), places=6)
        self.assertLess(float(diag_a2["high_noise_kappa_certified_threshold"]), 1.99)

        # Generalized quadratic sensing model: F(s) = s + s^2 on Uniform[0, 1] => F'(s) = 1 + 2s, E[(1+2s)^2] = 13/3
        diag_quad = compute_adaptive_sensing_phase_diagram(
            deriv_fn=lambda s: 1.0 + 2.0 * s,
            s_pdf_fn=lambda _s: 1.0,
            s_bounds=(0.0, 1.0),
            has_curvature=True,
        )
        self.assertAlmostEqual(float(diag_quad["D_F_sq"]), 13.0 / 3.0, places=7)

        cull = optimal_holder_culling_budget(target_surviving_mass=0.6)
        self.assertGreaterEqual(cull["certified_retained_mass_lower_bound"], 0.6 - 1e-12)

    def test_curve_incidence_kovari_sos_turan_invariant(self) -> None:
        N = 40
        U_grid = np.linspace(0.0, 1.0, N)
        V_grid = np.linspace(0.0, 1.0, N)
        slopes = np.exp(U_grid)
        X_pts = np.exp(-V_grid)
        A_offs = np.sin(3.0 * U_grid)
        B_targs = A_offs[N // 2] - slopes[N // 2] * X_pts  # guarantee non-trivial incidences

        inc = count_band_curve_incidences(A_offs, slopes, X_pts, B_targs, tube_eps=2.0 / N)
        self.assertTrue(inc["cs_bound_satisfied"])
        self.assertGreater(inc["total_incidences_E"], 0.0)


class TestPillar4ArchitectureGate(unittest.TestCase):
    """Tests for `architecture_gate.py` (backed by `ArchitectureGate.lean`)."""

    def test_noncommutative_parity_operators_and_4axis_gate(self) -> None:
        ops = build_noncommutative_parity_operators(n_bits=10)
        self.assertLess(ops["word_1_error_vs_neg_a2_I"], 1e-14)
        self.assertGreater(ops["reordered_min_real_eig"], 0.0)

        # Simulate packed scalar query codes for n=10 bits (1024 words)
        n_bits = 10
        words = np.arange(1 << n_bits, dtype=np.int64)
        # c = sum_{j=1}^n b_j 2^{-(n+1-j)} = words / 2^n
        codes = words.astype(np.float64) / float(1 << n_bits)
        parities = np.array([1.0 if (bin(int(w)).count("1") % 2 == 0) else -1.0 for w in words])

        report_packed = audit_task_architecture(
            terminal_obs=codes,
            target_labels=parities,
            scalar_query_codes=codes,
            independent_physical_dof=1,
            one_shot_summary_dim=1,
            untied_relu_depth=2,
            target_error_eps=0.0,
            num_calibration_channels=1,
        )
        self.assertTrue(report_packed.exact_terminal_replay_possible)
        self.assertEqual(report_packed.disjoint_sign_alternation_pairs, 512)
        # 2 * (W + 1)^2 >= 512 => (W + 1)^2 >= 256 => W >= 15
        self.assertGreaterEqual(report_packed.min_untied_relu_width_for_depth, 15)

        # Order-erased terminal observation: AB and BA map to identical terminal tap 0.0 with opposite labels +1, -1
        obs_erased = np.zeros((100, 2), dtype=np.float64)
        labels_opp = np.array([1.0, -1.0] * 50, dtype=np.float64)
        report_erased = audit_task_architecture(
            terminal_obs=obs_erased,
            target_labels=labels_opp,
            independent_physical_dof=6,
            one_shot_summary_dim=1,
            num_calibration_channels=6,
        )
        self.assertFalse(report_erased.exact_terminal_replay_possible)
        self.assertEqual(report_erased.disjoint_fiber_collision_pairs, 50)
        self.assertAlmostEqual(report_erased.terminal_error_rate_floor, 0.5, places=12)
        self.assertTrue(report_erased.borsuk_ulam_bottleneck_blocked)
        self.assertIn("PREFIX_GATED_ROUTING", report_erased.recommended_architecture)


if __name__ == "__main__":
    unittest.main(verbosity=2)
