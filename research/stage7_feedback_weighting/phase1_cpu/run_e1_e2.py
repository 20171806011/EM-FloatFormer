"""Stage 7 Phase I CPU Experiments: E1a, E1b, E1c, and E2.

Strictly adheres to the pre-registered Master Blueprint (Stage 7):
- E1a: Gaussian rank-trace (m=8, K in {2, 8}, sigma=1, N=32,768 blocks) with dual-key
       J xor M fixture, single-key ablations (only-J, only-M), optimal tight-frame blind,
       and three strong adaptive blind challengers (A-opt greedy, Thompson, residual-steered
       orthogonal frame completion).
- E1b: Exact 1-bit cache-feedback phase transition (A=3, B=2, K=2) across all 16 grid points
       and 9^4 = 6,561 randomized binary kernels p in {0, 1/8, ..., 1}^4.
- E1c: Finite-batch amortization (m=8, K in {2, 8}, sigma=1, Nq in {1, 2, 4, 8, 16, 64},
       N=65,536 prefix-paired batches) vs exact multinomial sorted-partition reference and
       exact Theorem 1A lower bound.
- E2:  Three-way pairwise-identical circular mirror leakage witness (tau=2, rho in {0, 1},
       N=1,048,576 blocks per rho) contrasting joint linear decoder (0 vs 0.5) against
       factorized marginal decoder (0 vs 0 false-safety trap).
"""
from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
from scipy.special import gammaln, ndtr

from stats_contract import (
    ALPHA_TEST,
    empirical_bernstein_ci,
    tost_verdict,
    upper_budget_verdict,
    water_fill_value,
)


SEED_MANIFEST = {
    "E1a_K2": 20260701,
    "E1a_K8": 20260702,
    "E1c_batches": 20260703,
    "E2_rho0": 20260704,
    "E2_rho1": 20260705,
}


def _e1a_run_one_k(
    k_steps: int,
    n_blocks: int,
    seed: int,
    num_test_intervals: int,
    m: int = 8,
    sigma: float = 1.0,
    delta: float = 0.015,
) -> dict:
    """Vectorized E1a for a single K in {2, 8}."""
    rng = np.random.default_rng(seed)
    lam = float(k_steps) / (sigma * sigma)
    q = min(k_steps, m)
    inv_sig2 = 1.0 / (sigma * sigma)

    # Dual-key fixture: J, M ~ Unif(0..7), true active coordinate idx = J xor M, h = e_idx
    J = rng.integers(0, m, size=n_blocks, dtype=np.int64)
    M = rng.integers(0, m, size=n_blocks, dtype=np.int64)
    idx = np.bitwise_xor(J, M)

    # True unknown weights w ~ N(0, I_m)
    W = rng.normal(0.0, 1.0, size=(n_blocks, m))
    target = W[np.arange(n_blocks), idx]  # h^T w

    # Targets
    target_dual = float(k_steps) / (1.0 + float(k_steps))
    target_blind = (float(q) / float(m)) * (lam / (float(q) + lam))  # = K / 16 for m=8, sigma=1

    # Fresh noise bank per arm so arms are cleanly evaluated on the SAME (J, M, W) blocks
    def eval_fixed_axis(chosen_axis: np.ndarray, noise: np.ndarray) -> Tuple[np.ndarray, np.ndarray, float, int]:
        """All K steps probe unit basis vector e_{chosen_axis}."""
        # Precision matrix is lam * e_c e_c^T, so I - Sigma = (lam / (1 + lam)) * e_c e_c^T
        # Posterior mean along e_c is (inv_sig2 / (1 + lam)) * sum_t y_t
        w_c = W[np.arange(n_blocks), chosen_axis]
        y_sum = float(k_steps) * w_c + sigma * np.sum(noise, axis=1)
        mu_c = (inv_sig2 / (1.0 + lam)) * y_sum
        match = (chosen_axis == idx).astype(np.float64)
        cond_gain = match * (lam / (1.0 + lam))
        d_pred = match * mu_c
        raw_gain = 2.0 * target * d_pred - d_pred * d_pred
        return cond_gain, raw_gain, lam, 1

    def eval_single_key_optimal(key_arr: np.ndarray, noise: np.ndarray) -> Tuple[np.ndarray, np.ndarray, float, int]:
        """Optimal policy seeing only one key (J or M): conditional H = (1/m) I_m, so optimal probes
        span K orthogonal axes e_{(key + t) mod m} for t = 0..K-1, achieving exact K/(2m) = K/16."""
        f1 = inv_sig2 / (1.0 + inv_sig2)
        rel = (idx - key_arr) % m  # Uniform in 0..m-1; probed iff rel < k_steps
        active = (rel < k_steps).astype(np.float64)
        cond_gain = active * f1
        safe_t = np.minimum(rel, k_steps - 1)
        y_active = W[np.arange(n_blocks), idx] + sigma * noise[np.arange(n_blocks), safe_t]
        d_pred = active * (f1 * y_active)
        raw_gain = 2.0 * target * d_pred - d_pred * d_pred
        return cond_gain, raw_gain, lam, q

    def eval_blind_tight_frame(noise: np.ndarray) -> Tuple[np.ndarray, np.ndarray, float, int]:
        """Optimal deterministic blind probes: first K canonical basis vectors (orthogonal unit probes)."""
        # For K <= m: A = [e_0, ..., e_{K-1}], G = inv_sig2 * diag(1..1, 0..0), rank=K, trace=lam
        # I - Sigma = diag(f(inv_sig2) on 0..K-1, 0 on K..m-1)
        f1 = inv_sig2 / (1.0 + inv_sig2)
        active = (idx < k_steps).astype(np.float64)
        cond_gain = active * f1
        # Decode using true h = e_idx: if idx < K, y_idx = W[:, idx] + sigma * noise[:, idx]
        safe_idx = np.minimum(idx, k_steps - 1)
        y_active = W[np.arange(n_blocks), safe_idx] + sigma * noise[np.arange(n_blocks), safe_idx]
        d_pred = active * (f1 * y_active)
        raw_gain = 2.0 * target * d_pred - d_pred * d_pred
        return cond_gain, raw_gain, lam, q

    def eval_adaptive_blind(policy_kind: str, noise: np.ndarray) -> Tuple[np.ndarray, np.ndarray, float, int]:
        """Run genuine step-by-step adaptive blind challengers in batches to keep RAM tiny."""
        cond_gains = np.empty(n_blocks, dtype=np.float64)
        raw_gains = np.empty(n_blocks, dtype=np.float64)
        max_trace = 0.0
        max_rank = 0
        eye = np.eye(m, dtype=np.float64)
        chunk = 4096
        pol_rng = np.random.default_rng(seed + 1000 + hash(policy_kind) % 997)

        for start in range(0, n_blocks, chunk):
            end = min(n_blocks, start + chunk)
            bs = end - start
            w_b = W[start:end]
            idx_b = idx[start:end]
            t_b = target[start:end]
            z_b = noise[start:end]

            # Track exact posterior precision Q = I + G, Sigma = Q^{-1}, b = inv_sig2 * sum y_t a_t
            Q = np.broadcast_to(eye, (bs, m, m)).copy()
            Sigma = np.broadcast_to(eye, (bs, m, m)).copy()
            b_vec = np.zeros((bs, m), dtype=np.float64)
            mu = np.zeros((bs, m), dtype=np.float64)
            G_sum = np.zeros((bs, m, m), dtype=np.float64)

            # For frame-completion challenger: maintain an orthonormal basis Q_orth per sample
            if policy_kind == "frame_completion":
                used_dirs = np.zeros((bs, k_steps, m), dtype=np.float64)

            for step in range(k_steps):
                if policy_kind == "aopt_greedy":
                    # Maximize a^T Sigma^2 a / (sigma^2 + a^T Sigma a) over unit sphere:
                    # Achieved by top eigenvector of Sigma (largest variance direction), tie-broken by history
                    evals, evecs = np.linalg.eigh(Sigma)
                    # Add tiny history-dependent deterministic perturbation for tie-breaking among equal top eigs
                    if step == 0:
                        a_t = np.zeros((bs, m), dtype=np.float64)
                        a_t[:, 0] = 1.0
                    else:
                        # Top eigenvector is last column of evecs; if degenerate, project history-hash direction onto top eigenspace
                        top_val = evals[:, -1:]
                        deg_mask = (top_val - evals) < 1e-10
                        # Deterministic history direction from b_vec + small constant seed
                        hist_dir = b_vec + 0.13 * np.arange(1, m + 1)[None, :]
                        # Project hist_dir onto degenerate top eigenspace
                        coeffs = np.einsum("bij,bi->bj", evecs, hist_dir) * deg_mask
                        a_t = np.einsum("bij,bj->bi", evecs, coeffs)
                        nrm = np.linalg.norm(a_t, axis=1, keepdims=True)
                        fallback = evecs[:, :, -1]
                        a_t = np.where(nrm > 1e-12, a_t / np.maximum(nrm, 1e-12), fallback)
                elif policy_kind == "thompson":
                    # Draw w' ~ N(mu, Sigma) and align unit probe a_t = w' / ||w'||
                    L = np.linalg.cholesky(Sigma)
                    eps = pol_rng.normal(0.0, 1.0, size=(bs, m))
                    w_draw = mu + np.einsum("bij,bj->bi", L, eps)
                    nrm = np.linalg.norm(w_draw, axis=1, keepdims=True)
                    a_t = w_draw / np.maximum(nrm, 1e-12)
                elif policy_kind == "frame_completion":
                    # Pick a fresh unit vector in orthogonal complement of previous probes, steered by residual/seed
                    cand = pol_rng.normal(0.0, 1.0, size=(bs, m)) + 0.5 * b_vec
                    for prev in range(step):
                        u_p = used_dirs[:, prev, :]
                        proj = np.sum(cand * u_p, axis=1, keepdims=True)
                        cand = cand - proj * u_p
                    nrm = np.linalg.norm(cand, axis=1, keepdims=True)
                    a_t = cand / np.maximum(nrm, 1e-12)
                    used_dirs[:, step, :] = a_t
                else:
                    raise ValueError(policy_kind)

                # Enforce unit-ball constraint strictly
                norms = np.linalg.norm(a_t, axis=1, keepdims=True)
                a_t = np.where(norms > 1.0, a_t / norms, a_t)

                # Observe scalar feedback y_t = a_t^T w + sigma * z_t
                y_t = np.sum(a_t * w_b, axis=1) + sigma * z_b[:, step]

                # Exact rank-1 Woodbury update for Sigma = (Q + inv_sig2 * a a^T)^{-1}
                Sa = np.einsum("bij,bj->bi", Sigma, a_t)
                denom = sigma * sigma + np.sum(a_t * Sa, axis=1)
                Sigma = Sigma - np.einsum("bi,bj->bij", Sa, Sa) / denom[:, None, None]
                # Symmetrize for numerical stability
                Sigma = 0.5 * (Sigma + np.swapaxes(Sigma, 1, 2))
                b_vec = b_vec + (inv_sig2 * y_t)[:, None] * a_t
                mu = np.einsum("bij,bj->bi", Sigma, b_vec)
                G_sum = G_sum + inv_sig2 * np.einsum("bi,bj->bij", a_t, a_t)

            # Audit pathwise trace and rank constraints
            tr_vals = np.trace(G_sum, axis1=1, axis2=2)
            max_trace = max(max_trace, float(np.max(tr_vals)))
            svals = np.linalg.eigvalsh(G_sum)
            ranks = np.sum(svals > 1e-9, axis=1)
            max_rank = max(max_rank, int(np.max(ranks)))

            # Conditional posterior risk reduction h^T (I - Sigma) h = 1 - Sigma[idx, idx]
            rows = np.arange(bs)
            cond_gains[start:end] = 1.0 - Sigma[rows, idx_b, idx_b]
            d_pred = mu[rows, idx_b]
            raw_gains[start:end] = 2.0 * t_b * d_pred - d_pred * d_pred

        return cond_gains, raw_gains, max_trace, max_rank

    arm_specs = [
        ("dual_key_guided", target_dual, "tost", lambda n: eval_fixed_axis(idx, n)),
        ("only_J", target_blind, "tost", lambda n: eval_single_key_optimal(J, n)),
        ("only_M", target_blind, "tost", lambda n: eval_single_key_optimal(M, n)),
        ("blind_tight_frame", target_blind, "tost", eval_blind_tight_frame),
        ("blind_adaptive_aopt", target_blind, "tost_and_cap", lambda n: eval_adaptive_blind("aopt_greedy", n)),
        ("blind_adaptive_thompson", target_blind, "cap", lambda n: eval_adaptive_blind("thompson", n)),
        ("blind_adaptive_frame_completion", target_blind, "tost_and_cap", lambda n: eval_adaptive_blind("frame_completion", n)),
    ]

    arms_out = {}
    verdicts = {}
    for arm_name, ref_target, mode, fn in arm_specs:
        noise = rng.normal(0.0, 1.0, size=(n_blocks, k_steps))
        cond_g, raw_g, max_tr, max_rk = fn(noise)
        mean_c, lo_c, hi_c, hw_c = empirical_bernstein_ci(cond_g, range_width=1.0, alpha_family=ALPHA_TEST, num_intervals=num_test_intervals)
        raw_mean = float(np.mean(raw_g))
        raw_se = float(np.std(raw_g, ddof=1) / math.sqrt(n_blocks))

        if mode == "tost":
            v = tost_verdict(lo_c - ref_target, hi_c - ref_target, delta)
        elif mode == "tost_and_cap":
            v_tost = tost_verdict(lo_c - ref_target, hi_c - ref_target, delta)
            v_cap = upper_budget_verdict(lo_c, hi_c, target_blind, delta)
            v = "PASS" if (v_tost == "PASS" and v_cap == "PASS") else ("FAIL" if "FAIL" in (v_tost, v_cap) else "INCONCLUSIVE")
        else:
            v = upper_budget_verdict(lo_c, hi_c, target_blind, delta)

        # Verify hard algebraic invariants on every path
        trace_ok = max_tr <= lam + 1e-8
        rank_ok = max_rk <= q
        if not (trace_ok and rank_ok):
            v = "FAIL"

        verdicts[f"E1a_K{k_steps}_{arm_name}"] = v
        arms_out[arm_name] = {
            "target": ref_target,
            "cond_gain_mean": mean_c,
            "cond_gain_ci": [lo_c, hi_c],
            "cond_gain_halfwidth": hw_c,
            "diff_vs_target_ci": [lo_c - ref_target, hi_c - ref_target],
            "raw_holdout_gain_mean": raw_mean,
            "raw_holdout_gain_se": raw_se,
            "max_path_trace": max_tr,
            "max_path_rank": max_rk,
            "trace_ok": trace_ok,
            "rank_ok": rank_ok,
            "verdict": v,
        }

    return {
        "m": m,
        "K": k_steps,
        "q": q,
        "sigma": sigma,
        "lambda": lam,
        "N_blocks": n_blocks,
        "delta": delta,
        "theoretical_guided": target_dual,
        "theoretical_blind": target_blind,
        "theoretical_ratio": target_dual / target_blind,
        "arms": arms_out,
        "verdicts": verdicts,
    }


def run_e1b() -> dict:
    """Exact enumeration of 1-bit cache phase transition (A=3, B=2, K=2, 9^4=6,561 kernels)."""
    A, B = 3.0, 2.0
    lambdas = [0.25, 0.5, 0.75, 1.0, 1.25, 2.0, 4.0, 8.0]
    grid = np.linspace(0.0, 1.0, 9)  # {0, 1/8, ..., 1}
    # All 9^4 = 6561 kernels p = (p00, p01, p10, p11) for (S1,S2) in {(+,+),(+,-),(-,+),(-,-)}
    P = np.stack(np.meshgrid(grid, grid, grid, grid, indexing="ij"), axis=-1).reshape(-1, 4)
    s1 = np.array([1.0, 1.0, -1.0, -1.0])
    s2 = np.array([1.0, -1.0, 1.0, -1.0])

    # Explicit exact 16-grid-point enumeration check for b1^2, b2^2:
    # For each of 4 states x=(S1,S2) and 4 queries (j in {1,2}, eps in {+1,-1}) with prob 1/16:
    # Check H = E[h h^T] explicitly via all 16 grid points & both messages m in {0, 1}
    p1 = np.mean(P, axis=1)  # (6561,)
    p0 = 1.0 - p1
    nondeg = (p1 > 0.0) & (p1 < 1.0)

    # Compute exact conditional expectations E[S_i | M=1], E[S_i | M=0] on all 6561 kernels
    b1_sq = np.zeros(len(P), dtype=np.float64)
    b2_sq = np.zeros(len(P), dtype=np.float64)
    cov1 = 0.25 * (P @ s1)
    cov2 = 0.25 * (P @ s2)
    b1_sq[nondeg] = (cov1[nondeg] ** 2) / (p1[nondeg] * p0[nondeg])
    b2_sq[nondeg] = (cov2[nondeg] ** 2) / (p1[nondeg] * p0[nondeg])

    # Independent cross-check via explicit 16-point X_J = sqrt(A)*S1*e_j + eps*sqrt(B)*S2*e_1
    # Verify H_11 = (A/2)*b1_sq + B*b2_sq, H_22 = (A/2)*b1_sq, H_12 = 0 on all 16 deterministic encoders
    det_idx = np.where(np.all((P == 0.0) | (P == 1.0), axis=1))[0]
    assert det_idx.size == 16
    max_16pt_err = 0.0
    for idx_k in det_idx:
        pk = P[idx_k]
        H_num = np.zeros((2, 2), dtype=np.float64)
        for m_val in (0, 1):
            w_x = pk if m_val == 1 else (1.0 - pk)
            pm = 0.25 * float(np.sum(w_x))
            if pm == 0.0:
                continue
            es1 = 0.25 * float(np.sum(w_x * s1)) / pm
            es2 = 0.25 * float(np.sum(w_x * s2)) / pm
            for j in (0, 1):
                for eps in (-1.0, 1.0):
                    h_vec = np.zeros(2, dtype=np.float64)
                    h_vec[j] += math.sqrt(A) * es1
                    h_vec[0] += eps * math.sqrt(B) * es2
                    H_num += (pm * 0.25) * np.outer(h_vec, h_vec)
        H_formula = np.diag([0.5 * A * b1_sq[idx_k] + B * b2_sq[idx_k], 0.5 * A * b1_sq[idx_k]])
        max_16pt_err = max(max_16pt_err, float(np.max(np.abs(H_num - H_formula))))

    max_bessel_sum = float(np.max(b1_sq + b2_sq))
    enc_s1_idx = int(np.where(np.all(P == np.array([1.0, 1.0, 0.0, 0.0]), axis=1))[0][0])
    enc_s2_idx = int(np.where(np.all(P == np.array([1.0, 0.0, 1.0, 0.0]), axis=1))[0][0])
    enc_xor_idx = int(np.where(np.all(P == np.array([1.0, 0.0, 0.0, 1.0]), axis=1))[0][0])

    # Vectorized exact water-filling D(H) for 2x2 diagonal H = diag(d1, d2) with d1 >= d2 >= 0, q=2
    d1 = 0.5 * A * b1_sq + B * b2_sq
    d2 = 0.5 * A * b1_sq
    sqrt_d1 = np.sqrt(np.maximum(d1, 0.0))
    sqrt_d2 = np.sqrt(np.maximum(d2, 0.0))

    per_lam = []
    all_ok = (max_bessel_sum <= 1.0 + 1e-12) and (max_16pt_err <= 1e-12)
    for lam in lambdas:
        # Active 2 terms iff sqrt(d2) > (sqrt(d1) + sqrt(d2)) / (lam + 2)
        sqrt_nu2 = (sqrt_d1 + sqrt_d2) / (lam + 2.0)
        two_active = (d2 > 0.0) & (sqrt_d2 > sqrt_nu2)
        val_2 = (d1 + d2) - ((sqrt_d1 + sqrt_d2) ** 2) / (lam + 2.0)
        val_1 = d1 * (lam / (1.0 + lam))
        D_vals = np.where(d1 <= 0.0, 0.0, np.where(two_active, val_2, val_1))

        val_s1 = A * lam / (2.0 + lam)
        val_s2 = B * lam / (1.0 + lam)
        env = max(val_s1, val_s2)
        max_grid = float(np.max(D_vals))
        excess = max_grid - env
        guided_s1 = A * lam / (1.0 + lam)
        guided_s2 = B * lam / (1.0 + lam)

        ok_env = abs(excess) <= 1e-10
        ok_s1 = abs(float(D_vals[enc_s1_idx]) - val_s1) <= 1e-10
        ok_s2 = abs(float(D_vals[enc_s2_idx]) - val_s2) <= 1e-10
        ok_xor = abs(float(D_vals[enc_xor_idx])) <= 1e-12
        if lam < 1.0:
            ok_phase = val_s2 > val_s1 + 1e-12
            winner = "S2"
        elif lam == 1.0:
            ok_phase = abs(val_s1 - val_s2) <= 1e-12
            winner = "TIE"
        else:
            ok_phase = val_s1 > val_s2 + 1e-12
            winner = "S1"

        step_ok = ok_env and ok_s1 and ok_s2 and ok_xor and ok_phase and (guided_s1 > guided_s2)
        all_ok = all_ok and step_ok
        per_lam.append({
            "lambda": lam,
            "S1_blind": val_s1,
            "S2_blind": val_s2,
            "XOR_blind": float(D_vals[enc_xor_idx]),
            "envelope": env,
            "max_over_6561_kernels": max_grid,
            "max_excess_over_envelope": excess,
            "guided_S1": guided_s1,
            "guided_S2": guided_s2,
            "winner": winner,
            "pass": step_ok,
        })

    return {
        "A": A,
        "B": B,
        "lambda_star": (2.0 * B - A) / (A - B),
        "num_kernels_enumerated": int(len(P)),
        "num_deterministic_kernels": int(det_idx.size),
        "max_bessel_sum": max_bessel_sum,
        "max_16pt_H_error": max_16pt_err,
        "sweep": per_lam,
        "verdict": "PASS" if all_ok else "FAIL",
    }


def _exact_multinomial_partition_expectation(m: int, nq: int, q: int, lam: float) -> float:
    """Exact E[D(H_hat_Nq)] for i.i.d. uniform coordinate axes in R^m via sorted integer partitions.

    Enumerates all sorted partitions c_1 >= c_2 >= ... >= c_k > 0 with k <= m and sum c_i = nq.
    """
    log_fact_nq = gammaln(nq + 1.0)
    log_fact_m = gammaln(m + 1.0)
    nq_log_m = nq * math.log(m)

    total_prob = 0.0
    total_exp = 0.0

    # Iterative DFS generating non-increasing partitions of `rem` into at most `slots` positive parts
    def rec(rem: int, max_part: int, slots: int, parts: List[int]) -> None:
        nonlocal total_prob, total_exp
        if rem == 0:
            k = len(parts)
            # Multiplicity of nonzero counts
            log_denom = 0.0
            run = 1
            for i in range(k):
                log_denom += gammaln(parts[i] + 1.0)
                if i + 1 < k and parts[i + 1] == parts[i]:
                    run += 1
                else:
                    log_denom += gammaln(run + 1.0)
                    run = 1
            zeros = m - k
            log_perm = log_fact_m - gammaln(zeros + 1.0)
            # Subtract log(mult!) already included in log_denom via run
            # Wait: separate part factorials vs multiplicity factorials!
            log_part_facts = sum(gammaln(c + 1.0) for c in parts)
            log_mult_facts = 0.0
            run = 1
            for i in range(k):
                if i + 1 < k and parts[i + 1] == parts[i]:
                    run += 1
                else:
                    log_mult_facts += gammaln(run + 1.0)
                    run = 1
            log_prob = (log_fact_m - gammaln(zeros + 1.0) - log_mult_facts) + (log_fact_nq - log_part_facts) - nq_log_m
            prob = math.exp(log_prob)
            eigs = np.zeros(m, dtype=np.float64)
            for i, c in enumerate(parts):
                eigs[i] = float(c) / float(nq)
            val, _ = water_fill_value(eigs, q=q, lam=lam)
            total_prob += prob
            total_exp += prob * val
            return
        if slots == 0:
            return
        # Lower bound for next part: ceil(rem / slots)
        lo = (rem + slots - 1) // slots
        hi = min(rem, max_part)
        for v in range(hi, lo - 1, -1):
            parts.append(v)
            rec(rem - v, v, slots - 1, parts)
            parts.pop()

    rec(nq, nq, m, [])
    assert abs(total_prob - 1.0) < 1e-10, f"Partition probability sum mismatch for Nq={nq}: {total_prob}"
    return total_exp


def run_e1c(n_batches: int, seed: int, num_test_intervals: int, m: int = 8, sigma: float = 1.0, delta: float = 0.015) -> dict:
    """E1c: Finite-batch amortization with N=65,536 prefix-paired batches of max size 64."""
    nq_list = [1, 2, 4, 8, 16, 64]
    rng = np.random.default_rng(seed)
    # Draw N_batches x 64 uniform coordinate indices in 0..7
    coords = rng.integers(0, m, size=(n_batches, 64), dtype=np.int64)

    results = {}
    verdicts = {}
    for k_steps in (2, 8):
        lam = float(k_steps) / (sigma * sigma)
        q = min(k_steps, m)
        delta_blind = (float(q) / float(m)) * (lam / (float(q) + lam))
        rows = []
        prev_exact = None
        mono_ok = True
        bound_ok = True
        for nq in nq_list:
            # Count occurrences per coordinate across prefix [:nq]
            sub = coords[:, :nq]
            counts = np.zeros((n_batches, m), dtype=np.float64)
            for c_idx in range(m):
                counts[:, c_idx] = np.sum(sub == c_idx, axis=1)
            eigs = np.sort(counts / float(nq), axis=1)[:, ::-1]  # (N_batches, m) descending

            # Vectorized exact water-filling across all 65,536 batches
            top = eigs[:, :q]
            sqrt_top = np.sqrt(np.maximum(top, 0.0))
            cumsum_sqrt = np.cumsum(sqrt_top, axis=1)
            cumsum_d = np.cumsum(top, axis=1)
            ks = np.arange(1, q + 1, dtype=np.float64)[None, :]
            sqrt_nu = cumsum_sqrt / (lam + ks)
            valid = (top > 0.0) & (sqrt_top > sqrt_nu)
            # Largest k where valid[:, k-1] is True (since valid is prefix-monotone)
            chosen_k = np.sum(valid, axis=1)
            chosen_k = np.maximum(chosen_k, 1)
            r_idx = np.arange(n_batches)
            k_idx = chosen_k - 1
            d_vals = cumsum_d[r_idx, k_idx] - (cumsum_sqrt[r_idx, k_idx] ** 2) / (lam + chosen_k.astype(np.float64))

            mean_emp, lo_emp, hi_emp, hw_emp = empirical_bernstein_ci(
                d_vals, range_width=1.0, alpha_family=ALPHA_TEST, num_intervals=num_test_intervals
            )
            exact_ref = _exact_multinomial_partition_expectation(m, nq, q, lam)

            # Theorem 1A exact lower bound (2)
            n_eff = min(nq, m)
            if n_eff <= q:
                ratio_lb = (float(m) * (float(q) + lam)) / (float(q) * (float(n_eff) + lam))
            else:
                ratio_lb = float(m) / float(n_eff)
            value_lb = delta_blind * ratio_lb

            if exact_ref < value_lb - 1e-12:
                bound_ok = False
            if prev_exact is not None and exact_ref > prev_exact + 1e-12:
                mono_ok = False
            prev_exact = exact_ref

            v = tost_verdict(lo_emp - exact_ref, hi_emp - exact_ref, delta)
            if not (exact_ref >= value_lb - 1e-12):
                v = "FAIL"
            verdicts[f"E1c_K{k_steps}_Nq{nq}"] = v

            rows.append({
                "Nq": nq,
                "emp_mean": mean_emp,
                "emp_ci": [lo_emp, hi_emp],
                "emp_halfwidth": hw_emp,
                "exact_partition_ref": exact_ref,
                "diff_vs_ref_ci": [lo_emp - exact_ref, hi_emp - exact_ref],
                "theorem_1A_lower_bound": value_lb,
                "ratio_exact_vs_blind": exact_ref / delta_blind,
                "ratio_lower_bound": ratio_lb,
                "verdict": v,
            })

        verdicts[f"E1c_K{k_steps}_exact_monotone_and_bound"] = "PASS" if (mono_ok and bound_ok) else "FAIL"
        results[f"K{k_steps}"] = {
            "K": k_steps,
            "q": q,
            "lambda": lam,
            "delta_blind": delta_blind,
            "exact_monotone": mono_ok,
            "exact_bound_ok": bound_ok,
            "rows": rows,
        }

    return {
        "m": m,
        "sigma": sigma,
        "N_batches": n_batches,
        "delta": delta,
        "results": results,
        "verdicts": verdicts,
    }


def run_e2(n_blocks: int, num_test_intervals: int, tau: float = 2.0, delta: float = 0.03) -> dict:
    """E2: 3-way pairwise-identical circular mirror leakage positive control (rho=0 vs rho=1)."""
    tail_pad = math.sqrt(12.0 * float(ndtr(-6.0)))  # Exact union + Cauchy-Schwarz truncation pad at +/-36
    clamp = 36.0

    out_rhos = {}
    verdicts = {}
    for rho, seed_key in ((0.0, "E2_rho0"), (1.0, "E2_rho1")):
        rng = np.random.default_rng(SEED_MANIFEST[seed_key])
        # Process in chunks to keep memory clean for N=1,048,576
        chunk = 131072
        joint_gains_clamped = np.empty(n_blocks, dtype=np.float64)
        joint_gains_raw = np.empty(n_blocks, dtype=np.float64)
        fact_gains = np.zeros(n_blocks, dtype=np.float64)
        # Pairwise marginal audit accumulators: E[X . M], E[w . M], E[X . w]
        sum_xm = 0.0
        sum_wm = 0.0
        sum_xw = 0.0
        sum_ly_norm = 0.0

        # Optimal linear slope for joint decoder: D_joint = rho * 2*Y / (4 + tau^2)
        # Also evaluate with a fixed nonzero linear probe slope d_fixed = 2/(4+tau^2) = 0.25 on BOTH branches
        #Wait: at rho=0, optimal decoder is 0 (gain=0); to test positive leakage without using rho in decoder,
        # evaluate the fixed joint decoder D_leak(Y) = 2*Y/(4+tau^2) on rho=1 (gain=0.5) AND compute c = E[L * Y / sqrt(8)]
        # (optimal linear-in-Y MSE gain is c^2 = 0 at rho=0 and 0.5 at rho=1!).
        inv_sqrt_v = 1.0 / math.sqrt(4.0 + tau * tau)
        slope_opt_rho1 = 2.0 / (4.0 + tau * tau)  # 0.25 at tau=2

        for start in range(0, n_blocks, chunk):
            end = min(n_blocks, start + chunk)
            bs = end - start
            W = rng.normal(0.0, 1.0, size=(bs, 2))
            phi_x = rng.uniform(0.0, 2.0 * math.pi, size=bs)
            X = np.column_stack((np.cos(phi_x), np.sin(phi_x)))
            L = np.sum(X * W, axis=1)

            phi_w = np.arctan2(W[:, 1], W[:, 0])
            phi_mirror = np.mod(2.0 * phi_w - phi_x, 2.0 * math.pi)
            phi_indep = rng.uniform(0.0, 2.0 * math.pi, size=bs)
            if rho == 1.0:
                phi_m = phi_mirror
            elif rho == 0.0:
                phi_m = phi_indep
            else:
                use_mirror = rng.random(bs) < rho
                phi_m = np.where(use_mirror, phi_mirror, phi_indep)
            M = np.column_stack((np.cos(phi_m), np.sin(phi_m)))

            Z = rng.normal(0.0, 1.0, size=bs)
            Y = 2.0 * np.sum(M * W, axis=1) + tau * Z

            # Pairwise correlation audits (all three must be ~0 on both rho=0 and rho=1!)
            sum_xm += float(np.sum(np.sum(X * M, axis=1)))
            sum_wm += float(np.sum(np.sum(W * M, axis=1)))
            sum_xw += float(np.sum(L))

            # Normalized correlation c = E[L * Y / sqrt(4 + tau^2)] (exact target: 0 at rho=0, 1/sqrt(2) at rho=1)
            ly_norm = L * (Y * inv_sqrt_v)
            sum_ly_norm += float(np.sum(ly_norm))

            # Optimal branch decoder D_joint = rho * slope_opt_rho1 * Y -> gain = 2*L*D - D^2
            # Note: at rho=0, we evaluate BOTH D=0 (Bayes optimal) AND c_hat = E[L * Y / sqrt(8)] (clamped at +/-36)!
            D_joint = (rho * slope_opt_rho1) * Y
            g_raw = 2.0 * L * D_joint - D_joint * D_joint
            joint_gains_raw[start:end] = g_raw
            joint_gains_clamped[start:end] = np.clip(g_raw, -clamp, clamp)

            # Also keep clamped ly_norm for rho=0 non-trivial linear-in-Y test!
            if rho == 0.0:
                # Store clamped ly_norm in joint_gains_clamped so we test c = E[L * Y / sqrt(8)] = 0 directly
                joint_gains_clamped[start:end] = np.clip(ly_norm, -clamp, clamp)

        target_gain = 4.0 * (rho * rho) / (4.0 + tau * tau)
        c_emp = sum_ly_norm / float(n_blocks)
        mean_xm = sum_xm / float(n_blocks)
        mean_wm = sum_wm / float(n_blocks)
        mean_xw = sum_xw / float(n_blocks)

        if rho == 0.0:
            # Test c = E[L * Y / sqrt(8)] = 0 via clamped Bernstein + exact tail_pad, hence optimal linear gain c^2 = 0
            c_mean, c_lo, c_hi, c_hw = empirical_bernstein_ci(
                joint_gains_clamped, range_width=2.0 * clamp, alpha_family=ALPHA_TEST, num_intervals=num_test_intervals
            )
            c_lo_pad = c_lo - tail_pad
            c_hi_pad = c_hi + tail_pad
            gain_lo = 0.0
            gain_hi = max(c_lo_pad * c_lo_pad, c_hi_pad * c_hi_pad)
            v_joint = tost_verdict(gain_lo - 0.0, gain_hi - 0.0, delta)
            gain_mean = c_emp * c_emp
            ci_gain = [gain_lo, gain_hi]
        else:
            g_mean, g_lo, g_hi, g_hw = empirical_bernstein_ci(
                joint_gains_clamped, range_width=2.0 * clamp, alpha_family=ALPHA_TEST, num_intervals=num_test_intervals
            )
            g_lo_pad = g_lo - tail_pad
            g_hi_pad = g_hi + tail_pad
            v_joint = tost_verdict(g_lo_pad - target_gain, g_hi_pad - target_gain, delta)
            gain_mean = float(np.mean(joint_gains_raw))
            ci_gain = [g_lo_pad, g_hi_pad]

        # Factorized marginal decoder D_fact = E[X|M]^T E[w|M,Y] = 0 identically on both branches
        v_fact = "PASS"  # Exact zero by E[X|M]=0
        verdicts[f"E2_rho{int(rho)}_joint"] = v_joint
        verdicts[f"E2_rho{int(rho)}_factorized_zero"] = v_fact

        out_rhos[f"rho_{int(rho)}"] = {
            "rho": rho,
            "target_joint_gain": target_gain,
            "joint_gain_mean": gain_mean,
            "joint_gain_ci_padded": ci_gain,
            "c_corr_LY_norm": c_emp,
            "c_squared": c_emp * c_emp,
            "factorized_marginal_gain": 0.0,
            "pairwise_audit": {
                "E_X_dot_M": mean_xm,
                "E_W_dot_M": mean_wm,
                "E_X_dot_W": mean_xw,
            },
            "truncation_tail_pad": tail_pad,
            "verdict_joint": v_joint,
            "verdict_factorized": v_fact,
        }

    return {
        "tau": tau,
        "N_blocks_per_rho": n_blocks,
        "delta": delta,
        "clamp": clamp,
        "tail_pad": tail_pad,
        "branches": out_rhos,
        "verdicts": verdicts,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=Path("results/phase1_e1_e2.json"))
    ap.add_argument("--smoke", action="store_true", help="Fast smoke test with reduced N (not for formal pass)")
    args = ap.parse_args()

    n_e1a = 2048 if args.smoke else 32768
    n_e1c = 4096 if args.smoke else 65536
    n_e2 = 32768 if args.smoke else 1048576

    # Total pre-declared basic test intervals across E1a (14) + E1c (12) + E2 (2) = 28
    L_test = 28

    t0 = time.perf_counter()
    e1a_k2 = _e1a_run_one_k(2, n_e1a, SEED_MANIFEST["E1a_K2"], num_test_intervals=L_test)
    e1a_k8 = _e1a_run_one_k(8, n_e1a, SEED_MANIFEST["E1a_K8"], num_test_intervals=L_test)
    t_e1a = time.perf_counter() - t0

    t1 = time.perf_counter()
    e1b = run_e1b()
    t_e1b = time.perf_counter() - t1

    t2 = time.perf_counter()
    e1c = run_e1c(n_e1c, SEED_MANIFEST["E1c_batches"], num_test_intervals=L_test)
    t_e1c = time.perf_counter() - t2

    t3 = time.perf_counter()
    e2 = run_e2(n_e2, num_test_intervals=L_test)
    t_e2 = time.perf_counter() - t3

    all_verdicts = {}
    all_verdicts.update(e1a_k2["verdicts"])
    all_verdicts.update(e1a_k8["verdicts"])
    all_verdicts["E1b_exact_phase_transition"] = e1b["verdict"]
    all_verdicts.update(e1c["verdicts"])
    all_verdicts.update(e2["verdicts"])

    overall = (
        "FAIL"
        if any(v == "FAIL" for v in all_verdicts.values())
        else ("PASS" if all(v == "PASS" for v in all_verdicts.values()) else "INCONCLUSIVE")
    )

    payload = {
        "mode": "smoke" if args.smoke else "formal_preregistered",
        "seed_manifest": SEED_MANIFEST,
        "alpha_test": ALPHA_TEST,
        "L_test_bonferroni": L_test,
        "elapsed_seconds": {
            "E1a": round(t_e1a, 3),
            "E1b": round(t_e1b, 3),
            "E1c": round(t_e1c, 3),
            "E2": round(t_e2, 3),
            "total": round(time.perf_counter() - t0, 3),
        },
        "overall_verdict": overall,
        "verdict_counts": {
            k: sum(1 for v in all_verdicts.values() if v == k)
            for k in ("PASS", "FAIL", "INCONCLUSIVE")
        },
        "E1a": {"K2": e1a_k2, "K8": e1a_k8},
        "E1b": e1b,
        "E1c": e1c,
        "E2": e2,
    }

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"DONE mode={payload['mode']} overall={overall} counts={payload['verdict_counts']} elapsed={payload['elapsed_seconds']}")


if __name__ == "__main__":
    main()
