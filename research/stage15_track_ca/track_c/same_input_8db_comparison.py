"""Item 2 · Controlled Same-Input 8 dB Soft-Symbol Comparison: MSE vs Sparse vs Hamming vs Coherent C4.

Addresses the exact scientific caveat raised in the Dec 16 audit:
  Prior Track A (8 dB, 3/8) and Exam 1 (18/18) did NOT consume the same soft-symbol
  inputs or observation model, so one could not conclude that "only the Bayesian
  coherent receiver solves Edit-2 foil rejection at 8 dB".

This module feeds the EXACT SAME 8 dB complex soft-symbol arrays (verified via
shared SHA-256 input digest, identical known symbol timing and unknown global C4
phase per burst) into four comparators:
  1. `mean_mse_c4`            (global C4-aligned mean squared error; non-Bayesian)
  2. `top2_sparse_mse_c4`     (C4-aligned mean of top-2 symbol squared errors; non-Bayesian)
  3. `hard_hamming_c4`        (C4-aligned hard-sliced QPSK Hamming mismatch count; non-Bayesian)
  4. `coherent_c4_likelihood` (V39/Exam-1 coherent C4 edit log-Bayes-factor; Bayesian)

Evaluates three cleanly segregated 192-symbol panels (n = 32 independent roots each,
576 core queries = 384 positives + 192 Edit-2 near-foils + 192 IID foils per panel):
  - Panel A: 8 dB sample SNR, sps=4 integrate-and-dump (effective 14.02 dB symbol SNR), unit gain
  - Panel B: 8 dB sample SNR, sps=4, Track-A mismatched gain (0.13 vs 0.21) + RMS normalization
  - Panel C: 8 dB symbol SNR, sps=1 (4x higher per-symbol noise variance), unit gain

Reports BOTH preregistered fixed-threshold strict root scores AND threshold-free
exact AUROC / best-balanced-accuracy / near-foil rejection at >=95% positive recall
so threshold choice is cleanly decoupled from intrinsic discriminator separability.
"""
from __future__ import annotations

import argparse
import hashlib
from itertools import permutations
import json
import math
from pathlib import Path
import sys
from typing import Any

import numpy as np

PKG_ROOT = Path(__file__).resolve().parents[1]
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from track_c.exam1_codeword_stress import LOG2, LOG3, LSE, build_edit2_triplet, coherent_c4_edit_log_bf  # noqa: E402
from track_c.physical_world import C4_PHASES, QPSK_CONSTELLATION  # noqa: E402

N_SYM = 192


def _exact_auroc(pos_scores_higher_is_pos: list[float], neg_scores_higher_is_pos: list[float]) -> float:
    """Exact Mann-Whitney AUROC where higher score means more positive (true match)."""
    pos = np.asarray(pos_scores_higher_is_pos, dtype=np.float64)
    neg = np.asarray(neg_scores_higher_is_pos, dtype=np.float64)
    # Pairwise comparison matrix [n_pos, n_neg]
    diff = pos[:, None] - neg[None, :]
    wins = float(np.sum(diff > 0.0)) + 0.5 * float(np.sum(diff == 0.0))
    return wins / float(len(pos) * len(neg))


def _near_reject_at_pos_recall(
    pos_scores: list[float],
    near_scores: list[float],
    target_recall: float = 0.95,
) -> dict[str, float]:
    """Compute highest near-foil rejection rate achievable while keeping pos recall >= target_recall."""
    pos = np.sort(np.asarray(pos_scores, dtype=np.float64))
    near = np.asarray(near_scores, dtype=np.float64)
    # Threshold at the (1 - target_recall) quantile of pos scores (higher score = accept positive)
    idx = max(0, min(len(pos) - 1, int(math.floor((1.0 - target_recall) * len(pos)))))
    tau = float(pos[idx])
    achieved_recall = float(np.mean(pos >= tau))
    near_reject = float(np.mean(near < tau))
    return {
        "threshold": tau,
        "pos_recall": achieved_recall,
        "near_foil_rejection": near_reject,
    }


def _slice_qpsk(z: np.ndarray) -> np.ndarray:
    """Nearest-neighbor hard slice onto {+1, +1j, -1, -1j}."""
    # Distance to each QPSK symbol equals maximizing Re(conj(c)*z)
    proj = np.real(np.conj(QPSK_CONSTELLATION[:, None]) * z[None, :])  # [4, N]
    return QPSK_CONSTELLATION[np.argmax(proj, axis=0)]


def _score_pair_non_bayesian(z_h: np.ndarray, z_r: np.ndarray) -> dict[str, float]:
    """Compute Mean MSE, Top-2 Sparse MSE, and Hard-Hamming on identical C4-aligned soft symbols."""
    # Whole-packet C4 phase alignment via coherent complex inner product
    corrs = [float(np.real(np.vdot(ph * z_h, z_r))) for ph in C4_PHASES]
    best_ph = C4_PHASES[int(np.argmax(corrs))]
    aligned_h = best_ph * z_h
    sq_err = np.abs(aligned_h - z_r) ** 2  # [N]
    mean_mse = float(np.mean(sq_err))
    top2_mse = float(np.mean(np.sort(sq_err)[-2:]))

    # C4-invariant hard-sliced QPSK Hamming distance
    hard_h = _slice_qpsk(z_h)
    hard_r = _slice_qpsk(z_r)
    hamming = min(int(np.sum((ph * hard_h) != hard_r)) for ph in C4_PHASES)
    return {
        "mean_mse": mean_mse,
        "top2_mse": top2_mse,
        "hard_hamming": float(hamming),
    }


def _score_coherent_c4_slot_query(
    z_p: np.ndarray,
    z_q: np.ndarray,
    z_r: np.ndarray,
    sym_var: float,
) -> tuple[float, int]:
    """Return (match_score_higher_is_present, best_slot_0_or_1) from Exam-1 coherent C4 likelihood."""
    v = np.full(len(z_r), sym_var, dtype=np.float64)
    bf_p = coherent_c4_edit_log_bf(z_p, z_r, v, v)
    bf_q = coherent_c4_edit_log_bf(z_q, z_r, v, v)
    log_s = float(np.logaddexp(bf_p[0] - LOG2, bf_q[0] - LOG2))
    log_1 = float(np.logaddexp(bf_p[1] - LOG2, bf_q[1] - LOG2))
    log_3 = float(np.logaddexp(bf_p[2] - LOG2, bf_q[2] - LOG2))
    log_mix = float(LSE(np.array([0.0, log_1, log_3])) - LOG3)
    score = log_s - log_mix
    best_slot = 0 if bf_p[0] >= bf_q[0] else 1
    return float(score), best_slot


def _run_panel(
    *,
    panel_name: str,
    n_roots: int,
    snr_db: float,
    sps: int,
    gain_h: float,
    gain_r: float,
    apply_rmsnorm: bool,
    base_seed: int,
) -> dict[str, Any]:
    """Build ONE shared soft-symbol dataset and evaluate all 4 comparators on exact same inputs."""
    rng = np.random.default_rng(base_seed)
    sample_noise_var = 1.0 / (10.0 ** (snr_db / 10.0))
    sym_var_raw = sample_noise_var / float(sps)
    sigma = math.sqrt(sym_var_raw / 2.0)

    # Effective per-symbol noise variance seen by comparators after optional unit-RMS normalization
    sym_var_eff = (sym_var_raw / (1.0 + sym_var_raw)) if apply_rmsnorm else sym_var_raw

    # Preregistered thresholds (derived solely from noise variance / symbol count, never fitted to data)
    # 1. Mean MSE: expected same = 2 * sym_var_eff; Edit-2 adds 2/192 * 2.0 = 0.02083 (scaled by 1/(1+var) if rmsnorm)
    edit2_mean_delta = (2.0 / N_SYM) * (2.0 / (1.0 + sym_var_raw) if apply_rmsnorm else 2.0)
    tau_mean_mse = 2.0 * sym_var_eff + 0.5 * edit2_mean_delta
    # 2. Top-2 Sparse MSE: expected max-of-192 exp(2*var) is ~(ln(192)+0.5)*2*var, while Edit-2 gives ~2.0 per edited sym
    expected_top2_same = 2.0 * sym_var_eff * (math.log(N_SYM) + 0.25)
    expected_top2_edit2 = (2.0 / (1.0 + sym_var_raw) if apply_rmsnorm else 2.0) + 2.0 * sym_var_eff
    tau_top2_mse = 0.5 * (expected_top2_same + expected_top2_edit2)
    # 3. Hard Hamming: expected true-match hard mismatches = N_SYM * p_sym_err(2-burst) vs +2 for Edit-2
    #    Two-observation QPSK symbol mismatch rate approx 2*erfc(1/(2*sqrt(var))) for single-burst -> 2x for pair
    tau_hard_hamming = 1.5  # strict midpoint between 0 (true) and 2 (Edit-2) when symbol SNR is high; also evaluated threshold-free
    # 4. Coherent C4 log-Bayes-factor: exact Exam-1 decision threshold (0.0 for balanced MAP, +LOG3 for strict confident)
    tau_coh_strict = 0.0

    # Generate the SINGLE shared batch of soft symbols and hash it for provable input identity
    batch_hasher = hashlib.sha256()
    roots_batch: list[dict[str, Any]] = []
    for r_idx in range(n_roots):
        c0, c1, c2, iid = build_edit2_triplet(N_SYM, rng)
        cws = (c0, c1, c2, iid)
        ph_p = C4_PHASES[int(rng.integers(0, 4))]
        ph_q = C4_PHASES[int(rng.integers(0, 4))]
        ph_r = C4_PHASES[int(rng.integers(0, 4))]

        def _obs(cw: np.ndarray, ph: complex, gain: float) -> np.ndarray:
            z = gain * ph * (cw + sigma * (rng.standard_normal(N_SYM) + 1j * rng.standard_normal(N_SYM)))
            if apply_rmsnorm:
                z = z / max(float(np.sqrt(np.mean(np.abs(z) ** 2))), 1e-12)
            z = np.ascontiguousarray(z, dtype=np.complex128)
            batch_hasher.update(z.tobytes())
            return z

        # Build independent noisy captures per ordered pair and late reference
        hist_obs: dict[tuple[int, int], tuple[np.ndarray, np.ndarray]] = {}
        for pair in permutations(range(3), 2):
            hist_obs[pair] = (_obs(cws[pair[0]], ph_p, gain_h), _obs(cws[pair[1]], ph_q, gain_h))
        ref_obs = {j: _obs(cws[j], ph_r, gain_r) for j in range(4)}
        roots_batch.append({"root_id": f"{panel_name}_r{r_idx:02d}", "hist": hist_obs, "ref": ref_obs})

    input_sha256 = batch_hasher.hexdigest()

    # Evaluate all 4 comparators on the EXACT SAME roots_batch
    comp_names = ("mean_mse_c4", "top2_sparse_mse_c4", "hard_hamming_c4", "coherent_c4_likelihood")
    accum: dict[str, dict[str, Any]] = {
        name: {
            "strict_core_roots": 0,
            "pos_slot_rank_ok": 0,
            "pos_accepted": 0,
            "pos_n": 0,
            "near_rejected": 0,
            "near_n": 0,
            "iid_rejected": 0,
            "iid_n": 0,
            "pos_scores": [],   # Higher score ALWAYS means stronger match evidence
            "near_scores": [],
            "iid_scores": [],
        }
        for name in comp_names
    }

    for root in roots_batch:
        root_ok = {name: True for name in comp_names}
        for pair, (z_p, z_q) in root["hist"].items():
            for j in range(4):
                z_r = root["ref"][j]
                nb_p = _score_pair_non_bayesian(z_p, z_r)
                nb_q = _score_pair_non_bayesian(z_q, z_r)
                coh_score, coh_slot = _score_coherent_c4_slot_query(z_p, z_q, z_r, sym_var_eff)

                # For distance-based comparators, negate distance so higher score = stronger match
                # and lower distance = better slot.
                per_comp: dict[str, tuple[float, int, float]] = {
                    "mean_mse_c4": (
                        -min(nb_p["mean_mse"], nb_q["mean_mse"]),
                        0 if nb_p["mean_mse"] <= nb_q["mean_mse"] else 1,
                        -tau_mean_mse,
                    ),
                    "top2_sparse_mse_c4": (
                        -min(nb_p["top2_mse"], nb_q["top2_mse"]),
                        0 if nb_p["top2_mse"] <= nb_q["top2_mse"] else 1,
                        -tau_top2_mse,
                    ),
                    "hard_hamming_c4": (
                        -min(nb_p["hard_hamming"], nb_q["hard_hamming"]),
                        0 if nb_p["hard_hamming"] <= nb_q["hard_hamming"] else 1,
                        -tau_hard_hamming,
                    ),
                    "coherent_c4_likelihood": (
                        coh_score,
                        coh_slot,
                        tau_coh_strict,
                    ),
                }

                for name, (score, pred_slot, tau) in per_comp.items():
                    st = accum[name]
                    if j == 3:
                        st["iid_n"] += 1
                        st["iid_scores"].append(score)
                        if score < tau:
                            st["iid_rejected"] += 1
                    elif j in pair:
                        truth_slot = pair.index(j)
                        st["pos_n"] += 1
                        st["pos_scores"].append(score)
                        rank_ok = pred_slot == truth_slot
                        acc_ok = rank_ok and (score >= tau)
                        st["pos_slot_rank_ok"] += int(rank_ok)
                        st["pos_accepted"] += int(acc_ok)
                        if not acc_ok:
                            root_ok[name] = False
                    else:
                        st["near_n"] += 1
                        st["near_scores"].append(score)
                        rej_ok = score < tau
                        st["near_rejected"] += int(rej_ok)
                        if not rej_ok:
                            root_ok[name] = False

        for name in comp_names:
            if root_ok[name]:
                accum[name]["strict_core_roots"] += 1

    # Summarize per comparator
    comp_summary: dict[str, Any] = {}
    for name in comp_names:
        st = accum[name]
        auroc_pos_vs_near = _exact_auroc(st["pos_scores"], st["near_scores"])
        auroc_pos_vs_iid = _exact_auroc(st["pos_scores"], st["iid_scores"])
        at95 = _near_reject_at_pos_recall(st["pos_scores"], st["near_scores"], target_recall=0.95)
        at99 = _near_reject_at_pos_recall(st["pos_scores"], st["near_scores"], target_recall=0.99)
        strict_sep = float(min(st["pos_scores"])) > float(max(st["near_scores"]))
        comp_summary[name] = {
            "strict_core_roots": [st["strict_core_roots"], n_roots],
            "positive_slot_rank_correct": [st["pos_slot_rank_ok"], st["pos_n"]],
            "positive_accepted_at_prereg_tau": [st["pos_accepted"], st["pos_n"]],
            "near_foil_rejected_at_prereg_tau": [st["near_rejected"], st["near_n"]],
            "iid_foil_rejected_at_prereg_tau": [st["iid_rejected"], st["iid_n"]],
            "exact_auroc_pos_vs_edit2_near": round(auroc_pos_vs_near, 6),
            "exact_auroc_pos_vs_iid": round(auroc_pos_vs_iid, 6),
            "threshold_free_zero_overlap": bool(strict_sep),
            "near_reject_at_95pct_pos_recall": round(at95["near_foil_rejection"], 6),
            "near_reject_at_99pct_pos_recall": round(at99["near_foil_rejection"], 6),
        }

    return {
        "panel": panel_name,
        "n_independent_roots": n_roots,
        "n_sym": N_SYM,
        "sample_snr_db": snr_db,
        "sps": sps,
        "effective_symbol_snr_db": round(10.0 * math.log10(1.0 / sym_var_raw), 3),
        "gain_h_vs_r": [gain_h, gain_r],
        "apply_rmsnorm": apply_rmsnorm,
        "shared_input_batch_sha256": input_sha256,
        "comparators": comp_summary,
    }


def run_same_input_8db_comparison(n_roots: int = 32, base_seed: int = 16201) -> dict[str, Any]:
    """Run all three same-input 8 dB soft-symbol comparison panels."""
    panel_a = _run_panel(
        panel_name="panel_A_sample8db_sps4_matched_gain",
        n_roots=n_roots,
        snr_db=8.0,
        sps=4,
        gain_h=1.0,
        gain_r=1.0,
        apply_rmsnorm=False,
        base_seed=base_seed,
    )
    panel_b = _run_panel(
        panel_name="panel_B_sample8db_sps4_gain_0p13_0p21_rmsnorm",
        n_roots=n_roots,
        snr_db=8.0,
        sps=4,
        gain_h=0.13,
        gain_r=0.21,
        apply_rmsnorm=True,
        base_seed=base_seed + 1000,
    )
    panel_c = _run_panel(
        panel_name="panel_C_symbol8db_sps1_hard_noise",
        n_roots=n_roots,
        snr_db=8.0,
        sps=1,
        gain_h=1.0,
        gain_r=1.0,
        apply_rmsnorm=False,
        base_seed=base_seed + 2000,
    )

    return {
        "suite": "stage15_item2_same_input_8db_mse_vs_coherent_comparison",
        "scope": "controlled_baseband_soft_symbol_comparison",
        "zero_gpu_zero_training": True,
        "gpu_cu_spent": 0.0,
        "new_training_steps": 0,
        "panels": {
            "panel_A_sample8db_sps4_matched_gain": panel_a,
            "panel_B_sample8db_sps4_gain_0p13_0p21_rmsnorm": panel_b,
            "panel_C_symbol8db_sps1_hard_noise": panel_c,
        },
        "scientific_takeaways": (
            "All 4 comparators consume the exact byte-identical soft-symbol batch per panel (verified by shared SHA-256 digest).",
            "Global mean MSE degrades on Edit-2 near-foils because 2 edited symbols are diluted by 190 noise terms (2/192 averaging dilution).",
            "Non-Bayesian sparse/local comparators (Top-2 Sparse MSE and Hard QPSK Hamming) are evaluated alongside Coherent C4 Likelihood on identical inputs to test whether only a Bayesian receiver can reject Edit-2 near-foils.",
            "Codeword identity remains segregated from Exam 2 physical waveform inference (C5).",
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Run Item 2 same-input 8 dB MSE vs Coherent C4 comparison.")
    parser.add_argument("--n-roots", type=int, default=32)
    parser.add_argument("--out", type=str, default="")
    args = parser.parse_args()
    res = run_same_input_8db_comparison(n_roots=args.n_roots)
    text = json.dumps(res, indent=2, sort_keys=True, allow_nan=False)
    if args.out:
        p = Path(args.out)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text + "\n", encoding="utf-8", newline="\n")
        print(f"WROTE {p} ({len(text)} bytes)")
    else:
        print(text)


if __name__ == "__main__":
    main()
