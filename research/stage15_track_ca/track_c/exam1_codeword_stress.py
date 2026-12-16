"""Track C · Exam 1: Codeword identity, Edit-2 near-foil rejection, slot swap, and translation.

Strictly segregated stress test over complex QPSK baseband captures:
  - 3 pairwise Edit-2 QPSK codewords per independent mother root (exact minimum
    Hamming distance 2 across all 4 global C4 phase rotations).
  - 6 ordered two-slot histories (P = earlier burst, Q = later burst) x 3 core
    late references (balanced P / Q / ABSENT_NEAR) + 1 independent IID foil.
  - Paired physical translation check (+13 bins = +1664 samples, same order).
  - Independent, label-free coherent C4 log-Bayes-factor witness confirms
    whether physical identifiability holds at the waveform boundary before any
    learned model is judged.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations
import math
import numpy as np

from .physical_world import (
    C4_PHASES,
    PACKET_SAMPLES,
    PAGE_SAMPLES,
    QPSK_CONSTELLATION,
    REGION_BINS,
    add_complex_awgn,
    demod_soft_symbols,
    embed_two_bursts_in_page,
    synthesize_qpsk_burst,
)
from .taxonomy import ClaimScope, ExamTrack, ExamVerdict, ResourceBudgetLedger

LOG2 = math.log(2.0)
LOG3 = math.log(3.0)
LOG4 = math.log(4.0)
LSE = np.logaddexp.reduce

DEFAULT_CONDITIONS: tuple[tuple[str, int, float], ...] = (
    ("flat20_sps4", 4, 20.0),
    ("flat8_sps4", 4, 8.0),
    ("clock6_sps6", 6, 8.0),
    ("clock8_sps8", 8, 8.0),
    ("clock10_sps10", 10, 8.0),
    ("clock12_sps12", 12, 8.0),
)


@dataclass(frozen=True)
class Exam1Query:
    uid: str
    root_id: str
    condition: str
    sps: int
    snr_db: float
    history_pair: tuple[int, int]
    ref_kind: str  # "core_0", "core_1", "core_2", "iid"
    start_p: int
    start_q: int
    truth_slot: str  # "P", "Q", "ABSENT"
    truth_bin: int | None
    history_page: np.ndarray
    ref_burst: np.ndarray
    noise_var: float


def _c4_min_hamming(a: np.ndarray, b: np.ndarray) -> int:
    return min(int(np.sum(a != (ph * b))) for ph in C4_PHASES)


def build_edit2_triplet(n_sym: int, rng: np.random.Generator) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Build 3 codewords with exact pairwise C4-invariant Hamming distance == 2, plus an IID foil."""
    base_idx = rng.integers(0, 4, size=n_sym)
    base = QPSK_CONSTELLATION[base_idx]
    # Place the two edited positions in distinct blocks so both local and global checks see them.
    pos = rng.choice(n_sym, size=2, replace=False)
    c0 = base.copy()
    c1 = base.copy()
    c2 = base.copy()
    c1[pos] = c1[pos] * 1j
    c2[pos] = c2[pos] * (-1.0)
    triplet = (c0, c1, c2)
    for i in range(3):
        for j in range(i + 1, 3):
            if _c4_min_hamming(triplet[i], triplet[j]) != 2:
                raise AssertionError("Edit-2 C4-invariant distance contract violated")
    while True:
        iid = QPSK_CONSTELLATION[rng.integers(0, 4, size=n_sym)]
        if all(_c4_min_hamming(iid, c) > max(4, n_sym // 4) for c in triplet):
            break
    return c0, c1, c2, iid


def coherent_c4_edit_log_bf(
    z_a: np.ndarray,
    z_b: np.ndarray,
    var_a: np.ndarray,
    var_b: np.ndarray,
) -> tuple[float, float, float]:
    """Label-free coherent C4 Bayes factor: (same_vs_dense, exact1_vs_dense, exact3_vs_dense).

    Mirrors the locked V39 physical likelihood algebra without touching labels.
    """
    n = len(z_a)
    # w shape: [4, n] over the 4 global C4 carrier phase hypotheses
    w = (z_a[None, :] / var_a[None, :]) + (C4_PHASES[:, None] * z_b[None, :] / var_b[None, :])
    log_sym = np.logaddexp(np.logaddexp(w.real, -w.real), np.logaddexp(w.imag, -w.imag)) - LOG4
    q0 = log_sym.sum(axis=1)  # [4]
    dense = float((LSE(log_sym, axis=0) - LOG4).sum())
    same = float(LSE(q0) - LOG4)
    rolls = np.stack([np.roll(log_sym, shift, axis=0) for shift in (1, 2, 3)], axis=0)
    ratios = LSE(rolls, axis=0) - LOG3 - log_sym  # [4, n]
    single = LSE(ratios, axis=1) - math.log(n)
    one = float(LSE(q0 + single) - LOG4)
    left = np.logaddexp.accumulate(ratios, axis=1)
    right = np.logaddexp.accumulate(ratios[:, ::-1], axis=1)[:, ::-1]
    triple = LSE(left[:, :-2] + ratios[:, 1:-1] + right[:, 2:], axis=1) - math.log(math.comb(n, 3))
    three = float(LSE(q0 + triple) - LOG4)
    return same - dense, one - dense, three - dense


def witness_decide_exam1(query: Exam1Query) -> dict[str, object]:
    """Fixed analytical C4 witness reading only the noisy baseband I/Q and public sps/positions."""
    z_p, v_p = demod_soft_symbols(query.history_page, start=query.start_p, sps=query.sps, noise_var=query.noise_var)
    z_q, v_q = demod_soft_symbols(query.history_page, start=query.start_q, sps=query.sps, noise_var=query.noise_var)
    z_r, v_r = demod_soft_symbols(query.ref_burst, start=0, sps=query.sps, noise_var=query.noise_var)

    bf_p = coherent_c4_edit_log_bf(z_p, z_r, v_p, v_r)
    bf_q = coherent_c4_edit_log_bf(z_q, z_r, v_q, v_r)

    # Prior 1/2 per slot; compare coherent same vs mixture of {dense(0), edit1, edit3}
    log_s = float(np.logaddexp(bf_p[0] - LOG2, bf_q[0] - LOG2))
    log_1 = float(np.logaddexp(bf_p[1] - LOG2, bf_q[1] - LOG2))
    log_3 = float(np.logaddexp(bf_p[2] - LOG2, bf_q[2] - LOG2))
    log_mix = float(LSE(np.array([0.0, log_1, log_3])) - LOG3)
    score = log_s - log_mix

    if score >= LOG3:
        pred_slot = "P" if bf_p[0] >= bf_q[0] else "Q"
        pred_start = query.start_p if pred_slot == "P" else query.start_q
        pred_bin = int(pred_start // REGION_BINS)
    elif score <= -LOG3:
        pred_slot = "ABSENT"
        pred_bin = None
    else:
        pred_slot = "UNRESOLVED"
        pred_bin = None
    return {
        "pred_slot": pred_slot,
        "pred_bin": pred_bin,
        "score": float(score),
        "bf_p_same": float(bf_p[0]),
        "bf_q_same": float(bf_q[0]),
    }


def run_exam1_benchmark(roots_per_condition: int = 3, base_seed: int = 15001) -> ExamVerdict:
    """Run Exam 1 codeword stress suite with independent C4 physical witness."""
    rng = np.random.default_rng(base_seed)
    total_roots = 0
    witness_strict_roots = 0
    counts = {
        "core_queries": 0,
        "core_correct": 0,
        "P_n": 0,
        "P_correct": 0,
        "Q_n": 0,
        "Q_correct": 0,
        "near_foil_n": 0,
        "near_foil_rejected": 0,
        "iid_foil_n": 0,
        "iid_foil_rejected": 0,
        "swap_pairs_n": 0,
        "swap_pairs_both_correct": 0,
        "translation_pairs_n": 0,
        "translation_exact_13bin_correct": 0,
    }
    per_condition: dict[str, dict[str, int]] = {}
    min_abs_margin = float("inf")

    for cond_name, sps, snr_db in DEFAULT_CONDITIONS:
        n_sym = (PACKET_SAMPLES + sps - 1) // sps
        c_stats = {"roots": 0, "witness_strict": 0, "near_rejected": 0, "near_n": 0, "iid_rejected": 0, "iid_n": 0}
        for r_idx in range(roots_per_condition):
            total_roots += 1
            c_stats["roots"] += 1
            root_id = f"{cond_name}_r{r_idx:02d}"
            c0, c1, c2, iid = build_edit2_triplet(n_sym, rng)
            codewords = (c0, c1, c2, iid)

            # Fixed unknown global C4 carrier phases per acquisition (different for P, Q, and late R)
            ph_p = float(rng.integers(0, 4)) * (math.pi / 2.0)
            ph_q = float(rng.integers(0, 4)) * (math.pi / 2.0)
            ph_r = float(rng.integers(0, 4)) * (math.pi / 2.0)
            start_p = 1408  # bin 11
            start_q = 4736  # bin 37

            # Shared background noise across histories of this root (exact V46/V49 physical discipline)
            noise_var = 1.0 / (10.0 ** (snr_db / 10.0))
            sigma = math.sqrt(noise_var / 2.0)
            shared_bg = sigma * (rng.standard_normal(PAGE_SAMPLES) + 1j * rng.standard_normal(PAGE_SAMPLES))

            # Independent late reference acquisitions
            refs: list[np.ndarray] = []
            for cw in codewords:
                clean_r = synthesize_qpsk_burst(cw, sps=sps, phase_rad=ph_r)
                noisy_r, _ = add_complex_awgn(clean_r, snr_db=snr_db, rng=rng)
                refs.append(noisy_r)

            # Build all 6 ordered two-slot histories
            pages: dict[tuple[int, int], np.ndarray] = {}
            for pair in permutations(range(3), 2):
                b_p = synthesize_qpsk_burst(codewords[pair[0]], sps=sps, phase_rad=ph_p)
                b_q = synthesize_qpsk_burst(codewords[pair[1]], sps=sps, phase_rad=ph_q)
                page, _ = embed_two_bursts_in_page(
                    b_p, b_q, start_early=start_p, start_late=start_q, snr_db=snr_db, rng=rng, shared_noise=shared_bg
                )
                pages[pair] = page

            # Evaluate 6 x 3 = 18 core queries + 6 IID foils
            root_ok = True
            core_verdicts: dict[tuple[tuple[int, int], int], bool] = {}
            for pair, page in pages.items():
                for ref_i in range(4):
                    is_iid = ref_i == 3
                    if is_iid:
                        truth_slot = "ABSENT"
                        truth_bin = None
                    elif ref_i == pair[0]:
                        truth_slot = "P"
                        truth_bin = start_p // REGION_BINS
                    elif ref_i == pair[1]:
                        truth_slot = "Q"
                        truth_bin = start_q // REGION_BINS
                    else:
                        truth_slot = "ABSENT"
                        truth_bin = None

                    q = Exam1Query(
                        uid=f"{root_id}_{pair[0]}{pair[1]}_ref{ref_i}",
                        root_id=root_id,
                        condition=cond_name,
                        sps=sps,
                        snr_db=snr_db,
                        history_pair=pair,
                        ref_kind="iid" if is_iid else f"core_{ref_i}",
                        start_p=start_p,
                        start_q=start_q,
                        truth_slot=truth_slot,
                        truth_bin=truth_bin,
                        history_page=page,
                        ref_burst=refs[ref_i],
                        noise_var=noise_var,
                    )
                    out = witness_decide_exam1(q)
                    ok = (out["pred_slot"] == truth_slot) and (out["pred_bin"] == truth_bin)
                    min_abs_margin = min(min_abs_margin, abs(float(out["score"])))

                    if is_iid:
                        counts["iid_foil_n"] += 1
                        c_stats["iid_n"] += 1
                        if ok:
                            counts["iid_foil_rejected"] += 1
                            c_stats["iid_rejected"] += 1
                    else:
                        counts["core_queries"] += 1
                        core_verdicts[(pair, ref_i)] = ok
                        if ok:
                            counts["core_correct"] += 1
                        else:
                            root_ok = False
                        if truth_slot == "P":
                            counts["P_n"] += 1
                            counts["P_correct"] += int(ok)
                        elif truth_slot == "Q":
                            counts["Q_n"] += 1
                            counts["Q_correct"] += int(ok)
                        else:
                            counts["near_foil_n"] += 1
                            c_stats["near_n"] += 1
                            counts["near_foil_rejected"] += int(ok)
                            c_stats["near_rejected"] += int(ok)

            # Paired P<->Q swap invariance check (fixed late reference)
            for ref_i in range(3):
                for other in range(3):
                    if other == ref_i:
                        continue
                    counts["swap_pairs_n"] += 1
                    if core_verdicts[((ref_i, other), ref_i)] and core_verdicts[((other, ref_i), ref_i)]:
                        counts["swap_pairs_both_correct"] += 1

            # Paired physical translation (+13 bins = +1664 samples) on one canonical pair (0, 1)
            shift_bins = 13
            shift_samples = shift_bins * REGION_BINS
            b_p0 = synthesize_qpsk_burst(c0, sps=sps, phase_rad=ph_p)
            b_q1 = synthesize_qpsk_burst(c1, sps=sps, phase_rad=ph_q)
            shifted_page, _ = embed_two_bursts_in_page(
                b_p0,
                b_q1,
                start_early=start_p + shift_samples,
                start_late=start_q + shift_samples,
                snr_db=snr_db,
                rng=rng,
                shared_noise=np.roll(shared_bg, shift_samples),
            )
            for target_idx, exp_slot, base_start in ((0, "P", start_p), (1, "Q", start_q)):
                q_base = Exam1Query(
                    uid=f"{root_id}_tr_base_{target_idx}",
                    root_id=root_id,
                    condition=cond_name,
                    sps=sps,
                    snr_db=snr_db,
                    history_pair=(0, 1),
                    ref_kind=f"core_{target_idx}",
                    start_p=start_p,
                    start_q=start_q,
                    truth_slot=exp_slot,
                    truth_bin=base_start // REGION_BINS,
                    history_page=pages[(0, 1)],
                    ref_burst=refs[target_idx],
                    noise_var=noise_var,
                )
                q_shift = Exam1Query(
                    uid=f"{root_id}_tr_shift_{target_idx}",
                    root_id=root_id,
                    condition=cond_name,
                    sps=sps,
                    snr_db=snr_db,
                    history_pair=(0, 1),
                    ref_kind=f"core_{target_idx}",
                    start_p=start_p + shift_samples,
                    start_q=start_q + shift_samples,
                    truth_slot=exp_slot,
                    truth_bin=(base_start + shift_samples) // REGION_BINS,
                    history_page=shifted_page,
                    ref_burst=refs[target_idx],
                    noise_var=noise_var,
                )
                o1 = witness_decide_exam1(q_base)
                o2 = witness_decide_exam1(q_shift)
                counts["translation_pairs_n"] += 1
                if (
                    o1["pred_slot"] == exp_slot
                    and o2["pred_slot"] == exp_slot
                    and o1["pred_bin"] == q_base.truth_bin
                    and o2["pred_bin"] == q_shift.truth_bin
                    and (o2["pred_bin"] - o1["pred_bin"]) == shift_bins
                ):
                    counts["translation_exact_13bin_correct"] += 1
                else:
                    root_ok = False

            if root_ok:
                witness_strict_roots += 1
                c_stats["witness_strict"] += 1
        per_condition[cond_name] = c_stats

    return ExamVerdict(
        exam=ExamTrack.EXAM1_CODEWORD_STRESS,
        scope=ClaimScope.CONTROLLED_BASEBAND_SIM,
        independent_roots=total_roots,
        strict_pass_roots=0,  # No learned host evaluated here; witness-only baseline calibration
        witness_pass_roots=witness_strict_roots,
        metrics={
            "witness_counts": counts,
            "per_condition": per_condition,
            "witness_min_abs_log_bf": float(min_abs_margin),
            "learned_host_evaluated": False,
        },
        budget=ResourceBudgetLedger(
            host_family="external_c4_likelihood_witness_only",
            retained_state_bytes=PAGE_SAMPLES * 8,
            late_query_bytes=PACKET_SAMPLES * 8,
            fresh_acquisitions=1,
            gpu_cu_spent=0.0,
            new_training_steps=0,
        ),
        caveats=(
            "Exam 1 is a coherent codeword identity / Edit-2 stress test, NOT the sole definition of RF understanding.",
            "Witness pass proves physical identifiability at the raw baseband boundary; learned_host_evaluated=False (strict_pass_roots=0).",
            "Synthetic AWGN baseband simulation; no measured field RF reliability claim.",
        ),
    )
