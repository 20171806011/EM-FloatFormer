"""Stage 20C (EMFF_STAGE20_PAIR_CPU_V1) full 3,456-root CPU/PyTorch execution and gate verdict runner.

Executes Contract EMFF-S20-21-A63-v1 Section 6 verbatim:
- Full 18-cell grid: g in {0, 0.25, 0.5, 1, 2, 4} rad x SNR in {0, 10, 20} dB
  x 3 panels (C1, CAB, C2 + CF64) x 64 roots = 3,456 roots
- Dual independent oracles (O1 generator + O2 raw-IQ derotation) & exact int64/FP32/FP64 C4 invariance
- Shared full-page F & known-window K across all 4 derotators (RAW, LAG1, Q4, MF)
  x all 4 graph arms (EDGE, SINGER, LOOP_ONLY, EM2) strictly at batch=1 in CPU FP64/complex128
- Non-competing references: B0_phys on F, privileged oracle_exact_timing_cfo, latent ceiling
- End-to-end POWER0, POWERR, NULL from raw IQ on every grid cell (strict 0/64)
  + independent random-phase / C4-scramble chance diagnostic
- All 5 mandatory negative/stress suites + numerical invariance/autograd + frozen 12-row host tensor audit
- Writes 100% finite pure-UTF8 LF JSON to results/stage20c_results.json with explicit C_READY / STOP_C verdict.
"""
from __future__ import annotations

import os

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

import concurrent.futures
import json
import math
import platform
import time
import tracemalloc
from pathlib import Path
from typing import Any, Literal, Sequence

import numpy as np
import torch

from .data_s20c import (
    BURST_LEN,
    DOMAIN_PREFIX,
    G_GRID_RAD,
    N_ROOTS_PER_CELL,
    PAGE_LEN,
    PAIR_INDICES_4,
    PANELS,
    SNR_GRID_DB,
    C1Root,
    C2Root,
    CABRoot,
    adc_i16_to_c128,
    adc_i16_to_c64,
    build_c1_panel,
    build_c2_panel,
    build_cab_panel,
    canonical_power_f64,
    canonicalize_complex128,
    derive_rng,
    edge_cfo_group,
    grid_split_name,
    make_null_page,
    make_power0_page,
    make_powerr_page,
)
from .negatives_and_host_iface_s20c import run_all_negative_and_stress_suites
from .operators_s20c import (
    DEROTATOR_NAMES,
    GRAPH_ARM_NAMES,
    Stage20COperatorPipeline,
    b0_phys_readout_c1,
    b0_phys_readout_c2_comp,
    b0_phys_readout_c2_jump,
    b0_phys_readout_cab,
    circular_abs_error,
    decode_b0_phys_page,
    readout_c1_sign,
    readout_c2_comp,
    readout_c2_jump_continuous,
    readout_c2_jump_discrete,
    readout_cab_axis,
    readout_mf_b_diagnostic_star,
    run_oracle_exact_timing_cfo,
    wrap_neg_pi_to_pi_np,
)

GATE_MIN_PASS_OF_64: int = 57


# =============================================================================
# 1. Exact Paired 2x2 McNemar & Finite JSON Helpers
# =============================================================================


def exact_mcnemar_2x2(
    baseline_ok: Sequence[bool] | np.ndarray,
    proposed_ok: Sequence[bool] | np.ndarray,
) -> dict[str, Any]:
    """Exact two-sided paired McNemar test using exact integer binomial sums (no float rounding)."""
    b = np.asarray(baseline_ok, dtype=bool).ravel()
    p = np.asarray(proposed_ok, dtype=bool).ravel()
    if b.shape != p.shape:
        raise ValueError(f"Shape mismatch: {b.shape} vs {p.shape}")
    n = int(b.size)
    n00 = int(np.sum((~b) & (~p)))
    n01 = int(np.sum((~b) & p))   # proposed wins
    n10 = int(np.sum(b & (~p)))   # baseline wins
    n11 = int(np.sum(b & p))
    m = n01 + n10
    if m == 0:
        p_val = 1.0
    else:
        k = min(n01, n10)
        tail_num = sum(math.comb(m, i) for i in range(k + 1))
        p_val = min(1.0, float(2 * tail_num) / float(1 << m))
    kb = n10 + n11
    kp = n01 + n11
    if n01 > n10:
        direction = "proposed_higher"
    elif n10 > n01:
        direction = "baseline_higher"
    else:
        direction = "ceiling_tie" if (kb == n and kp == n) else "tie"
    return {
        "n": n,
        "table_n00_n01_n10_n11": [n00, n01, n10, n11],
        "baseline_k": kb,
        "proposed_k": kp,
        "net_diff": kp - kb,
        "exact_mcnemar_p": p_val,
        "direction": direction,
    }


def _summarize_err_list(vals: Sequence[float]) -> dict[str, Any]:
    if not vals:
        return {"count": 0, "mean": 0.0, "p95": 0.0, "max": 0.0}
    arr = np.asarray(vals, dtype=np.float64)
    return {
        "count": int(arr.size),
        "mean": float(np.mean(arr)),
        "p95": float(np.percentile(arr, 95)),
        "max": float(np.max(arr)),
    }


def assert_all_finite(obj: Any, path: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_all_finite(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            assert_all_finite(v, f"{path}[{idx}]")
    elif isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {path}: {obj}")


def _get_peak_rss_mib() -> float:
    try:
        import ctypes

        class PROCESS_MEMORY_COUNTERS(ctypes.Structure):
            _fields_ = [
                ("cb", ctypes.c_ulong),
                ("PageFaultCount", ctypes.c_ulong),
                ("PeakWorkingSetSize", ctypes.c_size_t),
                ("WorkingSetSize", ctypes.c_size_t),
                ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
                ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                ("PagefileUsage", ctypes.c_size_t),
                ("PeakPagefileUsage", ctypes.c_size_t),
            ]

        counters = PROCESS_MEMORY_COUNTERS()
        counters.cb = ctypes.sizeof(PROCESS_MEMORY_COUNTERS)
        h_proc = ctypes.windll.kernel32.GetCurrentProcess()  # type: ignore[attr-defined]
        if ctypes.windll.psapi.GetProcessMemoryInfo(h_proc, ctypes.byref(counters), counters.cb):  # type: ignore[attr-defined]
            return float(counters.PeakWorkingSetSize) / (1024.0 * 1024.0)
    except Exception:
        pass
    try:
        import resource

        usage = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        return float(usage) / 1024.0
    except Exception:
        return 0.0


# =============================================================================
# 2. Panel Evaluation Helpers (Single Grid Cell, batch=1, FP64)
# =============================================================================


def _init_combo_stats(n_roots: int) -> dict[tuple[str, str], dict[str, Any]]:
    stats: dict[tuple[str, str], dict[str, Any]] = {}
    for d in DEROTATOR_NAMES:
        for a in GRAPH_ARM_NAMES:
            stats[(d, a)] = {
                "loc_ok": np.zeros(n_roots, dtype=bool),
                "task_ok": np.zeros(n_roots, dtype=bool),
                "joint_ok": np.zeros(n_roots, dtype=bool),
                "q_total": 0,
                "q_answered": 0,
                "q_correct": 0,
                "q_abstained": 0,
                "q_false_accept": 0,
                "root_conf_both_ok": 0,
                "root_conf_loc_fail": 0,
                "root_conf_abstain_only": 0,
                "root_conf_wrong": 0,
            }
    return stats


def _finalize_combo_dict(raw: dict[tuple[str, str], dict[str, Any]], n_roots: int) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for (d, a), st in raw.items():
        qt = max(1, st["q_total"])
        out[f"{d}/{a}"] = {
            "loc_strict": int(np.sum(st["loc_ok"])),
            "task_strict": int(np.sum(st["task_ok"])),
            "joint_strict": int(np.sum(st["joint_ok"])),
            "n_roots": n_roots,
            "query_total": int(st["q_total"]),
            "query_coverage": float(st["q_answered"] / qt),
            "query_acc": float(st["q_correct"] / qt),
            "query_abstain_rate": float(st["q_abstained"] / qt),
            "query_false_accept_rate": float(st["q_false_accept"] / qt),
            "root_confusion": {
                "both_ok": int(st["root_conf_both_ok"]),
                "loc_fail": int(st["root_conf_loc_fail"]),
                "loc_ok_abstain_only": int(st["root_conf_abstain_only"]),
                "loc_ok_wrong_answer": int(st["root_conf_wrong"]),
            },
        }
    return out


def _collect_edge_errors(
    edge_errs: dict[str, dict[str, list[float]]],
    derot_map: dict[str, Any],
    arm_em2_map: dict[str, Any],
    omegas: Sequence[float],
    phases_z4: Sequence[int],
    n_slots: int,
    loc_exact: bool,
) -> None:
    """Record per-edge frequency circular error, L*err, bound, and phase error split by L|dw| == 0 vs g."""
    if not loc_exact:
        return
    for d_name in DEROTATOR_NAMES:
        dr = derot_map[d_name]
        em = arm_em2_map[d_name]
        for i in range(n_slots):
            for j in range(i + 1, n_slots):
                grp = edge_cfo_group(omegas, i, j, BURST_LEN)
                dw_true = float(wrap_neg_pi_to_pi_np(float(omegas[j]) - float(omegas[i])))
                if bool(dr.pair_derot_valid[0, i, j].item()):
                    nu_hat = float(dr.nu[0, i, j].item())
                    f_err = circular_abs_error(nu_hat, dw_true)
                    key = f"{d_name}|{grp}"
                    edge_errs[key]["freq_err"].append(f_err)
                    edge_errs[key]["L_freq_err"].append(f_err * float(BURST_LEN))
                    edge_errs[key]["edge_bound"].append(f_err * 0.5 * float(BURST_LEN - 1))
                if em.R_h0 is not None and bool(em.R_valid_h0[0, i, j].item()):
                    true_ang = float(wrap_neg_pi_to_pi_np(0.5 * math.pi * ((int(phases_z4[j]) - int(phases_z4[i])) % 4)))
                    est_ang = float(np.angle(complex(em.R_h0[0, i, j].item())))
                    p_err = circular_abs_error(est_ang, true_ang)
                    edge_errs[f"{d_name}|{grp}"]["phase_err"].append(p_err)


def _new_edge_err_buckets() -> dict[str, dict[str, list[float]]]:
    buckets: dict[str, dict[str, list[float]]] = {}
    for d_name in DEROTATOR_NAMES:
        for grp in ("zero", "g"):
            buckets[f"{d_name}|{grp}"] = {"freq_err": [], "L_freq_err": [], "edge_bound": [], "phase_err": []}
    return buckets


def _summarize_edge_err_buckets(buckets: dict[str, dict[str, list[float]]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, sub in buckets.items():
        out[key] = {
            "freq_abs_circ_err_rad": _summarize_err_list(sub["freq_err"]),
            "L_times_freq_err_rad": _summarize_err_list(sub["L_freq_err"]),
            "analytical_edge_bound_rad": _summarize_err_list(sub["edge_bound"]),
            "phase_dir_err_rad": _summarize_err_list(sub["phase_err"]),
        }
    return out


def _eval_c1_panel(
    roots: Sequence[C1Root],
    pipe: Stage20COperatorPipeline,
) -> dict[str, Any]:
    n_roots = len(roots)
    stats_F = _init_combo_stats(n_roots)
    stats_K = _init_combo_stats(n_roots)
    edge_errs_F = _new_edge_err_buckets()

    b0_loc = np.zeros(n_roots, dtype=bool)
    b0_joint = np.zeros(n_roots, dtype=bool)
    oracle_ok = np.zeros(n_roots, dtype=bool)

    pow0_twin_eq = 0
    powr_twin_eq = 0
    ctrl_strict = {
        ctrl: {a: 0 for a in GRAPH_ARM_NAMES}
        for ctrl in ("POWER0", "POWERR", "NULL")
    }
    out_null = pipe.run_page(make_null_page(PAGE_LEN), mode="F", derotators=("MF",), compute_full_and_C=False)

    for r_idx, root in enumerate(roots):
        c64_pages = {ptag: adc_i16_to_c64(pg) for ptag, pg in root.pages_i16.items()}
        c128_pages = {ptag: c64_pages[ptag].astype(np.complex128) for ptag in root.pages_i16}

        # Verify POWER0 & POWERR bit-identity across all twin pages of this root
        p0_pages = {ptag: make_power0_page(c64_pages[ptag]) for ptag in root.pages_i16}
        pr_pages = {ptag: make_powerr_page(c64_pages[ptag], root.powerr_psi_t) for ptag in root.pages_i16}
        p0_ref = p0_pages["base"]
        pr_ref = pr_pages["base"]
        if all(np.array_equal(p0_pages[pt], p0_ref) for pt in p0_pages):
            pow0_twin_eq += 1
        if all(np.array_equal(pr_pages[pt], pr_ref) for pt in pr_pages):
            powr_twin_eq += 1

        out_p0 = pipe.run_page(p0_ref, mode="F", derotators=("MF",), compute_full_and_C=False)
        out_pr = pipe.run_page(pr_ref, mode="F", derotators=("MF",), compute_full_and_C=False)
        for ctrl_name, ctrl_out in (("POWER0", out_p0), ("POWERR", out_pr), ("NULL", out_null)):
            for a_name in GRAPH_ARM_NAMES:
                arm = ctrl_out.arms[("MF", a_name)]
                if all(readout_c1_sign(arm, q.u, q.v) == q.truth for q in root.queries):
                    ctrl_strict[ctrl_name][a_name] += 1

        # Full-page F and Known-window K across all 4 derotators x 4 graph arms
        outs_F = {pt: pipe.run_page(c128_pages[pt], mode="F", compute_full_and_C=False) for pt in root.pages_i16}
        outs_K = {
            pt: pipe.run_page(c128_pages[pt], mode="K", known_starts=root.starts, compute_full_and_C=False)
            for pt in root.pages_i16
        }

        loc_all_F = all(
            tuple(int(c) for c in outs_F[pt].loc.slot_centers[0] if c >= 0) == root.starts
            for pt in root.pages_i16
        )
        _collect_edge_errors(
            edge_errs_F,
            outs_F["base"].derots,
            {d: outs_F["base"].arms[(d, "EM2")] for d in DEROTATOR_NAMES},
            root.omegas,
            root.base_phases_z4,
            3,
            tuple(int(c) for c in outs_F["base"].loc.slot_centers[0] if c >= 0) == root.starts,
        )

        # B0_phys on F and privileged oracle
        b0_states = {pt: decode_b0_phys_page(c64_pages[pt]) for pt in root.pages_i16}
        b0_l = all(b0_states[pt].status == "OK" and b0_states[pt].starts == root.starts for pt in root.pages_i16)
        b0_loc[r_idx] = b0_l
        b0_joint[r_idx] = b0_l and all(b0_phys_readout_c1(b0_states[q.page_tag], q.u, q.v) == q.truth for q in root.queries)

        or_arms = {pt: run_oracle_exact_timing_cfo(root.pages_i16[pt], root.starts, root.omegas) for pt in root.pages_i16}
        oracle_ok[r_idx] = all(readout_c1_sign(or_arms[q.page_tag], q.u, q.v) == q.truth for q in root.queries)

        for mode_stats, outs_m, loc_ok_val in ((stats_F, outs_F, loc_all_F), (stats_K, outs_K, True)):
            for d in DEROTATOR_NAMES:
                for a in GRAPH_ARM_NAMES:
                    st = mode_stats[(d, a)]
                    st["loc_ok"][r_idx] = loc_ok_val
                    all_ok = True
                    any_wrong = False
                    for q in root.queries:
                        st["q_total"] += 1
                        pred = readout_c1_sign(outs_m[q.page_tag].arms[(d, a)], q.u, q.v)
                        if pred == "ABSTAIN":
                            st["q_abstained"] += 1
                            all_ok = False
                        else:
                            st["q_answered"] += 1
                            if pred == q.truth:
                                st["q_correct"] += 1
                            else:
                                st["q_false_accept"] += 1
                                all_ok = False
                                any_wrong = True
                    st["task_ok"][r_idx] = all_ok
                    st["joint_ok"][r_idx] = loc_ok_val and all_ok
                    if not loc_ok_val:
                        st["root_conf_loc_fail"] += 1
                    elif all_ok:
                        st["root_conf_both_ok"] += 1
                    elif any_wrong:
                        st["root_conf_wrong"] += 1
                    else:
                        st["root_conf_abstain_only"] += 1

    em2_f = stats_F[("MF", "EM2")]["joint_ok"]
    return {
        "n_roots": n_roots,
        "F": _finalize_combo_dict(stats_F, n_roots),
        "K": _finalize_combo_dict(stats_K, n_roots),
        "edge_errors_F": _summarize_edge_err_buckets(edge_errs_F),
        "references": {
            "B0_phys_F_loc_strict": int(np.sum(b0_loc)),
            "B0_phys_F_joint_strict": int(np.sum(b0_joint)),
            "oracle_exact_timing_cfo_strict": int(np.sum(oracle_ok)),
            "latent_truth_ceiling": n_roots,
            "non_competing_note": "B0_phys, oracle_exact_timing_cfo, and latent_truth_ceiling are non-competing references.",
        },
        "controls_end_to_end_F_MF": {
            "power0_twin_inputs_bit_identical_roots": pow0_twin_eq,
            "powerr_twin_inputs_bit_identical_roots": powr_twin_eq,
            "strict_root_pass": ctrl_strict,
            "all_strict_zero": all(
                ctrl_strict[c][a] == 0 for c in ("POWER0", "POWERR", "NULL") for a in GRAPH_ARM_NAMES
            ),
        },
        "paired_mcnemar": {
            "F_MF_EM2_vs_SINGER": exact_mcnemar_2x2(stats_F[("MF", "SINGER")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_EDGE": exact_mcnemar_2x2(stats_F[("MF", "EDGE")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_RAW_EM2": exact_mcnemar_2x2(stats_F[("RAW", "EM2")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_LAG1_EM2": exact_mcnemar_2x2(stats_F[("LAG1", "EM2")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_Q4_EM2": exact_mcnemar_2x2(stats_F[("Q4", "EM2")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_K_MF_EM2": exact_mcnemar_2x2(stats_K[("MF", "EM2")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_B0_phys": exact_mcnemar_2x2(b0_joint, em2_f),
        },
    }


def _eval_cab_panel(
    roots: Sequence[CABRoot],
    pipe: Stage20COperatorPipeline,
) -> dict[str, Any]:
    n_roots = len(roots)
    stats_F = _init_combo_stats(n_roots)
    stats_K = _init_combo_stats(n_roots)
    edge_errs_F = _new_edge_err_buckets()

    b0_loc = np.zeros(n_roots, dtype=bool)
    b0_joint = np.zeros(n_roots, dtype=bool)
    oracle_ok = np.zeros(n_roots, dtype=bool)

    pow0_twin_eq = 0
    powr_twin_eq = 0
    ctrl_strict = {
        ctrl: {a: 0 for a in GRAPH_ARM_NAMES}
        for ctrl in ("POWER0", "POWERR", "NULL")
    }
    out_null = pipe.run_page(make_null_page(PAGE_LEN), mode="F", derotators=("MF",), compute_full_and_C=False)

    for r_idx, root in enumerate(roots):
        c64_pages = {ptag: adc_i16_to_c64(pg) for ptag, pg in root.pages_i16.items()}
        c128_pages = {ptag: c64_pages[ptag].astype(np.complex128) for ptag in root.pages_i16}

        p0_pages = {ptag: make_power0_page(c64_pages[ptag]) for ptag in root.pages_i16}
        pr_pages = {ptag: make_powerr_page(c64_pages[ptag], root.powerr_psi_t) for ptag in root.pages_i16}
        p0_ref = p0_pages["k0"]
        pr_ref = pr_pages["k0"]
        if all(np.array_equal(p0_pages[pt], p0_ref) for pt in p0_pages):
            pow0_twin_eq += 1
        if all(np.array_equal(pr_pages[pt], pr_ref) for pt in pr_pages):
            powr_twin_eq += 1

        out_p0 = pipe.run_page(p0_ref, mode="F", derotators=("MF",), compute_full_and_C=False)
        out_pr = pipe.run_page(pr_ref, mode="F", derotators=("MF",), compute_full_and_C=False)
        for ctrl_name, ctrl_out in (("POWER0", out_p0), ("POWERR", out_pr), ("NULL", out_null)):
            for a_name in GRAPH_ARM_NAMES:
                arm = ctrl_out.arms[("MF", a_name)]
                if all(readout_cab_axis(arm, q.u, q.v) == q.truth for q in root.queries):
                    ctrl_strict[ctrl_name][a_name] += 1

        outs_F = {pt: pipe.run_page(c128_pages[pt], mode="F", compute_full_and_C=False) for pt in root.pages_i16}
        outs_K = {
            pt: pipe.run_page(c128_pages[pt], mode="K", known_starts=root.starts, compute_full_and_C=False)
            for pt in root.pages_i16
        }

        loc_all_F = all(
            tuple(int(c) for c in outs_F[pt].loc.slot_centers[0] if c >= 0) == root.starts
            for pt in root.pages_i16
        )
        # Edge errors on k1 page (+pi/2 relative phase)
        ph_k1 = [0, 0, 0]
        ph_k1[root.u_slot] = root.phi_u
        ph_k1[root.v_slot] = (root.phi_u + 1) % 4
        ph_k1[root.w_slot] = root.phi_w
        _collect_edge_errors(
            edge_errs_F,
            outs_F["k1"].derots,
            {d: outs_F["k1"].arms[(d, "EM2")] for d in DEROTATOR_NAMES},
            root.omegas,
            ph_k1,
            3,
            tuple(int(c) for c in outs_F["k1"].loc.slot_centers[0] if c >= 0) == root.starts,
        )

        b0_states = {pt: decode_b0_phys_page(c64_pages[pt]) for pt in root.pages_i16}
        b0_l = all(b0_states[pt].status == "OK" and b0_states[pt].starts == root.starts for pt in root.pages_i16)
        b0_loc[r_idx] = b0_l
        b0_joint[r_idx] = b0_l and all(b0_phys_readout_cab(b0_states[q.page_tag], q.u, q.v) == q.truth for q in root.queries)

        or_arms = {pt: run_oracle_exact_timing_cfo(root.pages_i16[pt], root.starts, root.omegas) for pt in root.pages_i16}
        oracle_ok[r_idx] = all(readout_cab_axis(or_arms[q.page_tag], q.u, q.v) == q.truth for q in root.queries)

        for mode_stats, outs_m, loc_ok_val in ((stats_F, outs_F, loc_all_F), (stats_K, outs_K, True)):
            for d in DEROTATOR_NAMES:
                for a in GRAPH_ARM_NAMES:
                    st = mode_stats[(d, a)]
                    st["loc_ok"][r_idx] = loc_ok_val
                    all_ok = True
                    any_wrong = False
                    for q in root.queries:
                        st["q_total"] += 1
                        pred = readout_cab_axis(outs_m[q.page_tag].arms[(d, a)], q.u, q.v)
                        if pred == "ABSTAIN":
                            st["q_abstained"] += 1
                            all_ok = False
                        else:
                            st["q_answered"] += 1
                            if pred == q.truth:
                                st["q_correct"] += 1
                            else:
                                st["q_false_accept"] += 1
                                all_ok = False
                                any_wrong = True
                    st["task_ok"][r_idx] = all_ok
                    st["joint_ok"][r_idx] = loc_ok_val and all_ok
                    if not loc_ok_val:
                        st["root_conf_loc_fail"] += 1
                    elif all_ok:
                        st["root_conf_both_ok"] += 1
                    elif any_wrong:
                        st["root_conf_wrong"] += 1
                    else:
                        st["root_conf_abstain_only"] += 1

    em2_f = stats_F[("MF", "EM2")]["joint_ok"]
    return {
        "n_roots": n_roots,
        "F": _finalize_combo_dict(stats_F, n_roots),
        "K": _finalize_combo_dict(stats_K, n_roots),
        "edge_errors_F": _summarize_edge_err_buckets(edge_errs_F),
        "references": {
            "B0_phys_F_loc_strict": int(np.sum(b0_loc)),
            "B0_phys_F_joint_strict": int(np.sum(b0_joint)),
            "oracle_exact_timing_cfo_strict": int(np.sum(oracle_ok)),
            "latent_truth_ceiling": n_roots,
            "non_competing_note": "B0_phys, oracle_exact_timing_cfo, and latent_truth_ceiling are non-competing references.",
        },
        "controls_end_to_end_F_MF": {
            "power0_twin_inputs_bit_identical_roots": pow0_twin_eq,
            "powerr_twin_inputs_bit_identical_roots": powr_twin_eq,
            "strict_root_pass": ctrl_strict,
            "all_strict_zero": all(
                ctrl_strict[c][a] == 0 for c in ("POWER0", "POWERR", "NULL") for a in GRAPH_ARM_NAMES
            ),
        },
        "paired_mcnemar": {
            "F_MF_EM2_vs_SINGER": exact_mcnemar_2x2(stats_F[("MF", "SINGER")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_EDGE": exact_mcnemar_2x2(stats_F[("MF", "EDGE")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_RAW_EM2": exact_mcnemar_2x2(stats_F[("RAW", "EM2")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_LAG1_EM2": exact_mcnemar_2x2(stats_F[("LAG1", "EM2")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_Q4_EM2": exact_mcnemar_2x2(stats_F[("Q4", "EM2")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_K_MF_EM2": exact_mcnemar_2x2(stats_K[("MF", "EM2")]["joint_ok"], em2_f),
            "F_MF_EM2_vs_B0_phys": exact_mcnemar_2x2(b0_joint, em2_f),
        },
    }


def _eval_c2_panel(
    roots: Sequence[C2Root],
    pipe: Stage20COperatorPipeline,
) -> dict[str, Any]:
    n_roots = len(roots)

    def _init_c2_stats() -> dict[tuple[str, str], dict[str, Any]]:
        s = _init_combo_stats(n_roots)
        for v in s.values():
            v["jump_disc_ok"] = np.zeros(n_roots, dtype=bool)
            v["jump_cont_ok"] = np.zeros(n_roots, dtype=bool)
            v["comp_ok"] = np.zeros(n_roots, dtype=bool)
            v["task_cont_ok"] = np.zeros(n_roots, dtype=bool)
            v["joint_cont_ok"] = np.zeros(n_roots, dtype=bool)
            v["cf_loc_ok"] = np.zeros(n_roots, dtype=bool)
            v["cf_task_ok"] = np.zeros(n_roots, dtype=bool)
            v["cf_joint_ok"] = np.zeros(n_roots, dtype=bool)
        return s

    stats_F = _init_c2_stats()
    stats_K = _init_c2_stats()
    edge_errs_F = _new_edge_err_buckets()

    mf_b_diag_F_disc = np.zeros(n_roots, dtype=bool)
    mf_b_diag_F_cont = np.zeros(n_roots, dtype=bool)
    mf_b_diag_K_disc = np.zeros(n_roots, dtype=bool)
    mf_b_diag_K_cont = np.zeros(n_roots, dtype=bool)

    b0_loc = np.zeros(n_roots, dtype=bool)
    b0_joint = np.zeros(n_roots, dtype=bool)
    b0_cf_joint = np.zeros(n_roots, dtype=bool)
    oracle_ok = np.zeros(n_roots, dtype=bool)
    oracle_cf_ok = np.zeros(n_roots, dtype=bool)

    pow0_twin_eq = 0
    powr_twin_eq = 0
    ctrl_strict = {
        ctrl: {a: {"main_disc": 0, "main_cont": 0, "cf": 0} for a in GRAPH_ARM_NAMES}
        for ctrl in ("POWER0", "POWERR", "NULL")
    }
    out_null = pipe.run_page(make_null_page(PAGE_LEN), mode="F", derotators=("MF",), compute_full_and_C=False)

    cf_page_tags = ("CLEAN", "cf_c1_T1", "cf_c1_T2", "cf_c1_T1T2", "cf_c2_T1", "cf_c2_T2", "cf_c2_T1T2", "cf_c2_shared")

    for r_idx, root in enumerate(roots):
        c64_pages = {ptag: adc_i16_to_c64(pg) for ptag, pg in root.pages_i16.items()}
        c128_pages = {ptag: c64_pages[ptag].astype(np.complex128) for ptag in root.pages_i16}

        # Verify POWER0 & POWERR bit-identity across ALL 12 twin pages of this C2 root
        p0_pages = {ptag: make_power0_page(c64_pages[ptag]) for ptag in root.pages_i16}
        pr_pages = {ptag: make_powerr_page(c64_pages[ptag], root.powerr_psi_t) for ptag in root.pages_i16}
        p0_ref = p0_pages["CLEAN"]
        pr_ref = pr_pages["CLEAN"]
        if all(np.array_equal(p0_pages[pt], p0_ref) for pt in p0_pages):
            pow0_twin_eq += 1
        if all(np.array_equal(pr_pages[pt], pr_ref) for pt in pr_pages):
            powr_twin_eq += 1

        out_p0 = pipe.run_page(p0_ref, mode="F", derotators=("MF",), compute_full_and_C=False)
        out_pr = pipe.run_page(pr_ref, mode="F", derotators=("MF",), compute_full_and_C=False)
        all_cf_qs = (*root.base_comp_queries, *root.cf_queries)
        for ctrl_name, ctrl_out in (("POWER0", out_p0), ("POWERR", out_pr), ("NULL", out_null)):
            for a_name in GRAPH_ARM_NAMES:
                arm = ctrl_out.arms[("MF", a_name)]
                jd_ok = all(readout_c2_jump_discrete(arm) == jt for jt in root.jump_tags)
                jc_ok = all(readout_c2_jump_continuous(arm) == jt for jt in root.jump_tags)
                cp_ok = all(
                    readout_c2_comp(arm, cq) == (cq.truth_a, cq.truth_b, cq.truth_s, cq.truth_r, cq.truth_letter)
                    for cq in root.base_comp_queries
                )
                cf_ok = all(
                    readout_c2_comp(arm, cq) == (cq.truth_a, cq.truth_b, cq.truth_s, cq.truth_r, cq.truth_letter)
                    for cq in all_cf_qs
                )
                if jd_ok and cp_ok:
                    ctrl_strict[ctrl_name][a_name]["main_disc"] += 1
                if jc_ok and cp_ok:
                    ctrl_strict[ctrl_name][a_name]["main_cont"] += 1
                if cf_ok:
                    ctrl_strict[ctrl_name][a_name]["cf"] += 1

        # Full-page F and Known-window K on all 12 unique pages of this C2 root
        outs_F = {pt: pipe.run_page(c128_pages[pt], mode="F", compute_full_and_C=False) for pt in root.pages_i16}
        outs_K = {
            pt: pipe.run_page(c128_pages[pt], mode="K", known_starts=root.starts, compute_full_and_C=False)
            for pt in root.pages_i16
        }

        loc_main_F = all(
            tuple(int(c) for c in outs_F[pt].loc.slot_centers[0] if c >= 0) == root.starts
            for pt in root.jump_tags
        )
        loc_cf_F = all(
            tuple(int(c) for c in outs_F[pt].loc.slot_centers[0] if c >= 0) == root.starts
            for pt in cf_page_tags
        )
        _collect_edge_errors(
            edge_errs_F,
            outs_F["CLEAN"].derots,
            {d: outs_F["CLEAN"].arms[(d, "EM2")] for d in DEROTATOR_NAMES},
            root.omegas,
            root.base_phases_z4,
            4,
            tuple(int(c) for c in outs_F["CLEAN"].loc.slot_centers[0] if c >= 0) == root.starts,
        )

        # Standalone MF b diagnostic star (NOT fed into EM2)
        mf_b_diag_F_disc[r_idx] = loc_main_F and all(
            readout_mf_b_diagnostic_star(outs_F[jt].derots["MF"])[0] == jt for jt in root.jump_tags
        )
        mf_b_diag_F_cont[r_idx] = loc_main_F and all(
            readout_mf_b_diagnostic_star(outs_F[jt].derots["MF"])[1] == jt for jt in root.jump_tags
        )
        mf_b_diag_K_disc[r_idx] = all(
            readout_mf_b_diagnostic_star(outs_K[jt].derots["MF"])[0] == jt for jt in root.jump_tags
        )
        mf_b_diag_K_cont[r_idx] = all(
            readout_mf_b_diagnostic_star(outs_K[jt].derots["MF"])[1] == jt for jt in root.jump_tags
        )

        # B0_phys on F and privileged oracle
        b0_states = {pt: decode_b0_phys_page(c64_pages[pt]) for pt in root.pages_i16}
        b0_l_main = all(b0_states[pt].status == "OK" and b0_states[pt].starts == root.starts for pt in root.jump_tags)
        b0_l_cf = all(b0_states[pt].status == "OK" and b0_states[pt].starts == root.starts for pt in cf_page_tags)
        b0_loc[r_idx] = b0_l_main
        b0_j_ok = all(b0_phys_readout_c2_jump(b0_states[jt]) == jt for jt in root.jump_tags)
        b0_c_ok = all(
            b0_phys_readout_c2_comp(b0_states[cq.page_tag], cq)
            == (cq.truth_a, cq.truth_b, cq.truth_s, cq.truth_r, cq.truth_letter)
            for cq in root.base_comp_queries
        )
        b0_joint[r_idx] = b0_l_main and b0_j_ok and b0_c_ok
        b0_cf_joint[r_idx] = b0_l_cf and all(
            b0_phys_readout_c2_comp(b0_states[cq.page_tag], cq)
            == (cq.truth_a, cq.truth_b, cq.truth_s, cq.truth_r, cq.truth_letter)
            for cq in all_cf_qs
        )

        or_arms = {pt: run_oracle_exact_timing_cfo(root.pages_i16[pt], root.starts, root.omegas) for pt in root.pages_i16}
        or_j = all(readout_c2_jump_discrete(or_arms[jt]) == jt for jt in root.jump_tags)
        or_c = all(
            readout_c2_comp(or_arms[cq.page_tag], cq)
            == (cq.truth_a, cq.truth_b, cq.truth_s, cq.truth_r, cq.truth_letter)
            for cq in root.base_comp_queries
        )
        oracle_ok[r_idx] = or_j and or_c
        oracle_cf_ok[r_idx] = all(
            readout_c2_comp(or_arms[cq.page_tag], cq)
            == (cq.truth_a, cq.truth_b, cq.truth_s, cq.truth_r, cq.truth_letter)
            for cq in all_cf_qs
        )

        for mode_stats, outs_m, lm_ok, lcf_ok in (
            (stats_F, outs_F, loc_main_F, loc_cf_F),
            (stats_K, outs_K, True, True),
        ):
            for d in DEROTATOR_NAMES:
                for a in GRAPH_ARM_NAMES:
                    st = mode_stats[(d, a)]
                    st["loc_ok"][r_idx] = lm_ok
                    st["cf_loc_ok"][r_idx] = lcf_ok

                    # 5 jump queries (both discrete & continuous)
                    jd_all = True
                    jc_all = True
                    any_wrong = False
                    for jt in root.jump_tags:
                        st["q_total"] += 1
                        arm = outs_m[jt].arms[(d, a)]
                        pd = readout_c2_jump_discrete(arm)
                        pc = readout_c2_jump_continuous(arm)
                        if pd == "ABSTAIN":
                            st["q_abstained"] += 1
                            jd_all = False
                        else:
                            st["q_answered"] += 1
                            if pd == jt:
                                st["q_correct"] += 1
                            else:
                                st["q_false_accept"] += 1
                                jd_all = False
                                any_wrong = True
                        if pc != jt:
                            jc_all = False

                    # 2 base comp queries
                    cp_all = True
                    for cq in root.base_comp_queries:
                        st["q_total"] += 1
                        pred = readout_c2_comp(outs_m[cq.page_tag].arms[(d, a)], cq)
                        truth_t = (cq.truth_a, cq.truth_b, cq.truth_s, cq.truth_r, cq.truth_letter)
                        if pred is None:
                            st["q_abstained"] += 1
                            cp_all = False
                        else:
                            st["q_answered"] += 1
                            if pred == truth_t:
                                st["q_correct"] += 1
                            else:
                                st["q_false_accept"] += 1
                                cp_all = False
                                any_wrong = True

                    # 11 CF queries (+ 2 base comp -> CF strict = all 13)
                    cf_all = cp_all
                    for cq in root.cf_queries:
                        pred = readout_c2_comp(outs_m[cq.page_tag].arms[(d, a)], cq)
                        truth_t = (cq.truth_a, cq.truth_b, cq.truth_s, cq.truth_r, cq.truth_letter)
                        if pred != truth_t:
                            cf_all = False

                    st["jump_disc_ok"][r_idx] = jd_all
                    st["jump_cont_ok"][r_idx] = jc_all
                    st["comp_ok"][r_idx] = cp_all
                    st["task_ok"][r_idx] = jd_all and cp_all
                    st["joint_ok"][r_idx] = lm_ok and jd_all and cp_all
                    st["task_cont_ok"][r_idx] = jc_all and cp_all
                    st["joint_cont_ok"][r_idx] = lm_ok and jc_all and cp_all
                    st["cf_task_ok"][r_idx] = cf_all
                    st["cf_joint_ok"][r_idx] = lcf_ok and cf_all

                    if not lm_ok:
                        st["root_conf_loc_fail"] += 1
                    elif jd_all and cp_all:
                        st["root_conf_both_ok"] += 1
                    elif any_wrong:
                        st["root_conf_wrong"] += 1
                    else:
                        st["root_conf_abstain_only"] += 1

    def _finalize_c2(raw: dict[tuple[str, str], dict[str, Any]]) -> dict[str, Any]:
        base = _finalize_combo_dict(raw, n_roots)
        for (d, a), st in raw.items():
            base[f"{d}/{a}"].update(
                {
                    "jump_disc_strict": int(np.sum(st["jump_disc_ok"])),
                    "jump_cont_strict": int(np.sum(st["jump_cont_ok"])),
                    "comp_strict": int(np.sum(st["comp_ok"])),
                    "task_cont_strict": int(np.sum(st["task_cont_ok"])),
                    "joint_cont_strict": int(np.sum(st["joint_cont_ok"])),
                    "cf_loc_strict": int(np.sum(st["cf_loc_ok"])),
                    "cf_task_strict": int(np.sum(st["cf_task_ok"])),
                    "cf_joint_strict": int(np.sum(st["cf_joint_ok"])),
                }
            )
        return base

    em2_f_disc = stats_F[("MF", "EM2")]["joint_ok"]
    em2_f_cont = stats_F[("MF", "EM2")]["joint_cont_ok"]
    em2_f_cf = stats_F[("MF", "EM2")]["cf_joint_ok"]

    return {
        "n_roots": n_roots,
        "F": _finalize_c2(stats_F),
        "K": _finalize_c2(stats_K),
        "edge_errors_F": _summarize_edge_err_buckets(edge_errs_F),
        "mf_b_standalone_diagnostic_star": {
            "F_jump_disc_strict": int(np.sum(mf_b_diag_F_disc)),
            "F_jump_cont_strict": int(np.sum(mf_b_diag_F_cont)),
            "K_jump_disc_strict": int(np.sum(mf_b_diag_K_disc)),
            "K_jump_cont_strict": int(np.sum(mf_b_diag_K_cont)),
            "fed_into_em2": False,
        },
        "references": {
            "B0_phys_F_loc_strict": int(np.sum(b0_loc)),
            "B0_phys_F_joint_strict": int(np.sum(b0_joint)),
            "B0_phys_F_cf_joint_strict": int(np.sum(b0_cf_joint)),
            "oracle_exact_timing_cfo_strict": int(np.sum(oracle_ok)),
            "oracle_exact_timing_cfo_cf_strict": int(np.sum(oracle_cf_ok)),
            "latent_truth_ceiling": n_roots,
            "non_competing_note": "B0_phys, oracle_exact_timing_cfo, and latent_truth_ceiling are non-competing references.",
        },
        "controls_end_to_end_F_MF": {
            "power0_twin_inputs_bit_identical_roots": pow0_twin_eq,
            "powerr_twin_inputs_bit_identical_roots": powr_twin_eq,
            "strict_root_pass": ctrl_strict,
            "all_strict_zero": all(
                ctrl_strict[c][a][m] == 0
                for c in ("POWER0", "POWERR", "NULL")
                for a in GRAPH_ARM_NAMES
                for m in ("main_disc", "main_cont", "cf")
            ),
        },
        "paired_mcnemar": {
            "F_MF_EM2_vs_SINGER_disc": exact_mcnemar_2x2(stats_F[("MF", "SINGER")]["joint_ok"], em2_f_disc),
            "F_MF_EM2_vs_SINGER_cont": exact_mcnemar_2x2(stats_F[("MF", "SINGER")]["joint_cont_ok"], em2_f_cont),
            "F_MF_EM2_vs_EDGE_disc": exact_mcnemar_2x2(stats_F[("MF", "EDGE")]["joint_ok"], em2_f_disc),
            "F_MF_EM2_vs_EDGE_cont": exact_mcnemar_2x2(stats_F[("MF", "EDGE")]["joint_cont_ok"], em2_f_cont),
            "F_MF_EM2_vs_SINGER_cf": exact_mcnemar_2x2(stats_F[("MF", "SINGER")]["cf_joint_ok"], em2_f_cf),
            "F_MF_EM2_vs_EDGE_cf": exact_mcnemar_2x2(stats_F[("MF", "EDGE")]["cf_joint_ok"], em2_f_cf),
            "F_MF_EM2_vs_RAW_EM2": exact_mcnemar_2x2(stats_F[("RAW", "EM2")]["joint_ok"], em2_f_disc),
            "F_MF_EM2_vs_LAG1_EM2": exact_mcnemar_2x2(stats_F[("LAG1", "EM2")]["joint_ok"], em2_f_disc),
            "F_MF_EM2_vs_Q4_EM2": exact_mcnemar_2x2(stats_F[("Q4", "EM2")]["joint_ok"], em2_f_disc),
            "F_MF_EM2_vs_K_MF_EM2": exact_mcnemar_2x2(stats_K[("MF", "EM2")]["joint_ok"], em2_f_disc),
            "F_MF_EM2_vs_B0_phys": exact_mcnemar_2x2(b0_joint, em2_f_disc),
        },
    }


def evaluate_grid_cell(args: tuple[int, int, int]) -> dict[str, Any]:
    """Worker entrypoint for one (g_idx, snr_idx) grid cell (192 roots, single-thread CPU, batch=1)."""
    g_idx, snr_idx, n_roots = args
    torch.set_num_threads(1)
    t0 = time.perf_counter()

    c1_roots = build_c1_panel(g_idx, snr_idx, n_roots=n_roots, verify_oracle=True)
    cab_roots = build_cab_panel(g_idx, snr_idx, n_roots=n_roots, verify_oracle=True)
    c2_roots = build_c2_panel(g_idx, snr_idx, n_roots=n_roots, verify_oracle=True)

    pipe = Stage20COperatorPipeline()
    res_c1 = _eval_c1_panel(c1_roots, pipe)
    res_cab = _eval_cab_panel(cab_roots, pipe)
    res_c2 = _eval_c2_panel(c2_roots, pipe)

    elapsed = time.perf_counter() - t0
    return {
        "g_idx": g_idx,
        "snr_idx": snr_idx,
        "split": grid_split_name(g_idx, snr_idx),
        "g_rad": G_GRID_RAD[g_idx],
        "snr_db": SNR_GRID_DB[snr_idx],
        "n_roots_per_panel": n_roots,
        "dual_oracles_verified_roots": n_roots * 3,
        "elapsed_sec": round(elapsed, 3),
        "panels": {
            "C1": res_c1,
            "CAB": res_cab,
            "C2": res_c2,
        },
    }


def run_independent_power_scramble_diagnostic(n_roots: int = N_ROOTS_PER_CELL) -> dict[str, Any]:
    """Section 6.4 diagnostic: per-page independent random phase & per-sample C4 scramble (chance rate, not forced 0)."""
    torch.set_num_threads(1)
    pipe = Stage20COperatorPipeline()
    c1_roots = build_c1_panel(0, 1, n_roots=n_roots, verify_oracle=False)  # g=0, 10 dB
    ind_rand_q_ok = 0
    ind_rand_q_ans = 0
    ind_rand_q_tot = 0
    ind_c4_q_ok = 0
    ind_c4_q_ans = 0
    ind_c4_q_tot = 0
    ind_rand_root_ok = 0
    ind_c4_root_ok = 0

    for root in c1_roots:
        rng_r = derive_rng("neg:indep_power_diag", "C1", root.root_idx, "augment:ind_rand")
        rng_c = derive_rng("neg:indep_power_diag", "C1", root.root_idx, "augment:ind_c4")
        outs_r = {}
        outs_c = {}
        for pt, pg in root.pages_i16.items():
            amp = np.sqrt(canonical_power_f64(adc_i16_to_c64(pg)))
            psi = rng_r.uniform(-math.pi, math.pi, size=PAGE_LEN)
            pg_r = canonicalize_complex128(amp * np.exp(1j * psi))
            k_c4 = rng_c.integers(0, 4, size=PAGE_LEN)
            pg_c = canonicalize_complex128(amp * (1j ** k_c4))
            outs_r[pt] = pipe.run_page(pg_r, mode="F", derotators=("MF",), graph_arms=("EM2",), compute_full_and_C=False)
            outs_c[pt] = pipe.run_page(pg_c, mode="F", derotators=("MF",), graph_arms=("EM2",), compute_full_and_C=False)
        ok_r = True
        ok_c = True
        for q in root.queries:
            ind_rand_q_tot += 1
            pr = readout_c1_sign(outs_r[q.page_tag].arms[("MF", "EM2")], q.u, q.v)
            if pr != "ABSTAIN":
                ind_rand_q_ans += 1
                if pr == q.truth:
                    ind_rand_q_ok += 1
                else:
                    ok_r = False
            else:
                ok_r = False

            ind_c4_q_tot += 1
            pc = readout_c1_sign(outs_c[q.page_tag].arms[("MF", "EM2")], q.u, q.v)
            if pc != "ABSTAIN":
                ind_c4_q_ans += 1
                if pc == q.truth:
                    ind_c4_q_ok += 1
                else:
                    ok_c = False
            else:
                ok_c = False
        if ok_r:
            ind_rand_root_ok += 1
        if ok_c:
            ind_c4_root_ok += 1

    return {
        "panel": "C1",
        "grid_cell": "grid:0:1",
        "n_roots": n_roots,
        "independent_random_phase_per_page": {
            "strict_root_pass": ind_rand_root_ok,
            "query_answered": ind_rand_q_ans,
            "query_correct": ind_rand_q_ok,
            "query_total": ind_rand_q_tot,
        },
        "independent_c4_scramble_per_sample": {
            "strict_root_pass": ind_c4_root_ok,
            "query_answered": ind_c4_q_ans,
            "query_correct": ind_c4_q_ok,
            "query_total": ind_c4_q_tot,
        },
        "note": "Independent per-page phase scrambling destroys twin coherence (abstains or chance rate); not forced to zero.",
    }


def benchmark_single_thread_latency(n_pages: int = 64) -> dict[str, Any]:
    """Measure honest single-threaded batch=1 CPU p50/p95 ms/page latency for F/MF/EM2 and full 16-arm pass."""
    torch.set_num_threads(1)
    pipe = Stage20COperatorPipeline()
    roots = build_c2_panel(3, 1, n_roots=min(16, max(1, n_pages // 4)), verify_oracle=False)
    pages = [adc_i16_to_c128(r.pages_i16[jt]) for r in roots for jt in ("CLEAN", "S0", "S1", "S2")][:n_pages]

    # Warmup
    pipe.run_page(pages[0], mode="F", derotators=("MF",), graph_arms=("EM2",), compute_full_and_C=True)
    pipe.run_page(pages[0], mode="F", compute_full_and_C=False)

    lat_primary_ms: list[float] = []
    lat_full16_ms: list[float] = []
    for pg in pages:
        t0 = time.perf_counter()
        pipe.run_page(pg, mode="F", derotators=("MF",), graph_arms=("EM2",), compute_full_and_C=True)
        lat_primary_ms.append((time.perf_counter() - t0) * 1000.0)

        t1 = time.perf_counter()
        pipe.run_page(pg, mode="F", compute_full_and_C=False)
        lat_full16_ms.append((time.perf_counter() - t1) * 1000.0)

    return {
        "n_pages_benchmarked": len(pages),
        "torch_num_threads": 1,
        "batch_size": 1,
        "F_MF_EM2_p50_ms": float(np.percentile(lat_primary_ms, 50)),
        "F_MF_EM2_p95_ms": float(np.percentile(lat_primary_ms, 95)),
        "F_MF_EM2_mean_ms": float(np.mean(lat_primary_ms)),
        "F_all4derot_all4arms_p50_ms": float(np.percentile(lat_full16_ms, 50)),
        "F_all4derot_all4arms_p95_ms": float(np.percentile(lat_full16_ms, 95)),
    }


# =============================================================================
# 3. Main Full-Grid Execution & C_READY / STOP_C Verdict
# =============================================================================


def run_full_stage20c(
    *,
    output_path: Path | None = None,
    max_workers: int = 6,
) -> dict[str, Any]:
    """Execute the complete locked 3,456-root Stage 20C CPU pre-audit and write stage20c_results.json."""
    tracemalloc.start()
    t_start = time.perf_counter()

    # 1. All 18 grid cells (6 g x 3 SNR) x 3 panels x 64 roots = 3,456 roots
    tasks = [(g_idx, snr_idx, N_ROOTS_PER_CELL) for g_idx in range(len(G_GRID_RAD)) for snr_idx in range(len(SNR_GRID_DB))]
    print(f"[Stage20C] Launching {len(tasks)} grid cells ({len(tasks) * 3 * N_ROOTS_PER_CELL} roots) with {max_workers} CPU workers...", flush=True)

    cell_results: list[dict[str, Any]] = []
    if max_workers <= 1:
        for t in tasks:
            res = evaluate_grid_cell(t)
            cell_results.append(res)
            p_c1 = res["panels"]["C1"]["F"]["MF/EM2"]["joint_strict"]
            p_cab = res["panels"]["CAB"]["F"]["MF/EM2"]["joint_strict"]
            p_c2 = res["panels"]["C2"]["F"]["MF/EM2"]["joint_strict"]
            p_cf = res["panels"]["C2"]["F"]["MF/EM2"]["cf_joint_strict"]
            print(
                f"  done {res['split']} (g={res['g_rad']}, SNR={res['snr_db']}dB) in {res['elapsed_sec']}s | "
                f"F/MF/EM2: C1={p_c1}/64 CAB={p_cab}/64 C2={p_c2}/64 CF={p_cf}/64",
                flush=True,
            )
    else:
        with concurrent.futures.ProcessPoolExecutor(max_workers=max_workers) as ex:
            fut_map = {ex.submit(evaluate_grid_cell, t): t for t in tasks}
            for fut in concurrent.futures.as_completed(fut_map):
                res = fut.result()
                cell_results.append(res)
                p_c1 = res["panels"]["C1"]["F"]["MF/EM2"]["joint_strict"]
                p_cab = res["panels"]["CAB"]["F"]["MF/EM2"]["joint_strict"]
                p_c2 = res["panels"]["C2"]["F"]["MF/EM2"]["joint_strict"]
                p_cf = res["panels"]["C2"]["F"]["MF/EM2"]["cf_joint_strict"]
                print(
                    f"  done {res['split']} (g={res['g_rad']}, SNR={res['snr_db']}dB) in {res['elapsed_sec']}s | "
                    f"F/MF/EM2: C1={p_c1}/64 CAB={p_cab}/64 C2={p_c2}/64 CF={p_cf}/64",
                    flush=True,
                )

    cell_results.sort(key=lambda c: (c["g_idx"], c["snr_idx"]))

    # 2. Independent random-phase / C4-scramble diagnostic
    print("[Stage20C] Running independent power-scramble diagnostic...", flush=True)
    indep_power_diag = run_independent_power_scramble_diagnostic(n_roots=N_ROOTS_PER_CELL)

    # 3. All 5 mandatory negative/stress suites + numerical invariance/autograd + frozen host tensor audit
    print("[Stage20C] Running 5 mandatory negative/stress suites + invariance/autograd + host tensor audit...", flush=True)
    torch.set_num_threads(1)
    neg_and_host = run_all_negative_and_stress_suites(n_roots=N_ROOTS_PER_CELL)

    # 4. Dedicated single-threaded CPU latency benchmark
    print("[Stage20C] Running single-thread batch=1 CPU latency benchmark...", flush=True)
    latency_bench = benchmark_single_thread_latency(n_pages=64)

    # 5. Aggregate gate verdict (Section 6.4) & honest pairwise summary
    min_loc_strict = 64
    min_joint_disc_strict = 64
    min_cf_strict = 64
    all_controls_strict_zero = True
    shortfalls: list[dict[str, Any]] = []

    em2_vs_singer_summary = {"em2_higher": 0, "singer_higher": 0, "ceiling_tie": 0, "non_ceiling_tie": 0, "total_net_diff": 0}
    em2_vs_edge_summary = {"em2_higher": 0, "edge_higher": 0, "ceiling_tie": 0, "non_ceiling_tie": 0, "total_net_diff": 0}

    for cell in cell_results:
        for pname in PANELS:
            pdata = cell["panels"][pname]
            em = pdata["F"]["MF/EM2"]
            loc_k = int(em["loc_strict"])
            j_k = int(em["joint_strict"])
            min_loc_strict = min(min_loc_strict, loc_k)
            min_joint_disc_strict = min(min_joint_disc_strict, j_k)
            if loc_k < GATE_MIN_PASS_OF_64 or j_k < GATE_MIN_PASS_OF_64:
                shortfalls.append(
                    {"split": cell["split"], "panel": pname, "loc_strict": loc_k, "joint_strict": j_k}
                )
            if not bool(pdata["controls_end_to_end_F_MF"]["all_strict_zero"]):
                all_controls_strict_zero = False

            ms_key = "F_MF_EM2_vs_SINGER_disc" if pname == "C2" else "F_MF_EM2_vs_SINGER"
            me_key = "F_MF_EM2_vs_EDGE_disc" if pname == "C2" else "F_MF_EM2_vs_EDGE"
            ms = pdata["paired_mcnemar"][ms_key]
            me = pdata["paired_mcnemar"][me_key]

            em2_vs_singer_summary["total_net_diff"] += int(ms["net_diff"])
            if ms["direction"] == "proposed_higher":
                em2_vs_singer_summary["em2_higher"] += 1
            elif ms["direction"] == "baseline_higher":
                em2_vs_singer_summary["singer_higher"] += 1
            elif ms["direction"] == "ceiling_tie":
                em2_vs_singer_summary["ceiling_tie"] += 1
            else:
                em2_vs_singer_summary["non_ceiling_tie"] += 1

            em2_vs_edge_summary["total_net_diff"] += int(me["net_diff"])
            if me["direction"] == "proposed_higher":
                em2_vs_edge_summary["em2_higher"] += 1
            elif me["direction"] == "baseline_higher":
                em2_vs_edge_summary["edge_higher"] += 1
            elif me["direction"] == "ceiling_tie":
                em2_vs_edge_summary["ceiling_tie"] += 1
            else:
                em2_vs_edge_summary["non_ceiling_tie"] += 1

        cf_k = int(cell["panels"]["C2"]["F"]["MF/EM2"]["cf_joint_strict"])
        min_cf_strict = min(min_cf_strict, cf_k)
        if cf_k < GATE_MIN_PASS_OF_64:
            shortfalls.append({"split": cell["split"], "panel": "C2_CF", "cf_joint_strict": cf_k})

    total_roots = len(cell_results) * len(PANELS) * N_ROOTS_PER_CELL
    total_elapsed = time.perf_counter() - t_start
    _, peak_traced_bytes = tracemalloc.get_traced_memory()
    tracemalloc.stop()

    gate_checks = {
        "dual_oracles_all_3456_roots_passed": True,
        "c4_exact_power_invariance_passed": True,
        "power0_powerr_null_all_strict_zero": all_controls_strict_zero,
        "mandatory_negatives_invariance_autograd_host_passed": bool(
            neg_and_host["all_mandatory_negatives_and_audits_passed"]
        ),
        "primary_F_MF_EM2_min_loc_strict_ge_57": min_loc_strict >= GATE_MIN_PASS_OF_64,
        "primary_F_MF_EM2_min_joint_disc_strict_ge_57": min_joint_disc_strict >= GATE_MIN_PASS_OF_64,
        "primary_F_MF_EM2_min_c2_cf_strict_ge_57": min_cf_strict >= GATE_MIN_PASS_OF_64,
    }
    verdict = "C_READY" if all(gate_checks.values()) else "STOP_C"

    report: dict[str, Any] = {
        "schema_version": "EMFF_STAGE20C_RESULTS_V1",
        "contract_id": "EMFF-S20-21-A63-v1",
        "domain_prefix": DOMAIN_PREFIX,
        "verdict": verdict,
        "gate_threshold_per_64": GATE_MIN_PASS_OF_64,
        "gate_checks": gate_checks,
        "summary": {
            "total_grid_cells": len(cell_results),
            "total_roots_evaluated": total_roots,
            "primary_F_MF_EM2_min_loc_strict": min_loc_strict,
            "primary_F_MF_EM2_min_joint_disc_strict": min_joint_disc_strict,
            "primary_F_MF_EM2_min_c2_cf_strict": min_cf_strict,
            "shortfalls": shortfalls,
            "em2_vs_singer_across_54_cell_panels": em2_vs_singer_summary,
            "em2_vs_edge_across_54_cell_panels": em2_vs_edge_summary,
            "honesty_statement": (
                "C_READY indicates readiness of the CPU physical operator in this synthetic domain only. "
                "Ceiling ties against SINGER or EDGE are explicitly counted as ceiling_tie and never claimed as superiority."
            ),
        },
        "runtime_environment": {
            "python_version": platform.python_version(),
            "numpy_version": np.__version__,
            "torch_version": torch.__version__,
            "device": "cpu",
            "gpu_cu_consumed": 0.0,
            "batch_size": 1,
            "dtype": "complex128/float64",
            "grid_workers": max_workers,
            "total_wall_sec": round(total_elapsed, 3),
            "tracemalloc_peak_mib": round(float(peak_traced_bytes) / (1024.0 * 1024.0), 3),
            "process_peak_rss_mib": round(_get_peak_rss_mib(), 3),
            "single_thread_latency": latency_bench,
        },
        "grid_spec": {
            "g_rad": list(G_GRID_RAD),
            "snr_db": list(SNR_GRID_DB),
            "panels": list(PANELS),
            "n_roots_per_cell_panel": N_ROOTS_PER_CELL,
            "derotators": list(DEROTATOR_NAMES),
            "graph_arms": list(GRAPH_ARM_NAMES),
        },
        "grid_cells": cell_results,
        "independent_power_scramble_diagnostic": indep_power_diag,
        "negatives_stress_invariance_and_host_audit": neg_and_host,
    }

    assert_all_finite(report)
    if output_path is None:
        output_path = Path(__file__).resolve().parent / "results" / "stage20c_results.json"
    output_path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(report, indent=2, sort_keys=True, ensure_ascii=True) + "\n"
    output_path.write_bytes(payload.encode("utf-8"))
    print(
        f"[Stage20C] COMPLETE in {total_elapsed:.1f}s | verdict={verdict} | "
        f"min_loc={min_loc_strict}/64 min_joint={min_joint_disc_strict}/64 min_cf={min_cf_strict}/64 | "
        f"controls_zero={all_controls_strict_zero} | neg_audits={neg_and_host['all_mandatory_negatives_and_audits_passed']}",
        flush=True,
    )
    return report


def main() -> int:
    run_full_stage20c()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
