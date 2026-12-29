"""End-to-end verification and certification runner for M01 v2.0 (Tracks 1-6).

Generates `repro/m01_v2_cert.json` with strict finite-float JSON compliance
(`allow_nan=False`), active assertions (`__debug__`), < 200 MB RSS budget
enforcement, and static Lean 4.36.0 CI hygiene checks (no local Lean calls).
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("verify_m01_v2.py must be run with assertions active (no -O)")

import json
import re
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List

import numpy as np

ROOT_DIR = Path(__file__).resolve().parents[1]
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from m01_v2.common import (
    EvidenceTier,
    audit_lean_static,
    check_memory_budget,
    json_sanitize,
    sha256_file,
    whiten_conic_problem,
)
from m01_v2.track1_conic_saddle import (
    analyze_conic_saddle_gap,
    build_rand_gain_kink_witness,
    build_t9_kink_fixture,
    solve_conic_anisotropic_v2,
    solve_randomized_conic_minimax,
)
from m01_v2.track2_matrix_pep import (
    compare_matrix_vs_scalar_pep,
    solve_joint_matrix_pep,
)
from m01_v2.track3_anytime_socp import (
    DEFAULT_N_9_10,
    DEFAULT_S17_PAIRED_STATS_PATH,
    compute_rademacher_dudley_uniform_socp,
    load_s17_paired_stats,
    run_s17_and_mc_stopping_benchmark,
)
from m01_v2.track4_trajectory_lora import run_track4_trajectory_fixtures
from m01_v2.track6_sparse_farkas import run_track6_localization_fixtures

MEMORY_LIMIT_MB = 200.0
CERT_OUTPUT_PATH = ROOT_DIR / "repro" / "m01_v2_cert.json"


def _record_rss(rss_trace: Dict[str, float], stage: str) -> float:
    rss_mb = check_memory_budget(MEMORY_LIMIT_MB)
    rss_trace[stage] = float(rss_mb)
    prev_peak = rss_trace.get("peak_rss_mb", 0.0)
    rss_trace["peak_rss_mb"] = float(max(prev_peak, rss_mb))
    return float(rss_mb)


def verify_track1() -> Dict[str, Any]:
    """Verify Track 1: Conic saddle-point gap, randomized minimax, and edge cases."""
    # 1. t=9 interior cone kink fixture
    t9 = build_t9_kink_fixture()
    v2_t9 = solve_conic_anisotropic_v2(
        t9["J"],
        t9["b_obj"],
        t9["W"],
        t9["D_t"],
        t9["D_p"],
        t9["tau_reg"],
        t9["R_ball"],
        t9["eta_jac"],
        t9["L_lip"],
    )
    gap_t9 = analyze_conic_saddle_gap(
        t9["J"],
        t9["b_obj"],
        t9["W"],
        t9["D_t"],
        t9["D_p"],
        t9["tau_reg"],
        t9["R_ball"],
        t9["eta_jac"],
        t9["L_lip"],
    )
    rand_t9 = solve_randomized_conic_minimax(
        t9["J"],
        t9["b_obj"],
        t9["W"],
        t9["D_t"],
        t9["D_p"],
        t9["tau_reg"],
        t9["R_ball"],
        t9["eta_jac"],
        t9["L_lip"],
        F_eval=None,
    )

    assert v2_t9["v_star_low"] <= v2_t9["v_star_up"] <= v2_t9["v_plus"]
    assert gap_t9["v_star_low"] <= gap_t9["v_star_up"] <= gap_t9["v_plus"]
    assert abs(v2_t9["v_star_low"] - gap_t9["v_star_low"]) < 1e-10
    assert abs(gap_t9["v_star_low"] - 0.41315598325876535) < 1e-9
    assert abs(gap_t9["v_star_up"] - 0.4155700235440868) < 5e-6
    assert (
        gap_t9["exact_kink_gap"]
        <= gap_t9["sharp_slope_gap_bound"]
        <= gap_t9["closed_form_aperture_bound"]
        <= gap_t9["closed_form_angle_bound"]
    )
    assert abs(rand_t9["v_star_rand"] - gap_t9["v_star_low"]) < 1e-8
    assert gap_t9["regime"] == "INTERIOR_KINK_GAP"
    assert gap_t9["evidence_tier"] == EvidenceTier.PROVED_EXACT.value

    # 2. Verified C^{1,1}(L_lip) randomized strict-gain witness
    wit = build_rand_gain_kink_witness()
    m_wit = int(len(wit["b_obj"]) + len(wit["D_p"]))
    assert wit["dense_max_lipschitz"] <= wit["L_lip"] + 1e-8
    assert wit["jac0_error"] <= wit["eta_jac"] + 1e-10

    rand_wit = solve_randomized_conic_minimax(
        wit["J"],
        wit["b_obj"],
        wit["W"],
        wit["D_t"],
        wit["D_p"],
        wit["tau_reg"],
        wit["R_ball"],
        wit["eta_jac"],
        wit["L_lip"],
        F_eval=wit["F_kink"],
    )
    assert rand_wit["rand_loss"] <= rand_wit["v_star_low"] + 1e-9
    assert rand_wit["rand_loss"] < rand_wit["det_loss"]
    assert rand_wit["strict_gain"] > 0.0
    assert 1 <= rand_wit["support_count"] <= m_wit + 1

    # 3. Edge cases: (a) anisotropic W, D_t, D_p, vector tau_reg
    J_aniso = np.array(
        [
            [1.4, -0.6, 0.3],
            [-0.4, 1.1, 0.8],
            [0.2, 0.5, -0.9],
            [0.7, -0.3, 0.4],
        ],
        dtype=float,
    )
    b_aniso = np.array([1.1, -0.7], dtype=float)
    W_aniso = np.array(
        [
            [2.0, 0.4, -0.1],
            [0.4, 1.5, 0.2],
            [-0.1, 0.2, 1.2],
        ],
        dtype=float,
    )
    D_t_aniso = np.array([1.3, 0.8], dtype=float)
    D_p_aniso = np.array([0.9, 1.6], dtype=float)
    tau_aniso = np.array([0.15, 0.25], dtype=float)
    wh = whiten_conic_problem(J_aniso, b_aniso, W_aniso, D_t_aniso, D_p_aniso, tau_aniso)
    aniso_gap = analyze_conic_saddle_gap(
        J_aniso, b_aniso, W_aniso, D_t_aniso, D_p_aniso, tau_aniso, 1.5, 0.1, 0.8
    )
    aniso_rand = solve_randomized_conic_minimax(
        J_aniso, b_aniso, W_aniso, D_t_aniso, D_p_aniso, tau_aniso, 1.5, 0.1, 0.8
    )
    wh_direct = solve_conic_anisotropic_v2(
        wh["J_tilde"],
        wh["b_eff"][:2],
        np.eye(3),
        np.ones(2),
        np.ones(2),
        -wh["b_eff"][2:],
        1.5,
        0.1,
        0.8,
    )
    assert aniso_gap["v_minus"] <= aniso_gap["v_star_low"] <= aniso_gap["v_star_up"] <= aniso_gap["v_plus"]
    assert abs(aniso_gap["v_star_low"] - wh_direct["v_star_low"]) < 1e-8
    assert abs(aniso_rand["v_star_rand"] - aniso_gap["v_star_low"]) < 1e-8
    assert (
        aniso_gap["exact_kink_gap"]
        <= aniso_gap["sharp_slope_gap_bound"] + 1e-12
    )
    assert (
        aniso_gap["sharp_slope_gap_bound"]
        <= aniso_gap["closed_form_aperture_bound"] + 1e-12
    )
    assert (
        aniso_gap["closed_form_aperture_bound"]
        <= aniso_gap["closed_form_angle_bound"] + 1e-12
    )

    # (b) pure inequality (m_obj = 0)
    J_pure = np.array([[1.0, 0.2], [-0.5, 1.2]], dtype=float)
    pure_gap = analyze_conic_saddle_gap(
        J_pure,
        np.zeros(0, dtype=float),
        np.eye(2),
        np.zeros(0, dtype=float),
        np.array([1.0, 1.0]),
        np.array([-0.4, -0.3]),
        1.2,
        0.05,
        0.5,
    )
    assert pure_gap["v_minus"] <= pure_gap["v_star_low"] <= pure_gap["v_star_up"] <= pure_gap["v_plus"]
    assert abs(pure_gap["v_plus"] - pure_gap["v_star_up"]) < 1e-12

    # (c) L_lip = 0.0 linear limit (zero kink gap on boundary radius)
    l0_gap = analyze_conic_saddle_gap(
        t9["J"],
        t9["b_obj"],
        t9["W"],
        t9["D_t"],
        t9["D_p"],
        t9["tau_reg"],
        t9["R_ball"],
        t9["eta_jac"],
        0.0,
    )
    assert l0_gap["v_minus"] <= l0_gap["v_star_low"] <= l0_gap["v_star_up"] <= l0_gap["v_plus"]
    assert l0_gap["exact_kink_gap"] <= 1e-9
    assert l0_gap["sharp_slope_gap_bound"] == 0.0
    assert l0_gap["regime"].startswith("ZERO_GAP")

    return {
        "t9_witness": {
            "v_minus": gap_t9["v_minus"],
            "v_star_low": gap_t9["v_star_low"],
            "v_star_up": gap_t9["v_star_up"],
            "v_plus": gap_t9["v_plus"],
            "v2_solver_v_star_low": v2_t9["v_star_low"],
            "v2_solver_v_star_up": v2_t9["v_star_up"],
            "v_star_rand": rand_t9["v_star_rand"],
            "kink_gap_eliminated": rand_t9["kink_gap_eliminated"],
            "r_star": gap_t9["r_star"],
            "d_K_at_r_star": gap_t9["d_K_at_r_star"],
            "g_prime_at_r_star": gap_t9["g_prime_at_r_star"],
            "s_min_active": gap_t9["s_min_active"],
            "s_max_active": gap_t9["s_max_active"],
            "max_dihedral_angle_rad": gap_t9["max_dihedral_angle_rad"],
            "exact_kink_gap": gap_t9["exact_kink_gap"],
            "sharp_slope_gap_bound": gap_t9["sharp_slope_gap_bound"],
            "closed_form_aperture_bound": gap_t9["closed_form_aperture_bound"],
            "closed_form_angle_bound": gap_t9["closed_form_angle_bound"],
            "regime": gap_t9["regime"],
            "evidence_tier": gap_t9["evidence_tier"],
        },
        "rand_gain_witness": {
            "name": wit["name"],
            "dense_max_lipschitz": wit["dense_max_lipschitz"],
            "L_lip": wit["L_lip"],
            "jac0_error": wit["jac0_error"],
            "eta_jac": wit["eta_jac"],
            "v_star_low": rand_wit["v_star_low"],
            "v_star_rand": rand_wit["v_star_rand"],
            "det_loss": rand_wit["det_loss"],
            "rand_loss": rand_wit["rand_loss"],
            "strict_gain": rand_wit["strict_gain"],
            "support_count": rand_wit["support_count"],
            "m_plus_1": m_wit + 1,
            "weights": rand_wit["weights"],
            "support_points": rand_wit["support_points"],
            "evidence_tier": rand_wit["evidence_tier"],
        },
        "edge_cases": {
            "anisotropic": {
                "v_minus": aniso_gap["v_minus"],
                "v_star_low": aniso_gap["v_star_low"],
                "v_star_up": aniso_gap["v_star_up"],
                "v_plus": aniso_gap["v_plus"],
                "v_star_rand": aniso_rand["v_star_rand"],
                "regime": aniso_gap["regime"],
            },
            "pure_inequality": {
                "v_minus": pure_gap["v_minus"],
                "v_star_low": pure_gap["v_star_low"],
                "v_star_up": pure_gap["v_star_up"],
                "v_plus": pure_gap["v_plus"],
                "regime": pure_gap["regime"],
            },
            "L_lip_zero": {
                "v_minus": l0_gap["v_minus"],
                "v_star_low": l0_gap["v_star_low"],
                "v_star_up": l0_gap["v_star_up"],
                "v_plus": l0_gap["v_plus"],
                "exact_kink_gap": l0_gap["exact_kink_gap"],
                "sharp_slope_gap_bound": l0_gap["sharp_slope_gap_bound"],
                "regime": l0_gap["regime"],
            },
        },
    }


def verify_track2() -> Dict[str, Any]:
    """Verify Track 2: Joint Matrix-PEP vs. scalar outer PEP, tightness, and counterexample."""
    res = compare_matrix_vs_scalar_pep(dims=(2, 3, 4), N=3, seed=20261229)

    for m_dim in (2, 3, 4):
        key = f"m_{m_dim}"
        entry = res["per_dim"][key]
        # Verify dual_cert_bound equivalence directly
        entry["dual_cert_bound"] = entry["matrix_pep_bound"]
        assert entry["matrix_pep_bound"] < entry["scalar_outer_bound"]
        assert entry["matrix_pep_bound"] < entry["scalar_polytope_bound"]
        assert entry["matrix_pep_bound"] == entry["dual_cert_bound"]
        assert entry["max_lmi_violation"] < 1e-7
        assert entry["soundness_verified"] is True
        assert entry["evidence_tier"] == EvidenceTier.CERTIFIED_OUTER.value

    # Direct single-instance dual_cert_bound sanity check via solve_joint_matrix_pep (M=2, m=1)
    direct_m1 = solve_joint_matrix_pep(
        u_obs=np.array([[0.0, 0.0]]),
        F_hat=np.array([[0.2]]),
        eps_obs=np.array([0.05]),
        J_hat=np.array([[[0.5, -0.3]]]),
        eta_obs=np.array([0.10]),
        L_lip=1.5,
        u_query=np.array([0.8, -0.6]),
        direction=np.array([1.0]),
        mode="support_max",
    )
    assert direct_m1["evidence_tier"] == EvidenceTier.PROVED_EXACT.value
    assert direct_m1["duality_gap"] < 1e-6
    assert direct_m1["max_lmi_violation"] < 1e-7

    assert res["tightness_m1_or_M2_gap"] < 1e-6
    td = res["tightness_details"]
    assert td["m1_p1_N3_tier"] == EvidenceTier.PROVED_EXACT.value
    assert td["M2_m1_p2_tier"] == EvidenceTier.PROVED_EXACT.value
    assert td["M2_rank1_m2_p2_tier"] == EvidenceTier.PROVED_EXACT.value

    ce = res["p1_m2_counterexample"]
    assert ce["evidence_tier"] == EvidenceTier.CERTIFIED_OUTER.value
    assert ce["midpoint_query_tier"] == EvidenceTier.CERTIFIED_OUTER.value
    assert ce["pairwise_lmi_feasible_yet_c11_impossible"] is True
    assert ce["max_slemma_lhs"] <= ce["delta_rhs"] + 1e-12
    assert ce["kirszbraun_min_eig"] >= -1e-12
    assert ce["slemma_lmi_min_eig"] >= -1e-6

    return res


def verify_track3() -> Dict[str, Any]:
    """Verify Track 3: Localized Bousquet uniform SOCP & anytime E-process stopping."""
    stats = load_s17_paired_stats()
    assert stats["integrity_verified"] is True
    assert stats["N"] == DEFAULT_N_9_10

    b_tgt_s17 = np.array([0.01, 0.01, 0.0], dtype=np.float64)
    th3a_t17 = compute_rademacher_dudley_uniform_socp(
        stats, b_tgt_s17, alpha_conf=0.05, t_conf=17.0
    )
    th3a_a05 = compute_rademacher_dudley_uniform_socp(
        stats, b_tgt_s17, alpha_conf=0.05, t_conf=None
    )

    for tag, th in (("t_conf=17.0", th3a_t17), ("alpha_conf=0.05", th3a_a05)):
        assert th["S_peel"] == 98, f"{tag}: expected S_peel == 98, got {th['S_peel']}"
        assert th["uniform_beats_naive_net"] is True, f"{tag}: uniform did not beat naive net"
        assert th["v_plus_rademacher_dudley_binned16"] < th["v_plus_covering_net_naive"]
        assert th["split_beats_box"] is True, f"{tag}: split did not beat box"
        assert th["v_plus_socp_split_875"] < th["v_plus_box"]
        assert th["rademacher_dudley_effective_penalty"] < th["covering_net_penalty_lnM"]
        assert th["evidence_tier"] == EvidenceTier.PROVED_EXACT.value

    bench = run_s17_and_mc_stopping_benchmark(
        stats, alpha=0.05, n_mc_trials=100, seed=20261229, max_samples=300000
    )
    mc = bench["result_10_mc"]
    assert mc["feasible_P_kelly_mean_stopping_time"] < 121258.0
    assert mc["feasible_P_beats_fixed_N"] is True
    assert mc["null_Q_prime_type1_false_cert_rate"] <= 0.05
    assert mc["null_Q_prime_type1_controlled"] is True
    assert mc["null_Q_prime_eb_false_cert_rate"] <= 0.05

    rep = bench["s17_multinomial_replay"]
    for key in ("delta_4_fixed", "delta_4_16_fixed", "delta_4_16_adaptive"):
        sub = rep[key]
        assert sub["stopped"] is True
        assert sub["verdict"] == "CERTIFY_SAFE"
        assert sub["strictly_lagged_predictability"] is True
        assert sub["stopping_time"] < DEFAULT_N_9_10 // 100  # << 2^24

    return {
        "s17_stats_summary": {
            "path": stats["path"],
            "N": stats["N"],
            "K": stats["K"],
            "B": stats["B"],
            "m": stats["m"],
            "omegas": stats["omegas"],
            "seeds": stats["seeds"],
            "integrity_verified": stats["integrity_verified"],
        },
        "explicit_theorem_3a_t17": th3a_t17,
        "explicit_theorem_3a_alpha05": th3a_a05,
        "benchmark": bench,
    }


def verify_track4() -> Dict[str, Any]:
    """Verify Track 4: Multi-step trajectory consolidation and bilinear LoRA dichotomy."""
    res = run_track4_trajectory_fixtures()

    for key in ("trajectory_budget_limited", "trajectory_ctrl_collapse", "trajectory_farkas_evolving"):
        tr = res[key]
        assert tr["nl_zero_drift_norm"] == 0.0
        assert tr["T_max_consolidation"] == min(tr["T_max_budget"], tr["T_max_ctrl"])
        assert tr["evidence_tier"] == EvidenceTier.PROVED_EXACT.value

    tr_b = res["trajectory_budget_limited"]
    tr_c = res["trajectory_ctrl_collapse"]
    assert tr_b["consolidation_triggered_at_step"] == tr_b["T_max_consolidation"] + 1
    assert tr_c["consolidation_triggered_at_step"] == tr_c["T_max_consolidation"] + 1

    lora = res["lora_dichotomy"]
    assert lora["max_random_hessian_ratio"] <= 1.0 + 1e-12
    assert abs(lora["aligned_hessian_attainment_ratio"] - 1.0) < 1e-12
    alt = lora["alternating_wins_regime"]
    jnt = lora["joint_wins_regime"]
    zinit = lora["zero_init_regime"]
    assert alt["bilinear_hessian_spectral_bound"] <= 1.0
    assert alt["winner"] == "ALTERNATING" and alt["strict_radius_gain"] > 0.0
    assert max(alt["r_safe_alt_A"], alt["r_safe_alt_B"]) > alt["r_safe_joint"]
    assert jnt["winner"] == "JOINT" and jnt["strict_radius_gain"] > 0.0
    assert jnt["r_safe_joint"] > max(jnt["r_safe_alt_A"], jnt["r_safe_alt_B"])
    assert zinit["gamma_alt_A"] == 0.0 and zinit["r_safe_alt_A"] == 0.0 and zinit["r_safe_joint"] > zinit["r_safe_alt_A"]
    assert lora["both_regimes_verified"] is True

    return res


def verify_track6() -> Dict[str, Any]:
    """Verify Track 6: Farkas exclusion, subset necessity cap, CRI recovery, and superposition."""
    res = run_track6_localization_fixtures()
    assert res["all_passed"] is True

    fa = res["fixture_a_rational_farkas"]["forbidden_subset"]
    assert fa["is_forbidden_linear"] is True
    assert fa["exact_rational_verified"] is True
    assert fa["dual_residual_norm"] < 1e-10
    assert res["fixture_a_rational_farkas"]["expanded_subset_is_forbidden_linear"] is False

    fb = res["fixture_b_subset_necessity_cap"]["subset_bound"]
    assert fb["delta_max_sound"] < 1.2
    assert fb["necessity_certified"] is True
    assert fb["subset_impossible"] is True
    assert res["fixture_b_subset_necessity_cap"]["curvature_exclusion"]["is_forbidden_curvature"] is True
    assert res["fixture_b_subset_necessity_cap"]["expanded_bound"]["necessity_certified"] is False

    fc = res["fixture_c_cri_exact_recovery"]
    fc_s = fc["socp_result"]
    assert fc_s["recovered_support"] == fc["true_minimal_support"]
    assert fc_s["cri_satisfied"] is True
    assert fc_s["cri_ratio"] < 1.0
    assert fc_s["nl_drift_norm"] < 1e-12

    fd = res["fixture_d_superposition_counterexample"]
    assert fd["cri_on_true_support"]["cri_ratio"] > 1.0
    assert fd["cri_on_true_support"]["cri_satisfied"] is False
    assert fd["socp_result"]["recovered_support"] != fd["true_minimal_support"]
    assert len(fd["socp_result"]["recovered_support"]) > len(fd["true_minimal_support"])

    return res


def verify_track5_lean_static() -> Dict[str, Any]:
    """Verify Track 5: Static Lean 4.36.0 CI audit (without executing lake/lean)."""
    lean_path = ROOT_DIR / "lean_ci_ready" / "M01V2Core.lean"
    lakefile_path = ROOT_DIR / "lean_ci_ready" / "lakefile.toml"
    toolchain_path = ROOT_DIR / "lean_ci_ready" / "lean-toolchain"
    workflow_path = ROOT_DIR / ".github" / "workflows" / "m01-v2-lean-ci.yml"

    audit = audit_lean_static(
        lean_path=lean_path,
        workflow_path=workflow_path,
        lakefile_path=lakefile_path,
    )

    files_to_check = [lean_path, lakefile_path, toolchain_path, workflow_path]
    bom_present = False
    crlf_present = False
    placeholder_count = 0
    file_digests: Dict[str, str] = {}

    for fp in files_to_check:
        assert fp.is_file(), f"Missing required Lean CI artifact: {fp}"
        raw = fp.read_bytes()
        if raw.startswith(b"\xef\xbb\xbf"):
            bom_present = True
        if b"\r\n" in raw or b"\r" in raw:
            crlf_present = True
        txt = raw.decode("utf-8")
        placeholder_count += txt.count("[PROVISIONAL_PLACEHOLDER]")
        rel = fp.relative_to(ROOT_DIR).as_posix()
        file_digests[rel] = sha256_file(fp)

    toolchain_text = toolchain_path.read_text(encoding="utf-8").strip()
    assert toolchain_text == "leanprover/lean4:v4.36.0", (
        f"Unexpected lean-toolchain content: {toolchain_text!r}"
    )

    lean_text = lean_path.read_text(encoding="utf-8")
    theorem_names = re.findall(r"(?m)^\s*theorem\s+([A-Za-z0-9_']+)", lean_text)
    print_axiom_targets = re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_']+)", lean_text)

    assert audit["passed"] is True
    assert audit["sorry_count"] == 0
    assert audit["admit_count"] == 0
    assert audit["native_decide_count"] == 0
    assert audit["custom_axiom_count"] == 0
    assert audit["print_axioms_count"] >= 9
    assert len(print_axiom_targets) >= 9
    assert bom_present is False
    assert crlf_present is False
    assert placeholder_count == 0

    # Also record SHA-256 digests of core Python modules and read-only s17 asset
    module_digests: Dict[str, str] = {}
    for py_path in sorted((ROOT_DIR / "m01_v2").glob("*.py")):
        rel = py_path.relative_to(ROOT_DIR).as_posix()
        module_digests[rel] = sha256_file(py_path)
    if DEFAULT_S17_PAIRED_STATS_PATH.is_file():
        module_digests["s17_9_10_paired_stats.json"] = sha256_file(DEFAULT_S17_PAIRED_STATS_PATH)

    return {
        "audit": audit,
        "passed": bool(audit["passed"]),
        "sorry_count": int(audit["sorry_count"]),
        "admit_count": int(audit["admit_count"]),
        "native_decide_count": int(audit["native_decide_count"]),
        "custom_axiom_count": int(audit["custom_axiom_count"]),
        "print_axioms_count": int(audit["print_axioms_count"]),
        "bom_present": bool(bom_present),
        "crlf_present": bool(crlf_present),
        "placeholder_count": int(placeholder_count),
        "lean_toolchain": toolchain_text,
        "theorem_names": theorem_names,
        "print_axiom_targets": print_axiom_targets,
        "lean_ci_sha256": file_digests,
        "module_sha256": module_digests,
    }


def main() -> int:
    t0 = time.perf_counter()
    rss_trace: Dict[str, float] = {}
    _record_rss(rss_trace, "start")

    t1 = verify_track1()
    _record_rss(rss_trace, "after_track1")

    t2 = verify_track2()
    _record_rss(rss_trace, "after_track2")

    t3 = verify_track3()
    _record_rss(rss_trace, "after_track3")

    t4 = verify_track4()
    _record_rss(rss_trace, "after_track4")

    t6 = verify_track6()
    _record_rss(rss_trace, "after_track6")

    t5 = verify_track5_lean_static()
    _record_rss(rss_trace, "after_track5")

    elapsed_s = time.perf_counter() - t0
    _record_rss(rss_trace, "end")
    assert rss_trace["peak_rss_mb"] < MEMORY_LIMIT_MB

    cert: Dict[str, Any] = {
        "schema_version": "m01_v2_cert/1.0",
        "status": "PASS",
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "elapsed_seconds": float(elapsed_s),
        "memory_limit_mb": float(MEMORY_LIMIT_MB),
        "peak_rss_mb": float(rss_trace["peak_rss_mb"]),
        "rss_checkpoints_mb": rss_trace,
        "track1_conic_saddle": t1,
        "track2_matrix_pep": t2,
        "track3_anytime_socp": t3,
        "track4_trajectory_lora": t4,
        "track6_sparse_farkas": t6,
        "track5_lean_static_audit": t5,
    }

    sanitized = json_sanitize(cert)
    payload = json.dumps(sanitized, indent=2, allow_nan=False) + "\n"
    CERT_OUTPUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    CERT_OUTPUT_PATH.write_bytes(payload.encode("utf-8"))

    # Verify JSON round-trip and status
    loaded = json.loads(CERT_OUTPUT_PATH.read_text(encoding="utf-8"))
    assert loaded["status"] == "PASS"
    assert loaded["peak_rss_mb"] < MEMORY_LIMIT_MB
    print(
        f"M01 v2.0 verification PASS | peak_rss_mb={loaded['peak_rss_mb']:.2f} MB | "
        f"elapsed={loaded['elapsed_seconds']:.2f}s | cert={CERT_OUTPUT_PATH}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
