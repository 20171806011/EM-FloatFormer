"""CPU-only unit, falsifiability, and end-to-end smoke tests for Phase 2 Promotion Evaluator."""
from __future__ import annotations

import json
import hashlib
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

import numpy as np
import pytest
import torch

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal import phase1_legibility_probe as p1
from research.stage14_open_signal import phase1_option_a_probe as oa
from research.stage14_open_signal import phase2_eval as p2e
from research.stage14_open_signal import phase2_ssl_data as p2d
from research.stage14_open_signal.atomic_suite import (
    SPLIT_NAMESPACES,
    STAGE14B_PRIMARY_FAMILIES,
    flatten_m3b_twin_pairs,
    generate_continuous_angle_diag_suite,
    generate_m3b_curve_panels,
    generate_m3b_qual_panels,
    generate_m3b_train_twins,
    generate_m3c_full_battery_panels,
    generate_primary_dev_500_pairs,
)
from research.stage14_open_signal.iq_frontend import ReversibleIQFrontend
from research.stage14_open_signal.phase2_relational_encoder import (
    ComplexRelationalEncoder,
    Phase2ProtectedRelationalFrontend,
)
from scripts.ci import verify_manifests_and_hygiene as ci_hyg


# ---------------------------------------------------------------------------
# Helpers for Synthetic Falsifiability Outcome Arrays
# ---------------------------------------------------------------------------


def _make_outcomes(n_pairs: int, acc: float, *, offset: int = 0) -> list[int]:
    """Build deterministic stratified-balanced binary outcomes with exact count round(n_pairs * acc)."""
    k_ones = max(0, min(n_pairs, int(round(float(n_pairs) * float(acc)))))
    arr = [0] * n_pairs
    # Spread 1s evenly across the 8 strata using modular stride
    idxs = [(i * 7 + offset) % n_pairs for i in range(n_pairs)]
    # Ensure unique permutation if gcd(7, n_pairs) == 1 (512 is power of 2 -> gcd(7, 512)=1)
    if len(set(idxs)) != n_pairs:
        idxs = [((i + offset) % n_pairs) for i in range(n_pairs)]
    for pos in idxs[:k_ones]:
        arr[pos] = 1
    return arr


def _make_synthetic_endpoint_map(
    *,
    n_pairs: int = 512,
    cand_acc: dict[str, float] | None = None,
    qr_acc: dict[str, float] | None = None,
    swap_acc: dict[str, float] | None = None,
    meta_acc: dict[str, float] | None = None,
    power_acc: dict[str, float] | None = None,
    nuis_acc: dict[str, float] | None = None,
    fp32_acc: dict[str, float] | None = None,
    cand_offset: int = 0,
) -> dict[str, dict[str, Any]]:
    strata = [f"s{i % 8:02d}" for i in range(n_pairs)]
    c_defaults = {
        "amplitude_ordering": 0.90,
        "open_signed_frequency": 0.88,
        "onset_and_offset": 0.88,
        "continuous_c5_phase": 0.88,
    }
    q_defaults = {
        "amplitude_ordering": 0.05,
        "open_signed_frequency": 0.87,
        "onset_and_offset": 0.05,
        "continuous_c5_phase": 0.05,
    }
    s_defaults = {ep: 0.25 for ep in p1.PHASE1_ENDPOINTS}
    m_defaults = {ep: 0.25 for ep in p1.PHASE1_ENDPOINTS}
    p_defaults = {
        "amplitude_ordering": 0.30,
        "open_signed_frequency": 0.50,
        "onset_and_offset": 0.30,
        "continuous_c5_phase": 0.25,
    }
    n_defaults = {
        "amplitude_ordering": 0.35,
        "open_signed_frequency": 0.86,
        "onset_and_offset": 0.35,
        "continuous_c5_phase": 0.35,
    }

    c_map = {**c_defaults, **(cand_acc or {})}
    q_map = {**q_defaults, **(qr_acc or {})}
    s_map = {**s_defaults, **(swap_acc or {})}
    m_map = {**m_defaults, **(meta_acc or {})}
    p_map = {**p_defaults, **(power_acc or {})}
    n_map = {**n_defaults, **(nuis_acc or {})}
    f_map = {ep: (fp32_acc[ep] if fp32_acc and ep in fp32_acc else c_map[ep]) for ep in p1.PHASE1_ENDPOINTS}

    out: dict[str, dict[str, Any]] = {}
    for ep_idx, ep in enumerate(p1.PHASE1_ENDPOINTS):
        c_out = _make_outcomes(n_pairs, c_map[ep], offset=cand_offset + ep_idx)
        q_out = _make_outcomes(n_pairs, q_map[ep], offset=11 + ep_idx)
        s_out = _make_outcomes(n_pairs, s_map[ep], offset=23 + ep_idx)
        m_out = _make_outcomes(n_pairs, m_map[ep], offset=37 + ep_idx)
        p_out = _make_outcomes(n_pairs, p_map[ep], offset=51 + ep_idx)
        nuis_dict = {
            "constant": _make_outcomes(n_pairs, n_map[ep], offset=67 + ep_idx),
            "random": _make_outcomes(n_pairs, max(0.0, n_map[ep] - 0.02), offset=79 + ep_idx),
            "shuffled_mismatch": _make_outcomes(n_pairs, max(0.0, n_map[ep] - 0.03), offset=89 + ep_idx),
        }
        out[ep] = {
            "cand_outcomes": c_out,
            "qr_outcomes": q_out,
            "swap_outcomes": s_out,
            "meta_outcomes": m_out,
            "power_outcomes": p_out,
            "nuisance_outcomes": nuis_dict,
            "stratum_ids": strata,
            "raw_dsp_reference": 1.0,
            "bf16_inverted_reference": 1.0,
            "cand_fp32_acc": f_map[ep],
            "no_constant_pair_output": True,
            "power_only_bf16_equal_all": True,
            "meta_only_bf16_equal_all": True,
            "coords_10_14_zero_leak_ok": True,
        }
    return out


# ---------------------------------------------------------------------------
# 1. CPU-Import Safety, Non-Mutation & Repo Hygiene
# ---------------------------------------------------------------------------


def test_phase2_eval_cpu_import_safety_non_mutation_and_hygiene() -> None:
    script = (
        "import os, sys\n"
        "os.environ['KMP_DUPLICATE_LIB_OK'] = 'TRUE'\n"
        "sys.path.insert(0, '.')\n"
        "for m in ('modal', 'transformers', 'peft', 'fla', 'scripts'):\n"
        "    sys.modules[m] = None\n"
        "import research.stage14_open_signal.phase2_eval as p2e\n"
        "assert len(p2e.PHASE2_SPLIT_NAMESPACES) == 4\n"
        "assert p2e.VERDICT_PROMOTE_TO_PHASE3 == 'PROMOTE_TO_PHASE3'\n"
        "print('PHASE2_EVAL_CPU_IMPORT_SAFE_OK')\n"
    )
    env = dict(os.environ)
    env["KMP_DUPLICATE_LIB_OK"] = "TRUE"
    cp = subprocess.run(
        [sys.executable, "-I", "-c", script],
        cwd=str(_REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp.returncode == 0, f"Isolated import failed:\nSTDOUT:{cp.stdout}\nSTDERR:{cp.stderr}"
    assert "PHASE2_EVAL_CPU_IMPORT_SAFE_OK" in cp.stdout

    # Verify existing repo files remain untouched
    protected_paths = [
        "research/stage14_open_signal/iq_frontend.py",
        "research/stage14_open_signal/phase1_legibility_probe.py",
        "research/stage14_open_signal/phase1_option_a_probe.py",
        "research/stage14_open_signal/phase1_option_a_cpu_controls.py",
        "research/stage14_open_signal/phase2_relational_encoder.py",
    ]
    cp_git = subprocess.run(
        ["git", "diff", "--", *protected_paths],
        cwd=str(_REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp_git.returncode == 0
    assert cp_git.stdout.strip() == "", f"Protected files were modified:\n{cp_git.stdout}"

    # Verify hygiene == 0
    files = [
        _REPO_ROOT / "research" / "stage14_open_signal" / "phase2_eval.py",
        _REPO_ROOT / "research" / "stage14_open_signal" / "tests" / "test_phase2_eval.py",
    ]
    hyg = check_hygiene(files, repo_root=_REPO_ROOT)
    assert hyg["hygiene_hits"] == 0, hyg
    for fp in files:
        ci_hyg.scan_file_hygiene(_REPO_ROOT, fp.relative_to(_REPO_ROOT).as_posix())


# ---------------------------------------------------------------------------
# 2. 21-Split Zero-Leakage Audit & Structural Template Checks
# ---------------------------------------------------------------------------


def test_phase2_21_split_zero_leakage_and_templates() -> None:
    assert len(SPLIT_NAMESPACES) == 8
    assert len(p1.PHASE1_SPLIT_NAMESPACES) == 2
    assert len(oa.OPT_A_SPLIT_NAMESPACES) == 4
    assert len(p2e.PHASE2_SPLIT_NAMESPACES) == 4
    assert len(p2d.PHASE2_SSL_NAMESPACES) == 3

    all_keys = (
        list(SPLIT_NAMESPACES.keys())
        + list(p1.PHASE1_SPLIT_NAMESPACES.keys())
        + list(oa.OPT_A_SPLIT_NAMESPACES.keys())
        + list(p2e.PHASE2_SPLIT_NAMESPACES.keys())
        + list(p2d.PHASE2_SSL_NAMESPACES.keys())
    )
    assert len(all_keys) == 21
    assert len(set(all_keys)) == 21
    assert "phase2_ssl_eval_proxy" in p2e.PHASE2_SPLIT_NAMESPACES
    assert "phase2_ssl_train" in p2d.PHASE2_SSL_NAMESPACES
    assert "phase2_ssl_train" not in p2e.PHASE2_SPLIT_NAMESPACES

    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="power_only", seed=14001).eval()
    fe_meta = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="meta_only", seed=14001).eval()

    def _collect(suites_dict: dict) -> list:
        out = []
        for s in suites_dict.values():
            for pair in s.pairs:
                out.extend([pair.member_0, pair.member_1])
        return out

    existing_splits = {
        "train": flatten_m3b_twin_pairs(generate_m3b_train_twins(num_pairs=40, seed=341111)),
        "train_bridge": flatten_m3b_twin_pairs(generate_m3b_train_twins(num_pairs=40, group_tag="m3b_bridge")),
        "dev": _collect(
            {
                fam: generate_primary_dev_500_pairs(
                    fam, num_pairs=20, c5_power_check_frontend=fe_pow if fam == "c5_relative_phase" else None
                )
                for fam in STAGE14B_PRIMARY_FAMILIES
            }
        ),
        "curve": _collect(generate_m3b_curve_panels(pairs_per_family=20, c5_power_check_frontend=fe_pow)),
        "qual": _collect(generate_m3b_qual_panels(bridge=False, pairs_per_family=20, c5_power_check_frontend=fe_pow)),
        "qual_bridge": _collect(generate_m3b_qual_panels(bridge=True, pairs_per_family=20, c5_power_check_frontend=fe_pow)),
        "full_battery": _collect(generate_m3c_full_battery_panels(pairs_per_family=20, c5_power_check_frontend=fe_pow)),
        "continuous_angle_diag": [
            ex
            for pair in generate_continuous_angle_diag_suite(num_pairs=20, c5_power_check_frontend=fe_pow).pairs
            for ex in (pair.member_0, pair.member_1)
        ],
    }

    def _gen_p1(split: str) -> dict[str, p1.Phase1EndpointSuite]:
        return {
            ep: p1.generate_phase1_endpoint_suite(
                ep, split=split, num_pairs=16,
                fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
                fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
            )
            for ep in p1.PHASE1_ENDPOINTS
        }

    def _gen_oa(split: str) -> dict[str, p1.Phase1EndpointSuite]:
        return {
            ep: oa.generate_opt_a_endpoint_suite(
                ep, split=split, num_pairs=16,
                fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
                fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
            )
            for ep in p1.PHASE1_ENDPOINTS
        }

    def _gen_p2(split: str) -> dict[str, p1.Phase1EndpointSuite]:
        return {
            ep: p2e.generate_phase2_endpoint_suite(
                ep, split=split, num_pairs=16,
                fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
                fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
            )
            for ep in p1.PHASE1_ENDPOINTS
        }

    p2_ssl = _gen_p2("phase2_ssl_eval_proxy")
    p2_ptr = _gen_p2("phase2_probe_train")
    p2_promo = _gen_p2("phase2_promotion")
    p2_htpl = _gen_p2("phase2_heldout_tpl")

    audit = p2e.verify_phase2_split_disjointness(
        existing_splits,
        _gen_p1("phase1_probe_train"),
        _gen_p1("phase1_promotion"),
        _gen_oa("opt_a_train"),
        _gen_oa("opt_a_calib"),
        _gen_oa("opt_a_eval"),
        _gen_oa("opt_a_heldout_tpl"),
        p2_ssl,
        p2_ptr,
        p2_promo,
        p2_htpl,
    )
    assert audit["total_splits"] == 21
    assert audit["multi_split_audit"]["total_pair_checks"] == 210
    assert audit["dict_key_collisions"] == {}
    assert audit["namespace_pools_disjoint"] is True
    assert audit["passed"] is True, audit

    # Verify structural distinctness of phase2_heldout_tpl
    ht_amp = p2e._build_phase2_amp_templates("phase2_heldout_tpl")
    assert all(on_b < off_b < on_a < off_a for (on_a, off_a, on_b, off_b) in ht_amp)
    ht_c5 = p2e._build_phase2_c5_templates("phase2_heldout_tpl")
    for on_1, off_1, on_2, off_2 in ht_c5:
        assert on_2 < off_2 < on_1 < off_1
        assert (off_1 - on_1) != (off_2 - on_2)
        assert (on_1 - off_2) >= 1536

    # Zero coordinate leak on timing & open_signed_frequency, and >= 95% raw DSP reference
    fe_full = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    for split_name, su_map in (("phase2_promotion", p2_promo), ("phase2_heldout_tpl", p2_htpl)):
        for ep in ("open_signed_frequency", "onset_and_offset"):
            c0 = p1.build_phase1_coord_features([p.member_0 for p in su_map[ep].pairs])
            assert float(c0[:, :, 10:14].abs().max().item()) == 0.0
        for ep in p1.PHASE1_ENDPOINTS:
            dsp = p1.evaluate_dsp_references_for_suite(su_map[ep], fe_full, batch_size=16)
            assert dsp["raw_dsp_acc"] >= 0.95, f"{split_name}/{ep} raw DSP={dsp['raw_dsp_acc']}"
            assert dsp["bf16_inversion_drop_pp"] <= 2.0


# ---------------------------------------------------------------------------
# 3. Phase2ProtectedRelationalFrontend Adapter & P0 Preservation Audit
# ---------------------------------------------------------------------------


def test_phase2_adapter_and_p0_preservation_audit() -> None:
    legacy = ReversibleIQFrontend(hidden_size=1024, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    rel = ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer", seed=24101).eval()
    phase2 = Phase2ProtectedRelationalFrontend(
        legacy,
        relational_encoder=rel,
        rho=0.5,
        d_rel=192,
        orth_mode="joint",
        lane_mode="relational",
    ).eval()

    # Clones must not mutate original frontend and must preserve orth_proj & relational_encoder
    clones = p2e.clone_phase2_ablation_modes(phase2)
    assert set(clones.keys()) == {"full", "power_only", "meta_only"}
    assert phase2.ablation_mode == "full"
    assert clones["power_only"].ablation_mode == "power_only"
    assert clones["meta_only"].ablation_mode == "meta_only"
    assert torch.equal(clones["full"].orth_proj.orthogonal_u(), phase2.orth_proj.orthogonal_u())

    # Full P0 preservation audit on Phase 2 wrapper
    p0_audit = p2e.run_phase2_p0_preservation_audit(
        phase2,
        num_stress_pages=24,
        num_weak_cases=16,
        num_c5_pairs=8,
        batch_size=16,
    )
    assert p0_audit["passed"] is True, p0_audit
    assert p0_audit["power_only_relation_calls"] == 0
    assert p0_audit["power_only_orth_mix_calls"] == 0
    assert p0_audit["meta_only_relation_calls"] == 0
    assert p0_audit["meta_only_orth_mix_calls"] == 0
    assert p0_audit["raw_meta_bf16_bitwise_equal"] is True
    assert p0_audit["reconstruct_bitwise_equal"] is True
    assert p0_audit["power_only_c5_bf16_equal_all"] is True
    assert p0_audit["meta_only_timing_bf16_equal_all"] is True
    assert p0_audit["coords_10_14_zero_leak_ok"] is True
    assert p0_audit["orthogonality"]["max_isometry_error"] < 1e-4
    assert p0_audit["orthogonality"]["max_cross_u_error"] < 1e-4
    assert p0_audit["phase2_bf16_nrmse_lt_2pct_frac"] >= 0.99
    assert p0_audit["phase2_silence_max_abs"] == 0.0

    # Nuisance lane cloning produces valid Phase2ProtectedRelationalFrontend with expected lane_mode
    const_fe = p2e.clone_phase2_nuisance_lane(phase2, "constant")
    assert const_fe.lane_mode == "constant"
    assert phase2.lane_mode == "relational"


# ---------------------------------------------------------------------------
# 4. Paired Comparison & All 6 Falsifiability Outcomes (Gate & 2nd-Seed)
# ---------------------------------------------------------------------------


def test_compute_phase2_paired_comparison_4cell_and_3way() -> None:
    n = 64
    strata = [f"s{i % 8}" for i in range(n)]
    # Construct explicit 4-cell counts:
    # both_wrong=4, fixed=40 (qr=0,cand=1), broken=4 (qr=1,cand=0), both_right=16 -> cand=56/64, qr=20/64
    cand = [0] * 4 + [1] * 40 + [0] * 4 + [1] * 16
    qr = [0] * 4 + [0] * 40 + [1] * 4 + [1] * 16
    swap = [0] * 48 + [1] * 16
    meta = [0] * 44 + [1] * 20
    power = [0] * 24 + [1] * 40  # power_only is strongest control!
    nuis = {"constant": [0] * 40 + [1] * 24, "random": [0] * 44 + [1] * 20}

    pc = p2e.compute_phase2_paired_comparison(
        cand, qr, swap, meta, power, strata,
        nuisance_outcomes=nuis, n_boot=500, seed=42,
    )
    assert pc["four_cell_vs_qr"] == {
        "both_wrong": 4,
        "fixed": 40,
        "broken": 4,
        "both_right": 16,
    }
    assert pc["stronger_control_3way"] == "power_only"
    assert pc["lcb90_delta_vs_qr"] > 0.0
    assert pc["lcb90_lead_stronger_3way"] > 0.15
    assert pc["lcb90_lead_nuisance"] is not None and pc["lcb90_lead_nuisance"] > 0.0


def test_falsifiability_all_6_gate_and_seed2_outcomes(tmp_path: Path) -> None:
    # (a) Clean pass on both seeds -> PROMOTE_TO_PHASE3
    s1_pass_map = _make_synthetic_endpoint_map()
    s1_pass = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s1_pass_map, n_boot=500)
    assert s1_pass["single_seed_passed"] is True, s1_pass["gate"]

    s2_pass_map = _make_synthetic_endpoint_map(cand_offset=3)
    s2_pass = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s2_pass_map, n_boot=500)
    assert s2_pass["single_seed_passed"] is True

    out_a = tmp_path / "case_a"
    rep_a = p2e.select_phase2_winner_and_verify_seed2(
        {"global_recon_only": {"encoder_mode": "global_4layer", "objective_mode": "recon_only", "single_seed_result": s1_pass}},
        lambda _arm: s2_pass,
        n_boot=500,
        out_dir=out_a,
        repo_root=_REPO_ROOT,
    )
    assert rep_a["verdict"] == p2e.VERDICT_PROMOTE_TO_PHASE3
    assert rep_a["selected_arm"] == "global_recon_only"
    assert rep_a["demoted_to_simpler"] is False
    assert rep_a["external_readers_ship_with_candidate"] is False
    assert (out_a / "phase2_promotion_report.json").is_file()
    assert (out_a / "phase2_promotion_report.md").is_file()
    assert (out_a / "phase2_per_pair_records.json").is_file()
    hyg_a = check_hygiene(
        [
            out_a / "phase2_promotion_report.json",
            out_a / "phase2_promotion_report.md",
            out_a / "phase2_per_pair_records.json",
        ],
        repo_root=_REPO_ROOT,
    )
    assert hyg_a["hygiene_hits"] == 0, hyg_a

    # (b) Non-blocking endpoint (open_signed_frequency) drop > 3 pp -> fail
    s_nonblock_drop = _make_synthetic_endpoint_map(
        cand_acc={"open_signed_frequency": 0.83},
        qr_acc={"open_signed_frequency": 0.87},  # -4.0 pp < -3.0 pp
    )
    res_b = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s_nonblock_drop, n_boot=500)
    assert res_b["single_seed_passed"] is False
    assert "open_signed_frequency" in res_b["gate"]["rel_qr_failed_endpoints"]

    # (c) Blocking gain < 10 pp OR lcb90_delta_vs_qr <= 0 -> fail
    s_block_small_gain = _make_synthetic_endpoint_map(
        cand_acc={"amplitude_ordering": 0.85},
        qr_acc={"amplitude_ordering": 0.77},  # +8 pp < +10 pp
    )
    res_c1 = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s_block_small_gain, n_boot=500)
    assert res_c1["single_seed_passed"] is False
    assert "amplitude_ordering" in res_c1["gate"]["rel_qr_failed_endpoints"]

    # Subcase c2: exact tie / non-positive lcb90_delta_vs_qr at small N even if point gain is borderline
    s_block_lcb_nonpos = _make_synthetic_endpoint_map(
        n_pairs=16,
        cand_acc={"continuous_c5_phase": 0.875},  # 14/16
        qr_acc={"continuous_c5_phase": 0.75},     # 12/16 (+12.5 pp, but disjoint indices -> LCB90 can be <= 0)
    )
    # Force broken/fixed pattern where bootstrap LCB90(cand - qr) <= 0
    s_block_lcb_nonpos["continuous_c5_phase"]["cand_outcomes"] = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]
    s_block_lcb_nonpos["continuous_c5_phase"]["qr_outcomes"]   = [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]
    # Wait: make qr=1 on the two where cand=0 so there are 4 fixed and 2 broken -> variance makes LCB90 <= 0!
    s_block_lcb_nonpos["continuous_c5_phase"]["cand_outcomes"] = [1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]  # 14/16
    s_block_lcb_nonpos["continuous_c5_phase"]["qr_outcomes"]   = [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]  # 12/16
    res_c2 = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s_block_lcb_nonpos, n_boot=500)
    assert res_c2["endpoints"]["continuous_c5_phase"]["paired_comparison"]["lcb90_delta_vs_qr"] <= 0.0
    assert res_c2["single_seed_passed"] is False
    assert "continuous_c5_phase" in res_c2["gate"]["rel_qr_failed_endpoints"]

    # Subcase c3: nuisance lane beats or ties candidate on blocking endpoint -> fail
    s_nuis_fail = _make_synthetic_endpoint_map(nuis_acc={"onset_and_offset": 0.90})
    res_c3 = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s_nuis_fail, n_boot=500)
    assert res_c3["single_seed_passed"] is False
    assert "onset_and_offset" in res_c3["gate"]["nuisance_failed_endpoints"]

    # (d) power_only stronger control reducing 3-way lead < 15 pp -> fail
    s_power_ctrl = _make_synthetic_endpoint_map(
        cand_acc={"open_signed_frequency": 0.85},
        power_acc={"open_signed_frequency": 0.74},  # lead = 11 pp < 15 pp even though swap=25%, meta=25%
    )
    res_d = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s_power_ctrl, n_boot=500)
    assert res_d["endpoints"]["open_signed_frequency"]["paired_comparison"]["stronger_control_3way"] == "power_only"
    assert res_d["single_seed_passed"] is False
    assert "open_signed_frequency" in res_d["gate"]["p1_failed_endpoints"]

    # (e) Seed 1 passes, Seed 2 fails -> STOP_AT_P0_P1_PHASE2_FAILED
    s2_fail_map = _make_synthetic_endpoint_map(
        cand_acc={"continuous_c5_phase": 0.60},  # fails P1 LCB90 >= 75% on Seed 2
    )
    s2_fail = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s2_fail_map, n_boot=500)
    assert s2_fail["single_seed_passed"] is False

    rep_e = p2e.select_phase2_winner_and_verify_seed2(
        {"global_recon_only": {"encoder_mode": "global_4layer", "objective_mode": "recon_only", "single_seed_result": s1_pass}},
        lambda _arm: s2_fail,
        n_boot=500,
    )
    assert rep_e["verdict"] == p2e.VERDICT_STOP_FAILED
    assert rep_e["selected_arm"] is None

    # (f1) local_only passes and global has NO increment on Seed 1 -> DEMOTE_TO_SIMPLER_AND_PROMOTE
    s1_local_map = _make_synthetic_endpoint_map(cand_acc={ep: 0.89 for ep in p1.PHASE1_ENDPOINTS})
    s1_global_tie_map = _make_synthetic_endpoint_map(cand_acc={ep: 0.89 for ep in p1.PHASE1_ENDPOINTS})
    s1_local = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s1_local_map, n_boot=500)
    s1_global_tie = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s1_global_tie_map, n_boot=500)
    assert s1_local["single_seed_passed"] and s1_global_tie["single_seed_passed"]

    s2_local_map = _make_synthetic_endpoint_map(cand_acc={ep: 0.89 for ep in p1.PHASE1_ENDPOINTS}, cand_offset=5)
    s2_local = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s2_local_map, n_boot=500)
    rep_f1 = p2e.select_phase2_winner_and_verify_seed2(
        {
            "local_recon_only": {"encoder_mode": "local_only", "objective_mode": "recon_only", "single_seed_result": s1_local},
            "global_recon_only": {"encoder_mode": "global_4layer", "objective_mode": "recon_only", "single_seed_result": s1_global_tie},
        },
        lambda arm: s2_local if arm == "local_recon_only" else s2_pass,
        n_boot=500,
    )
    assert rep_f1["verdict"] == p2e.VERDICT_DEMOTE_TO_SIMPLER_AND_PROMOTE
    assert rep_f1["selected_arm"] == "local_recon_only"
    assert rep_f1["demoted_to_simpler"] is True

    # (f2) global beats local on Seed 1, fails to reproduce increment on Seed 2 -> DEMOTE_TO_SIMPLER_AND_PROMOTE
    s1_global_win_map = _make_synthetic_endpoint_map(
        cand_acc={"amplitude_ordering": 0.92, "open_signed_frequency": 0.89, "onset_and_offset": 0.90, "continuous_c5_phase": 0.95}
    )
    s1_local_base_map = _make_synthetic_endpoint_map(
        cand_acc={"amplitude_ordering": 0.88, "open_signed_frequency": 0.88, "onset_and_offset": 0.88, "continuous_c5_phase": 0.86}
    )
    s1_global_win = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s1_global_win_map, n_boot=500)
    s1_local_base = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=s1_local_base_map, n_boot=500)

    # On Seed 2, both get 0.88 -> global increment fails to reproduce!
    s2_tie = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(cand_acc={ep: 0.88 for ep in p1.PHASE1_ENDPOINTS}),
        n_boot=500,
    )
    rep_f2 = p2e.select_phase2_winner_and_verify_seed2(
        {
            "local_recon_only": {"encoder_mode": "local_only", "objective_mode": "recon_only", "single_seed_result": s1_local_base},
            "global_recon_only": {"encoder_mode": "global_4layer", "objective_mode": "recon_only", "single_seed_result": s1_global_win},
        },
        lambda _arm: s2_tie,
        n_boot=500,
    )
    assert rep_f2["verdict"] == p2e.VERDICT_DEMOTE_TO_SIMPLER_AND_PROMOTE
    assert rep_f2["selected_arm"] == "local_recon_only"
    assert rep_f2["demoted_to_simpler"] is True


# ---------------------------------------------------------------------------
# 5. CLI --dry-run and --cpu-smoke End-to-End Tests
# ---------------------------------------------------------------------------


def test_cli_dry_run_and_cpu_smoke_end_to_end(
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    dry_dir = tmp_path / "dry_should_not_exist"
    rc_dry = p2e.main([
        "--dry-run",
        "--output-dir", str(dry_dir),
        "--repo-root", str(_REPO_ROOT),
    ])
    assert rc_dry == 0
    assert not dry_dir.exists()
    plan = json.loads(capsys.readouterr().out)
    assert plan["schema"] == "phase2_eval_dry_run_v1"
    assert plan["external_readers_ship_with_candidate"] is False
    assert plan["phase2_splits"] == list(p2e.PHASE2_SPLIT_NAMESPACES.keys())

    smoke_dir = tmp_path / "cpu_smoke_out"
    rc_smoke = p2e.main([
        "--cpu-smoke",
        "--output-dir", str(smoke_dir),
        "--repo-root", str(_REPO_ROOT),
    ])
    assert rc_smoke == 0

    rep_p = smoke_dir / "phase2_promotion_report.json"
    md_p = smoke_dir / "phase2_promotion_report.md"
    pp_p = smoke_dir / "phase2_per_pair_records.json"
    assert rep_p.is_file() and md_p.is_file() and pp_p.is_file()

    rep = json.loads(rep_p.read_text(encoding="utf-8"))
    assert rep["schema"] == "phase2_promotion_report_v1"
    assert rep["external_readers_ship_with_candidate"] is False
    assert rep["csi_hook"]["modality_label"] == "IQ_ONLY"
    assert rep["csi_hook"]["status"] == "NOT_RUN_PENDING_MASKED_TILER_ADMISSION"
    assert rep["seed1_selected_result"]["p0_audit"]["passed"] is True
    assert rep["seed1_selected_result"]["qr_baseline_legibility"]["eval_ablation_controls"] is False
    for ep in p1.PHASE1_ENDPOINTS:
        qr_ep = rep["seed1_selected_result"]["qr_baseline_legibility"]["endpoints"][ep]
        assert qr_ep["swap_bf16"] is None
        assert qr_ep["power_only_bf16"] is None
        assert qr_ep["metadata_only_bf16"] is None
    assert rep["verdict"] in {
        p2e.VERDICT_PROMOTE_TO_PHASE3,
        p2e.VERDICT_DEMOTE_TO_SIMPLER_AND_PROMOTE,
        p2e.VERDICT_STOP_FAILED,
    }
    hyg = check_hygiene([rep_p, md_p, pp_p], repo_root=_REPO_ROOT)
    assert hyg["hygiene_hits"] == 0, hyg


# ---------------------------------------------------------------------------
# 6. Remediation Regression Tests (Seed-2 Fail-Fast, Ckpt Loader, Multi-Hop, 3-Way Guard)
# ---------------------------------------------------------------------------


def _save_smoke_stage14b_ckpt(path: Path, *, hidden_size: int = 1024, seed: int = 14001) -> ReversibleIQFrontend:
    fe = ReversibleIQFrontend(
        hidden_size=hidden_size,
        beta_init=0.655775,
        learn_beta=True,
        ablation_mode="full",
        seed=seed,
    ).eval()
    torch.save(
        {
            "schema": "stage14b_smoke_v1",
            "hidden_size": hidden_size,
            "beta_init": 0.655775,
            "ablation_mode": "full",
            "frontend_state_dict": fe.state_dict(),
        },
        path,
    )
    return fe


def test_load_phase2_candidate_checkpoint_standalone_nondefault_and_sha_check(tmp_path: Path) -> None:
    leg = ReversibleIQFrontend(
        hidden_size=1024,
        beta_init=0.655775,
        learn_beta=True,
        ablation_mode="full",
        seed=14001,
    ).eval()
    rel = ComplexRelationalEncoder(
        d_rel=128,
        c_complex=32,
        c_real=48,
        num_heads=2,
        r_loc=1,
        encoder_mode="local_only",
        seed=24999,
    ).eval()
    fe = Phase2ProtectedRelationalFrontend(
        leg,
        relational_encoder=rel,
        rho=0.25,
        d_rel=128,
        orth_mode="spectral_only",
        lane_mode="relational",
    ).eval()

    # 1. Standalone phase2_frontend_state_dict + non-default encoder hyperparameters + metadata
    standalone_ckpt = tmp_path / "standalone_phase2.pt"
    torch.save(
        {
            "schema": "phase2_relational_encoder_ckpt_v1",
            "arm_name": "local_only_winning_obj",
            "step_name": "step3",
            "seed": 24999,
            "hidden_size": 1024,
            "d_rel": 128,
            "c_complex": 32,
            "c_real": 48,
            "num_heads": 2,
            "r_loc": 1,
            "rho": 0.25,
            "orth_mode": "spectral_only",
            "lane_mode": "relational",
            "encoder_mode": "local_only",
            "phase2_frontend_state_dict": fe.state_dict(),
            "screen_metadata": {"use_op_losses": True, "use_real_rf_mix": False},
        },
        standalone_ckpt,
    )

    loaded_fe, loaded_qr, meta = p2e.load_phase2_candidate_checkpoint(standalone_ckpt, device="cpu")
    assert loaded_fe.relational_encoder.c_complex == 32
    assert loaded_fe.relational_encoder.c_real == 48
    assert loaded_fe.relational_encoder.num_heads == 2
    assert loaded_fe.relational_encoder.r_loc == 1
    assert loaded_fe.relational_encoder.encoder_mode == "local_only"
    assert loaded_fe.orth_mode == "spectral_only"
    assert loaded_fe.rho == pytest.approx(0.25)
    assert meta["arm_name"] == "local_only_winning_obj"
    assert meta["step_name"] == "step3"
    assert meta["seed"] == 24999
    assert meta["c_complex"] == 32
    assert meta["c_real"] == 48
    assert meta["num_heads"] == 2
    assert meta["r_loc"] == 1
    assert meta["screen_metadata"] == {"use_op_losses": True, "use_real_rf_mix": False}
    assert loaded_qr.hidden_size == 1024

    # 2. stage14b_sha256 mismatch rejection against loaded stage14b_ckpt and expected_stage14b_sha256
    s14_ckpt = tmp_path / "stage14b.pt"
    _save_smoke_stage14b_ckpt(s14_ckpt, hidden_size=1024)
    bad_sha_ckpt = tmp_path / "bad_sha_phase2.pt"
    torch.save(
        {
            "schema": "phase2_relational_encoder_ckpt_v1",
            "arm_name": "local_only_winning_obj",
            "step_name": "step3",
            "seed": 24999,
            "stage14b_sha256": "0" * 64,
            "hidden_size": 1024,
            "d_rel": 128,
            "c_complex": 32,
            "c_real": 48,
            "num_heads": 2,
            "r_loc": 1,
            "rho": 0.25,
            "orth_mode": "spectral_only",
            "lane_mode": "relational",
            "encoder_mode": "local_only",
            "legacy_frontend_state_dict": leg.state_dict(),
            "relational_encoder_state_dict": rel.state_dict(),
            "orth_proj_state_dict": fe.orth_proj.state_dict(),
        },
        bad_sha_ckpt,
    )
    with pytest.raises(RuntimeError, match="stage14b_sha256"):
        p2e.load_phase2_candidate_checkpoint(bad_sha_ckpt, stage14b_ckpt=s14_ckpt, device="cpu")
    with pytest.raises(RuntimeError, match="expected_stage14b_sha256"):
        p2e.load_phase2_candidate_checkpoint(
            bad_sha_ckpt,
            expected_stage14b_sha256="f" * 64,
            device="cpu",
        )


def test_live_seed2_fail_fast_cpu_smoke_meta_inference_and_skip_seed2(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    s14_ckpt = tmp_path / "stage14b.pt"
    leg = _save_smoke_stage14b_ckpt(s14_ckpt, hidden_size=1024)
    rel = ComplexRelationalEncoder(
        d_rel=128,
        c_complex=32,
        c_real=48,
        num_heads=2,
        r_loc=1,
        encoder_mode="local_only",
        seed=24101,
    ).eval()
    fe = Phase2ProtectedRelationalFrontend(
        leg,
        relational_encoder=rel,
        rho=0.25,
        d_rel=128,
        orth_mode="spectral_only",
        lane_mode="relational",
    ).eval()
    cand_ckpt = tmp_path / "cand_local_d128.pt"
    torch.save(
        {
            "schema": "phase2_relational_encoder_ckpt_v1",
            "arm_name": "local_only_winning_obj",
            "step_name": "step4",
            "seed": 24101,
            "stage14b_sha256": "synthetic_smoke_legacy",
            "hidden_size": 1024,
            "d_rel": 128,
            "c_complex": 32,
            "c_real": 48,
            "num_heads": 2,
            "r_loc": 1,
            "rho": 0.25,
            "orth_mode": "spectral_only",
            "lane_mode": "relational",
            "encoder_mode": "local_only",
            "relational_encoder_state_dict": rel.state_dict(),
            "orth_proj_state_dict": fe.orth_proj.state_dict(),
            "screen_metadata": {"use_op_losses": True, "use_real_rf_mix": True},
        },
        cand_ckpt,
    )

    # 1. Live --candidate-ckpt without --candidate-seed2-ckpt fails fast BEFORE Seed-1 evaluation
    eval_calls: list[dict[str, Any]] = []
    orig_eval_fn = p2e.evaluate_phase2_single_seed_promotion

    def _spy_eval(*args: Any, **kwargs: Any) -> dict[str, Any]:
        eval_calls.append({"args": args, "kwargs": kwargs})
        return orig_eval_fn(*args, **kwargs)

    monkeypatch.setattr(p2e, "evaluate_phase2_single_seed_promotion", _spy_eval)
    with pytest.raises(ValueError, match="--candidate-seed2-ckpt is required"):
        p2e.main(
            [
                "--candidate-ckpt",
                str(cand_ckpt),
                "--stage14b-ckpt",
                str(s14_ckpt),
                "--output-dir",
                str(tmp_path / "live_fail_fast"),
                "--repo-root",
                str(_REPO_ROOT),
            ]
        )
    assert len(eval_calls) == 0

    with pytest.raises(ValueError, match="--candidate-seed2-ckpt requires --candidate-ckpt"):
        p2e.main(["--candidate-seed2-ckpt", str(cand_ckpt), "--cpu-smoke"])

    with pytest.raises(FileNotFoundError, match="seed-2"):
        p2e.main(
            [
                "--candidate-ckpt",
                str(cand_ckpt),
                "--candidate-seed2-ckpt",
                str(tmp_path / "missing_seed2.pt"),
            ]
        )
    assert len(eval_calls) == 0

    # 2. --cpu-smoke infers d_rel/encoder_mode/rho/orth_mode/c_complex/c_real/num_heads/r_loc from ckpt_meta
    # Use precomputed pass outcome inside spy so Seed 1 qualifies and _seed2_fn is invoked for Seed 2.
    synthetic_pass_res = orig_eval_fn(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(n_pairs=64),
        n_boot=200,
    )
    synthetic_pass_res["per_pair_records"] = {}

    def _spy_pass_eval(*args: Any, **kwargs: Any) -> dict[str, Any]:
        eval_calls.append({"args": args, "kwargs": kwargs})
        return synthetic_pass_res

    monkeypatch.setattr(p2e, "evaluate_phase2_single_seed_promotion", _spy_pass_eval)
    smoke_meta_dir = tmp_path / "smoke_meta_infer"
    rc_smoke = p2e.main(
        [
            "--candidate-ckpt",
            str(cand_ckpt),
            "--stage14b-ckpt",
            str(s14_ckpt),
            "--cpu-smoke",
            "--output-dir",
            str(smoke_meta_dir),
            "--repo-root",
            str(_REPO_ROOT),
        ]
    )
    assert rc_smoke == 0
    assert len(eval_calls) == 2
    s2_cand_fe = eval_calls[1]["args"][0]
    assert isinstance(s2_cand_fe, Phase2ProtectedRelationalFrontend)
    assert s2_cand_fe.d_rel == 128
    assert s2_cand_fe.rho == pytest.approx(0.25)
    assert s2_cand_fe.orth_mode == "spectral_only"
    assert s2_cand_fe.relational_encoder.encoder_mode == "local_only"
    assert s2_cand_fe.relational_encoder.c_complex == 32
    assert s2_cand_fe.relational_encoder.c_real == 48
    assert s2_cand_fe.relational_encoder.num_heads == 2
    assert s2_cand_fe.relational_encoder.r_loc == 1

    smoke_rep = json.loads((smoke_meta_dir / "phase2_promotion_report.json").read_text(encoding="utf-8"))
    arm_meta = smoke_rep["ablation_summary"]["local_only_winning_obj"]
    assert arm_meta["encoder_mode"] == "local_only"
    assert arm_meta["objective_mode"] == "recon_plus_op"
    assert arm_meta["data_regime"] == "mixed_80_20_real"

    # 3. --skip-seed2 emits SINGLE_SEED_SCREEN_ONLY (never PROMOTE_TO_PHASE3) on real Seed-1 evaluation
    monkeypatch.setattr(p2e, "evaluate_phase2_single_seed_promotion", _spy_eval)
    eval_calls.clear()
    skip_dir = tmp_path / "skip_seed2_out"
    rc_skip = p2e.main(
        [
            "--candidate-ckpt",
            str(cand_ckpt),
            "--stage14b-ckpt",
            str(s14_ckpt),
            "--skip-seed2",
            "--probe-train-pairs",
            "16",
            "--promo-pairs",
            "16",
            "--num-stress-pages",
            "16",
            "--num-weak-cases",
            "8",
            "--num-c5-stress-pairs",
            "4",
            "--n-boot",
            "200",
            "--epochs",
            "2",
            "--batch-size",
            "32",
            "--device",
            "cpu",
            "--output-dir",
            str(skip_dir),
            "--repo-root",
            str(_REPO_ROOT),
        ]
    )
    assert rc_skip == 0
    assert len(eval_calls) == 1
    skip_rep = json.loads((skip_dir / "phase2_promotion_report.json").read_text(encoding="utf-8"))
    assert skip_rep["verdict"] == "SINGLE_SEED_SCREEN_ONLY"
    assert skip_rep["verdict"] != p2e.VERDICT_PROMOTE_TO_PHASE3
    assert skip_rep["selected_arm"] is None
    assert skip_rep["seed2_skipped"] is True
    assert skip_rep["seed2_selected_result"] is None
    assert skip_rep["seed1_selected_result"]["p0_audit"]["passed"] is True
    assert skip_rep["ablation_summary"]["local_only_winning_obj"]["objective_mode"] == "recon_plus_op"
    assert skip_rep["ablation_summary"]["local_only_winning_obj"]["data_regime"] == "mixed_80_20_real"
    assert skip_rep["primary_arm"] == "local_only_winning_obj"
    assert skip_rep["evaluated_ckpt_sha256s"] == {
        "local_only_winning_obj": hashlib.sha256(cand_ckpt.read_bytes()).hexdigest(),
        "__stage14b__": hashlib.sha256(s14_ckpt.read_bytes()).hexdigest(),
    }
    assert (
        check_hygiene(
            [
                skip_dir / "phase2_promotion_report.json",
                skip_dir / "phase2_promotion_report.md",
                skip_dir / "phase2_per_pair_records.json",
            ],
            repo_root=_REPO_ROOT,
        )["hygiene_hits"]
        == 0
    )


def test_multihop_seed2_demotion_simplicity_meta_and_stop_failed_winner() -> None:
    # 1. _infer_arm_simplicity_meta("local_only_winning_obj", {}) and explicit booleans
    meta_win = p2e._infer_arm_simplicity_meta("local_only_winning_obj", {})
    assert meta_win["encoder_mode"] == "local_only"
    assert meta_win["objective_mode"] == "recon_plus_op"
    assert meta_win["data_regime"] == "synth_only"

    meta_bool = p2e._infer_arm_simplicity_meta(
        "winner_seed2",
        {"encoder_mode": "local_only", "use_op_losses": False, "use_real_rf_mix": True},
    )
    assert meta_bool["encoder_mode"] == "local_only"
    assert meta_bool["objective_mode"] == "recon_only"
    assert meta_bool["data_regime"] == "mixed_80_20_real"

    # 2. 3-tier multi-hop Seed-2 demotion:
    #    Seed 1: local_recon_only (0.85) < global_recon_only (0.91) < global_recon_plus_op (0.97)
    s1_t1 = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={ep: 0.85 for ep in p1.PHASE1_ENDPOINTS}
        ),
        n_boot=500,
    )
    s1_t2 = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={ep: 0.91 for ep in p1.PHASE1_ENDPOINTS}
        ),
        n_boot=500,
    )
    s1_t3 = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={ep: 0.97 for ep in p1.PHASE1_ENDPOINTS}
        ),
        n_boot=500,
    )

    # Seed 2: all 3 tie at 0.86 -> T3 fails increment over T2, AND T2 fails increment over T1 -> demote all way to T1!
    s2_tie = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={ep: 0.86 for ep in p1.PHASE1_ENDPOINTS}
        ),
        n_boot=500,
    )
    cands = {
        "local_recon_only": {"encoder_mode": "local_only", "objective_mode": "recon_only", "single_seed_result": s1_t1},
        "global_recon_only": {"encoder_mode": "global_4layer", "objective_mode": "recon_only", "single_seed_result": s1_t2},
        "global_recon_plus_op": {"encoder_mode": "global_4layer", "objective_mode": "recon_plus_op", "single_seed_result": s1_t3},
    }
    rep_2hop = p2e.select_phase2_winner_and_verify_seed2(
        cands,
        lambda _arm: s2_tie,
        n_boot=500,
    )
    assert rep_2hop["verdict"] == p2e.VERDICT_DEMOTE_TO_SIMPLER_AND_PROMOTE
    assert rep_2hop["selected_arm"] == "local_recon_only"
    assert rep_2hop["demoted_to_simpler"] is True
    assert "global_recon_plus_op__vs__global_recon_only" in rep_2hop["seed2_increment_checks"]
    assert "global_recon_only__vs__local_recon_only" in rep_2hop["seed2_increment_checks"]

    # 3. VERDICT_STOP_FAILED reports seed1_winner's result (not first dict key!)
    s1_bad = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={"continuous_c5_phase": 0.55}
        ),
        n_boot=500,
    )
    s2_bad = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={"continuous_c5_phase": 0.55}
        ),
        n_boot=500,
    )
    rep_stop = p2e.select_phase2_winner_and_verify_seed2(
        {
            "local_recon_only": {"encoder_mode": "local_only", "objective_mode": "recon_only", "single_seed_result": s1_bad},
            "global_recon_only": {"encoder_mode": "global_4layer", "objective_mode": "recon_only", "single_seed_result": s1_t3},
        },
        lambda _arm: s2_bad,
        n_boot=500,
    )
    assert rep_stop["verdict"] == p2e.VERDICT_STOP_FAILED
    assert rep_stop["selected_arm"] is None
    assert rep_stop["seed1_selected_result"]["endpoints"]["continuous_c5_phase"]["shallow_bf16"] == pytest.approx(
        s1_t3["endpoints"]["continuous_c5_phase"]["shallow_bf16"]
    )
    assert rep_stop["seed1_selected_result"]["endpoints"]["continuous_c5_phase"]["shallow_bf16"] != pytest.approx(
        s1_bad["endpoints"]["continuous_c5_phase"]["shallow_bf16"]
    )


def test_3way_min_lcb90_guard_rejects_high_variance_control() -> None:
    # Construct 256 pairs across 8 strata where:
    # - cand_acc = 216/256 = 0.84375
    # - swap_acc = 168/256 = 0.65625 (higher point acc than power_acc, subset of cand -> low variance lead = +18.75 pp, LCB90 >= 0.15)
    # - power_acc = 167/256 = 0.65234 (slightly lower point acc than swap, anti-correlated with cand -> high variance so lcb90_lead_power < 0.15!)
    n_pairs = 256
    strata = [f"s{i % 8:02d}" for i in range(n_pairs)]
    cand = [1] * 216 + [0] * 40
    qr = [0] * 256
    swap = [1] * 168 + [0] * 88
    meta = [0] * 256
    power = [0] * 89 + [1] * 167

    pc = p2e.compute_phase2_paired_comparison(
        cand, qr, swap, meta, power, strata, n_boot=5000, seed=123
    )
    assert pc["stronger_control_3way"] == "swap"
    assert pc["lcb90_lead_stronger_3way"] >= 0.15
    assert pc["lcb90_lead_min_3way"] < 0.15
    assert pc["lcb90_lead_3way_guarded"] == pytest.approx(pc["lcb90_lead_min_3way"])
    assert pc["passes_3way_lead_guard_15pp"] is False

    ep_map = _make_synthetic_endpoint_map(n_pairs=n_pairs)
    ep_map["open_signed_frequency"]["cand_outcomes"] = cand
    ep_map["open_signed_frequency"]["qr_outcomes"] = qr
    ep_map["open_signed_frequency"]["swap_outcomes"] = swap
    ep_map["open_signed_frequency"]["meta_outcomes"] = meta
    ep_map["open_signed_frequency"]["power_outcomes"] = power
    ep_map["open_signed_frequency"]["cand_fp32_acc"] = sum(cand) / n_pairs

    res = p2e.evaluate_phase2_single_seed_promotion(precomputed_endpoint_outcomes=ep_map, n_boot=5000)
    assert res["single_seed_passed"] is False
    assert "open_signed_frequency" in res["gate"]["p1_failed_endpoints"]


# ---------------------------------------------------------------------------
# 7. Pre-Flight CLI Extensions (--eval-split, --report-stem, --extra-candidate-ckpts, Dev Transfer, Step Selector)
# ---------------------------------------------------------------------------


def _save_smoke_phase2_ckpt(
    path: Path,
    leg: ReversibleIQFrontend,
    *,
    arm_name: str,
    encoder_mode: str = "global_4layer",
    lane_mode: str = "relational",
    rho: float = 0.5,
    use_op_losses: bool = False,
    use_real_rf_mix: bool = False,
    seed: int = 24101,
) -> None:
    rel = ComplexRelationalEncoder(
        d_rel=128,
        c_complex=32,
        c_real=48,
        num_heads=2,
        r_loc=1,
        encoder_mode=encoder_mode,  # type: ignore[arg-type]
        seed=seed,
    ).eval()
    fe = Phase2ProtectedRelationalFrontend(
        leg,
        relational_encoder=rel,
        rho=rho,
        d_rel=128,
        orth_mode="spectral_only",
        lane_mode=lane_mode,  # type: ignore[arg-type]
    ).eval()
    torch.save(
        {
            "schema": "phase2_relational_encoder_ckpt_v1",
            "arm_name": arm_name,
            "step_name": "step2",
            "seed": seed,
            "stage14b_sha256": "synthetic_smoke_legacy",
            "hidden_size": int(leg.hidden_size),
            "d_rel": 128,
            "c_complex": 32,
            "c_real": 48,
            "num_heads": 2,
            "r_loc": 1,
            "rho": float(rho),
            "orth_mode": "spectral_only",
            "lane_mode": lane_mode,
            "encoder_mode": encoder_mode,
            "relational_encoder_state_dict": rel.state_dict(),
            "orth_proj_state_dict": fe.orth_proj.state_dict(),
            "screen_metadata": {
                "use_op_losses": bool(use_op_losses),
                "use_real_rf_mix": bool(use_real_rf_mix),
            },
        },
        path,
    )


def test_eval_split_report_stem_extra_ckpts_and_dev_transfer(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    # 1. --dry-run checks for --eval-split, --report-stem, --extra-candidate-ckpts, --eval-dev-real-transfer
    for sp, exp_stem in (
        ("phase2_promotion", "phase2_promotion_report"),
        ("phase2_heldout_tpl", "phase2_heldout_tpl_report"),
        ("phase2_ssl_eval_proxy", "phase2_ssl_eval_proxy_report"),
    ):
        rc = p2e.main(
            [
                "--dry-run",
                "--eval-split",
                sp,
                "--extra-candidate-ckpts",
                "arm_a=a.pt",
                "b.pt",
                "--eval-dev-real-transfer",
                "--output-dir",
                str(tmp_path / "dry_unused"),
                "--repo-root",
                str(_REPO_ROOT),
            ]
        )
        assert rc == 0
        plan = json.loads(capsys.readouterr().out)
        assert plan["eval_split"] == sp
        assert plan["report_stem"] == exp_stem
        assert plan["extra_candidate_ckpts_count"] == 2
        assert plan["eval_dev_real_transfer"] is True

    with pytest.raises(ValueError, match="Invalid report_stem"):
        p2e.main(["--dry-run", "--report-stem", "../escape", "--repo-root", str(_REPO_ROOT)])

    # 2. Seed-1 + Seed-2 eval on phase2_heldout_tpl with --extra-candidate-ckpts & --report-stem
    s14_ckpt = tmp_path / "stage14b.pt"
    leg = _save_smoke_stage14b_ckpt(s14_ckpt, hidden_size=1024)
    c_only = tmp_path / "global_recon_only.pt"
    c_plus = tmp_path / "global_recon_plus_op.pt"
    c_qr = tmp_path / "qr_rho0.pt"
    c_s2 = tmp_path / "winner_seed2.pt"
    _save_smoke_phase2_ckpt(c_only, leg, arm_name="global_recon_only", use_op_losses=False, seed=24101)
    _save_smoke_phase2_ckpt(c_plus, leg, arm_name="global_recon_plus_op", use_op_losses=True, seed=24101)
    _save_smoke_phase2_ckpt(c_qr, leg, arm_name="qr_rho0", rho=0.0, use_op_losses=False, seed=24101)
    _save_smoke_phase2_ckpt(c_s2, leg, arm_name="winner_seed2", use_op_losses=True, seed=24202)

    # Missing extra ckpt fails fast before evaluation
    with pytest.raises(FileNotFoundError, match="Extra Phase 2"):
        p2e.main(
            [
                "--candidate-ckpt",
                str(c_plus),
                "--candidate-seed2-ckpt",
                str(c_s2),
                "--stage14b-ckpt",
                str(s14_ckpt),
                "--extra-candidate-ckpts",
                f"missing={tmp_path / 'nope.pt'}",
                "--cpu-smoke",
            ]
        )

    eval_spy_calls: list[dict[str, Any]] = []
    orig_eval_fn = p2e.evaluate_phase2_single_seed_promotion
    pass_low_template = orig_eval_fn(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            n_pairs=64,
            cand_acc={"amplitude_ordering": 0.85, "open_signed_frequency": 0.88, "onset_and_offset": 0.86, "continuous_c5_phase": 0.85},
        ),
        n_boot=200,
    )
    pass_low_template["per_pair_records"] = {}
    pass_win_template = orig_eval_fn(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            n_pairs=64,
            cand_acc={"amplitude_ordering": 0.92, "open_signed_frequency": 0.89, "onset_and_offset": 0.91, "continuous_c5_phase": 0.95},
        ),
        n_boot=200,
    )
    pass_win_template["per_pair_records"] = {}
    pass_qr_template = orig_eval_fn(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            n_pairs=64,
            cand_acc={ep: 0.20 for ep in p1.PHASE1_ENDPOINTS},
        ),
        n_boot=200,
    )
    pass_qr_template["per_pair_records"] = {}

    def _spy_split_eval(cand_fe: Any, *args: Any, **kwargs: Any) -> dict[str, Any]:
        call_idx = len(eval_spy_calls)
        eval_spy_calls.append({"rho": float(cand_fe.rho), "kwargs": dict(kwargs)})
        if float(cand_fe.rho) == 0.0:
            return dict(pass_qr_template, eval_split=kwargs.get("eval_split"))
        # Primary candidate (call 0) and Seed-2 verification (call >= 3) get higher acc; extra c_only (call 2) gets lower passing acc
        if call_idx == 2:
            return dict(pass_low_template, eval_split=kwargs.get("eval_split"))
        return dict(pass_win_template, eval_split=kwargs.get("eval_split"))

    monkeypatch.setattr(p2e, "evaluate_phase2_single_seed_promotion", _spy_split_eval)

    # Build mock dev real-RF cache to verify --eval-dev-real-transfer
    mock_rf_dir = tmp_path / "mock_rf_dev"
    p2d.build_mock_real_rf_archive_dir(mock_rf_dir, pages_per_asset=2)

    ht_out = tmp_path / "heldout_tpl_out"
    rc_ht = p2e.main(
        [
            "--candidate-ckpt",
            str(c_plus),
            "--candidate-seed2-ckpt",
            str(c_s2),
            "--extra-candidate-ckpts",
            f"qr_rho0={c_qr}",
            str(c_only),  # arm_name inferred from ckpt metadata
            "--stage14b-ckpt",
            str(s14_ckpt),
            "--eval-split",
            "phase2_heldout_tpl",
            "--eval-dev-real-transfer",
            "--public-cache-dir",
            str(mock_rf_dir),
            "--cpu-smoke",
            "--output-dir",
            str(ht_out),
            "--repo-root",
            str(_REPO_ROOT),
        ]
    )
    assert rc_ht == 0
    # 3 Seed-1 calls (primary + 2 extra) + Seed-2 verification call(s), all on phase2_heldout_tpl
    assert len(eval_spy_calls) >= 4
    assert all(c["kwargs"].get("eval_split") == "phase2_heldout_tpl" for c in eval_spy_calls)

    ht_json = ht_out / "phase2_heldout_tpl_report.json"
    ht_md = ht_out / "phase2_heldout_tpl_report.md"
    ht_pp = ht_out / "phase2_heldout_tpl_report_per_pair_records.json"
    assert ht_json.is_file() and ht_md.is_file() and ht_pp.is_file()
    assert not (ht_out / "phase2_promotion_report.json").exists()

    rep_ht = json.loads(ht_json.read_text(encoding="utf-8"))
    assert rep_ht["eval_split"] == "phase2_heldout_tpl"
    assert rep_ht["report_stem"] == "phase2_heldout_tpl_report"
    assert rep_ht["primary_arm"] == "global_recon_plus_op"
    assert rep_ht["evaluated_ckpt_sha256s"] == {
        "global_recon_plus_op": hashlib.sha256(c_plus.read_bytes()).hexdigest(),
        "global_recon_plus_op__seed2": hashlib.sha256(c_s2.read_bytes()).hexdigest(),
        "qr_rho0": hashlib.sha256(c_qr.read_bytes()).hexdigest(),
        "global_recon_only": hashlib.sha256(c_only.read_bytes()).hexdigest(),
        "__stage14b__": hashlib.sha256(s14_ckpt.read_bytes()).hexdigest(),
    }
    assert rep_ht["verdict"] in {p2e.VERDICT_PROMOTE_TO_PHASE3, p2e.VERDICT_DEMOTE_TO_SIMPLER_AND_PROMOTE}
    assert rep_ht["selected_arm"] == "global_recon_plus_op"
    assert "lacked a Seed-2 checkpoint / were not evaluated on Seed 2" in rep_ht["reason"]
    assert "failed Seed 2" not in rep_ht["reason"]
    assert set(rep_ht["ablation_summary"].keys()) == {"global_recon_plus_op", "qr_rho0", "global_recon_only"}
    assert set(rep_ht["arm_results"].keys()) == {"global_recon_plus_op", "qr_rho0", "global_recon_only"}
    assert rep_ht["dev_real_transfer"]["status"] == "ok"
    assert rep_ht["dev_real_transfer"]["dev_pages_count"] > 0
    assert rep_ht["dev_real_transfer"]["zero_overlap_passed"] is True
    assert rep_ht["dev_real_transfer"]["summary_var"] is not None
    assert check_hygiene([ht_json, ht_md, ht_pp], repo_root=_REPO_ROOT)["hygiene_hits"] == 0

    # 2b. Verify tie demotion to extra arm lacking a Seed-2 ckpt handles empty Seed-2 endpoints cleanly (no KeyError)
    monkeypatch.setattr(
        p2e,
        "evaluate_phase2_single_seed_promotion",
        lambda cand_fe, *a, **kw: dict(pass_qr_template if float(cand_fe.rho) == 0.0 else pass_win_template, eval_split=kw.get("eval_split")),
    )
    tie_out = tmp_path / "tie_no_extra_s2_out"
    rc_tie = p2e.main(
        [
            "--candidate-ckpt",
            str(c_plus),
            "--candidate-seed2-ckpt",
            str(c_s2),
            "--extra-candidate-ckpts",
            str(c_only),
            "--stage14b-ckpt",
            str(s14_ckpt),
            "--eval-split",
            "phase2_ssl_eval_proxy",
            "--cpu-smoke",
            "--output-dir",
            str(tie_out),
            "--repo-root",
            str(_REPO_ROOT),
        ]
    )
    assert rc_tie == 0
    tie_rep = json.loads((tie_out / "phase2_ssl_eval_proxy_report.json").read_text(encoding="utf-8"))
    assert tie_rep["verdict"] == p2e.VERDICT_STOP_FAILED
    assert (tie_out / "phase2_ssl_eval_proxy_report.md").is_file()

    # restore spy for --skip-seed2 check
    monkeypatch.setattr(p2e, "evaluate_phase2_single_seed_promotion", _spy_split_eval)
    eval_spy_calls.clear()

    # 3. --skip-seed2 + --report-stem + --extra-candidate-ckpts populates arm_results and seed1_recommended_arm
    scr_out = tmp_path / "screen_out"
    rc_scr = p2e.main(
        [
            "--candidate-ckpt",
            str(c_only),
            "--extra-candidate-ckpts",
            f"global_recon_plus_op={c_plus}",
            f"qr_rho0={c_qr}",
            "--stage14b-ckpt",
            str(s14_ckpt),
            "--skip-seed2",
            "--report-stem",
            "phase2_step12_screen_report",
            "--probe-train-pairs",
            "16",
            "--promo-pairs",
            "16",
            "--num-stress-pages",
            "16",
            "--num-weak-cases",
            "8",
            "--num-c5-stress-pairs",
            "4",
            "--n-boot",
            "200",
            "--epochs",
            "2",
            "--batch-size",
            "32",
            "--device",
            "cpu",
            "--output-dir",
            str(scr_out),
            "--repo-root",
            str(_REPO_ROOT),
        ]
    )
    assert rc_scr == 0
    scr_rep = json.loads((scr_out / "phase2_step12_screen_report.json").read_text(encoding="utf-8"))
    assert scr_rep["verdict"] == p2e.VERDICT_SINGLE_SEED_SCREEN_ONLY
    assert scr_rep["selected_arm"] is None
    assert scr_rep["seed1_recommended_arm"] == "global_recon_only"
    assert set(scr_rep["arm_results"].keys()) == {"global_recon_only", "global_recon_plus_op", "qr_rho0"}
    assert scr_rep["primary_arm"] == "global_recon_only"
    assert scr_rep["evaluated_ckpt_sha256s"] == {
        "global_recon_only": hashlib.sha256(c_only.read_bytes()).hexdigest(),
        "global_recon_plus_op": hashlib.sha256(c_plus.read_bytes()).hexdigest(),
        "qr_rho0": hashlib.sha256(c_qr.read_bytes()).hexdigest(),
        "__stage14b__": hashlib.sha256(s14_ckpt.read_bytes()).hexdigest(),
    }
    assert (
        check_hygiene(
            [
                scr_out / "phase2_step12_screen_report.json",
                scr_out / "phase2_step12_screen_report.md",
                scr_out / "phase2_step12_screen_report_per_pair_records.json",
            ],
            repo_root=_REPO_ROOT,
        )["hygiene_hits"]
        == 0
    )


def test_select_phase2_step_winner_from_eval_report_not_train_mae() -> None:
    # Step 2: if global_recon_only passes and global_recon_plus_op does not give LCB90 > 0 increment, choose False
    s_only_pass = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={ep: 0.89 for ep in p1.PHASE1_ENDPOINTS}
        ),
        n_boot=400,
    )
    s_plus_tie = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={ep: 0.89 for ep in p1.PHASE1_ENDPOINTS}
        ),
        n_boot=400,
    )
    rep_s2_tie = {
        "selected_arm": None,
        "seed1_recommended_arm": None,
        "arm_results": {
            "global_recon_only": s_only_pass,
            "global_recon_plus_op": s_plus_tie,
        },
    }
    assert p2e.select_phase2_step_winner_from_report(rep_s2_tie, step="step2", n_boot=400) is False

    # Step 2: if global_recon_plus_op yields a clear paired blocking increment with <= 3pp drop elsewhere, choose True
    s_only_low = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={"amplitude_ordering": 0.85, "open_signed_frequency": 0.88, "onset_and_offset": 0.86, "continuous_c5_phase": 0.85}
        ),
        n_boot=400,
    )
    s_plus_win = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={"amplitude_ordering": 0.92, "open_signed_frequency": 0.89, "onset_and_offset": 0.91, "continuous_c5_phase": 0.95}
        ),
        n_boot=400,
    )
    rep_s2_win = {
        "selected_arm": None,
        "seed1_recommended_arm": "global_recon_plus_op",
        "arm_results": {
            "global_recon_only": s_only_low,
            "global_recon_plus_op": s_plus_win,
        },
    }
    assert p2e.select_phase2_step_winner_from_report(rep_s2_win, step="step2", n_boot=400) is True

    # Step 3: local_only passes vs global_4layer passes with C5 increment -> global_4layer; tie -> local_only
    rep_s3_tie = {
        "selected_arm": None,
        "seed1_recommended_arm": "local_only_winning_obj",
        "arm_results": {
            "local_only_winning_obj": s_only_pass,
            "global_recon_plus_op": s_plus_tie,
        },
    }
    assert p2e.select_phase2_step_winner_from_report(rep_s3_tie, step="step3", win_op_losses=True, n_boot=400) == "local_only"

    rep_s3_glob = {
        "selected_arm": None,
        "seed1_recommended_arm": None,
        "arm_results": {
            "local_only_winning_obj": s_only_low,
            "global_recon_plus_op": s_plus_win,
        },
    }
    assert p2e.select_phase2_step_winner_from_report(rep_s3_glob, step="step3", win_op_losses=True, n_boot=400) == "global_4layer"

    # Step 4: keep synth (False) unless 80/20 wins P1 margin cleanly (True)
    rep_s4_keep = {
        "selected_arm": None,
        "seed1_recommended_arm": None,
        "arm_results": {
            "global_recon_plus_op": s_plus_tie,
            "winning_mixed_80_20_real": s_only_pass,
        },
    }
    assert (
        p2e.select_phase2_step_winner_from_report(
            rep_s4_keep, step="step4", win_op_losses=True, win_encoder_mode="global_4layer", n_boot=400
        )
        is False
    )
    rep_s4_mix = {
        "selected_arm": None,
        "seed1_recommended_arm": None,
        "arm_results": {
            "global_recon_plus_op": s_only_low,
            "winning_mixed_80_20_real": s_plus_win,
        },
    }
    assert (
        p2e.select_phase2_step_winner_from_report(
            rep_s4_mix, step="step4", win_op_losses=True, win_encoder_mode="global_4layer", n_boot=400
        )
        is True
    )


def test_seed2_simpler_chain_reason_distinguishes_failed_vs_missing_checkpoint() -> None:
    s1_low = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={"amplitude_ordering": 0.85, "open_signed_frequency": 0.88, "onset_and_offset": 0.86, "continuous_c5_phase": 0.85}
        ),
        n_boot=200,
    )
    s1_mid = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={"amplitude_ordering": 0.90, "open_signed_frequency": 0.89, "onset_and_offset": 0.90, "continuous_c5_phase": 0.92}
        ),
        n_boot=200,
    )
    s1_top = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(
            cand_acc={"amplitude_ordering": 0.96, "open_signed_frequency": 0.92, "onset_and_offset": 0.95, "continuous_c5_phase": 0.98}
        ),
        n_boot=200,
    )
    s2_fail = p2e.evaluate_phase2_single_seed_promotion(
        precomputed_endpoint_outcomes=_make_synthetic_endpoint_map(cand_acc={"continuous_c5_phase": 0.50}),
        n_boot=200,
    )
    s2_missing = {
        "schema": "phase2_single_seed_promotion_v1",
        "single_seed_passed": False,
        "seed2_evaluated": False,
        "reason": "No Seed-2 checkpoint supplied for extra arm 'local_only_winning_obj'",
        "endpoints": {},
    }
    cands = {
        "local_only_winning_obj": {"encoder_mode": "local_only", "objective_mode": "recon_only", "single_seed_result": s1_low},
        "global_recon_only": {"encoder_mode": "global_4layer", "objective_mode": "recon_only", "single_seed_result": s1_mid},
        "global_recon_plus_op": {"encoder_mode": "global_4layer", "objective_mode": "recon_plus_op", "single_seed_result": s1_top},
    }

    # Case 1: Simpler member genuinely evaluated and failed Seed 2
    rep_failed = p2e.select_phase2_winner_and_verify_seed2(
        cands,
        lambda arm: s1_top if arm == "global_recon_plus_op" else s2_fail,
        n_boot=200,
    )
    assert rep_failed["verdict"] == p2e.VERDICT_PROMOTE_TO_PHASE3
    assert "failed Seed 2" in rep_failed["reason"]
    assert "lacked a Seed-2 checkpoint" not in rep_failed["reason"]

    # Case 2: Both simpler members lacked Seed-2 checkpoints
    rep_missing = p2e.select_phase2_winner_and_verify_seed2(
        cands,
        lambda arm: s1_top if arm == "global_recon_plus_op" else s2_missing,
        n_boot=200,
    )
    assert rep_missing["verdict"] == p2e.VERDICT_PROMOTE_TO_PHASE3
    assert "lacked a Seed-2 checkpoint / were not evaluated on Seed 2" in rep_missing["reason"]
    assert "failed Seed 2" not in rep_missing["reason"]

    # Case 3: Mixed (one failed Seed 2, one lacked Seed-2 checkpoint)
    rep_mixed = p2e.select_phase2_winner_and_verify_seed2(
        cands,
        lambda arm: (
            s1_top if arm == "global_recon_plus_op" else (s2_fail if arm == "global_recon_only" else s2_missing)
        ),
        n_boot=200,
    )
    assert rep_mixed["verdict"] == p2e.VERDICT_PROMOTE_TO_PHASE3
    assert "failed Seed 2" in rep_mixed["reason"]
    assert "lacked a Seed-2 checkpoint / were not evaluated on Seed 2" in rep_mixed["reason"]


def _strip_report_nonsemantic_fields(obj: Any) -> Any:
    if isinstance(obj, dict):
        skip_keys = {"generated_utc", "wall_time_s", "eval_wall_s", "elapsed_s", "arm_cache_dir", "out_dir_rel"}
        return {
            k: _strip_report_nonsemantic_fields(v)
            for k, v in obj.items()
            if k not in skip_keys
        }
    if isinstance(obj, list):
        return [_strip_report_nonsemantic_fields(v) for v in obj]
    return obj


def _assert_json_exact_or_zero_diff(actual: Any, expected: Any, path: str = "root") -> None:
    if isinstance(expected, dict):
        assert isinstance(actual, dict), f"{path}: expected dict, got {type(actual)}"
        assert set(actual.keys()) == set(expected.keys()), f"{path}: key mismatch {set(actual.keys()) ^ set(expected.keys())}"
        for k in expected:
            _assert_json_exact_or_zero_diff(actual[k], expected[k], f"{path}.{k}")
    elif isinstance(expected, list):
        assert isinstance(actual, list), f"{path}: expected list, got {type(actual)}"
        assert len(actual) == len(expected), f"{path}: len mismatch {len(actual)} != {len(expected)}"
        for i, (a, e) in enumerate(zip(actual, expected)):
            _assert_json_exact_or_zero_diff(a, e, f"{path}[{i}]")
    elif isinstance(expected, float):
        assert isinstance(actual, (int, float)), f"{path}: expected float, got {type(actual)}"
        assert float(actual) == float(expected), f"{path}: float diff {actual} != {expected}"
    else:
        assert actual == expected, f"{path}: value diff {actual!r} != {expected!r}"


def test_phase2_eval_cached_vs_uncached_exact_parity_all_six_arms(tmp_path: Path) -> None:
    s14_ckpt = tmp_path / "stage14b.pt"
    leg = _save_smoke_stage14b_ckpt(s14_ckpt, hidden_size=1024, seed=14001)

    arm_specs = [
        ("global_recon_only", "relational", 0.5, False, 24101),
        ("qr_rho0", "relational", 0.0, False, 24101),
        ("const_nuisance", "constant", 0.5, False, 24101),
        ("rand_nuisance", "random", 0.5, False, 24101),
        ("shuffled_mismatch", "shuffled_mismatch", 0.5, False, 24101),
        ("global_recon_plus_op", "relational", 0.5, True, 24101),
    ]
    ckpt_paths: dict[str, Path] = {}
    for arm_name, lane_mode, rho_v, use_op, seed_v in arm_specs:
        cp = tmp_path / f"phase2_{arm_name}_s{seed_v}.pt"
        _save_smoke_phase2_ckpt(
            cp,
            leg,
            arm_name=arm_name,
            encoder_mode="global_4layer",
            lane_mode=lane_mode,
            rho=rho_v,
            use_op_losses=use_op,
            seed=seed_v,
        )
        ckpt_paths[arm_name] = cp

    extra_args = [f"{a}={ckpt_paths[a]}" for a, *_ in arm_specs[1:]]
    common_argv = [
        "--candidate-ckpt", str(ckpt_paths["global_recon_only"]),
        "--stage14b-ckpt", str(s14_ckpt),
        "--eval-split", "phase2_promotion",
        "--report-stem", "parity_screen",
        "--probe-train-pairs", "16",
        "--promo-pairs", "16",
        "--num-stress-pages", "12",
        "--num-weak-cases", "6",
        "--num-c5-stress-pairs", "4",
        "--n-boot", "200",
        "--epochs", "2",
        "--batch-size", "31",
        "--skip-seed2",
        "--device", "cpu",
        "--repo-root", str(_REPO_ROOT),
        "--extra-candidate-ckpts", *extra_args,
    ]

    out_uncached = tmp_path / "out_uncached"
    out_cached = tmp_path / "out_cached"
    arm_cache = tmp_path / "arm_cache"

    rc_uncached = p2e.main(common_argv + ["--output-dir", str(out_uncached), "--no-eval-cache"])
    rc_cached = p2e.main(common_argv + ["--output-dir", str(out_cached), "--arm-cache-dir", str(arm_cache)])
    assert rc_uncached == 0
    assert rc_cached == 0

    rep_u = json.loads((out_uncached / "parity_screen.json").read_text(encoding="utf-8"))
    rep_c = json.loads((out_cached / "parity_screen.json").read_text(encoding="utf-8"))
    pp_u = json.loads((out_uncached / rep_u["per_pair_records_file"]).read_text(encoding="utf-8"))
    pp_c = json.loads((out_cached / rep_c["per_pair_records_file"]).read_text(encoding="utf-8"))

    assert set(rep_u["arm_results"].keys()) == {a for a, *_ in arm_specs}
    assert set(rep_c["arm_results"].keys()) == {a for a, *_ in arm_specs}
    _assert_json_exact_or_zero_diff(
        _strip_report_nonsemantic_fields(rep_c),
        _strip_report_nonsemantic_fields(rep_u),
        path="report",
    )
    _assert_json_exact_or_zero_diff(pp_c, pp_u, path="per_pair_records")


def test_phase2_eval_per_arm_incremental_checkpoint_and_resume(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    s14_ckpt = tmp_path / "stage14b.pt"
    leg = _save_smoke_stage14b_ckpt(s14_ckpt, hidden_size=1024, seed=14001)

    c_only = tmp_path / "phase2_global_recon_only_s24101.pt"
    c_qr = tmp_path / "phase2_qr_rho0_s24101.pt"
    c_const = tmp_path / "phase2_const_nuisance_s24101.pt"
    _save_smoke_phase2_ckpt(c_only, leg, arm_name="global_recon_only", lane_mode="relational", rho=0.5, seed=24101)
    _save_smoke_phase2_ckpt(c_qr, leg, arm_name="qr_rho0", lane_mode="relational", rho=0.0, seed=24101)
    _save_smoke_phase2_ckpt(c_const, leg, arm_name="const_nuisance", lane_mode="constant", rho=0.5, seed=24101)

    common_argv = [
        "--candidate-ckpt", str(c_only),
        "--stage14b-ckpt", str(s14_ckpt),
        "--eval-split", "phase2_promotion",
        "--report-stem", "resume_screen",
        "--probe-train-pairs", "16",
        "--promo-pairs", "16",
        "--num-stress-pages", "10",
        "--num-weak-cases", "4",
        "--num-c5-stress-pairs", "4",
        "--n-boot", "200",
        "--epochs", "2",
        "--batch-size", "16",
        "--skip-seed2",
        "--device", "cpu",
        "--repo-root", str(_REPO_ROOT),
        "--extra-candidate-ckpts", f"qr_rho0={c_qr}", f"const_nuisance={c_const}",
    ]

    # 1. Baseline fresh run
    out_fresh = tmp_path / "out_fresh"
    assert p2e.main(common_argv + ["--output-dir", str(out_fresh)]) == 0
    rep_fresh = json.loads((out_fresh / "resume_screen.json").read_text(encoding="utf-8"))
    pp_fresh = json.loads((out_fresh / rep_fresh["per_pair_records_file"]).read_text(encoding="utf-8"))

    # 2. Simulated interruption after 2 completed arms
    out_resumed = tmp_path / "out_resumed"
    arm_cache = out_resumed / "_tmp_phase2_eval_cache"
    completed_callbacks: list[str] = []

    def _interrupt_after_two(event: dict[str, Any]) -> None:
        completed_callbacks.append(str(event.get("arm_name")))
        if len(completed_callbacks) >= 2:
            raise RuntimeError("simulated-preemption-after-2-arms")

    with pytest.raises(RuntimeError, match="simulated-preemption-after-2-arms"):
        p2e.main(
            common_argv + ["--output-dir", str(out_resumed), "--arm-cache-dir", str(arm_cache)],
            on_arm_complete=_interrupt_after_two,
        )
    assert len(completed_callbacks) == 2
    assert arm_cache.is_dir()

    # 3. Resume: only the 1 uncached arm should invoke evaluate_phase2_single_seed_promotion
    eval_calls: list[str] = []
    orig_eval_single = p2e.evaluate_phase2_single_seed_promotion

    def _spy_eval_single(*args: Any, **kwargs: Any) -> dict[str, Any]:
        eval_calls.append(str(kwargs.get("arm_name") or args[0].__class__.__name__))
        return orig_eval_single(*args, **kwargs)

    monkeypatch.setattr(p2e, "evaluate_phase2_single_seed_promotion", _spy_eval_single)
    resumed_callbacks: list[str] = []
    rc_resume = p2e.main(
        common_argv + ["--output-dir", str(out_resumed), "--arm-cache-dir", str(arm_cache), "--resume"],
        on_arm_complete=lambda ev: resumed_callbacks.append(str(ev.get("arm_name"))),
    )
    assert rc_resume == 0
    assert len(eval_calls) == 1
    assert len(resumed_callbacks) == 1

    rep_resumed = json.loads((out_resumed / "resume_screen.json").read_text(encoding="utf-8"))
    pp_resumed = json.loads((out_resumed / rep_resumed["per_pair_records_file"]).read_text(encoding="utf-8"))
    _assert_json_exact_or_zero_diff(
        _strip_report_nonsemantic_fields(rep_resumed),
        _strip_report_nonsemantic_fields(rep_fresh),
        path="resumed_report",
    )
    _assert_json_exact_or_zero_diff(pp_resumed, pp_fresh, path="resumed_per_pair_records")

    # 4. Invalidation check: adding --eval-dev-real-transfer must re-evaluate arms rather than reusing stale cache
    eval_calls.clear()
    out_dev = tmp_path / "out_dev_invalidated"
    rc_dev = p2e.main(
        common_argv + ["--output-dir", str(out_dev), "--arm-cache-dir", str(arm_cache), "--resume", "--eval-dev-real-transfer"],
    )
    assert rc_dev == 0
    assert len(eval_calls) == 3


def test_ablation_ctrl_cache_hits_8_of_48_across_six_arms_and_zero_parity(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    s14_ckpt = tmp_path / "stage14b.pt"
    leg = _save_smoke_stage14b_ckpt(s14_ckpt, hidden_size=1024, seed=14001)

    arm_specs = [
        ("global_recon_only", "relational", 0.5, False, 24101),
        ("qr_rho0", "relational", 0.0, False, 24101),
        ("const_nuisance", "constant", 0.5, False, 24101),
        ("rand_nuisance", "random", 0.5, False, 24101),
        ("shuffled_mismatch", "shuffled_mismatch", 0.5, False, 24101),
        ("global_recon_plus_op", "relational", 0.5, True, 24101),
    ]
    ckpt_paths: dict[str, Path] = {}
    for arm_name, lane_mode, rho_v, use_op, seed_v in arm_specs:
        cp = tmp_path / f"phase2_{arm_name}_s{seed_v}.pt"
        _save_smoke_phase2_ckpt(
            cp,
            leg,
            arm_name=arm_name,
            encoder_mode="global_4layer",
            lane_mode=lane_mode,
            rho=rho_v,
            use_op_losses=use_op,
            seed=seed_v,
        )
        ckpt_paths[arm_name] = cp

    extra_args = [f"{a}={ckpt_paths[a]}" for a, *_ in arm_specs[1:]]
    common_argv = [
        "--candidate-ckpt", str(ckpt_paths["global_recon_only"]),
        "--stage14b-ckpt", str(s14_ckpt),
        "--eval-split", "phase2_promotion",
        "--report-stem", "ctrl_hit_screen",
        "--probe-train-pairs", "16",
        "--promo-pairs", "16",
        "--num-stress-pages", "8",
        "--num-weak-cases", "4",
        "--num-c5-stress-pairs", "4",
        "--n-boot", "50",
        "--epochs", "1",
        "--batch-size", "16",
        "--skip-seed2",
        "--device", "cpu",
        "--repo-root", str(_REPO_ROOT),
        "--extra-candidate-ckpts", *extra_args,
    ]

    last_calib_id: list[str] = [""]
    ctrl_fit_records: list[tuple[str, str]] = []
    orig_calib = p2e.compute_train_only_coord_scale
    orig_fit_fast = p2e._fit_opt_a_probe_fast
    orig_fit_ref = p2e.fit_opt_a_probe

    def _spy_calib(*args: Any, **kwargs: Any) -> dict[str, Any]:
        last_calib_id[0] = str(kwargs.get("calib_split_id") or "")
        return orig_calib(*args, **kwargs)

    def _spy_fit_fast(*args: Any, **kwargs: Any) -> Any:
        if str(kwargs.get("probe_kind")) == "shallow" and (
            last_calib_id[0].endswith("_power_only") or last_calib_id[0].endswith("_meta_only")
        ):
            ctrl_fit_records.append((str(kwargs.get("endpoint")), last_calib_id[0]))
        return orig_fit_fast(*args, **kwargs)

    def _spy_fit_ref(*args: Any, **kwargs: Any) -> Any:
        if str(kwargs.get("probe_kind")) == "shallow" and (
            last_calib_id[0].endswith("_power_only") or last_calib_id[0].endswith("_meta_only")
        ):
            ctrl_fit_records.append((str(kwargs.get("endpoint")), last_calib_id[0]))
        return orig_fit_ref(*args, **kwargs)

    monkeypatch.setattr(p2e, "compute_train_only_coord_scale", _spy_calib)

    out_uncached = tmp_path / "out_uncached"
    with monkeypatch.context() as mp:
        mp.setattr(p2e, "fit_opt_a_probe", _spy_fit_ref)
        rc_u = p2e.main(common_argv + ["--output-dir", str(out_uncached), "--no-eval-cache"])
    assert rc_u == 0
    uncached_ctrl_fits = list(ctrl_fit_records)
    assert len(uncached_ctrl_fits) == 48

    ctrl_fit_records.clear()
    last_calib_id[0] = ""
    out_cached = tmp_path / "out_cached"
    arm_cache = tmp_path / "arm_cache"
    with monkeypatch.context() as mp:
        mp.setattr(p2e, "_fit_opt_a_probe_fast", _spy_fit_fast)
        rc_c = p2e.main(common_argv + ["--output-dir", str(out_cached), "--arm-cache-dir", str(arm_cache)])
    assert rc_c == 0
    cached_ctrl_fits = list(ctrl_fit_records)
    assert len(cached_ctrl_fits) == 8
    assert sum(1 for _, cid in cached_ctrl_fits if cid.endswith("_power_only")) == 4
    assert sum(1 for _, cid in cached_ctrl_fits if cid.endswith("_meta_only")) == 4

    rep_u = json.loads((out_uncached / "ctrl_hit_screen.json").read_text(encoding="utf-8"))
    rep_c = json.loads((out_cached / "ctrl_hit_screen.json").read_text(encoding="utf-8"))
    pp_u = json.loads((out_uncached / rep_u["per_pair_records_file"]).read_text(encoding="utf-8"))
    pp_c = json.loads((out_cached / rep_c["per_pair_records_file"]).read_text(encoding="utf-8"))
    _assert_json_exact_or_zero_diff(
        _strip_report_nonsemantic_fields(rep_c),
        _strip_report_nonsemantic_fields(rep_u),
        path="ctrl_hit_report",
    )
    _assert_json_exact_or_zero_diff(pp_c, pp_u, path="ctrl_hit_per_pair_records")


def test_ablation_ctrl_cache_rejects_legacy_full_leak_mutants_and_poisoned_sentinel(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import copy

    leg = ReversibleIQFrontend(hidden_size=1024, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    fe1 = Phase2ProtectedRelationalFrontend(
        copy.deepcopy(leg),
        relational_encoder=ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer", seed=24101).eval(),
        rho=0.5,
    ).eval()
    fe2 = Phase2ProtectedRelationalFrontend(
        copy.deepcopy(leg),
        relational_encoder=ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer", seed=24102).eval(),
        rho=0.5,
    ).eval()

    clones1 = p2e.clone_phase2_ablation_modes(fe1, device="cpu")
    suites_cache: dict[tuple[str, str], p1.Phase1EndpointSuite] = {}
    for ep in p1.PHASE1_ENDPOINTS:
        suites_cache[("phase2_probe_train", ep)] = p2e.generate_phase2_endpoint_suite(
            ep,
            split="phase2_probe_train",
            num_pairs=16,
            fe_power_check=clones1["power_only"] if ep == "continuous_c5_phase" else None,
            fe_meta_check=clones1["meta_only"] if ep == "onset_and_offset" else None,
        )
        suites_cache[("phase2_promotion", ep)] = p2e.generate_phase2_endpoint_suite(
            ep,
            split="phase2_promotion",
            num_pairs=16,
            fe_power_check=clones1["power_only"] if ep == "continuous_c5_phase" else None,
            fe_meta_check=clones1["meta_only"] if ep == "onset_and_offset" else None,
        )

    cache = p2e._Phase2EvalCache()
    r1 = p2e.evaluate_frontend_legibility(
        fe1,
        num_train_pairs=16,
        num_eval_pairs=16,
        epochs=1,
        batch_size=16,
        n_boot=50,
        device="cpu",
        eval_cache=cache,
        use_eval_cache=True,
        suites_cache=suites_cache,
    )
    assert len(r1["endpoints"]) == 4
    assert len(cache.ablation_ctrl_cache) == 8

    # Poison all power_only and meta_only cache entries with sentinels
    for key, val in cache.ablation_ctrl_cache.items():
        if key[0] == "power_only":
            val["pow_bf16"]["both_correct_acc"] = 0.7777
        elif key[0] == "meta_only":
            val["meta_bf16"]["both_correct_acc"] = 0.6666

    last_calib_id: list[str] = [""]
    mutant_ctrl_fits: list[str] = []
    orig_calib = p2e.compute_train_only_coord_scale
    orig_fit_fast = p2e._fit_opt_a_probe_fast

    def _spy_calib(*args: Any, **kwargs: Any) -> dict[str, Any]:
        last_calib_id[0] = str(kwargs.get("calib_split_id") or "")
        return orig_calib(*args, **kwargs)

    def _spy_fit_fast(*args: Any, **kwargs: Any) -> Any:
        if str(kwargs.get("probe_kind")) == "shallow" and (
            last_calib_id[0].endswith("_power_only") or last_calib_id[0].endswith("_meta_only")
        ):
            mutant_ctrl_fits.append(last_calib_id[0])
        return orig_fit_fast(*args, **kwargs)

    monkeypatch.setattr(p2e, "compute_train_only_coord_scale", _spy_calib)
    monkeypatch.setattr(p2e, "_fit_opt_a_probe_fast", _spy_fit_fast)

    # Variant 1: s2d_c1 [PROOF-2] mutant — forward_with_summaries delegates power_only/meta_only to legacy("full")
    # with relation_calls == 0 and orth_mix_calls == 0
    orig_fws = Phase2ProtectedRelationalFrontend.forward_with_summaries

    def _mutant_fws(self: Phase2ProtectedRelationalFrontend, iq: Any, metadata: Any = None, *, sample_valid_mask: Any = None, out_dtype: Any = None) -> Any:
        if self.ablation_mode in ("power_only", "meta_only"):
            saved_mode = self.legacy_frontend.ablation_mode
            self.legacy_frontend.ablation_mode = "full"
            try:
                out = self.legacy_frontend(iq, metadata, out_dtype=out_dtype)
            finally:
                self.legacy_frontend.ablation_mode = saved_mode
            return out, None, None
        return orig_fws(self, iq, metadata, sample_valid_mask=sample_valid_mask, out_dtype=out_dtype)

    with monkeypatch.context() as mp:
        mp.setattr(Phase2ProtectedRelationalFrontend, "forward_with_summaries", _mutant_fws)
        r_mut1 = p2e.evaluate_frontend_legibility(
            fe2,
            num_train_pairs=16,
            num_eval_pairs=16,
            epochs=1,
            batch_size=16,
            n_boot=50,
            device="cpu",
            eval_cache=cache,
            use_eval_cache=True,
            suites_cache=suites_cache,
        )
    assert len(mutant_ctrl_fits) == 8
    for ep, rec in r_mut1["endpoints"].items():
        assert rec["power_only_bf16"] != pytest.approx(0.7777), f"{ep} returned poisoned power_only sentinel"
        assert rec["metadata_only_bf16"] != pytest.approx(0.6666), f"{ep} returned poisoned meta_only sentinel"

    # Variant 2: inner legacy_frontend.ablation_mode mutated to "full" on power_only & meta_only clones
    mutant_ctrl_fits.clear()
    last_calib_id[0] = ""
    orig_clone_modes = p2e.clone_phase2_ablation_modes

    def _mutant_clone_modes(frontend: Any, **kwargs: Any) -> dict[str, Any]:
        cl = orig_clone_modes(frontend, **kwargs)
        cl["power_only"].legacy_frontend.ablation_mode = "full"
        cl["meta_only"].legacy_frontend.ablation_mode = "full"
        return cl

    with monkeypatch.context() as mp:
        mp.setattr(p2e, "clone_phase2_ablation_modes", _mutant_clone_modes)
        r_mut2 = p2e.evaluate_frontend_legibility(
            fe2,
            num_train_pairs=16,
            num_eval_pairs=16,
            epochs=1,
            batch_size=16,
            n_boot=50,
            device="cpu",
            eval_cache=cache,
            use_eval_cache=True,
            suites_cache=suites_cache,
        )
    assert len(mutant_ctrl_fits) == 8
    for ep, rec in r_mut2["endpoints"].items():
        assert rec["power_only_bf16"] != pytest.approx(0.7777), f"{ep} returned poisoned power_only sentinel (mut2)"
        assert rec["metadata_only_bf16"] != pytest.approx(0.6666), f"{ep} returned poisoned meta_only sentinel (mut2)"

    # Variant 3: _encode_phase2_examples_cached must fall back cleanly if inner legacy_frontend.ablation_mode != mode
    # even when outer wrapper.ablation_mode still reports "power_only"
    exs = [p.member_0 for p in suites_cache[("phase2_promotion", "amplitude_ordering")].pairs]

    class _MutPowFrontend(Phase2ProtectedRelationalFrontend):
        @property
        def ablation_mode(self) -> str:
            return "power_only"

    mut_pow = copy.deepcopy(clones1["power_only"])
    assert isinstance(mut_pow, Phase2ProtectedRelationalFrontend)
    mut_pow.__class__ = _MutPowFrontend
    mut_pow.legacy_frontend.ablation_mode = "full"
    seen_fallback_calls: list[int] = []
    orig_encode_uncached = p2e._encode_phase2_examples

    def _spy_uncached(*args: Any, **kwargs: Any) -> torch.Tensor:
        seen_fallback_calls.append(1)
        return orig_encode_uncached(*args, **kwargs)

    with monkeypatch.context() as mp:
        mp.setattr(p2e, "_encode_phase2_examples", _spy_uncached)
        emb_mut_cached = p2e._encode_phase2_examples_cached(
            mut_pow,
            exs,
            out_dtype=torch.bfloat16,
            row_mode="power_only",
            batch_size=8,
            eval_cache=cache,
            suite_role_key=("phase2_promotion", "amplitude_ordering", "mut_pow_chk", len(exs)),
        )
    assert len(seen_fallback_calls) == 1
    assert torch.equal(
        emb_mut_cached,
        orig_encode_uncached(mut_pow, exs, out_dtype=torch.bfloat16, row_mode="power_only", batch_size=8),
    )
