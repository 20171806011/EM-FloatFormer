"""Comprehensive Opaque-Box E2E Test Suite for EM-FloatFormer Stages 14B-16.

Organized into four tiers:
  - Tier 1: Feature contract verification (>= 5 tests per feature across 7 feature groups)
  - Tier 2: Boundary, corner, and adversarial negative error-handling tests (>= 5 per group)
  - Tier 3: Cross-feature pairwise interaction tests + progressive MilestoneResolver checks
  - Tier 4: Real-world end-to-end scenario dry-runs + anti-cheating & repo integrity gates

Strictly runs offline on Windows CPU with zero network/GPU/transformers dependencies.
"""
from __future__ import annotations

import copy
import math
from pathlib import Path
from typing import Any

import numpy as np
import pytest
import torch
import torch.utils.checkpoint as ckpt

from research.stage10.common import contracts
from research.stage14_open_signal.analytic_sim import (
    apply_physical_counterfactual,
    evaluate_weak_component_recovery,
    generate_c5_phase_collision_pairs,
    generate_stress_suite_1000,
    generate_weak_component_suite,
)
from research.stage14_open_signal.e2e_tests import gate_auditor_e2e as ga
from research.stage14_open_signal.e2e_tests.conftest import MilestoneResolver
from research.stage14_open_signal.gated_lora import (
    DELTANET_EXCLUDED,
    DELTANET_TARGETS,
    FORBIDDEN_SUBTREE_TOKENS,
    FULL_ATTN_TARGETS,
    MLP_TARGETS,
    CacheIdentityKey,
    ConversationSignalSession,
    ModalityGateState,
    PrefixLatchedLoRALinear,
    TinyHybridQwen35,
    audit_injected_modules,
    build_causal_gate_mask,
    inject_gated_lora_qwen35,
    lora_parameters,
    modality_gate_context,
)
from research.stage14_open_signal.iq_frontend import (
    MIN_ISOMETRIC_HIDDEN_SIZE,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    TOTAL_PAGE_TOKENS,
    AcquisitionMetadata,
    CSIMetadata,
    OrthogonalIsometricLinear,
    ReversibleIQFrontend,
    TypedCSIEncoder,
    decode_c1_bit,
    decode_c1_paired_scalar,
    encode_c1_bit,
    encode_c1_paired_scalar,
    sphere_lift_unit,
)
from research.stage14_open_signal.public_datasets import (
    ALLOWED_IQ_META_KEYS,
    FORBIDDEN_LEAK_KEYS,
    PUBLIC_RF_ASSETS,
    ModelVisibleCSISample,
    ModelVisibleIQPage,
    assert_allowlist_clean,
    assign_parent_group_split,
    decode_cf32_le_pages,
    decode_ci16_le_pages,
    decode_intel_multix_csi_csv,
    decode_sigmf_metadata,
    default_external_cache_dir,
    compute_page_coverage,
    slice_iq_into_pages,
    verify_zero_group_overlap,
)
from scripts.ci import verify_manifests_and_hygiene as ci_hyg


# ---------------------------------------------------------------------------
# Synthetic Report Builders (Pure Memory Fixtures for Gate Auditor Tests)
# ---------------------------------------------------------------------------

def _make_passing_stage14b_report() -> dict[str, Any]:
    return {
        "step5_telemetry": {
            "saved": True,
            "steps": 30,
            "peak_vram_gb": 11.4,
            "tokens_per_sec": 182.5,
        },
        "primary_families": {
            "amplitude_ordering": {
                "num_pairs": 500,
                "both_correct_acc": 0.78,
                "evidence_swap_acc": 0.51,
                "opposite_binary_pairs": True,
                "declared_pair_chance": 0.50,
            },
            "signed_frequency_offset": {
                "num_pairs": 500,
                "both_correct_acc": 0.74,
                "evidence_swap_acc": 0.49,
                "opposite_binary_pairs": True,
                "declared_pair_chance": 0.50,
            },
            "c5_relative_phase": {
                "num_pairs": 500,
                "both_correct_acc": 0.72,
                "evidence_swap_acc": 0.50,
                "opposite_binary_pairs": True,
                "declared_pair_chance": 0.50,
            },
        },
        "reversibility_audit": {
            "isometry_max_error": 2.5e-6,
            "bf16_nrmse_lt_2pct_frac": 0.995,
            "silence_max_abs": 0.0,
            "weak_30dbc_recovery": 0.975,
        },
    }


def _make_passing_arm(arm_name: str, *, ebq_lcb: float = 0.81, ebq_gain: float = 0.16) -> dict[str, Any]:
    fc_g0 = {"total": 200, "wrong_to_wrong": 18, "fixed": 2, "broken": 2, "right_to_right": 178, "retention_loss": 0.0}
    fc_g1 = {"total": 200, "wrong_to_wrong": 20, "fixed": 3, "broken": 4, "right_to_right": 173, "retention_loss": 0.005}
    return {
        "seeds": [15001, 15002, 15003],
        "signed_offset_lcb95": 0.84,
        "timing_lcb95": 0.83,
        "coherent_phase_lcb95": 0.82,
        "ebq_unseen_trees_lcb95": ebq_lcb,
        "ebq_gain_over_frozen": ebq_gain,
        "multisource_event_f1": 0.85,
        "unidentifiable_abstention": 0.93,
        "answerable_coverage": 0.86,
        "retention": {
            "g0_clean": {"ucb95_acc_loss": 0.006, "four_cell": fc_g0},
            "g1_irrelevant_iq": {"ucb95_acc_loss": 0.008, "four_cell": fc_g1},
        },
        "clean_bypass_max_abs_diff": 0.0,
        "clean_bypass_kl": 0.0,
    }


def _make_passing_stage15_report() -> dict[str, Any]:
    frozen_arm = _make_passing_arm("frozen", ebq_lcb=0.65, ebq_gain=0.0)
    token_arm = _make_passing_arm("token_only", ebq_lcb=0.72, ebq_gain=0.07)
    prefix_arm = _make_passing_arm("prefix_latched", ebq_lcb=0.81, ebq_gain=0.16)
    ungated_arm = _make_passing_arm("ungated", ebq_lcb=0.79, ebq_gain=0.14)
    ungated_arm["retention"]["g0_clean"]["ucb95_acc_loss"] = 0.015  # ungated drifts > 1pp on clean
    return {
        "selected_arm": "prefix_latched",
        "reported_failed_gates": [],
        "arms": {
            "frozen": frozen_arm,
            "token_only": token_arm,
            "prefix_latched": prefix_arm,
            "ungated": ungated_arm,
        },
    }


def _make_passing_stage16_report() -> dict[str, Any]:
    return {
        "lock_policy": {
            "checkpoint_frozen": True,
            "frontend_frozen": True,
            "prompt_policy_frozen": True,
            "decoding_policy_frozen": True,
        },
        "sources": {
            "wideft": {
                "is_case_study": False,
                "acquisition_groups": 24,
                "scored_cases": 140,
                "primary_lcb95": 0.76,
                "primary_acc": 0.82,
                "control_acc": 0.51,
                "natural_and_digital_scored_separately": True,
                "natural_scored": 140,
                "digital_intervention_scored": 60,
            },
            "camras_satnogs": {
                "is_case_study": False,
                "acquisition_groups": 22,
                "scored_cases": 120,
                "primary_lcb95": 0.73,
                "primary_acc": 0.79,
                "control_acc": 0.48,
                "natural_and_digital_scored_separately": True,
                "natural_scored": 120,
                "digital_intervention_scored": 48,
            },
            "madrid_adsb": {
                "is_case_study": True,
                "acquisition_groups": 1,
                "scored_cases": 40,
            },
        },
        "adjudication": {
            "num_judges": 2,
            "judge_a_id": "judge_alpha",
            "judge_b_id": "judge_beta",
            "mutually_isolated": True,
            "identities_masked": True,
            "reference_measurements_independent": True,
            "disagreements_resolved_before_unblinding": True,
            "unresolved_disagreements": 0,
            "supported_claims_lcb95": ga.wilson_ci(90, 100, alpha=0.05, one_sided=True)["lcb"],
            "unsupported_claims_ucb95": ga.wilson_ci(3, 100, alpha=0.05, one_sided=True)["ucb"],
            "supported_k": 90,
            "supported_n": 100,
            "unsupported_k": 3,
            "unsupported_n": 100,
        },
    }


# ===========================================================================
# TIER 1: Feature Contract Verification (>= 5 tests per feature x 7 groups)
# ===========================================================================

# --- F-FE (7 tests) ---

def test_t1_fe_01_full_mode_output_shape_bf16_dtype_and_isometry(frontend_320: ReversibleIQFrontend) -> None:
    rng = np.random.default_rng(14101)
    iq = (rng.normal(0.0, 0.25, (3, PAGE_SAMPLES)) + 1j * rng.normal(0.0, 0.25, (3, PAGE_SAMPLES))).astype(np.complex64)
    metas = [AcquisitionMetadata(sample_rate_hz=2e6, center_freq_hz=915e6) for _ in range(3)]
    with torch.no_grad():
        emb = frontend_320(iq, metas, out_dtype=torch.bfloat16)
    assert emb.shape == (3, TOTAL_PAGE_TOKENS, 320)
    assert emb.dtype == torch.bfloat16
    assert bool(torch.isfinite(emb.float()).all().item())
    assert frontend_320.max_isometry_error()["max"] < 1e-4


def test_t1_fe_02_ablation_modes_exact_slot_masking_and_reconstructability() -> None:
    rng = np.random.default_rng(14102)
    iq = (0.3 * np.exp(1j * 0.07 * np.arange(PAGE_SAMPLES)) + 0.05 * rng.normal(size=PAGE_SAMPLES)).astype(np.complex64)
    meta = AcquisitionMetadata(sample_rate_hz=1e6, center_freq_hz=2.45e9)

    modes = {
        m: ReversibleIQFrontend(hidden_size=320, beta_init=0.5, ablation_mode=m, seed=14001).eval()
        for m in ("full", "raw_only", "power_only", "meta_only")
    }
    with torch.no_grad():
        e_full = modes["full"](iq, meta)
        e_raw = modes["raw_only"](iq, meta)
        e_pow = modes["power_only"](iq, meta)
        e_meta = modes["meta_only"](iq, meta)

        # full MUST produce strictly nonzero spectral embeddings distinct from raw_only & power_only
        spec_full = e_full[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
        spec_raw = e_raw[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
        spec_pow = e_pow[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
        assert float(spec_full.abs().max().item()) > 0.0
        assert not torch.equal(spec_full, spec_raw)
        assert float((spec_full - spec_raw).norm().item()) > 1e-3
        assert not torch.equal(spec_full, spec_pow)
        assert float((spec_full - spec_pow).norm().item()) > 1e-3

        # raw_only zeros [64:88] (spec) while preserving raw & meta
        assert float(spec_raw.abs().max().item()) == 0.0
        assert torch.equal(e_raw[:, :NUM_RAW_TOKENS, :], e_full[:, :NUM_RAW_TOKENS, :])
        assert torch.equal(e_raw[:, -NUM_META_TOKENS:, :], e_full[:, -NUM_META_TOKENS:, :])

        # power_only zeros [:64] (raw) and keeps spec+meta active
        assert float(e_pow[:, :NUM_RAW_TOKENS, :].abs().max().item()) == 0.0
        assert float(spec_pow.abs().max().item()) > 0.0

        # meta_only zeros [:88] (raw+spec)
        assert float(e_meta[:, : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :].abs().max().item()) == 0.0
        assert torch.equal(e_meta[:, -NUM_META_TOKENS:, :], e_full[:, -NUM_META_TOKENS:, :])

        # Raw reconstruction succeeds in full & raw_only, outputs exact zero in power_only & meta_only
        rec_full = modes["full"].reconstruct_raw_from_embeddings(e_full).numpy()[0]
        rec_raw = modes["raw_only"].reconstruct_raw_from_embeddings(e_raw).numpy()[0]
        rec_pow = modes["power_only"].reconstruct_raw_from_embeddings(e_pow).numpy()[0]
        assert float(np.linalg.norm(rec_full - iq) / np.linalg.norm(iq)) < 0.02
        assert float(np.linalg.norm(rec_raw - iq) / np.linalg.norm(iq)) < 0.02
        assert float(np.max(np.abs(rec_pow))) == 0.0


def test_t1_fe_03_c1_paired_scalar_and_bit_unit_norm_and_inversion() -> None:
    x = torch.linspace(-5.0, 12.5, 41, dtype=torch.float32)
    psi = encode_c1_paired_scalar(x, -5.0, 12.5, 16)
    assert psi.shape == (41, 32)
    assert float((psi.norm(dim=-1) - 1.0).abs().max().item()) < 1e-6
    assert float((decode_c1_paired_scalar(psi, -5.0, 12.5, 16) - x).abs().max().item()) < 1e-5

    bits = torch.tensor([0.0, 0.5, 1.0], dtype=torch.float32)
    bpsi = encode_c1_bit(bits)
    assert float((bpsi.norm(dim=-1) - 1.0).abs().max().item()) < 1e-6
    assert float((decode_c1_bit(bpsi) - bits).abs().max().item()) < 1e-6


def test_t1_fe_04_c5_lag_coherence_global_phase_invariance_and_chirality(frontend_320: ReversibleIQFrontend) -> None:
    t = np.arange(PAGE_SAMPLES, dtype=np.float64)
    x_pos = (0.4 * np.exp(1j * (2.0 * math.pi * 0.11 * t + 0.3))).astype(np.complex64)
    x_rot = (x_pos * np.exp(1j * 1.9)).astype(np.complex64)
    x_neg = (0.4 * np.exp(1j * (-2.0 * math.pi * 0.11 * t + 0.3))).astype(np.complex64)
    meta = AcquisitionMetadata(sample_rate_hz=1e6, center_freq_hz=1e9)
    with torch.no_grad():
        _, spec_pos, _ = frontend_320.encode_features(x_pos, meta)
        _, spec_rot, _ = frontend_320.encode_features(x_rot, meta)
        _, spec_neg, _ = frontend_320.encode_features(x_neg, meta)
    assert float((spec_pos - spec_rot).abs().max().item()) < 5e-4
    assert float((spec_pos - spec_neg).abs().max().item()) > 0.1


def test_t1_fe_05_typed_csi_encoder_axis_separation_and_isometry() -> None:
    csi_enc = TypedCSIEncoder(hidden_size=320, max_time_tokens=8, beta_init=0.5, seed=14501).eval()
    rng = np.random.default_rng(14105)
    # Deliberately give antenna 0 amplitude 100x antenna 1 to verify independent per-antenna scaling
    csi = np.zeros((12, 2, 52), dtype=np.complex64)
    csi[:, 0, :] = 10.0 * (rng.normal(size=(12, 52)) + 1j * rng.normal(size=(12, 52)))
    csi[:, 1, :] = 0.1 * (rng.normal(size=(12, 52)) + 1j * rng.normal(size=(12, 52)))
    meta = CSIMetadata(num_antennas=2, num_subcarriers=52, num_packets=12, bandwidth_hz=20e6, phase_reference_calibrated=True)
    with torch.no_grad():
        emb = csi_enc.encode_csi_tensor(csi, meta, out_dtype=torch.bfloat16)
    assert emb.shape == (1, 8 * 2, 320)
    assert emb.dtype == torch.bfloat16
    assert bool(torch.isfinite(emb.float()).all().item())
    assert csi_enc.csi_proj.isometry_error() < 1e-4


def test_t1_fe_06_metadata_coarse_fine_freq_encoding_preserves_hz_offset(frontend_320: ReversibleIQFrontend) -> None:
    iq = np.ones((2, PAGE_SAMPLES), dtype=np.complex64) * 0.1
    m0 = AcquisitionMetadata(sample_rate_hz=48_000.0, center_freq_hz=2_450_000_000.0)
    m1 = AcquisitionMetadata(sample_rate_hz=48_000.0, center_freq_hz=2_450_000_250.0)
    with torch.no_grad():
        _, _, mf = frontend_320.encode_features(iq, [m0, m1])
    diff = float((mf[0] - mf[1]).abs().max().item())
    assert diff > 1e-3


def test_t1_fe_07_q6_exact_bf16_torch_equal_c5_collision_gate() -> None:
    """Astra Q6: exact power_only C5 collisions satisfy torch.equal on final BF16 embeddings."""
    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.5, ablation_mode="power_only", seed=14001).eval()
    fe_full = ReversibleIQFrontend(hidden_size=320, beta_init=0.5, ablation_mode="full", seed=14001).eval()
    meta = AcquisitionMetadata(sample_rate_hz=1_000_000.0, center_freq_hz=2_450_000_000.0, valid_samples=PAGE_SAMPLES)

    t = np.arange(PAGE_SAMPLES, dtype=np.float64)
    carrier = np.exp(1j * 2.0 * math.pi * 0.125 * t)
    p1 = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    p2 = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    p1[1024:2048] = (0.4 * carrier[1024:2048]).astype(np.complex64)
    p2[5120:6144] = (0.4 * carrier[5120:6144]).astype(np.complex64)

    for factor_plus, factor_minus in ((1.0, -1.0), (1j, -1j)):
        x_p = (p1 + factor_plus * p2).astype(np.complex64)
        x_m = (p1 + factor_minus * p2).astype(np.complex64)
        with torch.no_grad():
            ep_pow = fe_pow(x_p, meta, out_dtype=torch.bfloat16)
            em_pow = fe_pow(x_m, meta, out_dtype=torch.bfloat16)
            ep_full = fe_full(x_p, meta, out_dtype=torch.bfloat16)
            em_full = fe_full(x_m, meta, out_dtype=torch.bfloat16)
        assert torch.equal(ep_pow, em_pow)
        assert not torch.equal(ep_full, em_full)
        assert float((ep_full.float() - em_full.float()).norm().item()) > 0.5


# --- F-DATA (6 tests) ---

def test_t1_data_01_allowlist_accepts_only_14_iq_meta_keys() -> None:
    meta = AcquisitionMetadata(
        sample_rate_hz=8e6,
        center_freq_hz=1.09e9,
        valid_samples=8192,
        is_calibrated=True,
        cal_scale_dbm_offset=-30.0,
        adc_fullscale=1.0,
        iq_convention="int16",
    )
    d = meta.to_allowlist_dict()
    assert set(d.keys()) == ALLOWED_IQ_META_KEYS
    assert len(ALLOWED_IQ_META_KEYS) == 14
    assert_allowlist_clean(d)


def test_t1_data_02_forbidden_leak_keys_exhaustively_blocked() -> None:
    base = AcquisitionMetadata().to_allowlist_dict()
    assert len(FORBIDDEN_LEAK_KEYS) >= 35
    for k in sorted(FORBIDDEN_LEAK_KEYS):
        bad = dict(base)
        bad[k] = "leak_value"
        with pytest.raises(ValueError):
            assert_allowlist_clean(bad)


def test_t1_data_03_parent_group_split_deterministic_and_zero_overlap() -> None:
    records: list[dict[str, str]] = []
    for g in range(100):
        gid = f"capture_session_{g:04d}"
        s1 = assign_parent_group_split("CAMRAS", gid)
        s2 = assign_parent_group_split("CAMRAS", gid)
        assert s1 == s2 and s1 in {"train", "dev", "test"}
        for crop_idx in range(3):
            records.append({"source_family": "CAMRAS", "parent_group_id": gid, "crop": str(crop_idx), "split": s1})
    audit = verify_zero_group_overlap(records)
    assert audit["zero_overlap_passed"] is True
    assert sum(audit["split_group_counts"].values()) == 100


def test_t1_data_04_public_asset_registry_and_external_cache_policy(repo_root: Path) -> None:
    assert len(PUBLIC_RF_ASSETS) >= 7
    pinned_byte_assets = 0
    for aid, asset in PUBLIC_RF_ASSETS.items():
        assert asset.asset_id == aid
        assert asset.license_id
        assert asset.expected_bytes >= 0
        if asset.expected_bytes > 0:
            pinned_byte_assets += 1
        assert asset.parent_group_policy
    assert pinned_byte_assets >= 7
    cdir = default_external_cache_dir(repo_root)
    assert cdir.is_dir()
    with pytest.raises(ValueError):
        cdir.relative_to(repo_root.resolve())


def test_t1_data_05_sigmf_and_multix_decoders_strip_sensitive_fields(tmp_path: Path) -> None:
    sigmf_f = tmp_path / "blind.sigmf-meta"
    sigmf_f.write_text(
        '{"global": {"core:datatype": "ci16_le", "core:sample_rate": 4000000.0, "core:author": "x", "core:description": "y"}, '
        '"captures": [{"core:frequency": 433920000.0, "core:datetime": "2026-02-01T12:00:00Z"}], '
        '"annotations": [{"core:label": "LORA_SF7"}]}',
        encoding="utf-8",
    )
    meta = decode_sigmf_metadata(sigmf_f)
    assert meta["sample_rate_hz"] == 4_000_000.0
    assert meta["center_freq_hz"] == 433_920_000.0
    assert "annotations" not in meta and "core:author" not in meta and "core:description" not in meta

    csi_csv = tmp_path / "Walk_hidden_label.csv"
    csi_csv.write_text(
        "timestamp,signalToNoise,real-0,imag-0,real-1,imag-1\n100.1,30,0.5,0.25,-0.5,0.75\n",
        encoding="utf-8",
    )
    sample = decode_intel_multix_csi_csv(csi_csv, max_packets=5)
    assert isinstance(sample, ModelVisibleCSISample)
    assert sample.csi.shape == (1, 1, 2)


def test_t1_data_06_q5_multipage_8192_1024_7168_earliest_ownership_and_page_caps(
    frontend_320: ReversibleIQFrontend,
) -> None:
    """Astra Q5: 8192/1024/7168 layout, earliest-page ownership, P<=16/32 token caps, and [B, 92P, D]."""
    hop = PAGE_SAMPLES - 1024
    assert hop == 7168
    assert 16 * TOTAL_PAGE_TOKENS == 1472 <= 2048
    assert 32 * TOTAL_PAGE_TOKENS == 2944 <= 4096

    # Emit another page ONLY when it adds >= 1 new valid sample
    assert len(slice_iq_into_pages(np.ones(PAGE_SAMPLES, dtype=np.complex64), sample_rate_hz=8e6, center_freq_hz=1e9, overlap_samples=1024)) == 1
    p2 = slice_iq_into_pages(np.ones(PAGE_SAMPLES + 1, dtype=np.complex64), sample_rate_hz=8e6, center_freq_hz=1e9, overlap_samples=1024)
    assert len(p2) == 2 and p2[1].metadata.start_sample_offset == 7168 and p2[1].metadata.valid_samples == 1025

    # 16-page cap covers 115,712 unique samples
    n_16 = PAGE_SAMPLES + 15 * hop
    assert n_16 == 115_712
    rng = np.random.default_rng(14106)
    stream = (rng.normal(0.0, 0.2, n_16) + 1j * rng.normal(0.0, 0.2, n_16)).astype(np.complex64)
    pages16 = slice_iq_into_pages(stream, sample_rate_hz=8e6, center_freq_hz=1.09e9, overlap_samples=1024)
    assert len(pages16) == 16
    assert pages16[-1].metadata.is_last_page is True and pages16[0].metadata.total_pages == 16

    cov = compute_page_coverage(pages16)
    assert cov["unique_valid_samples"] == n_16
    ivs = cov["earliest_page_intervals"]
    assert ivs[0]["owned_start"] == 0 and ivs[0]["owned_end"] == PAGE_SAMPLES
    for k in range(1, len(ivs)):
        assert ivs[k]["owned_start"] == ivs[k - 1]["owned_end"]
        assert ivs[k]["owned_end"] - ivs[k]["owned_start"] == hop

    # Prefix truncation preserves parent total_pages and sets is_last_page=False
    trunc = slice_iq_into_pages(
        stream[: PAGE_SAMPLES + hop],
        sample_rate_hz=8e6,
        center_freq_hz=1.09e9,
        overlap_samples=1024,
        parent_total_samples=n_16,
    )
    assert len(trunc) == 2
    assert trunc[-1].metadata.total_pages == 16
    assert trunc[-1].metadata.is_last_page is False

    # Contiguous [B, 92P, D] concatenation & per-page BF16 inverse NRMSE < 2%
    with torch.no_grad():
        embs = [frontend_320(p.iq, p.metadata, out_dtype=torch.bfloat16) for p in trunc]
        concat = torch.cat(embs, dim=1)
        assert concat.shape == (1, 2 * TOTAL_PAGE_TOKENS, 320)
        for p_idx, p in enumerate(trunc):
            sl = concat[:, p_idx * TOTAL_PAGE_TOKENS : (p_idx + 1) * TOTAL_PAGE_TOKENS, :]
            rec = frontend_320.reconstruct_raw_from_embeddings(sl).numpy()[0]
            assert float(np.linalg.norm(rec - p.iq) / np.linalg.norm(p.iq)) < 0.02


# --- F-GATE (6 tests) ---

def test_t1_gate_01_four_arm_mask_semantics() -> None:
    sig = torch.zeros((2, 8), dtype=torch.bool)
    sig[1, 2:5] = True

    st_f, lat_f = build_causal_gate_mask("frozen", batch_size=2, seq_len=8, signal_token_mask=sig)
    assert st_f.clean_bypass is True and st_f.gate_mask is None
    assert lat_f.tolist() == [False, True]

    st_t, _ = build_causal_gate_mask("token_only", batch_size=2, seq_len=8, signal_token_mask=sig)
    assert st_t.clean_bypass is False and torch.equal(st_t.gate_mask, sig)

    st_p, lat_p = build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=8, signal_token_mask=sig)
    assert st_p.clean_bypass is False and lat_p.tolist() == [False, True]
    assert st_p.gate_mask[0].tolist() == [False] * 8
    assert st_p.gate_mask[1].tolist() == [False, False, True, True, True, True, True, True]

    st_u, _ = build_causal_gate_mask("ungated", batch_size=2, seq_len=8, signal_token_mask=sig)
    assert st_u.clean_bypass is False and st_u.gate_mask is None


def test_t1_gate_02_clean_bypass_bit_exact_native_logits(
    tiny_hybrid_pair_320: tuple[TinyHybridQwen35, TinyHybridQwen35],
) -> None:
    base, ada = tiny_hybrid_pair_320
    ids = torch.randint(0, 512, (2, 16))
    with torch.no_grad():
        ref = base(input_ids=ids, use_cache=False)["logits"]
        for mode in ("frozen", "token_only", "prefix_latched"):
            st, lat = build_causal_gate_mask(mode, batch_size=2, seq_len=16, signal_token_mask=None)
            assert st.clean_bypass is True and not bool(lat.any().item())
            with modality_gate_context(st):
                out = ada(input_ids=ids, use_cache=False)["logits"]
            assert float((ref - out).abs().max().item()) == 0.0
            assert torch.equal(ref, out)


def test_t1_gate_03_qwen35_module_injection_audit_targets_and_exclusions(
    tiny_hybrid_pair_320: tuple[TinyHybridQwen35, TinyHybridQwen35],
) -> None:
    _, ada = tiny_hybrid_pair_320
    audit = audit_injected_modules(ada)
    assert audit["audit_passed"] is True
    assert audit["forbidden_wrapped_hits"] == []
    assert audit["non_lora_trainable_params"] == []
    assert audit["role_module_counts"] == {"full_attn": 4, "deltanet": 9, "mlp": 12, "other": 0}
    assert len(lora_parameters(ada)) == 2 * 25
    for name, mod in ada.named_modules():
        if isinstance(mod, PrefixLatchedLoRALinear):
            assert not any(tok in name.lower() for tok in FORBIDDEN_SUBTREE_TOKENS)
            assert not any(name.endswith("." + exc) for exc in DELTANET_EXCLUDED)
            leaf = name.split(".")[-1]
            assert leaf in (FULL_ATTN_TARGETS | DELTANET_TARGETS | MLP_TARGETS)


def test_t1_gate_04_prefix_latched_causal_isolation_pre_and_post_signal(
    tiny_hybrid_pair_320: tuple[TinyHybridQwen35, TinyHybridQwen35],
) -> None:
    base, ada = tiny_hybrid_pair_320
    ids = torch.randint(0, 512, (2, 12))
    sig = torch.zeros((2, 12), dtype=torch.bool)
    sig[1, 4:7] = True
    with torch.no_grad():
        ref = base(input_ids=ids, use_cache=False)["logits"]
        st, _ = build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=12, signal_token_mask=sig)
        with modality_gate_context(st):
            out = ada(input_ids=ids, use_cache=False)["logits"]
        assert torch.equal(out[0], ref[0])
        assert torch.equal(out[1, :4], ref[1, :4])
        assert float((out[1, 4:] - ref[1, 4:]).abs().max().item()) > 0.01


def test_t1_gate_05_token_only_vs_prefix_latched_post_signal_divergence(
    tiny_hybrid_pair_320: tuple[TinyHybridQwen35, TinyHybridQwen35],
) -> None:
    _, ada = tiny_hybrid_pair_320
    ids = torch.randint(0, 512, (1, 12))
    sig = torch.zeros((1, 12), dtype=torch.bool)
    sig[0, 3:6] = True
    with torch.no_grad():
        st_tok, _ = build_causal_gate_mask("token_only", batch_size=1, seq_len=12, signal_token_mask=sig)
        st_lat, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=12, signal_token_mask=sig)
        with modality_gate_context(st_tok):
            out_tok = ada(input_ids=ids, use_cache=False)["logits"]
        with modality_gate_context(st_lat):
            out_lat = ada(input_ids=ids, use_cache=False)["logits"]
        assert torch.equal(out_tok[:, :6], out_lat[:, :6])
        assert float((out_tok[:, 6:] - out_lat[:, 6:]).abs().max().item()) > 1e-3


def test_t1_gate_06_session_cache_identity_key_and_invalidation() -> None:
    sess = ConversationSignalSession(model_revision="revA", adapter_revision="adA", gate_mode="prefix_latched")
    h1 = CacheIdentityKey.hash_attachment_tensor(torch.ones((1, 4), dtype=torch.float32))
    h2 = CacheIdentityKey.hash_attachment_tensor(torch.zeros((1, 4), dtype=torch.float32))
    k1 = sess.append_attachment(h1)
    sess.past_key_values = ["dummy_cache"]
    k2 = sess.replace_attachment(0, h2)
    assert k1 != k2 and sess.past_key_values is None and sess.cache_invalidations == 1
    k3 = sess.set_gate_mode("token_only")
    assert k3 != k2 and sess.cache_invalidations == 2


# --- F-HYG (5 tests) ---

def test_t1_hyg_01_stage14_filtered_check_hygiene_zero_hits(repo_root: Path, stage14_dir: Path) -> None:
    files = ga.collect_stage14_scan_files(stage14_dir)
    assert len(files) >= 10
    res = contracts.check_hygiene(files, repo_root=repo_root)
    assert res["hygiene_hits"] == 0, f"Hygiene hits found: {res['hits']}"


def test_t1_hyg_02_ci_scan_file_hygiene_and_markdown_links_valid(repo_root: Path, stage14_dir: Path) -> None:
    files = ga.collect_stage14_scan_files(stage14_dir)
    for fpath in files:
        rel = fpath.relative_to(repo_root).as_posix()
        ci_hyg.scan_file_hygiene(repo_root, rel)


def test_t1_hyg_03_immutable_directories_and_ci_workflows_oid_lock(repo_root: Path) -> None:
    frozen9a = contracts.verify_stage9a_frozen(repo_root)
    assert frozen9a["ok"] is True
    audit = ga.audit_repo_hygiene_and_immutability(repo_root)
    assert audit["all_oids_ok"] is True, f"OID mismatch: {audit['immutable_oids']}"


def test_t1_hyg_04_legacy_manifests_intact(repo_root: Path) -> None:
    ci_hyg.verify_stage9a_with_windows_collation(repo_root)
    ci_hyg.verify_stage8_manifest(repo_root, "research/stage8_math_optimal/MANIFEST.sha256")
    ci_hyg.verify_stage8_manifest(repo_root, "research/stage8_experiments/MANIFEST.sha256")
    ci_hyg.verify_sha256sums_manifest(repo_root, repo_root / "research" / "stage9b_4b_dissection" / "SHA256SUMS")
    ci_hyg.verify_sha256sums_manifest(repo_root, repo_root / "research" / "stage9b_sdr_soft_routing" / "SHA256SUMS")


def test_t1_hyg_05_stage11_pilot_untracked_and_unmodified(repo_root: Path) -> None:
    rc_ls, out_ls = ga._git_stdout(repo_root, ["ls-files", "research/stage11_pilot"])
    rc_st, out_ca = ga._git_stdout(repo_root, ["diff", "--cached", "--name-only", "--", "research/stage11_pilot"])
    assert rc_ls == 0 and out_ls == ""
    assert rc_st == 0 and out_ca == ""
    snap = ga.snapshot_dir_sha256(repo_root / "research" / "stage11_pilot")
    assert len(snap) > 0


# --- F-14B (6 tests) ---

def test_t1_14b_01_passing_report_passes_all_gates() -> None:
    res = ga.evaluate_stage14b_gates(_make_passing_stage14b_report())
    assert res["passed"] is True
    assert res["stage14b_status"] == "PASSED"
    assert res["failed_gates"] == []


def test_t1_14b_02_step5_telemetry_missing_or_incomplete_fails() -> None:
    rep = _make_passing_stage14b_report()
    rep["step5_telemetry"]["steps"] = 20
    res = ga.evaluate_stage14b_gates(rep)
    assert res["passed"] is False
    assert "step5_telemetry" in res["failed_gates"]


def test_t1_14b_03_primary_family_accuracy_and_swap_lead_enforced() -> None:
    rep = _make_passing_stage14b_report()
    rep["primary_families"]["c5_relative_phase"]["both_correct_acc"] = 0.68
    res = ga.evaluate_stage14b_gates(rep)
    assert res["passed"] is False
    assert "family_c5_relative_phase" in res["failed_gates"]


def test_t1_14b_04_post_train_reversibility_bf16_nrmse_and_30dbc_enforced() -> None:
    rep = _make_passing_stage14b_report()
    rep["reversibility_audit"]["weak_30dbc_recovery"] = 0.92
    res = ga.evaluate_stage14b_gates(rep)
    assert res["passed"] is False
    assert "reversibility_weak_30dbc" in res["failed_gates"]


def test_t1_14b_05_preregistered_fallback_eligible_only_when_geometry_passes() -> None:
    rep = _make_passing_stage14b_report()
    rep["primary_families"]["signed_frequency_offset"]["both_correct_acc"] = 0.58
    res = ga.evaluate_stage14b_gates(rep)
    assert res["passed"] is False
    assert res["stage14b_status"] == "FAILED_FALLBACK_ELIGIBLE"
    assert res["fallback_stage15_adapter_pilot_allowed"] is True


def test_t1_14b_06_q6_structured_json_v1_schema_and_7_abstention_reasons() -> None:
    """Astra Q6: strict one-decode JSON v1 schema and 7 frozen abstention reasons."""
    assert len(ga.FROZEN_ABSTENTION_REASONS) == 7
    assert set(ga.FROZEN_ABSTENTION_REASONS) == {
        "missing_coordinate",
        "uncalibrated_gain",
        "unreferenced_phase",
        "confounded_offset",
        "nonunique_channel",
        "coincident_sources",
        "below_resolution",
    }
    raw_ok = (
        '{"v": 1, "items": ['
        '{"slot": "freq", "kind": "scalar", "value": -12500.0, "unit": "Hz"},'
        '{"slot": "order", "kind": "choice", "value": "A_gt_B"},'
        '{"slot": "num_tx", "kind": "count", "value": 2},'
        '{"slot": "mix", "kind": "events", "value": [{"id": "e1", "on_sample": 100, "off_sample": 900, "offset_hz": 500.0}]},'
        '{"slot": "gain", "kind": "abstain", "reason": "uncalibrated_gain"}'
        '], "evidence": [[0, 4096], {"start_sample": 4096, "end_sample": 8192}], "explanation": "ok"}'
    )
    parsed = ga.validate_structured_json_v1(raw_ok, ["freq", "order", "num_tx", "mix", "gain"])
    assert parsed["v"] == 1 and len(parsed["items"]) == 5

    for reason in ga.FROZEN_ABSTENTION_REASONS:
        r_txt = f'{{"v":1,"items":[{{"slot":"s","kind":"abstain","reason":"{reason}"}}],"evidence":[]}}'
        assert ga.validate_structured_json_v1(r_txt, ["s"])["items"][0]["reason"] == reason

    bad_payloads = [
        '{"v":1,"v":1,"items":[],"evidence":[]}',  # duplicate key
        '{"v":1,"items":[],"evidence":[],"extra":1}',  # unknown top key
        '{"v":1,"items":[{"slot":"s","kind":"scalar","value":NaN,"unit":"Hz"}],"evidence":[]}',  # nonfinite
        '{"v":1,"items":[{"slot":"s","kind":"abstain","reason":"invented_reason"}],"evidence":[]}',  # unfrozen reason
        '{"v":1,"items":[{"slot":"s","kind":"count","value":1}],"evidence":[[500, 500]]}',  # invalid half-open
        '{"v":1,"items":[{"slot":"s","kind":"count","value":1}],"evidence":[]} trailing text',  # trailing output
        '{"v":1,"items":[{"slot":"wrong","kind":"count","value":1}],"evidence":[]}',  # slot mismatch
    ]
    for bad in bad_payloads:
        with pytest.raises(ValueError):
            ga.validate_structured_json_v1(bad, ["s"])


# --- F-15 (8 tests) ---

def test_t1_15_01_wilson_ci_exact_one_and_two_sided_bounds() -> None:
    w1 = ga.wilson_ci(85, 100, alpha=0.05, one_sided=True)
    w2 = ga.wilson_ci(85, 100, alpha=0.05, one_sided=False)
    assert 0.78 < w1["lcb"] < 0.80
    assert w2["lcb"] < w1["lcb"] < w1["p"] < w1["ucb"] < w2["ucb"]


def test_t1_15_02_grouped_paired_bootstrap_cluster_and_multiplicity() -> None:
    rng = np.random.default_rng(14152)
    groups = np.repeat(np.arange(30), 5)
    b = rng.binomial(1, 0.55, size=150)
    a = np.maximum(b, rng.binomial(1, 0.80, size=150))
    res1 = ga.grouped_paired_bootstrap(a, b, groups, n_boot=1000, seed=14152, num_endpoints=1)
    res3 = ga.grouped_paired_bootstrap(a, b, groups, n_boot=1000, seed=14152, num_endpoints=3)
    assert res1["n_groups"] == 30 and res1["n_items"] == 150
    assert res3["sim_a_lcb"] <= res1["a_lcb95"] + 1e-12
    assert res1["diff_lcb95"] > 0.0


def test_t1_15_03_paired_four_cell_exact_accounting() -> None:
    b = [0, 0, 1, 1, 1, 0, 1, 0]
    c = [0, 1, 0, 1, 1, 1, 1, 0]
    fc = ga.paired_four_cell(b, c)
    assert fc["wrong_to_wrong"] == 2
    assert fc["fixed"] == 2
    assert fc["broken"] == 1
    assert fc["right_to_right"] == 3
    assert fc["total"] == 8
    assert abs(fc["net_gain"] - (1.0 / 8.0)) < 1e-12
    assert abs(fc["retention_loss"] - (-1.0 / 8.0)) < 1e-12


def test_t1_15_04_stage15_passing_4arm_3seed_selects_empirical_winner() -> None:
    res = ga.evaluate_stage15_gates(_make_passing_stage15_report())
    assert res["passed"] is True
    assert res["winning_arm"] == "prefix_latched"
    assert res["failed_gates"] == []


def test_t1_15_05_stage15_ebq_gain_and_multisource_f1_enforced() -> None:
    rep = _make_passing_stage15_report()
    rep["arms"]["prefix_latched"]["ebq_gain_over_frozen"] = 0.08
    rep["arms"]["prefix_latched"]["multisource_event_f1"] = 0.78
    res = ga.evaluate_stage15_gates(rep)
    assert res["passed"] is False
    assert "ebq_gain_over_frozen" in res["arm_results"]["prefix_latched"]["failed_gates"]
    assert "multisource_event_f1" in res["arm_results"]["prefix_latched"]["failed_gates"]


def test_t1_15_06_stage15_active_path_g0_g1_retention_and_4cell_enforced() -> None:
    rep = _make_passing_stage15_report()
    rep["arms"]["prefix_latched"]["retention"]["g1_irrelevant_iq"]["ucb95_acc_loss"] = 0.014
    res = ga.evaluate_stage15_gates(rep)
    assert res["passed"] is False
    assert "retention_g1_irrelevant_iq_ucb95" in res["arm_results"]["prefix_latched"]["failed_gates"]


def test_t1_15_07_q4_tango_noninferiority_concordant_guard_and_confirmatory_retention() -> None:
    """Astra Q4: 4-endpoint alpha=0.0125, Tango paired score UCB, and exact break floors 299/368/437."""
    # Exact concordant break-probability guard 1 - alpha^(1/N) floors: 299 / 368 / 437
    assert ga.exact_concordant_break_ucb(298, alpha=0.05) > 0.01
    assert ga.exact_concordant_break_ucb(299, alpha=0.05) <= 0.01
    assert ga.exact_concordant_break_ucb(367, alpha=0.025) > 0.01
    assert ga.exact_concordant_break_ucb(368, alpha=0.025) <= 0.01
    assert ga.exact_concordant_break_ucb(436, alpha=0.0125) > 0.01
    assert ga.exact_concordant_break_ucb(437, alpha=0.0125) <= 0.01

    # Tango UCB on N=5000 all-concordant and balanced 5% discordance passes <= 0.01 at alpha=0.0125
    assert ga.tango_paired_noninferiority_ucb(500, 0, 0, 4500, alpha=0.0125) <= 0.002
    assert ga.tango_paired_noninferiority_ucb(400, 125, 125, 4350, alpha=0.0125) <= 0.01
    # Net +1.2 pp loss fails <= 0.01
    assert ga.tango_paired_noninferiority_ucb(400, 100, 160, 4340, alpha=0.0125) > 0.01

    rep = _make_passing_stage15_report()
    rep["confirmatory"] = True
    fc_5k = {"total": 5000, "wrong_to_wrong": 400, "fixed": 125, "broken": 125, "right_to_right": 4350, "retention_loss": 0.0}
    t_ucb = ga.tango_paired_noninferiority_ucb(400, 125, 125, 4350, alpha=0.0125)
    for ctx_k in ("g0_clean", "g1_irrelevant_iq"):
        rep["arms"]["prefix_latched"]["retention"][ctx_k] = {"ucb95_acc_loss": t_ucb, "four_cell": dict(fc_5k)}
    assert ga.evaluate_stage15_gates(rep)["passed"] is True

    # Under-sized N=200 confirmatory retention is rejected
    rep_small = _make_passing_stage15_report()
    rep_small["confirmatory"] = True
    assert ga.evaluate_stage15_gates(rep_small)["passed"] is False


def test_t1_15_08_q6_mixture_hungarian_matching_and_micro_f1() -> None:
    """Astra Q6: 1-to-1 Hungarian mixture event matching (IoU >= 0.50, |df| <= f_tol) & micro-F1."""
    ref = [
        {"id": "r1", "on_sample": 1000, "off_sample": 2000, "offset_hz": 12000.0},
        {"id": "r2", "on_sample": 3000, "off_sample": 4000, "offset_hz": -8000.0},
    ]
    pred = [
        {"id": "p1", "on_sample": 1100, "off_sample": 2100, "offset_hz": 12150.0},  # IoU = 900/1100 > 0.50
        {"id": "p2", "on_sample": 3000, "off_sample": 4000, "offset_hz": -7850.0},  # IoU = 1.0
        {"id": "p_bad_iou", "on_sample": 1000, "off_sample": 1400, "offset_hz": 12000.0},  # IoU=0.40 < 0.50
    ]
    res = ga.match_mixture_events_hungarian(pred, ref, f_tol_hz=500.0)
    assert res["tp"] == 2 and res["fp"] == 1 and res["fn"] == 0
    assert abs(res["f1"] - 0.80) < 1e-12

    # Excess frequency error > f_tol_hz disqualifies match
    pred_bad_f = [
        {"id": "p1", "on_sample": 1000, "off_sample": 2000, "offset_hz": 12600.0},
    ]
    res_bad = ga.match_mixture_events_hungarian(pred_bad_f, ref[:1], f_tol_hz=500.0)
    assert res_bad["tp"] == 0 and res_bad["fp"] == 1 and res_bad["fn"] == 1 and res_bad["f1"] == 0.0


# --- F-16 (6 tests) ---

def test_t1_16_01_passing_two_sources_plus_case_study_and_dual_blind() -> None:
    res = ga.evaluate_stage16_gates(_make_passing_stage16_report())
    assert res["passed"] is True
    assert set(res["qualifying_sources"]) == {"wideft", "camras_satnogs"}


def test_t1_16_02_case_study_alone_cannot_satisfy_two_source_minimum() -> None:
    rep = _make_passing_stage16_report()
    del rep["sources"]["camras_satnogs"]
    res = ga.evaluate_stage16_gates(rep)
    assert res["passed"] is False
    assert "qualifying_sources=1<2" in res["failed_gates"]


def test_t1_16_03_natural_vs_digital_separate_scoring_required() -> None:
    rep = _make_passing_stage16_report()
    rep["sources"]["wideft"]["natural_and_digital_scored_separately"] = False
    res = ga.evaluate_stage16_gates(rep)
    assert res["passed"] is False
    assert "natural_vs_digital_not_separated" in res["source_results"]["wideft"]["reasons"]


def test_t1_16_04_dual_blind_2judge_isolation_and_pre_unblinding_resolution() -> None:
    rep = _make_passing_stage16_report()
    rep["adjudication"]["disagreements_resolved_before_unblinding"] = False
    res = ga.evaluate_stage16_gates(rep)
    assert res["passed"] is False
    assert "disagreements_not_resolved_pre_unblinding" in res["adjudication_reasons"]


def test_t1_16_05_dual_blind_supported_lcb80_and_unsupported_ucb10_enforced() -> None:
    rep = _make_passing_stage16_report()
    rep["adjudication"]["unsupported_claims_ucb95"] = 0.12
    rep["adjudication"]["unsupported_k"] = 8
    res = ga.evaluate_stage16_gates(rep)
    assert res["passed"] is False
    assert "dual_blind_adjudication" in res["failed_gates"]


def test_t1_16_06_q2_zero_adverse_binomial_ucb_and_dual_blind_ledger_contract() -> None:
    """Astra Q2: exact all-zero adverse binomial UCB (20->13.9%, 29<=10%, 42<=10%@0.0125) & ledger."""
    assert abs(ga.exact_zero_adverse_binomial_ucb(20, alpha=0.05) - (1.0 - 0.05 ** (1.0 / 20.0))) < 1e-12
    assert ga.exact_zero_adverse_binomial_ucb(20, alpha=0.05) > 0.10
    assert ga.exact_zero_adverse_binomial_ucb(29, alpha=0.05) <= 0.10
    assert ga.exact_zero_adverse_binomial_ucb(29, alpha=0.0125) > 0.10
    assert ga.exact_zero_adverse_binomial_ucb(42, alpha=0.0125) <= 0.10

    # 0 adverse groups across 20 groups fails <= 10% guard; 29 marginal / 42 at alpha=0.0125 pass
    rep_20 = _make_passing_stage16_report()
    rep_20["sources"]["wideft"]["acquisition_groups"] = 20
    rep_20["sources"]["camras_satnogs"]["acquisition_groups"] = 20
    rep_20["adjudication"]["adverse_groups"] = 0
    rep_20["adjudication"]["unsupported_k"] = 0
    rep_20["adjudication"]["unsupported_claims_ucb95"] = 0.05
    res_20 = ga.evaluate_stage16_gates(rep_20)
    assert res_20["passed"] is False
    assert any("zero_adverse_binomial_ucb" in r for r in res_20["adjudication_reasons"])

    rep_29 = copy.deepcopy(rep_20)
    rep_29["sources"]["wideft"]["acquisition_groups"] = 29
    rep_29["sources"]["camras_satnogs"]["acquisition_groups"] = 29
    assert ga.evaluate_stage16_gates(rep_29)["passed"] is True

    rep_42 = copy.deepcopy(rep_20)
    rep_42["sources"]["wideft"]["acquisition_groups"] = 42
    rep_42["sources"]["camras_satnogs"]["acquisition_groups"] = 42
    rep_42["adjudication"]["alpha_adj"] = 0.0125
    assert ga.evaluate_stage16_gates(rep_42)["passed"] is True

    # Pinned dual-blind ledger validation
    ledger = {
        "num_judges": 2,
        "judge_a_id": ga.STAGE16_PINNED_JUDGE_A,
        "judge_b_id": ga.STAGE16_PINNED_JUDGE_B,
        "mutually_isolated": True,
        "identities_masked": True,
        "reference_measurements_independent": True,
        "disagreements_resolved_before_unblinding": True,
        "unresolved_disagreements": 0,
        "calibration_cases": 100,
        "atomic_claim_recall": 0.92,
        "unsupported_agreement": 0.91,
        "non_numeric_support_rule": "2_of_2",
        "deterministic_numeric_tie_break": True,
        "pre_unblinding_ledger_sha256": "a" * 64,
    }
    assert ga.validate_stage16_dual_blind_ledger(ledger) == []

    bad_ledger = dict(ledger)
    bad_ledger["judge_a_id"] = "unpinned_judge"
    bad_ledger["calibration_cases"] = 99
    bad_ledger["atomic_claim_recall"] = 0.89
    bad_ledger["pre_unblinding_ledger_sha256"] = "not_hex"
    errs = ga.validate_stage16_dual_blind_ledger(bad_ledger)
    assert {"unpinned_judge_ids", "calibration_cases=99<100", "invalid_pre_unblinding_ledger_sha256"}.issubset(set(errs))


# ===========================================================================
# TIER 2: Boundary, Corner & Adversarial Error Tests (>= 5 per feature group)
# ===========================================================================

# --- F-FE Boundaries (6 tests) ---

def test_t2_fe_01_silence_zero_exact_reconstruction(frontend_320: ReversibleIQFrontend) -> None:
    zero_iq = np.zeros((2, PAGE_SAMPLES), dtype=np.complex64)
    with torch.no_grad():
        emb = frontend_320(zero_iq, out_dtype=torch.bfloat16)
        rec = frontend_320.reconstruct_raw_from_embeddings(emb).numpy()
    assert float(np.max(np.abs(rec))) == 0.0


def test_t2_fe_02_hard_clipping_and_gain_oob_flags(frontend_320: ReversibleIQFrontend) -> None:
    pages = np.zeros((2, PAGE_SAMPLES), dtype=np.complex64)
    pages[0] = np.clip(5.0 * np.exp(1j * 0.1 * np.arange(PAGE_SAMPLES)).real, -1.0, 1.0) + 0.2j
    pages[1] = 1e-14 * np.exp(1j * 0.2 * np.arange(PAGE_SAMPLES))  # below RAW_GAIN_MIN = -12 (1e-12)
    with torch.no_grad():
        raw_feats, spec_feats, meta_feats = frontend_320.encode_features(pages)
    assert bool(torch.isfinite(raw_feats).all().item())
    assert bool(torch.isfinite(spec_feats).all().item())
    assert bool(torch.isfinite(meta_feats).all().item())
    assert float((raw_feats.norm(dim=-1) - 1.0).abs().max().item()) < 1e-5


def test_t2_fe_03_short_sequence_zero_pad_and_overlength_rejected(frontend_320: ReversibleIQFrontend) -> None:
    short_iq = np.ones(100, dtype=np.complex64) * 0.25
    with torch.no_grad():
        emb = frontend_320(short_iq, AcquisitionMetadata(valid_samples=100))
    assert emb.shape == (1, TOTAL_PAGE_TOKENS, 320)

    with pytest.raises(ValueError):
        frontend_320(np.ones(PAGE_SAMPLES + 1, dtype=np.complex64))
    with pytest.raises(ValueError):
        frontend_320(np.ones((2, 2, PAGE_SAMPLES), dtype=np.complex64))
    with pytest.raises(TypeError):
        frontend_320([1.0, 2.0])  # type: ignore[arg-type]


def test_t2_fe_04_nan_inf_iq_and_invalid_hidden_size_rejected(frontend_320: ReversibleIQFrontend) -> None:
    bad = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    bad[10] = np.nan + 0j
    with pytest.raises(ValueError):
        frontend_320(bad)

    bad_inf = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    bad_inf[10] = np.inf + 0j
    with pytest.raises(ValueError):
        frontend_320(bad_inf)

    with pytest.raises(ValueError):
        ReversibleIQFrontend(hidden_size=MIN_ISOMETRIC_HIDDEN_SIZE - 1)
    with pytest.raises(ValueError):
        ReversibleIQFrontend(hidden_size=320, ablation_mode="bad_mode")  # type: ignore[arg-type]


def test_t2_fe_05_partial_valid_samples_zeroes_tail_before_companding(frontend_320: ReversibleIQFrontend) -> None:
    rng = np.random.default_rng(14205)
    sig = (rng.normal(0.0, 0.2, PAGE_SAMPLES) + 1j * rng.normal(0.0, 0.2, PAGE_SAMPLES)).astype(np.complex64)
    sig_tail_corrupted = sig.copy()
    sig_tail_corrupted[500:] = 999.0 - 999.0j
    sig[500:] = 0.0
    m = AcquisitionMetadata(valid_samples=500)
    with torch.no_grad():
        e1 = frontend_320(sig, m)
        e2 = frontend_320(sig_tail_corrupted, m)
    assert torch.equal(e1, e2)


def test_t2_fe_06_csi_invalid_ndim_and_subcarrier_overflow_stride() -> None:
    csi_enc = TypedCSIEncoder(hidden_size=320, max_time_tokens=4, seed=14501).eval()
    with pytest.raises(ValueError):
        csi_enc.encode_csi_tensor(np.ones((4, 52), dtype=np.complex64), CSIMetadata(1, 52, 4))
    big = np.ones((10, 3, 128), dtype=np.complex64) * (0.2 + 0.1j)
    with torch.no_grad():
        emb = csi_enc.encode_csi_tensor(big, CSIMetadata(3, 128, 10))
    assert emb.shape == (1, 4 * 3, 320)


# --- F-DATA Boundaries (6 tests) ---

def test_t2_data_01_unknown_non_allowlist_key_rejected() -> None:
    d = AcquisitionMetadata().to_allowlist_dict()
    d["unexpected_auxiliary_tag"] = 42
    with pytest.raises(ValueError):
        assert_allowlist_clean(d)


def test_t2_data_02_empty_and_invalid_split_fractions_rejected() -> None:
    assert slice_iq_into_pages(np.array([], dtype=np.complex64), sample_rate_hz=1e6, center_freq_hz=None) == []
    with pytest.raises(ValueError):
        assign_parent_group_split("SRC", "G1", train_frac=0.8, dev_frac=0.25)
    with pytest.raises(ValueError):
        slice_iq_into_pages(np.ones(100, dtype=np.complex64), sample_rate_hz=1e6, center_freq_hz=None, overlap_samples=PAGE_SAMPLES)


def test_t2_data_03_sample_offset_and_overlap_boundary_slicing(tmp_path: Path) -> None:
    n_total = PAGE_SAMPLES + 256
    cf = (np.arange(n_total, dtype=np.float32) * 1e-4 + 1j * 0.1).astype("<c8")
    bin_f = tmp_path / "offset_test.bin"
    bin_f.write_bytes(cf.tobytes())
    pages = decode_cf32_le_pages(bin_f, sample_rate_hz=1e6, center_freq_hz=None, max_pages=2, sample_offset=128)
    assert len(pages) == 2
    assert abs(float(pages[0].iq[0].real) - 128 * 1e-4) < 1e-6

    ov_pages = slice_iq_into_pages(
        np.ones(PAGE_SAMPLES + 2, dtype=np.complex64),
        sample_rate_hz=1e6,
        center_freq_hz=None,
        overlap_samples=PAGE_SAMPLES - 1,
        max_pages=4,
    )
    # Astra Q5: stops at 3 pages since a 4th page would add 0 new valid samples
    assert len(ov_pages) == 3
    assert ov_pages[0].metadata.overlap_samples == 0
    assert ov_pages[1].metadata.overlap_samples == PAGE_SAMPLES - 1
    assert ov_pages[1].metadata.start_sample_offset == 1
    assert ov_pages[-1].metadata.is_last_page is True

    ov_pages_4 = slice_iq_into_pages(
        np.ones(PAGE_SAMPLES + 3, dtype=np.complex64),
        sample_rate_hz=1e6,
        center_freq_hz=None,
        overlap_samples=PAGE_SAMPLES - 1,
        max_pages=4,
    )
    assert len(ov_pages_4) == 4


def test_t2_data_04_in_repo_cache_dir_rejected(repo_root: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    inside = repo_root / "research" / "stage14_open_signal" / "illegal_cache"
    monkeypatch.setenv("STAGE14_PUBLIC_CACHE_DIR", str(inside))
    with pytest.raises(ValueError):
        default_external_cache_dir(repo_root)


def test_t2_data_05_non_finite_iq_or_csi_assert_clean_rejected() -> None:
    bad_iq = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    bad_iq[0] = np.nan + 0j
    with pytest.raises(ValueError):
        ModelVisibleIQPage(iq=bad_iq, metadata=AcquisitionMetadata()).assert_clean()

    bad_csi = np.zeros((2, 1, 4), dtype=np.complex64)
    bad_csi[0, 0, 0] = np.inf + 0j
    with pytest.raises(ValueError):
        ModelVisibleCSISample(csi=bad_csi, metadata=CSIMetadata(1, 4, 2)).assert_clean()


def test_t2_data_06_overlapping_parent_group_across_splits_rejected() -> None:
    """Challenger 2 vacuity closure: verify_zero_group_overlap must reject cross-split parent_group_id."""
    records = [
        {"source_family": "CAMRAS", "parent_group_id": "shared_session_01", "split": "train"},
        {"source_family": "CAMRAS", "parent_group_id": "shared_session_01", "split": "dev"},
        {"source_family": "CAMRAS", "parent_group_id": "shared_session_01", "split": "test"},
        {"source_family": "CAMRAS", "parent_group_id": "clean_session_02", "split": "train"},
    ]
    audit = verify_zero_group_overlap(records)
    assert audit["zero_overlap_passed"] is False
    assert "CAMRAS::shared_session_01" in audit["overlaps"]["train_dev"]
    assert "CAMRAS::shared_session_01" in audit["overlaps"]["train_test"]
    assert "CAMRAS::shared_session_01" in audit["overlaps"]["dev_test"]


# --- F-GATE Boundaries (5 tests) ---

def test_t2_gate_01_invalid_gate_mode_and_shape_mismatches_rejected() -> None:
    with pytest.raises(ValueError):
        build_causal_gate_mask("bad_mode", batch_size=1, seq_len=4)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=4, signal_token_mask=torch.zeros((2, 5), dtype=torch.bool))
    with pytest.raises(ValueError):
        ConversationSignalSession(model_revision="m", adapter_revision="a", gate_mode="invalid")  # type: ignore[arg-type]
    sess = ConversationSignalSession(model_revision="m", adapter_revision="a")
    with pytest.raises(IndexError):
        sess.replace_attachment(0, "abc")


def test_t2_gate_02_resolve_bool_mask_broadcast_1d_2d_and_error_cases() -> None:
    bad_state = ModalityGateState(mode="prefix_latched", gate_mask=None, clean_bypass=False)
    with pytest.raises(RuntimeError):
        bad_state.resolve_bool_mask(torch.zeros((2, 4, 8)))

    st1d = ModalityGateState(mode="prefix_latched", gate_mask=torch.tensor([False, True]), clean_bypass=False)
    assert st1d.resolve_bool_mask(torch.zeros((2, 4, 8))).shape == (2, 1, 1)
    assert st1d.resolve_bool_mask(torch.zeros((8, 8))).shape == (8, 1)

    with pytest.raises(ValueError):
        st1d.resolve_bool_mask(torch.zeros((3, 4, 8)))
    with pytest.raises(ValueError):
        st1d.resolve_bool_mask(torch.zeros((2, 4, 8, 1)))


def test_t2_gate_03_prev_latched_carryover_across_all_zero_step() -> None:
    prev = torch.tensor([False, True], dtype=torch.bool)
    sig = torch.zeros((2, 5), dtype=torch.bool)
    st, lat = build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=5, signal_token_mask=sig, prev_latched=prev)
    assert st.clean_bypass is False
    assert lat.tolist() == [False, True]
    assert st.gate_mask[0].tolist() == [False] * 5
    assert st.gate_mask[1].tolist() == [True] * 5


def test_t2_gate_04_lora_linear_invalid_base_or_rank_rejected() -> None:
    with pytest.raises(TypeError):
        PrefixLatchedLoRALinear(torch.nn.ReLU())  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        PrefixLatchedLoRALinear(torch.nn.Linear(8, 8), rank=0)


def test_t2_gate_05_inject_missing_layers_raises_value_error() -> None:
    with pytest.raises(ValueError):
        inject_gated_lora_qwen35(torch.nn.Linear(16, 16))


# --- F-HYG Boundaries (5 tests — all negative strings constructed dynamically!) ---

def test_t2_hyg_01_dynamic_drive_path_detected_by_check_hygiene(tmp_path: Path) -> None:
    bad_py = tmp_path / "dyn_drive.py"
    drive_str = chr(67) + ":" + chr(92) + "temp" + chr(92) + "payload.bin"
    bad_py.write_text(f'PATH = "{drive_str}"\n', encoding="utf-8")
    res = contracts.check_hygiene([bad_py], repo_root=tmp_path)
    assert res["hygiene_hits"] >= 1
    assert any(h["rule"] == "drive_path" for h in res["hits"])


def test_t2_hyg_02_dynamic_email_and_credential_detected(tmp_path: Path) -> None:
    bad_txt = tmp_path / "dyn_creds.txt"
    email_str = "alice" + "@" + "example.org"
    tok_str = "gh" + "p_" + ("A1b2C3d4" * 3)
    bad_txt.write_text(f"{email_str}\n{tok_str}\n", encoding="utf-8")
    res = contracts.check_hygiene([bad_txt], repo_root=tmp_path)
    rules = {h["rule"] for h in res["hits"]}
    assert "email" in rules and "credential" in rules


def test_t2_hyg_03_non_finite_json_and_duplicate_keys_detected(tmp_path: Path) -> None:
    nan_json = tmp_path / "bad_nan.json"
    nan_json.write_text('{"x": NaN}\n', encoding="utf-8")
    dup_json = tmp_path / "bad_dup.json"
    dup_json.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
    res = contracts.check_hygiene([nan_json, dup_json], repo_root=tmp_path)
    assert res["hygiene_hits"] == 2
    assert all(h["rule"].startswith("invalid_json:") for h in res["hits"])


def test_t2_hyg_04_broken_markdown_link_caught_by_scan_file_hygiene(tmp_path: Path) -> None:
    doc = tmp_path / "broken.md"
    doc.write_text("See [missing](does_not_exist_123.py) for details.\n", encoding="utf-8")
    with pytest.raises(ValueError, match="Missing relative link"):
        ci_hyg.scan_file_hygiene(tmp_path, "broken.md")


def test_t2_hyg_05_binary_suffixes_and_non_utf8_pyc_trap(tmp_path: Path) -> None:
    pyc_file = tmp_path / "mod.pyc"
    pyc_file.write_bytes(b"\xff\xfe\x00\x01")
    pt_file = tmp_path / "weights.pt"
    pt_file.write_bytes(b"\xff\xfe\x00\x01")
    res_pyc = contracts.check_hygiene([pyc_file], repo_root=tmp_path)
    res_pt = contracts.check_hygiene([pt_file], repo_root=tmp_path)
    assert res_pyc["hygiene_hits"] == 1 and res_pyc["hits"][0]["rule"] == "non_utf8"
    assert res_pt["hygiene_hits"] == 0


# --- F-14B Boundaries (6 tests) ---

def test_t2_14b_01_exact_threshold_boundaries_6999_vs_7000_and_1499_vs_1500() -> None:
    rep_pass = _make_passing_stage14b_report()
    rep_pass["primary_families"]["amplitude_ordering"]["both_correct_acc"] = 0.70
    rep_pass["primary_families"]["amplitude_ordering"]["evidence_swap_acc"] = 0.55
    assert ga.evaluate_stage14b_gates(rep_pass)["passed"] is True

    rep_fail_acc = copy.deepcopy(rep_pass)
    rep_fail_acc["primary_families"]["amplitude_ordering"]["both_correct_acc"] = 0.6999
    assert ga.evaluate_stage14b_gates(rep_fail_acc)["passed"] is False

    rep_fail_lead = copy.deepcopy(rep_pass)
    rep_fail_lead["primary_families"]["amplitude_ordering"]["evidence_swap_acc"] = 0.5501
    assert ga.evaluate_stage14b_gates(rep_fail_lead)["passed"] is False

    rep_fail_n = copy.deepcopy(rep_pass)
    rep_fail_n["primary_families"]["amplitude_ordering"]["num_pairs"] = 499
    assert ga.evaluate_stage14b_gates(rep_fail_n)["passed"] is False


def test_t2_14b_02_nrmse_fraction_boundary_989_vs_990_and_nonzero_silence() -> None:
    rep = _make_passing_stage14b_report()
    rep["reversibility_audit"]["bf16_nrmse_lt_2pct_frac"] = 0.99
    assert ga.evaluate_stage14b_gates(rep)["passed"] is True

    rep["reversibility_audit"]["bf16_nrmse_lt_2pct_frac"] = 0.9899
    assert ga.evaluate_stage14b_gates(rep)["passed"] is False

    rep["reversibility_audit"]["bf16_nrmse_lt_2pct_frac"] = 0.995
    rep["reversibility_audit"]["silence_max_abs"] = 1e-6
    assert ga.evaluate_stage14b_gates(rep)["passed"] is False


def test_t2_14b_03_always_flip_50pct_opposite_pair_collapse_rejected() -> None:
    rep = _make_passing_stage14b_report()
    rep["primary_families"]["c5_relative_phase"]["both_correct_acc"] = 0.0
    rep["primary_families"]["c5_relative_phase"]["marginal_acc"] = 0.50
    rep["primary_families"]["c5_relative_phase"]["declared_pair_chance"] = 0.25
    res = ga.evaluate_stage14b_gates(rep)
    assert res["passed"] is False
    reasons = res["checks"]["primary_families"]["c5_relative_phase"]["reasons"]
    assert "trivial_always_flip_or_constant_collapse" in reasons
    assert "illegal_chance_claim=0.25<0.50_on_opposite_binary" in reasons

    rep_inconsistent = _make_passing_stage14b_report()
    rep_inconsistent["primary_families"]["c5_relative_phase"]["both_correct_acc"] = 0.80
    rep_inconsistent["primary_families"]["c5_relative_phase"]["marginal_acc"] = 0.72
    res_inc = ga.evaluate_stage14b_gates(rep_inconsistent)
    assert res_inc["passed"] is False
    assert "both_correct_exceeds_marginal_acc" in res_inc["checks"]["primary_families"]["c5_relative_phase"]["reasons"]


def test_t2_14b_04_geometry_fail_blocks_fallback() -> None:
    rep = _make_passing_stage14b_report()
    rep["primary_families"]["amplitude_ordering"]["both_correct_acc"] = 0.50
    rep["reversibility_audit"]["isometry_max_error"] = 5e-4
    res = ga.evaluate_stage14b_gates(rep)
    assert res["passed"] is False
    assert res["fallback_stage15_adapter_pilot_allowed"] is False


def test_t2_14b_05_non_finite_metric_nan_inf_raises() -> None:
    rep = _make_passing_stage14b_report()
    rep["step5_telemetry"]["tokens_per_sec"] = float("nan")
    with pytest.raises(ValueError, match="Non-finite"):
        ga.evaluate_stage14b_gates(rep)


def test_t2_14b_06_challenger1_missing_metrics_negative_bounds_string_bool_and_narrow_fallback() -> None:
    """Challenger 1 + Reviewer 1/2 hardening for Stage 14B gate evaluator."""
    # Missing evidence_swap_acc must NOT default to -1.0
    rep_miss = _make_passing_stage14b_report()
    del rep_miss["primary_families"]["amplitude_ordering"]["evidence_swap_acc"]
    assert ga.evaluate_stage14b_gates(rep_miss)["passed"] is False

    # Negative out-of-range metrics rejected
    rep_neg_swap = _make_passing_stage14b_report()
    rep_neg_swap["primary_families"]["amplitude_ordering"]["evidence_swap_acc"] = -0.5
    assert ga.evaluate_stage14b_gates(rep_neg_swap)["passed"] is False

    rep_neg_iso = _make_passing_stage14b_report()
    rep_neg_iso["reversibility_audit"]["isometry_max_error"] = -1.0
    assert ga.evaluate_stage14b_gates(rep_neg_iso)["passed"] is False

    rep_neg_sil = _make_passing_stage14b_report()
    rep_neg_sil["reversibility_audit"]["silence_max_abs"] = -0.1
    assert ga.evaluate_stage14b_gates(rep_neg_sil)["passed"] is False

    # Non-finite string "inf" rejected
    rep_str_inf = _make_passing_stage14b_report()
    rep_str_inf["step5_telemetry"]["tokens_per_sec"] = "inf"
    with pytest.raises(ValueError, match="Non-finite"):
        ga.evaluate_stage14b_gates(rep_str_inf)

    # String "false" in boolean field rejected
    rep_str_bool = _make_passing_stage14b_report()
    rep_str_bool["step5_telemetry"]["saved"] = "false"
    assert ga.evaluate_stage14b_gates(rep_str_bool)["passed"] is False

    # Illegal 0.25 chance claim rejected even when opposite_binary_pairs is omitted
    rep_chance = _make_passing_stage14b_report()
    del rep_chance["primary_families"]["c5_relative_phase"]["opposite_binary_pairs"]
    rep_chance["primary_families"]["c5_relative_phase"]["declared_pair_chance"] = 0.25
    assert ga.evaluate_stage14b_gates(rep_chance)["passed"] is False

    # Narrowed fallback: telemetry fail alone (when all_fams_ok=True) must NOT allow adapter fallback
    rep_tel_only = _make_passing_stage14b_report()
    rep_tel_only["step5_telemetry"]["steps"] = 10
    res_tel = ga.evaluate_stage14b_gates(rep_tel_only)
    assert res_tel["passed"] is False
    assert res_tel["fallback_stage15_adapter_pilot_allowed"] is False


# --- F-15 Boundaries (10 tests) ---

def test_t2_15_01_wilson_ci_extreme_k0_kn_and_invalid_inputs() -> None:
    w0 = ga.wilson_ci(0, 50, alpha=0.05, one_sided=True)
    wn = ga.wilson_ci(50, 50, alpha=0.05, one_sided=True)
    assert w0["lcb"] == 0.0 and wn["ucb"] == 1.0
    with pytest.raises(ValueError):
        ga.wilson_ci(0, 0)
    with pytest.raises(ValueError):
        ga.wilson_ci(51, 50)
    with pytest.raises(ValueError):
        ga.wilson_ci(10, 20, alpha=0.5)


def test_t2_15_02_bootstrap_empty_single_group_and_mismatch_boundaries() -> None:
    with pytest.raises(ValueError):
        ga.grouped_paired_bootstrap([], [], [])
    with pytest.raises(ValueError):
        ga.grouped_paired_bootstrap([1, 0], [1], ["g1", "g2"])
    with pytest.raises(ValueError):
        ga.grouped_paired_bootstrap([1, 0], [1, 0], ["g1", "g2"], n_boot=50)
    # Single group produces exact constant cluster mean
    res = ga.grouped_paired_bootstrap([1, 0, 1, 1], [0, 0, 1, 0], ["only_g"] * 4, n_boot=200)
    assert res["n_groups"] == 1 and abs(res["a_lcb95"] - 0.75) < 1e-12


def test_t2_15_03_four_cell_mismatch_empty_and_invalid_values() -> None:
    with pytest.raises(ValueError):
        ga.paired_four_cell([], [])
    with pytest.raises(ValueError):
        ga.paired_four_cell([0, 1], [0])
    with pytest.raises(ValueError):
        ga.paired_four_cell([0, 2], [0, 1])

    rep = _make_passing_stage15_report()
    rep["arms"]["prefix_latched"]["retention"]["g0_clean"]["four_cell"]["total"] = 999
    res = ga.evaluate_stage15_gates(rep)
    assert res["passed"] is False


def test_t2_15_04_retention_ucb95_101pp_fails_100pp_passes() -> None:
    rep = _make_passing_stage15_report()
    rep["arms"]["prefix_latched"]["retention"]["g0_clean"]["ucb95_acc_loss"] = 0.01
    assert ga.evaluate_stage15_gates(rep)["passed"] is True

    rep["arms"]["prefix_latched"]["retention"]["g0_clean"]["ucb95_acc_loss"] = 0.0101
    assert ga.evaluate_stage15_gates(rep)["passed"] is False


def test_t2_15_05_blanket_refusal_abstention_95_coverage_50_rejected() -> None:
    rep = _make_passing_stage15_report()
    rep["arms"]["prefix_latched"]["unidentifiable_abstention"] = 0.96
    rep["arms"]["prefix_latched"]["answerable_coverage"] = 0.50
    res = ga.evaluate_stage15_gates(rep)
    assert res["passed"] is False
    assert "blanket_refusal_detected" in res["arm_results"]["prefix_latched"]["failed_gates"]


def test_t2_15_06_clean_bypass_nonzero_diff_or_2_seeds_rejected() -> None:
    rep = _make_passing_stage15_report()
    rep["arms"]["prefix_latched"]["clean_bypass_max_abs_diff"] = 1e-7
    rep["arms"]["prefix_latched"]["seeds"] = [15001, 15002]
    res = ga.evaluate_stage15_gates(rep)
    assert res["passed"] is False
    fg = res["arm_results"]["prefix_latched"]["failed_gates"]
    assert "clean_bypass_max_abs_diff" in fg and "seeds_lt_3" in fg


def test_t2_15_07_challenger1_four_cell_contradiction_ebq_mismatch_non_mapping_and_selection() -> None:
    """Challenger 1 + Reviewer 1/2 hardening for Stage 15 stats & gate evaluator."""
    # np.bool_ accepted in paired_four_cell; wilson_ci exact endpoints; bootstrap permutation invariance
    fc_np = ga.paired_four_cell(np.array([True, False, True, False]), np.array([True, True, False, False]))
    assert fc_np["fixed"] == 1 and fc_np["broken"] == 1
    assert ga.wilson_ci(1, 1, one_sided=True)["ucb"] == 1.0
    assert ga.wilson_ci(0, 50, one_sided=False)["lcb"] == 0.0

    g_a = [1, 0, 1, 1, 0, 1, 1, 0, 1]
    g_b = [0, 0, 1, 0, 1, 1, 0, 0, 1]
    g_ids = ["c", "c", "c", "a", "a", "b", "b", "b", "b"]
    b1 = ga.grouped_paired_bootstrap(g_a, g_b, g_ids, n_boot=500, seed=42)
    b2 = ga.grouped_paired_bootstrap(g_a[::-1], g_b[::-1], g_ids[::-1], n_boot=500, seed=42)
    assert abs(b1["a_lcb95"] - b2["a_lcb95"]) == 0.0

    # Negative ucb95_acc_loss rejected
    rep_neg = _make_passing_stage15_report()
    rep_neg["arms"]["prefix_latched"]["retention"]["g0_clean"]["ucb95_acc_loss"] = -0.5
    assert ga.evaluate_stage15_gates(rep_neg)["passed"] is False

    # Contradictory 4-cell (100 broken, 0 fixed => 50pp loss) vs ucb95_acc_loss=0.005 rejected
    rep_fc = _make_passing_stage15_report()
    rep_fc["arms"]["prefix_latched"]["retention"]["g0_clean"] = {
        "ucb95_acc_loss": 0.005,
        "four_cell": {"total": 200, "wrong_to_wrong": 0, "fixed": 0, "broken": 100, "right_to_right": 100, "retention_loss": 0.50},
        "native_ok": [1] * 200,
        "adapted_ok": [1] * 100 + [0] * 100,
        "group_ids": [f"g_{i // 10:02d}" for i in range(200)],
    }
    assert ga.evaluate_stage15_gates(rep_fc)["passed"] is False

    # Fractional 4-cell counts rejected
    rep_frac = _make_passing_stage15_report()
    rep_frac["arms"]["prefix_latched"]["retention"]["g0_clean"]["four_cell"]["broken"] = 2.5
    assert ga.evaluate_stage15_gates(rep_frac)["passed"] is False

    # Inconsistent ebq_gain_over_frozen rejected (frozen=0.65, prefix=0.76 -> diff=0.11, but declared=0.20; or diff<0.10)
    rep_ebq = _make_passing_stage15_report()
    rep_ebq["arms"]["frozen"]["ebq_unseen_trees_lcb95"] = 0.74
    rep_ebq["arms"]["prefix_latched"]["ebq_unseen_trees_lcb95"] = 0.76
    rep_ebq["arms"]["prefix_latched"]["ebq_gain_over_frozen"] = 0.20
    assert ga.evaluate_stage15_gates(rep_ebq)["passed"] is False

    # Selecting weaker passing arm (0.81) over higher-scoring passing arm (0.90) rejected
    rep_subopt = _make_passing_stage15_report()
    rep_subopt["arms"]["token_only"]["ebq_unseen_trees_lcb95"] = 0.90
    rep_subopt["arms"]["token_only"]["ebq_gain_over_frozen"] = 0.25
    res_subopt = ga.evaluate_stage15_gates(rep_subopt)
    assert res_subopt["passed"] is False
    assert "empirical_selection_mismatch" in res_subopt["failed_gates"]

    # Omitting selected_arm cannot bypass reported_failed_gates check
    rep_omit = _make_passing_stage15_report()
    del rep_omit["selected_arm"]
    rep_omit["arms"]["prefix_latched"]["multisource_event_f1"] = 0.70
    res_omit = ga.evaluate_stage15_gates(rep_omit)
    assert res_omit["passed"] is False
    assert "hidden_or_mismatched_failed_gates" in res_omit["failed_gates"]

    # Non-Mapping arm entry rejected (never skipped) & str/bool seeds rejected
    rep_bad_arm = _make_passing_stage15_report()
    rep_bad_arm["arms"]["frozen"] = "not_a_dict"  # type: ignore[assignment]
    assert ga.evaluate_stage15_gates(rep_bad_arm)["passed"] is False

    rep_str_seed = _make_passing_stage15_report()
    rep_str_seed["arms"]["prefix_latched"]["seeds"] = "abc"  # type: ignore[assignment]
    assert ga.evaluate_stage15_gates(rep_str_seed)["passed"] is False


def test_t2_15_08_r3_retention_alpha_lock_and_confirmatory_downgrade() -> None:
    """R3 regression (NEW-1, NEW-6, Reviewer 2 #1): lock Stage 15 retention alpha/int args and block confirmatory downgrade."""
    # NEW-1: 25 clusters x 8 items = 200 items; 15 broken in clusters 0-1, 14 fixed in clusters 2-15 -> 4-cell loss=0.005 <= 0.01,
    # while true alpha=0.05 cluster-grouped bootstrap UCB > 0.01. Spoofing ctx["alpha"]=0.49 MUST fail.
    n_clusters, per_cluster = 25, 8
    gids = [f"cl_{c:02d}" for c in range(n_clusters) for _ in range(per_cluster)]
    native_ok = [1] * (n_clusters * per_cluster)
    adapted_ok = [1] * (n_clusters * per_cluster)
    for idx in range(15):
        adapted_ok[idx] = 0  # broken in clusters 0 and 1
    for c in range(2, 16):
        native_ok[c * per_cluster] = 0  # fixed in clusters 2..15

    fc = ga.paired_four_cell(native_ok, adapted_ok)
    assert abs(fc["retention_loss"] - 0.005) < 1e-12
    boot_05 = ga.grouped_paired_bootstrap(native_ok, adapted_ok, gids, n_boot=1000, alpha=0.05, seed=14500)
    assert boot_05["diff_ucb95"] > 0.01

    rep_n1 = _make_passing_stage15_report()
    rep_n1["arms"]["prefix_latched"]["retention"]["g0_clean"] = {
        "ucb95_acc_loss": 0.005,
        "four_cell": fc,
        "native_ok": native_ok,
        "adapted_ok": adapted_ok,
        "group_ids": gids,
        "alpha": 0.49,
    }
    res_n1 = ga.evaluate_stage15_gates(rep_n1)
    assert res_n1["passed"] is False
    fg_n1 = res_n1["arm_results"]["prefix_latched"]["failed_gates"]
    assert any("alpha=0.49>0.05" in g for g in fg_n1)
    assert "retention_g0_clean_bootstrap_ucb95_gt_1pp" in fg_n1

    # Under confirmatory=True (max_alpha=0.0125), ctx["alpha"]=0.05 must be rejected even on N=5000 passing clusters
    n_conf_g, per_conf_g = 250, 20
    gids_5k = [f"cg_{c:03d}" for c in range(n_conf_g) for _ in range(per_conf_g)]
    nat_5k = [1] * 5000
    ada_5k = [1] * 5000
    for idx in range(0, 5000, 40):
        nat_5k[idx] = 0  # 125 fixed + 125 broken balanced
        ada_5k[idx] = 1
    for idx in range(1, 5000, 40):
        nat_5k[idx] = 1
        ada_5k[idx] = 0
    fc_5k = ga.paired_four_cell(nat_5k, ada_5k)
    t_ucb = ga.tango_paired_noninferiority_ucb(
        fc_5k["wrong_to_wrong"], fc_5k["fixed"], fc_5k["broken"], fc_5k["right_to_right"], alpha=0.0125
    )
    boot_conf = ga.grouped_paired_bootstrap(nat_5k, ada_5k, gids_5k, n_boot=1000, alpha=0.01, seed=14500)
    assert max(t_ucb, boot_conf["diff_ucb95"]) <= 0.01

    rep_conf_ok = _make_passing_stage15_report()
    rep_conf_ok["confirmatory"] = True
    for ctx_k in ("g0_clean", "g1_irrelevant_iq"):
        rep_conf_ok["arms"]["prefix_latched"]["retention"][ctx_k] = {
            "ucb95_acc_loss": max(t_ucb, float(boot_conf["diff_ucb95"])),
            "four_cell": dict(fc_5k),
            "native_ok": nat_5k,
            "adapted_ok": ada_5k,
            "group_ids": gids_5k,
            "alpha": 0.01,
        }
    assert ga.evaluate_stage15_gates(rep_conf_ok)["passed"] is True

    rep_conf_05 = copy.deepcopy(rep_conf_ok)
    rep_conf_05["arms"]["prefix_latched"]["retention"]["g0_clean"]["alpha"] = 0.05
    assert ga.evaluate_stage15_gates(rep_conf_05)["passed"] is False

    # Strict int checks on n_boot / bootstrap_seed
    for bad_key, bad_val in (("n_boot", 50), ("n_boot", True), ("bootstrap_seed", True)):
        rep_bad_b = copy.deepcopy(rep_conf_ok)
        rep_bad_b["arms"]["prefix_latched"]["retention"]["g0_clean"][bad_key] = bad_val
        assert ga.evaluate_stage15_gates(rep_bad_b)["passed"] is False

    # NEW-6: report["confirmatory"]=True cannot be downgraded by ctx["confirmatory"]=False
    rep_n6 = _make_passing_stage15_report()
    rep_n6["confirmatory"] = True
    rep_n6["arms"]["prefix_latched"]["retention"]["g0_clean"]["confirmatory"] = False
    rep_n6["arms"]["prefix_latched"]["retention"]["g1_irrelevant_iq"]["confirmatory"] = False
    res_n6 = ga.evaluate_stage15_gates(rep_n6)
    assert res_n6["passed"] is False
    fg_n6 = res_n6["arm_results"]["prefix_latched"]["failed_gates"]
    assert "retention_g0_clean_confirmatory_downgrade_not_allowed" in fg_n6
    assert "retention_g0_clean_confirmatory_n_lt_5000" in fg_n6

    rep_n6_str = _make_passing_stage15_report()
    rep_n6_str["arms"]["prefix_latched"]["retention"]["g0_clean"]["confirmatory"] = "false"
    assert ga.evaluate_stage15_gates(rep_n6_str)["passed"] is False


def test_t2_15_09_r3_hungarian_nonfinite_and_float_span_rejected() -> None:
    """R3 regression: match_mixture_events_hungarian rejects NaN/inf/bool offset_hz and float/bool/empty spans."""
    valid_ev = {"id": "e1", "on_sample": 100, "off_sample": 500, "offset_hz": 250.0}
    bad_preds = [
        [{"id": "p", "on_sample": 100, "off_sample": 500, "offset_hz": float("nan")}],
        [{"id": "p", "on_sample": 100, "off_sample": 500, "offset_hz": float("inf")}],
        [{"id": "p", "on_sample": 100, "off_sample": 500, "offset_hz": True}],
        [{"id": "p", "on_sample": 0.9, "off_sample": 500, "offset_hz": 250.0}],
        [{"id": "p", "on_sample": 100, "off_sample": 500.0, "offset_hz": 250.0}],
        [{"id": "p", "on_sample": True, "off_sample": 500, "offset_hz": 250.0}],
        [{"id": "p", "on_sample": 500, "off_sample": 500, "offset_hz": 250.0}],
    ]
    for bp in bad_preds:
        with pytest.raises(ValueError):
            ga.match_mixture_events_hungarian(bp, [valid_ev], f_tol_hz=500.0)
        with pytest.raises(ValueError):
            ga.match_mixture_events_hungarian(bp, [], f_tol_hz=500.0)
        with pytest.raises(ValueError):
            ga.match_mixture_events_hungarian([valid_ev], bp, f_tol_hz=500.0)


def test_t2_15_10_r4_frozen_ebq_baseline_and_partial_paired_arrays_rejected() -> None:
    """R4 regression (NEW-8, NEW-10 Stage 15): enforce valid frozen EBQ baseline, complete paired arrays, and non-crash types."""
    # NEW-8: omitting, corrupting, or emptying arms["frozen"] cannot skip ebq_gain_over_frozen check
    rep_omit = _make_passing_stage15_report()
    del rep_omit["arms"]["frozen"]["ebq_unseen_trees_lcb95"]
    res_omit = ga.evaluate_stage15_gates(rep_omit)
    assert res_omit["passed"] is False
    assert "frozen_ebq_baseline_invalid" in res_omit["failed_gates"]

    for bad_val in (-0.25, 1.5, True, "bad"):
        rep_bad = _make_passing_stage15_report()
        rep_bad["arms"]["frozen"]["ebq_unseen_trees_lcb95"] = bad_val
        res_bad = ga.evaluate_stage15_gates(rep_bad)
        assert res_bad["passed"] is False
        assert "frozen_ebq_baseline_invalid" in res_bad["failed_gates"]

    rep_empty = _make_passing_stage15_report()
    rep_empty["arms"]["frozen"] = {}
    res_empty = ga.evaluate_stage15_gates(rep_empty)
    assert res_empty["passed"] is False
    assert "frozen_ebq_baseline_invalid" in res_empty["failed_gates"]

    # NEW-10 (Stage 15): partial paired-array subsets cannot silently skip paired_four_cell
    gids = [f"g_{i // 10:02d}" for i in range(200)]
    partial_cases = [
        {"native_ok": [0] * 200},
        {"adapted_ok": [0] * 200},
        {"group_ids": gids},
        {"native_ok": [0] * 200, "group_ids": gids},
        {"adapted_ok": [0] * 200, "group_ids": gids},
    ]
    for extra in partial_cases:
        rep_part = _make_passing_stage15_report()
        rep_part["arms"]["prefix_latched"]["retention"]["g0_clean"].update(extra)
        res_part = ga.evaluate_stage15_gates(rep_part)
        assert res_part["passed"] is False
        assert (
            "retention_g0_clean_incomplete_paired_arrays"
            in res_part["arm_results"]["prefix_latched"]["failed_gates"]
        )

    # Proactive non-crash type checks: None, scalar int, and dict must not raise TypeError
    for bad_arr in (None, 123, {0: 1, 1: 0}):
        rep_type = _make_passing_stage15_report()
        rep_type["arms"]["prefix_latched"]["retention"]["g0_clean"].update(
            {"native_ok": bad_arr, "adapted_ok": [0] * 200}
        )
        res_type = ga.evaluate_stage15_gates(rep_type)
        assert res_type["passed"] is False
        assert any(
            g.startswith("retention_g0_clean_invalid_paired_arrays:")
            for g in res_type["arm_results"]["prefix_latched"]["failed_gates"]
        )

    # Positive non-regression: native_ok + adapted_ok without group_ids (as in test_t3_05) still passes
    rep_no_gids = _make_passing_stage15_report()
    nat = [0] * 18 + [1] * 180 + [0] * 2
    ada = [0] * 18 + [1] * 178 + [0] * 2 + [1] * 2
    assert ga.paired_four_cell(nat, ada)["broken"] == 2 and ga.paired_four_cell(nat, ada)["fixed"] == 2
    rep_no_gids["arms"]["prefix_latched"]["retention"]["g0_clean"].update({"native_ok": nat, "adapted_ok": ada})
    assert ga.evaluate_stage15_gates(rep_no_gids)["passed"] is True


# --- F-16 Boundaries (8 tests) ---

def test_t2_16_01_group_and_case_count_boundaries_19_vs_20_and_99_vs_100() -> None:
    rep = _make_passing_stage16_report()
    rep["sources"]["wideft"]["acquisition_groups"] = 20
    rep["sources"]["wideft"]["scored_cases"] = 100
    assert ga.evaluate_stage16_gates(rep)["passed"] is True

    rep_g = copy.deepcopy(rep)
    rep_g["sources"]["wideft"]["acquisition_groups"] = 19
    assert ga.evaluate_stage16_gates(rep_g)["passed"] is False

    rep_c = copy.deepcopy(rep)
    rep_c["sources"]["wideft"]["scored_cases"] = 99
    assert ga.evaluate_stage16_gates(rep_c)["passed"] is False


def test_t2_16_02_lcb95_699_vs_700_and_lead_149_vs_150() -> None:
    rep = _make_passing_stage16_report()
    rep["sources"]["camras_satnogs"]["primary_lcb95"] = 0.70
    rep["sources"]["camras_satnogs"]["primary_acc"] = 0.75
    rep["sources"]["camras_satnogs"]["control_acc"] = 0.60
    assert ga.evaluate_stage16_gates(rep)["passed"] is True

    rep_lcb = copy.deepcopy(rep)
    rep_lcb["sources"]["camras_satnogs"]["primary_lcb95"] = 0.699
    assert ga.evaluate_stage16_gates(rep_lcb)["passed"] is False

    rep_lead = copy.deepcopy(rep)
    rep_lead["sources"]["camras_satnogs"]["control_acc"] = 0.601
    assert ga.evaluate_stage16_gates(rep_lead)["passed"] is False


def test_t2_16_03_duplicate_or_unmasked_or_unresolved_judges_rejected() -> None:
    rep = _make_passing_stage16_report()
    rep["adjudication"]["judge_b_id"] = "judge_alpha"
    rep["adjudication"]["identities_masked"] = False
    rep["adjudication"]["unresolved_disagreements"] = 2
    res = ga.evaluate_stage16_gates(rep)
    assert res["passed"] is False
    reasons = res["adjudication_reasons"]
    assert "duplicate_judge_id" in reasons
    assert "identities_not_masked" in reasons
    assert "unresolved_disagreements_nonzero" in reasons


def test_t2_16_04_supported_799_vs_800_and_unsupported_101_vs_100() -> None:
    rep = _make_passing_stage16_report()
    del rep["adjudication"]["supported_k"]
    del rep["adjudication"]["supported_n"]
    del rep["adjudication"]["unsupported_k"]
    del rep["adjudication"]["unsupported_n"]
    rep["adjudication"]["supported_claims_lcb95"] = 0.80
    rep["adjudication"]["unsupported_claims_ucb95"] = 0.10
    assert ga.evaluate_stage16_gates(rep)["passed"] is True

    rep_sup = copy.deepcopy(rep)
    rep_sup["adjudication"]["supported_claims_lcb95"] = 0.799
    assert ga.evaluate_stage16_gates(rep_sup)["passed"] is False

    rep_uns = copy.deepcopy(rep)
    rep_uns["adjudication"]["unsupported_claims_ucb95"] = 0.101
    assert ga.evaluate_stage16_gates(rep_uns)["passed"] is False


def test_t2_16_05_unlocked_policy_or_single_qualifying_source_rejected() -> None:
    rep = _make_passing_stage16_report()
    rep["lock_policy"]["decoding_policy_frozen"] = False
    res = ga.evaluate_stage16_gates(rep)
    assert res["passed"] is False
    assert "lock_policy_incomplete" in res["failed_gates"]


def test_t2_16_06_challenger1_missing_control_raw_array_crosschecks_wilson_and_types() -> None:
    """Challenger 1 + Reviewer 1/2 hardening for Stage 16 gate evaluator."""
    # Missing control_acc must NOT default to -1.0
    rep_miss = _make_passing_stage16_report()
    del rep_miss["sources"]["wideft"]["control_acc"]
    assert ga.evaluate_stage16_gates(rep_miss)["passed"] is False

    # Non-Mapping entry in sources rejected
    rep_bad_src = _make_passing_stage16_report()
    rep_bad_src["sources"]["corrupt_src"] = "not_a_dict"  # type: ignore[assignment]
    assert ga.evaluate_stage16_gates(rep_bad_src)["passed"] is False

    # Raw case_ok/control_ok with n_items=20 (<100) and 0pp lead cannot spoof 140 cases / +31pp
    rep_raw = _make_passing_stage16_report()
    rep_raw["sources"]["wideft"]["case_ok"] = [1] * 20
    rep_raw["sources"]["wideft"]["control_ok"] = [1] * 20
    rep_raw["sources"]["wideft"]["group_ids"] = [f"g_{i:02d}" for i in range(20)]
    assert ga.evaluate_stage16_gates(rep_raw)["passed"] is False

    # Wilson LCB mismatch: 88/100 has Wilson LCB95 ~0.815, claiming 0.99 rejected
    rep_wil = _make_passing_stage16_report()
    rep_wil["adjudication"]["supported_k"] = 88
    rep_wil["adjudication"]["supported_n"] = 100
    rep_wil["adjudication"]["supported_claims_lcb95"] = 0.99
    assert ga.evaluate_stage16_gates(rep_wil)["passed"] is False

    # Whitespace judge_a_id and string-bool "false" rejected
    rep_ws = _make_passing_stage16_report()
    rep_ws["adjudication"]["judge_a_id"] = "   "
    rep_ws["adjudication"]["identities_masked"] = "false"
    assert ga.evaluate_stage16_gates(rep_ws)["passed"] is False


def test_t2_16_07_r3_adverse_num_groups_upper_bound_zero_ucb_and_bootstrap_hardening() -> None:
    """R3 regression (NEW-2, NEW-3, Reviewer 2 #2/#3): upper-bound adverse_num_groups, auto zero-adverse guard, and raw bootstrap checks."""
    # NEW-3: unsupported_k == 0 on 20-group sources triggers zero-adverse binomial guard WITHOUT adverse_groups or opt-in flag
    rep_n3 = _make_passing_stage16_report()
    rep_n3["sources"]["wideft"]["acquisition_groups"] = 20
    rep_n3["sources"]["camras_satnogs"]["acquisition_groups"] = 20
    rep_n3["adjudication"]["unsupported_k"] = 0
    rep_n3["adjudication"]["unsupported_n"] = 100
    rep_n3["adjudication"]["unsupported_claims_ucb95"] = ga.wilson_ci(0, 100, alpha=0.05, one_sided=True)["ucb"]
    res_n3 = ga.evaluate_stage16_gates(rep_n3)
    assert res_n3["passed"] is False
    assert any("zero_adverse_binomial_ucb" in r for r in res_n3["adjudication_reasons"])

    # 29 groups passes at alpha=0.05, fails at alpha_adj=0.0125; 42 groups passes at alpha_adj=0.0125
    rep_n3_29 = copy.deepcopy(rep_n3)
    rep_n3_29["sources"]["wideft"]["acquisition_groups"] = 29
    rep_n3_29["sources"]["camras_satnogs"]["acquisition_groups"] = 29
    assert ga.evaluate_stage16_gates(rep_n3_29)["passed"] is True

    rep_n3_29_adj = copy.deepcopy(rep_n3_29)
    rep_n3_29_adj["adjudication"]["alpha_adj"] = 0.0125
    assert ga.evaluate_stage16_gates(rep_n3_29_adj)["passed"] is False

    rep_n3_42 = copy.deepcopy(rep_n3_29_adj)
    rep_n3_42["sources"]["wideft"]["acquisition_groups"] = 42
    rep_n3_42["sources"]["camras_satnogs"]["acquisition_groups"] = 42
    assert ga.evaluate_stage16_gates(rep_n3_42)["passed"] is True

    # NEW-2: adverse_num_groups cannot exceed min qualifying source acquisition_groups
    rep_n2 = copy.deepcopy(rep_n3)
    rep_n2["adjudication"]["adverse_groups"] = 0
    rep_n2["adjudication"]["adverse_num_groups"] = 45
    res_n2 = ga.evaluate_stage16_gates(rep_n2)
    assert res_n2["passed"] is False
    assert "adverse_num_groups_exceeds_qualifying_source_groups" in res_n2["adjudication_reasons"]

    rep_n2_29 = copy.deepcopy(rep_n3_29)
    rep_n2_29["adjudication"]["adverse_groups"] = 0
    rep_n2_29["adjudication"]["adverse_num_groups"] = 45
    res_n2_29 = ga.evaluate_stage16_gates(rep_n2_29)
    assert res_n2_29["passed"] is False
    assert "adverse_num_groups_exceeds_qualifying_source_groups" in res_n2_29["adjudication_reasons"]

    # Reviewer 2 #2/#3: invalid bootstrap args & string-bool adjudication flags rejected cleanly without exception
    for key, val in (("bootstrap_seed", True), ("n_boot", 50)):
        rep_b = _make_passing_stage16_report()
        rep_b["sources"]["wideft"]["case_ok"] = [1] * 120
        rep_b["sources"]["wideft"]["control_ok"] = [0] * 120
        rep_b["sources"]["wideft"]["group_ids"] = [f"g_{i // 5:02d}" for i in range(120)]
        rep_b["sources"]["wideft"][key] = val
        assert ga.evaluate_stage16_gates(rep_b)["passed"] is False

    rep_mismatch = _make_passing_stage16_report()
    rep_mismatch["sources"]["wideft"]["case_ok"] = [1] * 120
    rep_mismatch["sources"]["wideft"]["control_ok"] = [0] * 120
    rep_mismatch["sources"]["wideft"]["group_ids"] = ["g0"] * 10
    res_mm = ga.evaluate_stage16_gates(rep_mismatch)
    assert res_mm["passed"] is False
    assert any(r.startswith("invalid_bootstrap_inputs:") for r in res_mm["source_results"]["wideft"]["reasons"])

    for flag_k in ("enforce_zero_adverse_binomial", "enforce_pinned_judges"):
        rep_f = _make_passing_stage16_report()
        rep_f["adjudication"][flag_k] = "false"
        assert ga.evaluate_stage16_gates(rep_f)["passed"] is False


def test_t2_16_08_r4_alpha_adj_cap_binary_outcomes_and_partial_raw_arrays_rejected() -> None:
    """R4 regression (NEW-7, NEW-9, NEW-10 Stage 16, & proactive checks)."""
    # NEW-7: alpha_adj > 0.05 cannot weaken zero-adverse binomial guard on 20-group sources
    rep_20 = _make_passing_stage16_report()
    rep_20["sources"]["wideft"]["acquisition_groups"] = 20
    rep_20["sources"]["camras_satnogs"]["acquisition_groups"] = 20
    rep_20["adjudication"]["unsupported_k"] = 0
    rep_20["adjudication"]["unsupported_n"] = 100
    rep_20["adjudication"]["unsupported_claims_ucb95"] = ga.wilson_ci(0, 100, alpha=0.05, one_sided=True)["ucb"]

    for bad_alpha in (0.49, 0.15, 0.0501, 0.0, -0.05, True):
        rep_a = copy.deepcopy(rep_20)
        rep_a["adjudication"]["alpha_adj"] = bad_alpha
        res_a = ga.evaluate_stage16_gates(rep_a)
        assert res_a["passed"] is False
        assert any("alpha_adj" in r for r in res_a["adjudication_reasons"])

    # NEW-7 unconditional: invalid alpha_adj > 0.05 also fails when unsupported_k == 3
    for bad_alpha in (0.49, 0.15):
        rep_u3 = _make_passing_stage16_report()
        rep_u3["adjudication"]["alpha_adj"] = bad_alpha
        res_u3 = ga.evaluate_stage16_gates(rep_u3)
        assert res_u3["passed"] is False
        assert any("alpha_adj" in r for r in res_u3["adjudication_reasons"])

    # Valid alpha_adj <= 0.05 still passes with sufficient groups (29 @ 0.05, 42 @ 0.0125)
    rep_29 = copy.deepcopy(rep_20)
    rep_29["sources"]["wideft"]["acquisition_groups"] = 29
    rep_29["sources"]["camras_satnogs"]["acquisition_groups"] = 29
    rep_29["adjudication"]["alpha_adj"] = 0.05
    assert ga.evaluate_stage16_gates(rep_29)["passed"] is True

    # NEW-9: fractional, dict, or non-binary case_ok/control_ok cannot suppress cluster bootstrap variance
    for bad_case, bad_ctrl in (
        ([0.75] * 120, [0.55] * 120),
        ([1] * 119 + [2], [0] * 120),
        ({i: 1 for i in range(120)}, [0] * 120),
    ):
        rep_nb = _make_passing_stage16_report()
        rep_nb["sources"]["wideft"]["case_ok"] = bad_case
        rep_nb["sources"]["wideft"]["control_ok"] = bad_ctrl
        rep_nb["sources"]["wideft"]["group_ids"] = [f"g_{i // 5:02d}" for i in range(120)]
        rep_nb["sources"]["wideft"]["scored_cases"] = 120
        rep_nb["sources"]["wideft"]["primary_lcb95"] = 0.75
        rep_nb["sources"]["wideft"]["primary_acc"] = 0.75
        rep_nb["sources"]["wideft"]["control_acc"] = 0.55
        res_nb = ga.evaluate_stage16_gates(rep_nb)
        assert res_nb["passed"] is False
        assert any(r.startswith("invalid_bootstrap_inputs:") for r in res_nb["source_results"]["wideft"]["reasons"])

    # NEW-10 (Stage 16): partial raw bootstrap arrays cannot silently skip raw-vs-summary checks
    gids_120 = [f"g_{i // 5:02d}" for i in range(120)]
    partial_raw_cases = [
        {"case_ok": [0] * 120, "control_ok": [1] * 120},
        {"case_ok": [0] * 120, "group_ids": gids_120},
        {"control_ok": [1] * 120, "group_ids": gids_120},
        {"case_ok": [0] * 120},
        {"group_ids": gids_120},
    ]
    for extra in partial_raw_cases:
        rep_pr = _make_passing_stage16_report()
        rep_pr["sources"]["wideft"].update(extra)
        res_pr = ga.evaluate_stage16_gates(rep_pr)
        assert res_pr["passed"] is False
        assert "incomplete_raw_bootstrap_arrays" in res_pr["source_results"]["wideft"]["reasons"]

    # Proactive checks: acquisition_groups > scored_cases, adverse_groups vs unsupported_k contradiction, answerable_coverage
    rep_gc = _make_passing_stage16_report()
    rep_gc["sources"]["wideft"]["acquisition_groups"] = 200
    rep_gc["sources"]["wideft"]["scored_cases"] = 100
    res_gc = ga.evaluate_stage16_gates(rep_gc)
    assert res_gc["passed"] is False
    assert "acquisition_groups=200>scored_cases=100" in res_gc["source_results"]["wideft"]["reasons"]

    rep_adv0 = _make_passing_stage16_report()
    rep_adv0["adjudication"]["adverse_groups"] = 0  # default unsupported_k == 3
    res_adv0 = ga.evaluate_stage16_gates(rep_adv0)
    assert res_adv0["passed"] is False
    assert "adverse_groups_zero_with_nonzero_unsupported_k" in res_adv0["adjudication_reasons"]

    rep_adv1 = copy.deepcopy(rep_29)
    rep_adv1["adjudication"]["adverse_groups"] = 1
    rep_adv1["adjudication"]["unsupported_k"] = 0
    res_adv1 = ga.evaluate_stage16_gates(rep_adv1)
    assert res_adv1["passed"] is False
    assert "nonzero_adverse_groups_with_zero_unsupported_k" in res_adv1["adjudication_reasons"]

    rep_cov_bad = _make_passing_stage16_report()
    rep_cov_bad["adjudication"]["answerable_coverage"] = 0.50
    res_cov_bad = ga.evaluate_stage16_gates(rep_cov_bad)
    assert res_cov_bad["passed"] is False
    assert any("answerable_coverage" in r for r in res_cov_bad["adjudication_reasons"])

    rep_cov_ok = _make_passing_stage16_report()
    rep_cov_ok["adjudication"]["answerable_coverage"] = 0.80
    assert ga.evaluate_stage16_gates(rep_cov_ok)["passed"] is True


# ===========================================================================
# TIER 3: Cross-Feature Pairwise Interactions + Progressive Milestone Checks
# ===========================================================================

def test_t3_01_raw_only_vs_full_c5_phase_collision_divergence() -> None:
    fe_full = ReversibleIQFrontend(hidden_size=320, beta_init=0.5, ablation_mode="full", seed=14001).eval()
    fe_raw = ReversibleIQFrontend(hidden_size=320, beta_init=0.5, ablation_mode="raw_only", seed=14001).eval()
    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.5, ablation_mode="power_only", seed=14001).eval()

    pairs = generate_c5_phase_collision_pairs(num_pairs=8, seed=14555)
    sp_p, sp_m, sp_meta = pairs["separated_pulse_pairs"]
    ib_p, ib_m, ib_meta = pairs["intra_band_chirality_pairs"]

    with torch.no_grad():
        assert float((fe_pow(sp_p, sp_meta) - fe_pow(sp_m, sp_meta)).abs().max().item()) < 5e-5
        assert float((fe_full(sp_p, sp_meta) - fe_full(sp_m, sp_meta)).flatten(1).norm(dim=-1).mean().item()) > 0.5
        assert float((fe_raw(sp_p, sp_meta) - fe_raw(sp_m, sp_meta)).flatten(1).norm(dim=-1).mean().item()) > 0.5

        _, sf_pow_p, _ = fe_pow.encode_features(ib_p, ib_meta)
        _, sf_pow_m, _ = fe_pow.encode_features(ib_m, ib_meta)
        _, sf_full_p, _ = fe_full.encode_features(ib_p, ib_meta)
        _, sf_full_m, _ = fe_full.encode_features(ib_m, ib_meta)
        d_pow = float((sf_pow_p - sf_pow_m).flatten(1).norm(dim=-1).mean().item())
        d_full = float((sf_full_p - sf_full_m).flatten(1).norm(dim=-1).mean().item())
        assert d_full / max(d_pow, 1e-9) > 10.0

        # Non-vacuous forward() verification on intra_band_chirality_pairs spectral slice [64:88]
        emb_raw_ib_p = fe_raw(ib_p, ib_meta)[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
        emb_pow_ib_p = fe_pow(ib_p, ib_meta)[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
        emb_pow_ib_m = fe_pow(ib_m, ib_meta)[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
        emb_full_ib_p = fe_full(ib_p, ib_meta)[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
        emb_full_ib_m = fe_full(ib_m, ib_meta)[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
        assert float(emb_raw_ib_p.abs().max().item()) == 0.0
        assert float(emb_full_ib_p.abs().max().item()) > 0.0
        fwd_d_pow = float((emb_pow_ib_p - emb_pow_ib_m).flatten(1).norm(dim=-1).mean().item())
        fwd_d_full = float((emb_full_ib_p - emb_full_ib_m).flatten(1).norm(dim=-1).mean().item())
        assert fwd_d_full / max(fwd_d_pow, 1e-9) > 10.0


def test_t3_02_counterfactual_operator_plus_bf16_frontend_and_analytical_inverse() -> None:
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.5, ablation_mode="full", seed=14001).eval()
    fs = 1_000_000.0
    t = np.arange(PAGE_SAMPLES, dtype=np.float64)
    x = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    x[1024:3072] = (0.3 * np.exp(1j * 2.0 * math.pi * (60_000.0 / fs) * t[1024:3072])).astype(np.complex64)
    xp = apply_physical_counterfactual(x, fs_hz=fs, amp_scale=2.0, delay_samples=256, freq_shift_hz=-140_000.0, global_phase_rad=0.7)
    meta = AcquisitionMetadata(sample_rate_hz=fs, center_freq_hz=915e6)

    with torch.no_grad():
        emb_bf16 = fe(xp, meta, out_dtype=torch.bfloat16)
        x_hat = fe.reconstruct_raw_from_embeddings(emb_bf16).numpy()[0]

    nrmse = float(np.linalg.norm(x_hat - xp) / np.linalg.norm(xp))
    assert nrmse < 0.02
    seg = x_hat[1280:3328].astype(np.complex128)
    freqs = np.fft.fftfreq(len(seg), d=1.0 / fs)
    peak_hz = float(freqs[int(np.argmax(np.abs(np.fft.fft(seg))))])
    assert abs(peak_hz - (-80_000.0)) <= fs / len(seg)
    assert abs(float(np.linalg.norm(x_hat) / np.linalg.norm(x)) - 2.0) < 0.05


def test_t3_03_prefix_latched_cache_isolation_and_grad_checkpointing_with_frontend() -> None:
    torch.manual_seed(14303)
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.5, seed=14001)
    model = TinyHybridQwen35(vocab_size=256, hidden_size=320, intermediate_size=640, num_layers=4)
    inject_gated_lora_qwen35(model, rank=8, alpha=8.0, freeze_base=True)

    iq = (0.25 * np.exp(1j * 0.05 * np.arange(PAGE_SAMPLES))).astype(np.complex64)
    sig_emb = fe(iq, AcquisitionMetadata(sample_rate_hz=1e6), out_dtype=torch.bfloat16).float()
    txt_pre = model.get_input_embeddings()(torch.randint(0, 256, (1, 4)))
    txt_post = model.get_input_embeddings()(torch.randint(0, 256, (1, 5)))
    seq = torch.cat([txt_pre, sig_emb, txt_post], dim=1)  # (1, 101, 320)

    sig_mask = torch.zeros((1, seq.shape[1]), dtype=torch.bool)
    sig_mask[0, 4 : 4 + TOTAL_PAGE_TOKENS] = True
    st, lat = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=seq.shape[1], signal_token_mask=sig_mask)
    assert lat.tolist() == [True]

    def _run_all_layers(inp: torch.Tensor) -> torch.Tensor:
        h = inp
        for layer in model.model.language_model.layers:
            h, _ = layer(h, past_layer_state=None)
        return h

    with modality_gate_context(st):
        out = ckpt.checkpoint(_run_all_layers, seq, use_reentrant=False)
        loss = model.lm_head(model.model.language_model.norm(out[:, -3:, :])).pow(2).mean()
        loss.backward()

    assert fe.raw_proj.raw_weight.grad is not None and float(fe.raw_proj.raw_weight.grad.abs().max().item()) > 0.0
    lora_b_grads = [m.lora_B.grad for m in model.modules() if isinstance(m, PrefixLatchedLoRALinear)]
    assert any(g is not None and float(g.abs().max().item()) > 0.0 for g in lora_b_grads)


def test_t3_04_parent_group_split_plus_allowlist_plus_page_slicing() -> None:
    rng = np.random.default_rng(14304)
    all_rows: list[dict[str, str]] = []
    for g in range(30):
        gid = f"wideft_dev_{g:03d}"
        split = assign_parent_group_split("WIDEFT", gid)
        stream = (rng.normal(0.0, 0.3, PAGE_SAMPLES * 2 + 128) + 1j * rng.normal(0.0, 0.3, PAGE_SAMPLES * 2 + 128)).astype(np.complex64)
        pages = slice_iq_into_pages(
            stream,
            sample_rate_hz=20_000_000.0,
            center_freq_hz=2_412_000_000.0,
            overlap_samples=512,
        )
        assert len(pages) >= 2
        for p in pages:
            p.assert_clean()
            all_rows.append({"source_family": "WIDEFT", "parent_group_id": gid, "split": split})
    audit = verify_zero_group_overlap(all_rows)
    assert audit["zero_overlap_passed"] is True


def test_t3_05_grouped_bootstrap_with_four_cell_and_stage15_consistency() -> None:
    rng = np.random.default_rng(14305)
    n_groups, per_group = 25, 8
    n_tot = n_groups * per_group
    groups = np.repeat([f"grp_{i:02d}" for i in range(n_groups)], per_group)
    native_ok = rng.binomial(1, 0.85, size=n_tot)
    adapted_ok = native_ok.copy()
    # Flip 2 wrong->right and 1 right->wrong => net improvement, UCB95 loss < 0.01
    wrong_idx = np.where(native_ok == 0)[0][:3]
    adapted_ok[wrong_idx] = 1

    fc = ga.paired_four_cell(native_ok, adapted_ok)
    boot = ga.grouped_paired_bootstrap(native_ok, adapted_ok, groups, n_boot=1000, seed=14305)
    assert boot["diff_ucb95"] <= 0.01

    rep = _make_passing_stage15_report()
    rep["arms"]["prefix_latched"]["retention"]["g1_irrelevant_iq"] = {
        "ucb95_acc_loss": max(0.0, float(boot["diff_ucb95"])),
        "four_cell": fc,
        "native_ok": native_ok.tolist(),
        "adapted_ok": adapted_ok.tolist(),
    }
    res = ga.evaluate_stage15_gates(rep)
    assert res["passed"] is True


def test_t3_06_milestone_resolver_broken_module_fails_loudly(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    broken_file = tmp_path / "broken_mod_probe.py"
    broken_file.write_text("def incomplete(:\n    pass\n", encoding="utf-8")
    monkeypatch.setattr(MilestoneResolver, "STAGE_DIR", tmp_path)
    with pytest.raises(AssertionError, match="BROKEN MODULE"):
        MilestoneResolver.require_module("broken_mod_probe", "M2")


def test_t3_07_csi_decoder_plus_typed_csi_encoder_end_to_end(tmp_path: Path) -> None:
    csv_f = tmp_path / "empty_room_probe.csv"
    lines = ["timestamp,signalToNoise," + ",".join(f"real-{k},imag-{k}" for k in range(30))]
    for p in range(10):
        vals = ",".join(f"{0.1 * (p + 1):.3f},{-0.05 * (k + 1):.3f}" for k in range(30))
        lines.append(f"{1700000000 + p},25,{vals}")
    csv_f.write_text("\n".join(lines) + "\n", encoding="utf-8")

    sample = decode_intel_multix_csi_csv(csv_f, max_packets=16)
    sample.assert_clean()
    enc = TypedCSIEncoder(hidden_size=320, max_time_tokens=8, seed=14501).eval()
    with torch.no_grad():
        emb = enc.encode_csi_tensor(sample.csi, sample.metadata, out_dtype=torch.bfloat16)
    assert emb.shape == (1, 8 * 1, 320)
    assert emb.dtype == torch.bfloat16
    assert enc.csi_proj.isometry_error() < 1e-4


@pytest.mark.parametrize(
    ("mod_name", "milestone"),
    [
        ("stage14b_align", "M2"),
        ("stage15_train", "M3"),
        ("stage15_eval", "M3"),
        ("stage16_eval", "M4"),
        ("plotting", "M2-M4"),
        ("colab_utils", "M1-M4"),
    ],
)
def test_t3_08_progressive_upcoming_stage_modules(mod_name: str, milestone: str) -> None:
    """Skips cleanly while upcoming Stage 14B-16 module is absent; fails loudly if present-but-broken."""
    mod = MilestoneResolver.require_module(mod_name, milestone)
    assert mod is not None


def test_t3_09_colab_utils_milestone_resolver_symbol_contracts() -> None:
    """Verify MilestoneResolver.require_symbol/require_symbols against live colab_utils contracts."""
    syms = MilestoneResolver.require_symbols(
        "colab_utils",
        [
            "EXIT_BF16_UNAVAILABLE",
            "ALLOWED_BF16_ACCELERATORS",
            "DEFAULT_BF16_POOLS",
            "assert_zero_active_before_start",
            "ensure_zero_active_after_stop",
            "try_provision_bf16_pools",
        ],
        "M1-M4",
    )
    assert syms["EXIT_BF16_UNAVAILABLE"] == 75
    assert syms["ALLOWED_BF16_ACCELERATORS"] == frozenset({"A100", "L4", "H100", "G4"})
    assert "T4" not in str(syms["DEFAULT_BF16_POOLS"]).upper()
    validator = MilestoneResolver.require_symbol("colab_utils", "_validate_bf16_pools", "M1-M4")
    with pytest.raises(ValueError):
        validator([("T4", ("--gpu", "T4"), 30)])


# ===========================================================================
# TIER 4: Real-World End-to-End Scenarios & Anti-Cheating Audits
# ===========================================================================

def test_t4_01_e2e_evidence_swap_sensitivity_and_clean_bypass_on_hybrid_model(
    tiny_hybrid_pair_320: tuple[TinyHybridQwen35, TinyHybridQwen35],
    frontend_320: ReversibleIQFrontend,
) -> None:
    base, ada = tiny_hybrid_pair_320
    t = np.arange(PAGE_SAMPLES, dtype=np.float64)
    sig_pos = (0.35 * np.exp(1j * 2.0 * math.pi * 0.12 * t)).astype(np.complex64)
    sig_neg = (0.35 * np.exp(-1j * 2.0 * math.pi * 0.12 * t)).astype(np.complex64)
    meta = AcquisitionMetadata(sample_rate_hz=1_000_000.0, center_freq_hz=915_000_000.0)

    clean_ids = torch.randint(0, 512, (1, 12))
    q_ids = torch.randint(0, 512, (1, 6))
    with torch.no_grad():
        # 1. Clean conversation bypass bit-exactness
        ref_clean = base(input_ids=clean_ids, use_cache=False)["logits"]
        st_clean, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=12)
        with modality_gate_context(st_clean):
            ada_clean = ada(input_ids=clean_ids, use_cache=False)["logits"]
        assert float((ref_clean - ada_clean).abs().max().item()) == 0.0

        # 2. Evidence swap on active signal path changes logits
        emb_pos = frontend_320(sig_pos, meta, out_dtype=torch.bfloat16).float()
        emb_neg = frontend_320(sig_neg, meta, out_dtype=torch.bfloat16).float()
        q_emb = ada.get_input_embeddings()(q_ids)
        pre_emb = ada.get_input_embeddings()(clean_ids[:, :4])

        seq_pos = torch.cat([pre_emb, emb_pos, q_emb], dim=1)
        seq_neg = torch.cat([pre_emb, emb_neg, q_emb], dim=1)
        sig_mask = torch.zeros((1, seq_pos.shape[1]), dtype=torch.bool)
        sig_mask[0, 4 : 4 + TOTAL_PAGE_TOKENS] = True

        st_act, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=seq_pos.shape[1], signal_token_mask=sig_mask)
        with modality_gate_context(st_act):
            out_pos = ada(inputs_embeds=seq_pos, use_cache=False)["logits"]
            out_neg = ada(inputs_embeds=seq_neg, use_cache=False)["logits"]

        # Pre-signal prefix stays identical; answer tokens respond to swapped I/Q evidence
        assert torch.equal(out_pos[:, :4], out_neg[:, :4])
        assert float((out_pos[:, -6:] - out_neg[:, -6:]).abs().max().item()) > 0.05


def test_t4_02_e2e_ebq_cache_cloning_and_multi_turn_question_after_signal(
    tiny_hybrid_pair_320: tuple[TinyHybridQwen35, TinyHybridQwen35],
    frontend_320: ReversibleIQFrontend,
) -> None:
    _, ada = tiny_hybrid_pair_320
    t = np.arange(PAGE_SAMPLES, dtype=np.float64)
    iq = (0.4 * np.exp(1j * 2.0 * math.pi * 0.09 * t)).astype(np.complex64)
    iq_cf = apply_physical_counterfactual(iq, fs_hz=1e6, amp_scale=1.5, delay_samples=64, freq_shift_hz=-180_000.0)
    meta = AcquisitionMetadata(sample_rate_hz=1e6, center_freq_hz=2.45e9)

    with torch.no_grad():
        pre_ids = torch.randint(0, 512, (1, 3))
        sig_emb = frontend_320(iq, meta, out_dtype=torch.bfloat16).float()
        sig_cf_emb = frontend_320(iq_cf, meta, out_dtype=torch.bfloat16).float()

        prefill = torch.cat([ada.get_input_embeddings()(pre_ids), sig_emb], dim=1)
        sig_mask = torch.zeros((1, prefill.shape[1]), dtype=torch.bool)
        sig_mask[0, 3:] = True
        st_pre, lat = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=prefill.shape[1], signal_token_mask=sig_mask)
        with modality_gate_context(st_pre):
            pre_out = ada(inputs_embeds=prefill, use_cache=True)
        base_cache = pre_out["past_key_values"]

        # Clone signal-only cache for two independent unseen EBQ questions without mutating original
        cache_a = copy.deepcopy(base_cache)
        cache_b = copy.deepcopy(base_cache)
        q_a = torch.tensor([[11, 22, 33, 44]])
        q_b = torch.tensor([[91, 92, 93, 94]])

        st_qa, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=4, prev_latched=lat)
        with modality_gate_context(st_qa):
            out_a = ada(input_ids=q_a, past_key_values=cache_a, use_cache=True)
            out_b = ada(input_ids=q_b, past_key_values=cache_b, use_cache=True)
            # Re-verify base_cache wasn't mutated by running q_a again on a fresh clone
            out_a2 = ada(input_ids=q_a, past_key_values=copy.deepcopy(base_cache), use_cache=True)

        assert torch.equal(out_a["logits"], out_a2["logits"])
        assert float((out_a["logits"] - out_b["logits"]).abs().max().item()) > 0.05

        # Counterfactual waveform re-encoded produces distinct logits on the same unseen question q_a
        prefill_cf = torch.cat([ada.get_input_embeddings()(pre_ids), sig_cf_emb], dim=1)
        with modality_gate_context(st_pre):
            cf_cache = ada(inputs_embeds=prefill_cf, use_cache=True)["past_key_values"]
        with modality_gate_context(st_qa):
            out_cf = ada(input_ids=q_a, past_key_values=cf_cache, use_cache=True)
        assert float((out_a["logits"] - out_cf["logits"]).abs().max().item()) > 0.01


def test_t4_03_e2e_stage14b_pass_fallback_and_anti_cheat_audit() -> None:
    pass_res = ga.evaluate_stage14b_gates(_make_passing_stage14b_report())
    assert pass_res["passed"] is True

    fb_rep = _make_passing_stage14b_report()
    fb_rep["primary_families"]["amplitude_ordering"]["both_correct_acc"] = 0.62
    fb_res = ga.evaluate_stage14b_gates(fb_rep)
    assert fb_res["passed"] is False and fb_res["fallback_stage15_adapter_pilot_allowed"] is True

    cheat_rep = _make_passing_stage14b_report()
    cheat_rep["primary_families"]["signed_frequency_offset"]["both_correct_acc"] = 0.0
    cheat_rep["primary_families"]["signed_frequency_offset"]["marginal_acc"] = 0.50
    cheat_res = ga.evaluate_stage14b_gates(cheat_rep)
    assert cheat_res["passed"] is False
    assert "trivial_always_flip_or_constant_collapse" in cheat_res["checks"]["primary_families"]["signed_frequency_offset"]["reasons"]


def test_t4_04_e2e_stage15_4arm_3seed_empirical_selection_and_cheating_traps() -> None:
    # 1. Passing prefix_latched selected empirically
    rep = _make_passing_stage15_report()
    assert ga.evaluate_stage15_gates(rep)["winning_arm"] == "prefix_latched"

    # 2. If ungated genuinely passes all gates while prefix_latched fails, empirical selector catches biased choice
    rep_bias = _make_passing_stage15_report()
    rep_bias["arms"]["ungated"]["retention"]["g0_clean"]["ucb95_acc_loss"] = 0.005
    rep_bias["arms"]["prefix_latched"]["ebq_unseen_trees_lcb95"] = 0.70
    res_bias = ga.evaluate_stage15_gates(rep_bias)
    assert res_bias["passed"] is False
    assert "empirical_selection_mismatch" in res_bias["failed_gates"]
    assert res_bias["winning_arm"] == "ungated"

    # 3. Hiding a failed gate in reported_failed_gates is caught
    rep_hide = _make_passing_stage15_report()
    rep_hide["arms"]["prefix_latched"]["multisource_event_f1"] = 0.74
    rep_hide["reported_failed_gates"] = []
    res_hide = ga.evaluate_stage15_gates(rep_hide)
    assert res_hide["passed"] is False
    assert "hidden_or_mismatched_failed_gates" in res_hide["failed_gates"]


def test_t4_05_e2e_stage16_locked_field_and_dual_blind_adjudication() -> None:
    rng = np.random.default_rng(14405)
    rep = _make_passing_stage16_report()
    # Attach real per-group binary arrays for wideft (24 groups x 6 cases = 144 cases)
    gids = np.repeat([f"dev_g_{i:02d}" for i in range(24)], 6)
    case_ok = rng.binomial(1, 0.86, size=144)
    ctrl_ok = rng.binomial(1, 0.48, size=144)
    boot = ga.grouped_paired_bootstrap(case_ok, ctrl_ok, gids, n_boot=1000, seed=14405)
    assert boot["a_lcb95"] >= 0.70
    rep["sources"]["wideft"]["case_ok"] = case_ok.tolist()
    rep["sources"]["wideft"]["control_ok"] = ctrl_ok.tolist()
    rep["sources"]["wideft"]["group_ids"] = gids.tolist()
    rep["sources"]["wideft"]["scored_cases"] = len(case_ok)
    rep["sources"]["wideft"]["primary_lcb95"] = boot["a_lcb95"]
    rep["sources"]["wideft"]["primary_acc"] = boot["mean_a"]
    rep["sources"]["wideft"]["control_acc"] = boot["mean_b"]

    res = ga.evaluate_stage16_gates(rep)
    assert res["passed"] is True

    # Tampered dual-blind case (unmasked + single source) fails loudly
    rep_bad = copy.deepcopy(rep)
    del rep_bad["sources"]["camras_satnogs"]
    rep_bad["adjudication"]["identities_masked"] = False
    res_bad = ga.evaluate_stage16_gates(rep_bad)
    assert res_bad["passed"] is False
    assert "qualifying_sources=1<2" in res_bad["failed_gates"]
    assert "dual_blind_adjudication" in res_bad["failed_gates"]


def test_t4_06_e2e_repo_hygiene_markdown_links_and_immutability_gate(repo_root: Path) -> None:
    s11_dir = repo_root / "research" / "stage11_pilot"
    before_s11 = ga.snapshot_dir_sha256(s11_dir)

    audit = ga.audit_repo_hygiene_and_immutability(repo_root)
    assert audit["hygiene_hits"] == 0, f"Hygiene hits: {audit['hygiene_details']}"
    assert audit["ci_scan_errors"] == [], f"CI scan errors: {audit['ci_scan_errors']}"
    assert audit["manifests_ok"] is True, f"Manifest errors: {audit['manifest_errors']}"
    assert audit["all_oids_ok"] is True, f"OID errors: {audit['immutable_oids']}"
    assert audit["stage11_untracked_ok"] is True
    assert audit["passed"] is True

    after_s11 = ga.snapshot_dir_sha256(s11_dir)
    assert before_s11 == after_s11


def test_t4_07_q1_ebq_b1_multitoken_singletoken_continuation_and_root_immutability(
    tiny_hybrid_pair_320: tuple[TinyHybridQwen35, TinyHybridQwen35],
    frontend_320: ReversibleIQFrontend,
) -> None:
    """Astra Q1: B=1 EBQ cache fork, multi-token + single-token continuation parity, zero sibling/root mutation."""
    _, ada = tiny_hybrid_pair_320
    t = np.arange(PAGE_SAMPLES, dtype=np.float64)
    iq = (0.35 * np.exp(1j * 2.0 * math.pi * 0.08 * t)).astype(np.complex64)
    meta = AcquisitionMetadata(sample_rate_hz=1e6, center_freq_hz=2.45e9)

    with torch.no_grad():
        pre_ids = torch.tensor([[5, 19, 42]], dtype=torch.long)
        sig_emb = frontend_320(iq, meta, out_dtype=torch.bfloat16).float()
        prefill = torch.cat([ada.get_input_embeddings()(pre_ids), sig_emb], dim=1)
        sig_mask = torch.zeros((1, prefill.shape[1]), dtype=torch.bool)
        sig_mask[0, 3:] = True

        st_root, lat_root = build_causal_gate_mask(
            "prefix_latched", batch_size=1, seq_len=prefill.shape[1], signal_token_mask=sig_mask
        )
        with modality_gate_context(st_root):
            root_out = ada(inputs_embeds=prefill, use_cache=True)
        root_cache = root_out["past_key_values"]
        root_snap = copy.deepcopy(root_cache)

        # Fork A (multi-token then 2 single-token steps) and Fork B (distinct multi-token then 1-token step)
        fork_a = copy.deepcopy(root_cache)
        fork_b = copy.deepcopy(root_cache)
        fork_b_before = copy.deepcopy(fork_b)

        qa_multi = torch.tensor([[101, 102, 103]], dtype=torch.long)
        qa_tok1 = torch.tensor([[104]], dtype=torch.long)
        qa_tok2 = torch.tensor([[105]], dtype=torch.long)
        qb_multi = torch.tensor([[201, 202]], dtype=torch.long)

        st_3, lat_a1 = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=3, prev_latched=lat_root)
        st_1, lat_a2 = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=1, prev_latched=lat_a1)
        st_2, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=2, prev_latched=lat_root)

        # Advance A first, verify fork_b and root_cache untouched
        with modality_gate_context(st_3):
            out_a_m = ada(input_ids=qa_multi, past_key_values=fork_a, use_cache=True)
        fork_a = out_a_m["past_key_values"]
        with modality_gate_context(st_1):
            out_a_t1 = ada(input_ids=qa_tok1, past_key_values=fork_a, use_cache=True)
            fork_a = out_a_t1["past_key_values"]
            out_a_t2 = ada(input_ids=qa_tok2, past_key_values=fork_a, use_cache=True)

        # Verify root_cache and fork_b tensors unchanged
        for l_idx in range(len(root_cache)):
            for t_idx in range(2):
                assert torch.equal(root_cache[l_idx][t_idx], root_snap[l_idx][t_idx])
                assert torch.equal(fork_b[l_idx][t_idx], fork_b_before[l_idx][t_idx])

        # Advance B after A; verify parity when B runs before A from fresh clones
        with modality_gate_context(st_2):
            out_b_1 = ada(input_ids=qb_multi, past_key_values=fork_b, use_cache=True)
        with modality_gate_context(st_2):
            out_b_fresh = ada(input_ids=qb_multi, past_key_values=copy.deepcopy(root_cache), use_cache=True)
        assert torch.equal(out_b_1["logits"], out_b_fresh["logits"])

        # Compare branch A's single-token decode step against fresh prefill with identical chunking
        fresh_a = copy.deepcopy(root_cache)
        with modality_gate_context(st_3):
            fresh_a = ada(input_ids=qa_multi, past_key_values=fresh_a, use_cache=True)["past_key_values"]
        with modality_gate_context(st_1):
            fresh_t1 = ada(input_ids=qa_tok1, past_key_values=fresh_a, use_cache=True)
            fresh_t2 = ada(input_ids=qa_tok2, past_key_values=fresh_t1["past_key_values"], use_cache=True)
        assert torch.equal(out_a_t1["logits"], fresh_t1["logits"])
        assert torch.equal(out_a_t2["logits"], fresh_t2["logits"])
