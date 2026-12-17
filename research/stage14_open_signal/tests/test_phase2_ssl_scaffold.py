"""CPU-only unit, invariance, anti-leakage, dry-run & smoke tests for Phase 2A SSL Scaffold."""
from __future__ import annotations

import json
import math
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
from research.stage14_open_signal import launch_colab_phase2 as launcher_p2
from research.stage14_open_signal import phase2_ssl_data as p2_data
from research.stage14_open_signal import phase2_ssl_pretrain as p2_pre
from research.stage14_open_signal.colab_utils import assert_zero_active_before_start
from research.stage14_open_signal.iq_frontend import (
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    STFT_SCALES,
    TOTAL_PAGE_TOKENS,
)
from research.stage14_open_signal.phase1_legibility_probe import _build_c5_templates
from research.stage14_open_signal.phase2_relational_encoder import (
    ComplexRelationalEncoder,
    Phase2ProtectedRelationalFrontend,
    heisenberg_weyl_apply,
    heisenberg_weyl_compose,
)
from research.stage14_open_signal.public_datasets import (
    CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS,
    CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS,
    CAMRAS_OVERPASS_CATALOG,
    get_camras_confirmatory_test_assets,
)

_OWNED_FILES = [
    _REPO_ROOT / "research" / "stage14_open_signal" / "configs" / "phase2_ssl_screen.json",
    _REPO_ROOT / "research" / "stage14_open_signal" / "phase2_ssl_data.py",
    _REPO_ROOT / "research" / "stage14_open_signal" / "phase2_ssl_pretrain.py",
    _REPO_ROOT / "research" / "stage14_open_signal" / "launch_colab_phase2.py",
    _REPO_ROOT / "research" / "stage14_open_signal" / "tests" / "test_phase2_ssl_scaffold.py",
]

_GATED_UNMODIFIED_FILES = [
    "research/stage14_open_signal/iq_frontend.py",
    "research/stage14_open_signal/phase1_legibility_probe.py",
    "research/stage14_open_signal/phase1_option_a_probe.py",
    "research/stage14_open_signal/phase2_relational_encoder.py",
    "research/stage14_open_signal/public_datasets.py",
    "research/stage14_open_signal/analytic_sim.py",
    "research/stage14_open_signal/atomic_suite.py",
    "research/stage14_open_signal/colab_utils.py",
]


# ---------------------------------------------------------------------------
# 1. CPU-Import Safety, Zero Mutation of Gated Files & Hygiene
# ---------------------------------------------------------------------------


def test_cpu_import_safety_non_mutation_and_hygiene() -> None:
    script = (
        "import os, sys\n"
        "os.environ['KMP_DUPLICATE_LIB_OK'] = 'TRUE'\n"
        "for mod in ('transformers', 'peft', 'fla', 'modal', 'scripts'):\n"
        "    sys.modules[mod] = None\n"
        f"sys.path.insert(0, {_REPO_ROOT.as_posix()!r})\n"
        "import research.stage14_open_signal.phase2_ssl_data as d\n"
        "import research.stage14_open_signal.phase2_ssl_pretrain as p\n"
        "import research.stage14_open_signal.launch_colab_phase2 as l\n"
        "assert hasattr(d, 'CleanRealRFTrainMixer')\n"
        "assert hasattr(p, 'Phase2U1ConsistentMAEDecoder')\n"
        "assert hasattr(l, 'L4_ONLY_POOLS')\n"
        "print('PHASE2A_CPU_IMPORT_OK')\n"
    )
    cp = subprocess.run([sys.executable, "-I", "-c", script], capture_output=True, text=True, check=False)
    assert cp.returncode == 0, f"Isolated import failed:\nSTDOUT:{cp.stdout}\nSTDERR:{cp.stderr}"
    assert "PHASE2A_CPU_IMPORT_OK" in cp.stdout

    cp_git = subprocess.run(
        ["git", "diff", "--", *_GATED_UNMODIFIED_FILES],
        cwd=str(_REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp_git.returncode == 0
    assert cp_git.stdout.strip() == "", f"Existing gated file modified:\n{cp_git.stdout}"

    hyg = check_hygiene(_OWNED_FILES, repo_root=_REPO_ROOT)
    assert hyg["hygiene_hits"] == 0, f"Hygiene violations: {hyg['hits']}"


# ---------------------------------------------------------------------------
# 2. Disjoint Namespaces (17 Splits), Multi-Regime Data & Signal-Independent Mask
# ---------------------------------------------------------------------------


def test_disjoint_phase2_namespaces_and_multiregime_parent_generation() -> None:
    audit = p2_data.audit_phase2_ssl_split_disjointness()
    assert audit["passed"] is True, audit
    assert audit["existing_splits_count"] == 18
    assert audit["phase2_splits_count"] == 3
    assert audit["total_splits_audited"] == 21
    assert audit["dict_key_collisions"] == {}
    assert audit["multi_split_leakage_passed"] is True

    # Negative collision test: duplicate raw split key must fail closed
    colliding_eval = {
        "phase2_ssl_train": {
            "seed_base": 9_999_001,
            "pg_prefix": "syn_coll",
            "pid_prefix": "p_coll",
            "fs_pool": (99_000.0,),
            "fc_pool": (999_000_000.0,),
        }
    }
    bad_audit = p2_data.audit_phase2_ssl_split_disjointness(phase2_eval_namespaces=colliding_eval)
    assert bad_audit["passed"] is False
    assert "phase2_ssl_train" in bad_audit["dict_key_collisions"]

    # Test both parent lengths L in {8192, 15360} and all 11 scene regimes
    b0 = p2_data.generate_phase2_ssl_parent_batch(step_idx=0, batch_size=11, seed=2141000)
    b1 = p2_data.generate_phase2_ssl_parent_batch(step_idx=1, batch_size=11, seed=2141000)
    assert b0["x_parent"].shape == (11, 8192)
    assert b1["x_parent"].shape == (11, 15360)
    assert set(b0["regimes"]) == set(p2_data.PHASE2_SCENE_REGIMES)
    assert bool(b0["is_noise_only"].any().item())
    assert bool((~b0["is_noise_only"]).any().item())

    # Deterministic repeatability across matched arms
    b0_rep = p2_data.generate_phase2_ssl_parent_batch(step_idx=0, batch_size=11, seed=2141000)
    assert torch.equal(b0["x_parent"], b0_rep["x_parent"])
    assert torch.equal(b0["valid_samples"], b0_rep["valid_samples"])

    # Signal-independent mask generator & deterministic HW tuples
    m_a = p2_data.sample_signal_independent_parent_mask(4, 15360, 12345)
    m_b = p2_data.sample_signal_independent_parent_mask(4, 15360, 12345)
    assert m_a.dtype == torch.bool and m_a.shape == (4, 15360)
    assert torch.equal(m_a, m_b)
    assert bool(m_a.any().item()) and bool((~m_a).any().item())

    hw_a = p2_data.sample_heisenberg_weyl_transform_tuples(step_idx=3, batch_size=8, seed=2141700, parent_len=8192)
    hw_b = p2_data.sample_heisenberg_weyl_transform_tuples(step_idx=3, batch_size=8, seed=2141700, parent_len=8192)
    assert len(hw_a) == 8
    assert any(not t.is_coherent for t in hw_a)
    assert any(t.is_coherent for t in hw_a)
    for ta, tb in zip(hw_a, hw_b):
        assert (ta.phi1, ta.nu1, ta.d1, ta.phi2, ta.nu2, ta.d2, ta.gain_scale, ta.is_coherent) == (
            tb.phi1, tb.nu1, tb.d1, tb.phi2, tb.nu2, tb.d2, tb.gain_scale, tb.is_coherent
        )
        assert torch.equal(ta.m_src, tb.m_src)


# ---------------------------------------------------------------------------
# 3. U(1) Gauge Invariance of EM-MAE Loss & Pre-Norm Hidden-Mutation Invariance
# ---------------------------------------------------------------------------


def test_u1_mae_gauge_invariance_noise_floor_and_prenorm_hidden_mutation() -> None:
    torch.manual_seed(24010)
    legacy = ReversibleIQFrontend(hidden_size=1024, beta_init=0.655775, seed=14001).eval()
    rel = ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer", seed=24101).eval()
    fe = Phase2ProtectedRelationalFrontend(legacy, relational_encoder=rel, rho=0.5, d_rel=192, orth_mode="joint").eval()
    dec = p2_pre.Phase2U1ConsistentMAEDecoder(d_rel=192, decoder_hidden=128).eval()

    batch = p2_data.generate_phase2_ssl_parent_batch(step_idx=1, batch_size=6, seed=2141000, parent_len_override=15360)
    xp = batch["x_parent"]
    vs = batch["valid_samples"]
    metas = batch["metadata"]
    is_noise = batch["is_noise_only"]
    keep = p2_data.sample_signal_independent_parent_mask(6, 15360, 7777)

    # A. Pre-norm hidden-mutation bitwise invariance (mutate ~keep by 1e4!)
    xp_mut = xp.clone()
    xp_mut[~keep] = xp_mut[~keep] + complex(1e4, -7e3)

    s_orig = p2_pre.prepare_masked_parent_batch(xp, keep, metadata_list=metas, valid_samples=vs)
    s_mut = p2_pre.prepare_masked_parent_batch(xp_mut, keep, metadata_list=metas, valid_samples=vs)
    assert torch.equal(s_orig["x_vis_pages"], s_mut["x_vis_pages"])
    assert torch.equal(s_orig["keep_pages"], s_mut["keep_pages"])
    assert s_orig["metadata_pages"] == s_mut["metadata_pages"]
    assert not torch.equal(s_orig["target_pages"], s_mut["target_pages"])

    with torch.inference_mode():
        tok1, h1, _ = fe.forward_pages_with_summaries(
            s_orig["x_vis_pages"], s_orig["metadata_pages"], sample_valid_mask=s_orig["keep_pages"], out_dtype=torch.float32
        )
        tok2, h2, _ = fe.forward_pages_with_summaries(
            s_mut["x_vis_pages"], s_mut["metadata_pages"], sample_valid_mask=s_mut["keep_pages"], out_dtype=torch.float32
        )
        assert h1 is not None and h2 is not None
        assert torch.equal(tok1, tok2)
        assert torch.equal(h1, h2)

        mae_orig = dec.compute_masked_loss(
            h1, s_orig["target_pages"], s_orig["target_mask_pages"], s_orig["valid_mask_pages"], is_noise_only=is_noise
        )
        mae_mut = dec.compute_masked_loss(
            h2, s_mut["target_pages"], s_mut["target_mask_pages"], s_mut["valid_mask_pages"], is_noise_only=is_noise
        )
        # Supervised targets & loss MUST change when hidden samples are mutated
        assert abs(float(mae_orig["loss"].item()) - float(mae_mut["loss"].item())) > 1e-2

        # B. U(1) global phase invariance across all 3 STFT_SCALES = (64, 256, 1024)
        thetas = torch.tensor([0.37, -1.91, math.pi, -0.5, 2.41, -2.99], dtype=torch.float32).unsqueeze(-1)
        xp_rot = xp * torch.complex(torch.cos(thetas), torch.sin(thetas))
        s_rot = p2_pre.prepare_masked_parent_batch(xp_rot, keep, metadata_list=metas, valid_samples=vs)
        _, h_rot, _ = fe.forward_pages_with_summaries(
            s_rot["x_vis_pages"], s_rot["metadata_pages"], sample_valid_mask=s_rot["keep_pages"], out_dtype=torch.float32
        )
        assert h_rot is not None
        mae_rot = dec.compute_masked_loss(
            h_rot, s_rot["target_pages"], s_rot["target_mask_pages"], s_rot["valid_mask_pages"], is_noise_only=is_noise
        )
        assert abs(float(mae_orig["loss"].item()) - float(mae_rot["loss"].item())) < 2e-5
        assert set(mae_orig["per_scale_pow_loss"].keys()) == {str(s) for s in STFT_SCALES}
        assert mae_orig["pred_std"] > 1e-4
        assert float(h1.std(dim=0).mean().item()) > 1e-4

        # C. Thermal-noise conditional error floor logging check
        noise_batch = p2_data.generate_phase2_ssl_parent_batch(step_idx=0, batch_size=11, seed=2141000)
        k_n = p2_data.sample_signal_independent_parent_mask(11, 8192, 999)
        s_n = p2_pre.prepare_masked_parent_batch(
            noise_batch["x_parent"], k_n, metadata_list=noise_batch["metadata"], valid_samples=noise_batch["valid_samples"]
        )
        _, h_n, _ = fe.forward_pages_with_summaries(
            s_n["x_vis_pages"], s_n["metadata_pages"], sample_valid_mask=s_n["keep_pages"], out_dtype=torch.float32
        )
        assert h_n is not None
        mae_n = dec.compute_masked_loss(
            h_n, s_n["target_pages"], s_n["target_mask_pages"], s_n["valid_mask_pages"], is_noise_only=noise_batch["is_noise_only"]
        )
        assert mae_n["n_noise_items"] == 1
        assert mae_n["noise_floor_mae_loss"] > 0.0


# ---------------------------------------------------------------------------
# 4. Heisenberg-Weyl g1 o g2 == g12 Pre-Forward Crop & Cross-Window Coherence
# ---------------------------------------------------------------------------


def test_heisenberg_weyl_crop_loss_and_incoherent_negative_skipping() -> None:
    from research.stage14_open_signal.phase2_relational_encoder import (
        heisenberg_weyl_3mask_intersection,
        heisenberg_weyl_consistency_loss,
    )

    torch.manual_seed(24020)
    enc = ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer", seed=24101).eval()

    batch = p2_data.generate_phase2_ssl_parent_batch(step_idx=0, batch_size=4, seed=2141000, parent_len_override=8192)
    xp = batch["x_parent"]
    vs = batch["valid_samples"]
    metas = batch["metadata"]

    # 0. readout_summaries_from_backbone exact bitwise parity with encoder(...)
    bb_chk = enc.encode_backbone(xp.unsqueeze(1), metadata_pages=[[m] for m in metas])
    h_bb = p2_pre.readout_summaries_from_backbone(enc, bb_chk)
    with torch.inference_mode():
        h_fwd = enc(xp.unsqueeze(1), metadata_pages=[[m] for m in metas])
    assert torch.equal(h_bb, h_fwd)
    assert float((h_bb - h_fwd).abs().max().item()) == 0.0

    # 1. Exact identity gives 0.0 loss
    m_full = torch.ones((4, 8192), dtype=torch.bool)
    with torch.inference_mode():
        id_res = p2_pre.compute_pair_hw_encoder_consistency(enc, xp, m_full, xp, m_full, metadata_list=metas)
    assert id_res["empty_support"] is False
    assert float(id_res["loss"].item()) < 1e-10

    # 1b. Exact U(1) covariance (d=0, nu=0, gain=1) on Z/R/h
    hw_u1 = [
        p2_data.HeisenbergWeylTransformTuple(
            phi1=0.91, nu1=0.0, d1=0, phi2=0.0, nu2=0.0, d2=0,
            gain_scale=1.0, m_src=m_full[0], m_mid=m_full[0], m_out=m_full[0], is_coherent=True,
        )
        for _ in range(4)
    ]
    with torch.inference_mode():
        x_rot = torch.stack([heisenberg_weyl_apply(xp[i], 0.91, 0.0, 0) for i in range(4)], dim=0)
        u1_pair = p2_pre.compute_pair_hw_encoder_consistency(enc, xp, m_full, x_rot, m_full, metadata_list=metas)
    assert float(u1_pair["loss_r"].item()) < 1e-5
    assert float(u1_pair["loss_h"].item()) < 1e-5

    # 2. Exact g1 o g2 == g12 waveform identity (< 1e-10) AND non-vacuous untrained encoder hw_loss / xwin_loss (> 1e-3) + grad norms (> 1e-3)
    hw_tuples = p2_data.sample_heisenberg_weyl_transform_tuples(step_idx=0, batch_size=4, seed=2141700, parent_len=8192)
    hw_exact = [
        p2_data.HeisenbergWeylTransformTuple(
            phi1=t.phi1, nu1=t.nu1, d1=t.d1, phi2=t.phi2, nu2=t.nu2, d2=t.d2,
            gain_scale=t.gain_scale, m_src=t.m_src, m_mid=t.m_mid, m_out=t.m_out, is_coherent=True,
        )
        for t in hw_tuples
    ]
    # Verify g1 o g2 == g12 waveform identity explicitly
    for b_i, t_b in enumerate(hw_exact):
        x_m = heisenberg_weyl_apply(xp[b_i], t_b.phi2, t_b.nu2, t_b.d2, src_mask=t_b.m_src, out_mask=t_b.m_mid)
        x_c = heisenberg_weyl_apply(x_m, t_b.phi1, t_b.nu1, t_b.d1, src_mask=t_b.m_mid, out_mask=t_b.m_out)
        p12, n12, d12 = heisenberg_weyl_compose(t_b.phi1, t_b.nu1, t_b.d1, t_b.phi2, t_b.nu2, t_b.d2)
        x_d = heisenberg_weyl_apply(xp[b_i], p12, n12, d12, src_mask=t_b.m_src, out_mask=t_b.m_out)
        v_b = heisenberg_weyl_3mask_intersection(t_b.m_src, t_b.m_mid, t_b.m_out, t_b.d1, t_b.d2)
        wf_chk = heisenberg_weyl_consistency_loss(x_c, x_d, v_b)
        assert float(wf_chk["loss"].item()) < 1e-10

    enc_train = ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer", seed=24101).train()
    op_res = p2_pre.compute_encoder_hw_and_xwin_losses(enc_train, xp, vs, hw_exact, metadata_list=metas)
    assert op_res["hw_empty_support"] is False
    assert op_res["hw_waveform_comp_err"] < 1e-5
    assert float(op_res["hw_loss"].item()) > 1e-3
    assert float(op_res["hw_loss_gain"].item()) > 1e-3
    assert op_res["coherent_count"] == 4
    assert op_res["incoherent_skipped_count"] == 0
    assert float(op_res["xwin_loss"].item()) > 1e-3

    # Non-vacuity gradient check on untrained encoder
    enc_train.zero_grad(set_to_none=True)
    op_res["hw_loss"].backward(retain_graph=True)
    grad_hw = math.sqrt(sum(float(p.grad.detach().pow(2).sum().item()) for p in enc_train.parameters() if p.grad is not None))
    enc_train.zero_grad(set_to_none=True)
    op_res["xwin_loss"].backward()
    grad_xwin = math.sqrt(sum(float(p.grad.detach().pow(2).sum().item()) for p in enc_train.parameters() if p.grad is not None))
    assert grad_hw > 1e-3, f"Vacuous hw_loss gradient: {grad_hw}"
    assert grad_xwin > 1e-3, f"Vacuous xwin_loss gradient: {grad_xwin}"

    # Perturb nu or d on direct branch -> strictly nonzero hw_loss
    t0 = hw_exact[0]
    phi12, nu12, d12 = heisenberg_weyl_compose(t0.phi1, t0.nu1, t0.d1, t0.phi2, t0.nu2, t0.d2)
    x_mid = heisenberg_weyl_apply(xp[0], t0.phi2, t0.nu2, t0.d2, src_mask=t0.m_src, out_mask=t0.m_mid)
    x_comp = heisenberg_weyl_apply(x_mid, t0.phi1, t0.nu1, t0.d1, src_mask=t0.m_mid, out_mask=t0.m_out)
    x_wrong_nu = heisenberg_weyl_apply(xp[0], phi12, nu12 + 0.04, d12, src_mask=t0.m_src, out_mask=t0.m_out)
    x_wrong_d = heisenberg_weyl_apply(xp[0], phi12, nu12, d12 + 128, src_mask=t0.m_src, out_mask=t0.m_out)

    v0 = heisenberg_weyl_3mask_intersection(t0.m_src, t0.m_mid, t0.m_out, t0.d1, t0.d2)
    with torch.inference_mode():
        res_wnu = p2_pre.compute_pair_hw_encoder_consistency(
            enc, x_comp.unsqueeze(0), v0.unsqueeze(0), x_wrong_nu.unsqueeze(0), v0.unsqueeze(0)
        )
        res_wd = p2_pre.compute_pair_hw_encoder_consistency(
            enc, x_comp.unsqueeze(0), v0.unsqueeze(0), x_wrong_d.unsqueeze(0), v0.unsqueeze(0)
        )
    assert float(res_wnu["loss"].item()) > 1e-3
    assert float(res_wd["loss"].item()) > 1e-3

    # 3. Incoherent negatives (is_coherent=False) skip phase coherence loss (xwin_loss == 0.0)
    hw_incoh = [
        p2_data.HeisenbergWeylTransformTuple(
            phi1=t.phi1, nu1=t.nu1, d1=t.d1, phi2=t.phi2, nu2=t.nu2, d2=t.d2,
            gain_scale=t.gain_scale, m_src=t.m_src, m_mid=t.m_mid, m_out=t.m_out, is_coherent=False,
        )
        for t in hw_tuples
    ]
    with torch.inference_mode():
        incoh_res = p2_pre.compute_encoder_hw_and_xwin_losses(enc, xp, vs, hw_incoh, metadata_list=metas)
    assert incoh_res["incoherent_skipped_count"] == 4
    assert incoh_res["coherent_count"] == 0
    assert float(incoh_res["xwin_loss"].item()) == 0.0

    # 4. Empty support returns 0.0 cleanly with empty_support=True
    m_empty = torch.zeros((1, 8192), dtype=torch.bool)
    empty_res = p2_pre.compute_pair_hw_encoder_consistency(enc, xp[:1], m_empty, xp[:1], m_empty)
    assert empty_res["empty_support"] is True
    assert float(empty_res["loss"].item()) == 0.0

    # 5. FP32 numerical island wrapper preserves state_dict keys and runs idempotently
    legacy = ReversibleIQFrontend(hidden_size=1024, beta_init=0.655775, seed=14001).eval()
    fe = Phase2ProtectedRelationalFrontend(legacy, relational_encoder=enc, rho=0.5, d_rel=192, orth_mode="joint").eval()
    sd_keys_before = set(fe.state_dict().keys())
    wrapped_1 = p2_pre.install_phase2_fp32_numerical_islands(fe, torch.device("cpu"))
    wrapped_2 = p2_pre.install_phase2_fp32_numerical_islands(fe, torch.device("cpu"))
    assert len(wrapped_1) >= 20
    assert wrapped_2 == []
    assert set(fe.state_dict().keys()) == sd_keys_before
    assert getattr(fe.relational_encoder.stem_gate.forward, "_phase2_fp32_island_wrapped", False) is True


# ---------------------------------------------------------------------------
# 5. Budget Parity, Receptive Field < Promo Spacing & Parameter-Count Parity
# ---------------------------------------------------------------------------


def test_equal_exposure_budget_receptive_field_and_parameter_parity() -> None:
    cfg = p2_pre.load_phase2_ssl_config()
    tr = cfg["training"]
    arch = cfg["architecture"]

    assert int(tr["total_steps"]) == 2048
    assert int(tr["tiles_per_step"]) == 32
    assert int(tr["exposures_per_arm"]) == 65536
    assert int(tr["total_steps"]) * int(tr["tiles_per_step"]) == 65536
    assert bool(tr["allow_tf32"]) is False
    assert float(arch["rho"]) == 0.5
    assert str(arch["orth_mode"]) == "joint"
    assert int(arch["r_loc"]) == 3

    for step_key in ("step1", "step2", "step3", "step4", "seed2"):
        assert int(cfg["screen_steps"][step_key]["exposures_per_trained_arm"]) == 65536

    # Verify local_only 4-layer receptive field < ALL phase1_promotion C5 pulse spacings
    rf_patches = int(arch["num_blocks"]) * int(arch["r_loc"])
    rf_samples = rf_patches * int(arch["patch_samples"])
    assert rf_patches == 12
    assert rf_samples == 1536

    promo_c5_tpls = _build_c5_templates("phase1_promotion")
    min_promo_gap = min(on_2 - off_1 for _, off_1, on_2, _ in promo_c5_tpls)
    assert min_promo_gap >= 2688
    assert min_promo_gap // int(arch["patch_samples"]) >= 21
    assert rf_samples < min_promo_gap

    # Verify exact trainable parameter parity between global_4layer and local_only
    enc_global = ComplexRelationalEncoder(d_rel=int(arch["d_rel"]), r_loc=int(arch["r_loc"]), encoder_mode="global_4layer")
    enc_local = ComplexRelationalEncoder(d_rel=int(arch["d_rel"]), r_loc=int(arch["r_loc"]), encoder_mode="local_only")
    p_global = sum(p.numel() for p in enc_global.parameters() if p.requires_grad)
    p_local = sum(p.numel() for p in enc_local.parameters() if p.requires_grad)
    assert p_global == p_local


# ---------------------------------------------------------------------------
# 6. 80/20 Clean Real-RF Zero-Leakage & Negative Contamination Injection Tests
# ---------------------------------------------------------------------------


def test_clean_80_20_real_rf_zero_leakage_and_negative_rejection(tmp_path: Path) -> None:
    clean_train_ids = set(p2_data.get_clean_phase2_train_real_rf_asset_ids())
    conf_test_ids = set(get_camras_confirmatory_test_assets())
    obs_to_utc = dict(CAMRAS_OVERPASS_CATALOG)

    # Zero overlap with ALL 29 confirmatory clusters, 15 exposed clusters, 31 conflict clusters, madrid, loradar, csi
    assert len(clean_train_ids) >= 133
    assert clean_train_ids.isdisjoint(conf_test_ids)
    for aid in clean_train_ids:
        assert "madrid_adsb" not in aid.lower()
        assert "loradar" not in aid.lower()
        assert "csi" not in aid.lower()
        if aid.startswith("camras_satnogs_"):
            oid = aid[len("camras_satnogs_") :]
            assert oid not in CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS
            assert obs_to_utc[oid] not in CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS

    # Build offline mock archives and test CleanRealRFTrainMixer
    mock_dir = tmp_path / "mock_real_rf"
    mock_info = p2_data.build_mock_real_rf_archive_dir(mock_dir, pages_per_asset=3)
    mixer = p2_data.CleanRealRFTrainMixer(
        train_asset_ids=mock_info["train_assets"],
        dev_asset_ids=mock_info["dev_assets"],
        local_real_dir=mock_dir,
        allow_remote_fetch=False,
        total_steps=2048,
        tiles_per_step=32,
        real_rf_mix_ratio=0.20,
    )
    assert mixer.train_audit["zero_overlap_passed"] is True
    assert mixer.cross_split_overlap_audit["zero_overlap_passed"] is True

    sched = mixer.exposure_schedule_summary()
    assert sched["total_exposures"] == 65536
    assert sched["real_exposures"] == round(0.20 * 65536)  # 13107
    assert sched["synthetic_exposures"] == 65536 - 13107    # 52429

    mix_b = mixer.sample_mixed_parent_batch(step_idx=0, batch_size=32)
    assert mix_b["x_parent"].shape[0] == 32
    assert mix_b["real_count"] + mix_b["synth_count"] == 32
    assert int(mix_b["is_real_rf"].sum().item()) == mix_b["real_count"]

    # Same-parent multi-page concatenation check for L=15360 (pages_per_asset=3)
    mix_long = mixer.sample_mixed_parent_batch(step_idx=1, batch_size=32, lengths=(15360,))
    assert mix_long["parent_len"] == 15360
    for idx_r in range(32):
        if bool(mix_long["is_real_rf"][idx_r].item()):
            assert int(mix_long["valid_samples"][idx_r].item()) == 15360

    # Cross-asset non-concatenation check when pages_per_asset=1 across CAMRAS (48 kHz) & CTTC (2 MHz)
    mock_single_dir = tmp_path / "mock_real_rf_single_page"
    mock_single_info = p2_data.build_mock_real_rf_archive_dir(mock_single_dir, pages_per_asset=1)
    mixer_single = p2_data.CleanRealRFTrainMixer(
        train_asset_ids=mock_single_info["train_assets"],
        dev_asset_ids=mock_single_info["dev_assets"],
        local_real_dir=mock_single_dir,
        allow_remote_fetch=False,
        total_steps=2048,
        tiles_per_step=32,
        real_rf_mix_ratio=0.50,
    )
    assert mixer_single._multipage_pair_indices == ()
    mix_single_long = mixer_single.sample_mixed_parent_batch(step_idx=1, batch_size=32, lengths=(15360,))
    assert mix_single_long["real_count"] > 0
    for idx_r in range(32):
        if bool(mix_single_long["is_real_rf"][idx_r].item()):
            assert int(mix_single_long["valid_samples"][idx_r].item()) <= PAGE_SAMPLES
            assert torch.equal(
                mix_single_long["x_parent"][idx_r, PAGE_SAMPLES:],
                torch.zeros_like(mix_single_long["x_parent"][idx_r, PAGE_SAMPLES:]),
            )

    dev_b = mixer.get_dev_transfer_batch(batch_size=8)
    assert dev_b["x_parent"].shape == (8, PAGE_SAMPLES)
    assert dev_b["split"] == "phase2_ssl_dev"

    # Negative injection tests: fail-closed on ANY contaminated asset
    sample_conf_test = sorted(conf_test_ids)[0]
    sample_exposed = f"camras_satnogs_{sorted(CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS)[0]}"
    conflict_utc = sorted(CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS)[0]
    sample_conflict = next(
        f"camras_satnogs_{oid}" for oid, utc in CAMRAS_OVERPASS_CATALOG if utc == conflict_utc
    )
    for bad_aid in (
        sample_conf_test,
        sample_exposed,
        sample_conflict,
        "madrid_adsb_sigmf_data",
        "loradar_part001",
        "intel_multix_csi_walk",
    ):
        with pytest.raises((ValueError, RuntimeError)):
            p2_data.validate_clean_phase2_real_rf_asset_ids([bad_aid], expected_split="train")


# ---------------------------------------------------------------------------
# 7. Zero Task Heads, Stripped Decoder Audit & power_only BF16 Equality
# ---------------------------------------------------------------------------


def test_export_audit_zero_task_heads_and_power_only_bf16_equality(tmp_path: Path) -> None:
    legacy = ReversibleIQFrontend(hidden_size=1024, beta_init=0.655775, seed=14001).eval()
    rel = ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer", seed=24101).eval()
    fe = Phase2ProtectedRelationalFrontend(legacy, relational_encoder=rel, rho=0.5, d_rel=192, orth_mode="joint").eval()

    ckpt_p = tmp_path / "phase2_exported.pt"
    p2_pre.export_phase2_encoder_checkpoint(
        fe,
        ckpt_p,
        arm_name="global_recon_plus_op",
        step_name="step2",
        seed=24101,
        exposures=65536,
        stage14b_sha256="synthetic_smoke_legacy",
    )
    audit = p2_pre.audit_exported_phase2_checkpoint(
        ckpt_p,
        expected_stage14b_sha256=None,
        legacy_frontend_override=legacy,
    )
    assert audit["passed"] is True
    assert audit["zero_task_heads"] is True
    assert audit["auxiliary_decoder_stripped"] is True
    assert audit["power_only_relation_calls"] == 0
    assert audit["power_only_orth_mix_calls"] == 0
    assert audit["power_only_c5_bf16_equal"] is True
    assert audit["protected_raw_meta_bf16_equal"] is True

    # Negative audit test: injecting a forbidden mae_decoder key must fail loudly
    bad_ckpt = tmp_path / "phase2_bad_with_decoder.pt"
    payload = torch.load(ckpt_p, map_location="cpu", weights_only=True)
    payload["relational_encoder_state_dict"]["mae_decoder.weight"] = torch.zeros(1)
    torch.save(payload, bad_ckpt)
    with pytest.raises(RuntimeError, match="forbidden"):
        p2_pre.audit_exported_phase2_checkpoint(bad_ckpt, expected_stage14b_sha256=None, legacy_frontend_override=legacy)


# ---------------------------------------------------------------------------
# 8. Colab L4 Launcher --dry-run, Billing Guard & 2-Step CPU Smoke + Resume Parity
# ---------------------------------------------------------------------------


def test_colab_l4_launcher_dry_run_and_billing_guard(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # 1. Verify L4_ONLY_POOLS & zero T4
    assert len(launcher_p2.L4_ONLY_POOLS) == 1
    assert launcher_p2.L4_ONLY_POOLS[0][0] == "L4"
    assert all("T4" not in str(p).upper() for p in launcher_p2.L4_ONLY_POOLS)

    # 2. Mocked CLI guard: Active assignments: 0 passes, Active assignments: 1 rejects
    monkeypatch.setattr(
        "research.stage14_open_signal.colab_utils.run_cmd",
        lambda cmd, **kw: subprocess.CompletedProcess(
            cmd, 0, stdout="Current balance: 2511.64 compute units\nUsage rate: 0.00/hr\nActive assignments: 0\n", stderr=""
        ),
    )
    out_u = assert_zero_active_before_start("colab")
    assert "Active assignments: 0" in out_u

    # Run launcher --dry-run with live usage check against mocked zero-billing CLI
    out_dir = tmp_path / "dry_out"
    rc = launcher_p2.main(
        [
            "--repo-root", str(_REPO_ROOT),
            "--out-dir", str(out_dir),
            "--step", "eval",
            "--verify-live-usage",
            "--dry-run",
        ]
    )
    assert rc == 0
    dry_rep = json.loads((out_dir / "phase2_launcher_dry_run.json").read_text(encoding="utf-8"))
    assert dry_rep["pools"] == ["L4"]
    assert dry_rep["no_t4_enforced"] is True
    assert dry_rep["billing_guard_checked"] is True
    assert dry_rep["gpu_launched"] is False
    assert dry_rep["remote_module"] == "research.stage14_open_signal.phase2_eval"
    assert "--candidate-ckpt" in dry_rep["remote_argv"]
    assert "--candidate-seed2-ckpt" in dry_rep["remote_argv"]
    assert "--promo-pairs" in dry_rep["remote_argv"]

    # Explicit --candidate-ckpt + --candidate-seed2-ckpt forwarding
    out_dir_both = tmp_path / "dry_out_both"
    rc_both = launcher_p2.main(
        [
            "--repo-root", str(_REPO_ROOT),
            "--out-dir", str(out_dir_both),
            "--step", "eval",
            "--candidate-ckpt", "custom_s1.pt",
            "--candidate-seed2-ckpt", "custom_s2.pt",
            "--dry-run",
        ]
    )
    assert rc_both == 0
    dry_both = json.loads((out_dir_both / "phase2_launcher_dry_run.json").read_text(encoding="utf-8"))
    assert "custom_s1.pt" in dry_both["remote_argv"]
    assert "custom_s2.pt" in dry_both["remote_argv"]

    # Explicit --candidate-ckpt without --candidate-seed2-ckpt or --skip-seed2 must fail fast
    with pytest.raises(ValueError, match="candidate-seed2-ckpt"):
        launcher_p2.main(
            [
                "--repo-root", str(_REPO_ROOT),
                "--out-dir", str(tmp_path / "dry_err"),
                "--step", "eval",
                "--candidate-ckpt", "only_s1.pt",
                "--dry-run",
            ]
        )

    # --skip-seed2 forwards --skip-seed2 cleanly
    out_dir_skip = tmp_path / "dry_out_skip"
    rc_skip = launcher_p2.main(
        [
            "--repo-root", str(_REPO_ROOT),
            "--out-dir", str(out_dir_skip),
            "--step", "eval",
            "--candidate-ckpt", "only_s1.pt",
            "--skip-seed2",
            "--dry-run",
        ]
    )
    assert rc_skip == 0
    dry_skip = json.loads((out_dir_skip / "phase2_launcher_dry_run.json").read_text(encoding="utf-8"))
    assert "--skip-seed2" in dry_skip["remote_argv"]
    assert "--candidate-seed2-ckpt" not in dry_skip["remote_argv"]

    # Live --step eval pre-GPU validation fails BEFORE ColabBF16Session when local ckpt is missing
    def _fail_if_session_called(*args: Any, **kwargs: Any) -> Any:
        raise AssertionError("ColabBF16Session should not be instantiated when local candidate ckpt is missing")

    monkeypatch.setattr(launcher_p2, "ColabBF16Session", _fail_if_session_called)
    with pytest.raises(FileNotFoundError):
        launcher_p2.main(
            [
                "--repo-root", str(_REPO_ROOT),
                "--out-dir", str(tmp_path / "live_missing"),
                "--step", "eval",
                "--candidate-ckpt", str(tmp_path / "does_not_exist_s1.pt"),
                "--candidate-seed2-ckpt", str(tmp_path / "does_not_exist_s2.pt"),
            ]
        )

    # Active assignments: 1 must raise RuntimeError
    monkeypatch.setattr(
        "research.stage14_open_signal.colab_utils.run_cmd",
        lambda cmd, **kw: subprocess.CompletedProcess(
            cmd, 0, stdout="Usage rate: 2.10/hr\nActive assignments: 1\n", stderr=""
        ),
    )
    with pytest.raises(RuntimeError, match="Refusing to start"):
        assert_zero_active_before_start("colab")


def test_two_step_cpu_smoke_and_checkpoint_resume_parity(tmp_path: Path) -> None:
    cfg = p2_pre.load_phase2_ssl_config()

    # Run 2-step uninterrupted CPU smoke at D=1024
    out_full = tmp_path / "out_full"
    ckpt_full = tmp_path / "ckpt_full"
    res_full = p2_pre.train_phase2_ssl_arm(
        arm_name="global_recon_plus_op",
        step_name="step2",
        encoder_mode="global_4layer",
        lane_mode="relational",
        rho=0.5,
        use_mae=True,
        use_op_losses=True,
        use_real_rf_mix=False,
        cfg=cfg,
        encoder_seed=24101,
        stage14b_ckpt_path=None,
        output_dir=out_full,
        ckpt_dir=ckpt_full,
        device=torch.device("cpu"),
        total_steps_override=2,
        batch_size_override=2,
        hidden_size_override=1024,
        calib_batches_override=1,
        resume=False,
    )
    assert res_full["exposures"] == 4
    assert res_full["final_diagnostics"]["collapsed"] is False
    assert res_full["final_diagnostics"]["coord_shuffle_delta"] > 1e-4
    assert res_full["export_audit"]["passed"] is True

    # Run step 1 of 2 (with stop_after_step=1), then resume to step 2 -> exported weights must match uninterrupted 2-step run!
    out_res = tmp_path / "out_res"
    ckpt_res = tmp_path / "ckpt_res"
    p2_pre.train_phase2_ssl_arm(
        arm_name="global_recon_plus_op",
        step_name="step2",
        encoder_mode="global_4layer",
        lane_mode="relational",
        rho=0.5,
        use_mae=True,
        use_op_losses=True,
        use_real_rf_mix=False,
        cfg=cfg,
        encoder_seed=24101,
        stage14b_ckpt_path=None,
        output_dir=out_res,
        ckpt_dir=ckpt_res,
        device=torch.device("cpu"),
        total_steps_override=2,
        batch_size_override=2,
        hidden_size_override=1024,
        calib_batches_override=1,
        stop_after_step=1,
        save_every_steps_override=1,
        resume=False,
    )
    res_resumed = p2_pre.train_phase2_ssl_arm(
        arm_name="global_recon_plus_op",
        step_name="step2",
        encoder_mode="global_4layer",
        lane_mode="relational",
        rho=0.5,
        use_mae=True,
        use_op_losses=True,
        use_real_rf_mix=False,
        cfg=cfg,
        encoder_seed=24101,
        stage14b_ckpt_path=None,
        output_dir=out_res,
        ckpt_dir=ckpt_res,
        device=torch.device("cpu"),
        total_steps_override=2,
        batch_size_override=2,
        hidden_size_override=1024,
        calib_batches_override=1,
        resume=True,
    )
    sd_a = torch.load(ckpt_full / res_full["exported_checkpoint"], map_location="cpu", weights_only=True)["relational_encoder_state_dict"]
    sd_b = torch.load(ckpt_res / res_resumed["exported_checkpoint"], map_location="cpu", weights_only=True)["relational_encoder_state_dict"]
    for k in sd_a:
        assert torch.equal(sd_a[k], sd_b[k]), f"Mid-run resume parity mismatch on {k}"
    assert res_resumed["real_exposures"] == res_full["real_exposures"]
    assert res_resumed["synth_exposures"] == res_full["synth_exposures"]
    assert res_resumed["real_exposures"] + res_resumed["synth_exposures"] == res_resumed["exposures"]

    # Mid-run --resume exposure counter parity on 80/20 mixed real-RF
    mock_rf_dir = tmp_path / "resume_mock_rf"
    mock_rf_info = p2_data.build_mock_real_rf_archive_dir(mock_rf_dir, pages_per_asset=2)
    mixer_res = p2_data.CleanRealRFTrainMixer(
        train_asset_ids=mock_rf_info["train_assets"],
        dev_asset_ids=mock_rf_info["dev_assets"],
        local_real_dir=mock_rf_dir,
        allow_remote_fetch=False,
        total_steps=2,
        tiles_per_step=2,
        real_rf_mix_ratio=0.50,
    )
    mix_full = p2_pre.train_phase2_ssl_arm(
        arm_name="winning_mixed_80_20_real",
        step_name="step4",
        encoder_mode="global_4layer",
        lane_mode="relational",
        rho=0.5,
        use_mae=True,
        use_op_losses=False,
        use_real_rf_mix=True,
        cfg=cfg,
        encoder_seed=24101,
        stage14b_ckpt_path=None,
        output_dir=tmp_path / "mix_full_out",
        ckpt_dir=tmp_path / "mix_full_ckpt",
        device=torch.device("cpu"),
        real_rf_mixer=mixer_res,
        total_steps_override=2,
        batch_size_override=2,
        hidden_size_override=1024,
        calib_batches_override=1,
        resume=False,
    )
    p2_pre.train_phase2_ssl_arm(
        arm_name="winning_mixed_80_20_real",
        step_name="step4",
        encoder_mode="global_4layer",
        lane_mode="relational",
        rho=0.5,
        use_mae=True,
        use_op_losses=False,
        use_real_rf_mix=True,
        cfg=cfg,
        encoder_seed=24101,
        stage14b_ckpt_path=None,
        output_dir=tmp_path / "mix_res_out",
        ckpt_dir=tmp_path / "mix_res_ckpt",
        device=torch.device("cpu"),
        real_rf_mixer=mixer_res,
        total_steps_override=2,
        batch_size_override=2,
        hidden_size_override=1024,
        calib_batches_override=1,
        stop_after_step=1,
        save_every_steps_override=1,
        resume=False,
    )
    mix_resumed = p2_pre.train_phase2_ssl_arm(
        arm_name="winning_mixed_80_20_real",
        step_name="step4",
        encoder_mode="global_4layer",
        lane_mode="relational",
        rho=0.5,
        use_mae=True,
        use_op_losses=False,
        use_real_rf_mix=True,
        cfg=cfg,
        encoder_seed=24101,
        stage14b_ckpt_path=None,
        output_dir=tmp_path / "mix_res_out",
        ckpt_dir=tmp_path / "mix_res_ckpt",
        device=torch.device("cpu"),
        real_rf_mixer=mixer_res,
        total_steps_override=2,
        batch_size_override=2,
        hidden_size_override=1024,
        calib_batches_override=1,
        resume=True,
    )
    assert mix_resumed["real_exposures"] == mix_full["real_exposures"]
    assert mix_resumed["synth_exposures"] == mix_full["synth_exposures"]
    assert mix_resumed["real_exposures"] + mix_resumed["synth_exposures"] == mix_resumed["exposures"]

    # Also run launch_colab_phase2 --cpu-smoke (invokes both phase2_ssl_pretrain and phase2_eval)
    smoke_out = tmp_path / "launcher_smoke"
    smoke_ckpt = tmp_path / "launcher_ckpt"
    smoke_rep = launcher_p2.run_cpu_smoke_pipeline(cfg=cfg, out_dir=smoke_out, ckpt_dir=smoke_ckpt, resume=False)
    assert "global_recon_plus_op" in smoke_rep["pretrain_arms"]
    assert smoke_rep["phase2_eval_invoked"] is True
    assert smoke_rep["phase2_eval_rc"] == 0
    assert (smoke_out / "phase2_cpu_smoke_report.json").is_file()

    # Verify step4 mixed 80/20 CPU smoke runs cleanly
    step4_out = tmp_path / "step4_smoke"
    step4_ckpt = tmp_path / "step4_ckpt"
    s4_rep = p2_pre.run_phase2_4step_screen(
        cfg=cfg,
        step="step4",
        output_dir=step4_out,
        ckpt_dir=step4_ckpt,
        device="cpu",
        cpu_smoke=True,
    )
    assert "winning_mixed_80_20_real" in s4_rep["arms"]
    assert s4_rep["arms"]["winning_mixed_80_20_real"]["export_audit"]["passed"] is True

    # Dynamic --win-* propagation checks across step3, step4, and seed2
    s3_dyn = p2_pre.run_phase2_4step_screen(
        cfg=cfg,
        step="step3",
        output_dir=tmp_path / "dyn_s3",
        ckpt_dir=tmp_path / "dyn_s3_ckpt",
        device="cpu",
        dry_run=True,
        win_op_losses=False,
        win_encoder_mode="local_only",
        win_real_rf_mix=True,
    )
    assert s3_dyn["selected_arms"] == ["global_recon_only", "local_only_winning_obj"]
    assert s3_dyn["resolved_winner"]["win_op_losses"] is False
    assert s3_dyn["resolved_winner"]["win_encoder_mode"] == "local_only"
    assert s3_dyn["resolved_winner"]["win_real_rf_mix"] is True

    s4_dyn = p2_pre.run_phase2_4step_screen(
        cfg=cfg,
        step="step4",
        output_dir=tmp_path / "dyn_s4",
        ckpt_dir=tmp_path / "dyn_s4_ckpt",
        device="cpu",
        dry_run=True,
        win_op_losses=False,
        win_encoder_mode="local_only",
        win_real_rf_mix=True,
    )
    assert s4_dyn["selected_arms"] == ["local_only_winning_obj", "winning_mixed_80_20_real"]

    seed2_dyn = p2_pre.run_phase2_4step_screen(
        cfg=cfg,
        step="seed2",
        output_dir=tmp_path / "dyn_seed2",
        ckpt_dir=tmp_path / "dyn_seed2_ckpt",
        device="cpu",
        cpu_smoke=True,
        win_op_losses=False,
        win_encoder_mode="local_only",
        win_real_rf_mix=True,
    )
    s2_arm = seed2_dyn["arms"]["winner_seed2"]
    assert s2_arm["encoder_mode"] == "local_only"
    assert s2_arm["use_op_losses"] is False
    assert s2_arm["use_real_rf_mix"] is True
    assert s2_arm["real_exposures"] + s2_arm["synth_exposures"] == s2_arm["exposures"]

    # Launcher pretrain dry-run forwards --win-* flags
    pre_dry = launcher_p2.run_dry_run_preflight(
        repo=_REPO_ROOT,
        cfg=cfg,
        step="seed2",
        arm=None,
        candidate_ckpt="",
        out_dir=tmp_path / "pre_dry",
        win_op_losses=False,
        win_encoder_mode="local_only",
        win_real_rf_mix=True,
    )
    assert "--no-win-op-losses" in pre_dry["remote_argv"]
    assert "--win-encoder-mode" in pre_dry["remote_argv"]
    assert "local_only" in pre_dry["remote_argv"]
    assert "--win-real-rf-mix" in pre_dry["remote_argv"]

    # Verify resolve_phase2_winner precedence: CLI > config_override > promotion_report > summary_auto > config_default
    ws_dir = tmp_path / "winner_prec"
    ws_dir.mkdir(parents=True, exist_ok=True)
    # 1) config_default
    w_def = p2_pre.resolve_phase2_winner(cfg, output_dir=ws_dir)
    assert w_def["sources"]["win_op_losses"] == "config_default"
    assert w_def["win_op_losses"] is False
    # 2) summary_auto beats config_default
    (ws_dir / f"train_summary_global_recon_only_s{cfg['seeds']['enc_seed_1']}.json").write_text(
        json.dumps({"final_diagnostics": {"collapsed": False}, "history": [{"signal_mae_loss": 2.0}]}),
        encoding="utf-8",
    )
    (ws_dir / f"train_summary_global_recon_plus_op_s{cfg['seeds']['enc_seed_1']}.json").write_text(
        json.dumps({"final_diagnostics": {"collapsed": False}, "history": [{"signal_mae_loss": 1.5}]}),
        encoding="utf-8",
    )
    (ws_dir / f"train_summary_local_only_winning_obj_s{cfg['seeds']['enc_seed_1']}.json").write_text(
        json.dumps({"final_diagnostics": {"collapsed": False}, "history": [{"signal_mae_loss": 1.49}]}),
        encoding="utf-8",
    )
    w_sum = p2_pre.resolve_phase2_winner(cfg, output_dir=ws_dir)
    assert w_sum["sources"]["win_op_losses"] == "summary_auto"
    assert w_sum["win_op_losses"] is True
    assert w_sum["sources"]["win_encoder_mode"] == "summary_auto"
    assert w_sum["win_encoder_mode"] == "local_only"  # global didn't improve >= 1% over local_only
    # 3) promotion_report beats summary_auto
    (ws_dir / "phase2_promotion_report.json").write_text(
        json.dumps(
            {
                "selected_arm": "global_recon_only",
                "ablation_summary": {
                    "global_recon_only": {
                        "encoder_mode": "global_4layer",
                        "objective_mode": "recon_only",
                        "data_regime": "mixed_80_20_real",
                    }
                },
            }
        ),
        encoding="utf-8",
    )
    w_promo = p2_pre.resolve_phase2_winner(cfg, output_dir=ws_dir)
    assert w_promo["sources"]["win_op_losses"] == "promotion_report"
    assert w_promo["win_op_losses"] is False
    assert w_promo["win_encoder_mode"] == "global_4layer"
    assert w_promo["win_real_rf_mix"] is True
    # 4) config_override beats promotion_report, CLI beats config_override
    cfg_ov = json.loads(json.dumps(cfg))
    cfg_ov["winner_selection"]["win_encoder_mode"] = "local_only"
    w_cli = p2_pre.resolve_phase2_winner(cfg_ov, output_dir=ws_dir, win_encoder_mode="global_4layer")
    assert w_cli["sources"]["win_encoder_mode"] == "cli"
    assert w_cli["win_encoder_mode"] == "global_4layer"


def test_launcher_eval_forwarding_full_pipeline_dry_run_and_incremental_sync(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import hashlib

    # 1. --step eval forwards --eval-split, --report-stem, --extra-candidate-ckpts, --eval-dev-real-transfer
    eval_dry_dir = tmp_path / "eval_fwd_dry"
    rc_ev = launcher_p2.main(
        [
            "--repo-root", str(_REPO_ROOT),
            "--out-dir", str(eval_dry_dir),
            "--step", "eval",
            "--candidate-ckpt", "win_s1.pt",
            "--candidate-seed2-ckpt", "win_s2.pt",
            "--extra-candidate-ckpts", "qr_rho0=qr.pt", "local_only.pt",
            "--eval-split", "phase2_heldout_tpl",
            "--report-stem", "custom_heldout_stem",
            "--eval-dev-real-transfer",
            "--dry-run",
        ]
    )
    assert rc_ev == 0
    ev_plan = json.loads((eval_dry_dir / "phase2_launcher_dry_run.json").read_text(encoding="utf-8"))
    ev_argv = ev_plan["remote_argv"]
    assert ev_plan["eval_split"] == "phase2_heldout_tpl"
    assert ev_plan["report_stem"] == "custom_heldout_stem"
    assert ev_plan["extra_candidate_ckpts_count"] == 2
    assert ev_plan["eval_dev_real_transfer"] is True
    assert "--eval-split" in ev_argv and "phase2_heldout_tpl" in ev_argv
    assert "--report-stem" in ev_argv and "custom_heldout_stem" in ev_argv
    assert "--extra-candidate-ckpts" in ev_argv and "qr_rho0=qr.pt" in ev_argv and "local_only.pt" in ev_argv
    assert "--eval-dev-real-transfer" in ev_argv

    # Missing extra ckpt in live --step eval fails fast BEFORE ColabBF16Session
    c1_real = tmp_path / "c1.pt"
    c2_real = tmp_path / "c2.pt"
    c1_real.write_bytes(b"c1")
    c2_real.write_bytes(b"c2")
    monkeypatch.setattr(
        launcher_p2,
        "ColabBF16Session",
        lambda *a, **kw: (_ for _ in ()).throw(AssertionError("ColabBF16Session must not start on missing extra ckpt")),
    )
    with pytest.raises(FileNotFoundError, match="Extra Phase 2"):
        launcher_p2.main(
            [
                "--repo-root", str(_REPO_ROOT),
                "--out-dir", str(tmp_path / "missing_extra_live"),
                "--step", "eval",
                "--candidate-ckpt", str(c1_real),
                "--candidate-seed2-ckpt", str(c2_real),
                "--extra-candidate-ckpts", f"qr_rho0={tmp_path / 'missing_extra.pt'}",
            ]
        )

    # 2. --step full_pipeline --dry-run compiles full-pipeline driver & emits all stages
    fp_dir = tmp_path / "full_pipeline_dry"
    rc_fp = launcher_p2.main(
        [
            "--repo-root", str(_REPO_ROOT),
            "--out-dir", str(fp_dir),
            "--step", "full_pipeline",
            "--resume",
            "--dry-run",
        ]
    )
    assert rc_fp == 0
    fp_plan = json.loads((fp_dir / "phase2_launcher_dry_run.json").read_text(encoding="utf-8"))
    assert fp_plan["step"] == "full_pipeline"
    assert fp_plan["pools"] == ["L4"]
    assert fp_plan["gpu_launched"] is False
    assert fp_plan["incremental_sync_queue"] == launcher_p2.REMOTE_SYNC_QUEUE_DIR
    assert fp_plan["driver_bytes"] > 2000
    assert fp_plan["pipeline_stages"] == [
        "step1_pretrain",
        "step2_pretrain_global_recon_plus_op",
        "step12_eval_phase2_step12_screen_report",
        "step3_pretrain_local_only_winning_obj",
        "step3_eval_phase2_step3_screen_report",
        "step4_pretrain_winning_mixed_80_20_real",
        "step4_eval_phase2_step4_screen_report_with_dev_transfer",
        "seed2_pretrain_winner_seed2",
        "final_eval_phase2_promotion",
        "final_eval_phase2_heldout_tpl",
        "final_eval_phase2_ssl_eval_proxy",
    ]

    # 3. Incremental sync queue manifest parsing (single-file, chunked parts, dedup, sanitize, path traversal rejection)
    remote_store: dict[str, bytes] = {}
    download_calls: list[str] = []

    def _fake_run_cmd(cmd: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
        if len(cmd) >= 6 and cmd[1] == "download":
            rem_path = cmd[4]
            loc_path = Path(cmd[5])
            download_calls.append(rem_path)
            if rem_path not in remote_store:
                return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="not found")
            loc_path.parent.mkdir(parents=True, exist_ok=True)
            loc_path.write_bytes(remote_store[rem_path])
            return subprocess.CompletedProcess(cmd, 0, stdout="ok", stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(launcher_p2, "run_cmd", _fake_run_cmd)

    small_ckpt_bytes = b"PHASE2_SMALL_CKPT_V1"
    part0 = b"PART0_AAA_"
    part1 = b"PART1_BBB_"
    chunked_full = part0 + part1
    fake_priv = "".join([chr(67), ":", chr(92), "Us", "ers", chr(92), "TestUser", chr(92), "secret"])
    rep_bytes = json.dumps({"schema": "phase2_promotion_report_v1", "note": fake_priv}).encode("utf-8")

    remote_store["/content/phase2_ckpts/phase2_qr_rho0_s24101_exported.pt"] = small_ckpt_bytes
    remote_store["/content/_phase2_ckpt_sync_parts/phase2_big_s24101_resume.pt.part_000"] = part0
    remote_store["/content/_phase2_ckpt_sync_parts/phase2_big_s24101_resume.pt.part_001"] = part1
    remote_store["/content/phase2_out/phase2_step12_screen_report.json"] = rep_bytes

    manifest_1 = {
        "schema": "phase2_sync_queue_v1",
        "seq": 1,
        "tag": "step12_eval",
        "checkpoints": [
            {
                "filename": "phase2_qr_rho0_s24101_exported.pt",
                "size_bytes": len(small_ckpt_bytes),
                "sha256": hashlib.sha256(small_ckpt_bytes).hexdigest(),
                "remote_path": "/content/phase2_ckpts/phase2_qr_rho0_s24101_exported.pt",
                "parts": [],
            },
            {
                "filename": "phase2_big_s24101_resume.pt",
                "size_bytes": len(chunked_full),
                "sha256": hashlib.sha256(chunked_full).hexdigest(),
                "remote_path": "/content/phase2_ckpts/phase2_big_s24101_resume.pt",
                "parts": [
                    "phase2_big_s24101_resume.pt.part_000",
                    "phase2_big_s24101_resume.pt.part_001",
                ],
                "parts_dir": "/content/_phase2_ckpt_sync_parts",
            },
        ],
        "artifacts": [
            {
                "rel_path": "phase2_step12_screen_report.json",
                "size_bytes": len(rep_bytes),
                "sha256": hashlib.sha256(rep_bytes).hexdigest(),
                "remote_path": "/content/phase2_out/phase2_step12_screen_report.json",
            }
        ],
    }

    sync_out = tmp_path / "sync_out"
    sync_ckpt = tmp_path / "sync_ckpt"
    synced_hashes: dict[str, str] = {}
    ev1 = launcher_p2.sync_incremental_queue_manifest(
        colab_exe="colab",
        session_name="phase2_l4_full_pipeline",
        manifest=manifest_1,
        out_dir=sync_out,
        ext_ckpt_dir=sync_ckpt,
        synced_hashes=synced_hashes,
    )
    assert ev1["seq"] == 1
    assert all(c["verified"] for c in ev1["checkpoints"])
    assert all(a["verified"] for a in ev1["artifacts"])
    assert (sync_ckpt / "phase2_qr_rho0_s24101_exported.pt").read_bytes() == small_ckpt_bytes
    assert (sync_ckpt / "phase2_big_s24101_resume.pt").read_bytes() == chunked_full
    sanitized_rep = json.loads((sync_out / "phase2_step12_screen_report.json").read_text(encoding="utf-8"))
    assert sanitized_rep["note"] == "<LOCAL_PATH>"

    # Re-polling unchanged manifest skips all downloads
    calls_before = len(download_calls)
    ev2 = launcher_p2.sync_incremental_queue_manifest(
        colab_exe="colab",
        session_name="phase2_l4_full_pipeline",
        manifest=manifest_1,
        out_dir=sync_out,
        ext_ckpt_dir=sync_ckpt,
        synced_hashes=synced_hashes,
    )
    assert len(download_calls) == calls_before
    assert ev2["checkpoints"] == [] and ev2["artifacts"] == []

    # Path traversal in manifest must be rejected
    bad_manifest = {
        "schema": "phase2_sync_queue_v1",
        "seq": 2,
        "tag": "bad",
        "checkpoints": [],
        "artifacts": [
            {
                "rel_path": "../escape.json",
                "size_bytes": 2,
                "sha256": hashlib.sha256(b"{}").hexdigest(),
            }
        ],
    }
    with pytest.raises(ValueError, match="Unsafe sync relative path"):
        launcher_p2.sync_incremental_queue_manifest(
            colab_exe="colab",
            session_name="phase2_l4_full_pipeline",
            manifest=bad_manifest,
            out_dir=sync_out,
            ext_ckpt_dir=sync_ckpt,
            synced_hashes=synced_hashes,
        )


def test_full_pipeline_driver_isolated_cwd_import_and_finally_packaging(tmp_path: Path) -> None:
    import hashlib
    import tarfile

    content_root = tmp_path / "sim_content"
    work_dir = content_root / "phase2_work"
    pkg_dir = work_dir / "research" / "stage14_open_signal"
    pkg_dir.mkdir(parents=True)
    (work_dir / "research" / "__init__.py").write_text("", encoding="utf-8")
    (pkg_dir / "__init__.py").write_text("", encoding="utf-8")
    (pkg_dir / "phase2_eval.py").write_text(
        "import json, os, sys\n"
        "from pathlib import Path\n"
        "Path(__file__).with_name('import_probe.json').write_text("
        "json.dumps({'cwd': os.getcwd(), 'sys_path': sys.path}), encoding='utf-8')\n"
        "def select_phase2_step_winner_from_report(*a, **k):\n"
        "    return False\n",
        encoding="utf-8",
    )

    iso_cwd = tmp_path / "isolated_cwd"
    iso_cwd.mkdir(parents=True)

    clean_env = {k: v for k, v in os.environ.items() if k.upper() != "PYTHONPATH"}

    # Case 1: Missing stage14b ckpt fails inside try:, never raises ModuleNotFoundError, and finally: emits archive & markers
    fake_sha = hashlib.sha256(b"dummy_stage14b_bytes").hexdigest()
    src_missing_ckpt = _build_src_with_tmp_content(
        launcher_p2._build_full_pipeline_driver_source(
            public_cache_dir="/content/public_datasets",
            cfg_remote="/content/phase2_work/cfg.json",
            enc_seed_1=24101,
            enc_seed_2=24202,
            resume=False,
            stage14b_sha256=fake_sha,
        ),
        content_root,
    )
    drv_p = iso_cwd / "_driver_phase2.py"
    drv_p.write_text(src_missing_ckpt, encoding="utf-8")
    cp1 = subprocess.run(
        [sys.executable, "-u", str(drv_p)],
        cwd=str(iso_cwd),
        env=clean_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp1.returncode != 0
    assert "ModuleNotFoundError" not in cp1.stderr
    assert "ModuleNotFoundError" not in cp1.stdout
    assert "Missing uploaded checkpoint" in cp1.stdout
    assert (content_root / "phase2_out" / "remote_exit_code.txt").read_text(encoding="utf-8").strip() == "1"
    assert json.loads((content_root / "phase2_out" / "_driver_done.json").read_text(encoding="utf-8")) == {"rc": 1}
    assert (content_root / "phase2_out.tar.gz").is_file()

    # Case 2: With valid stage14b ckpt, import inside try: succeeds from isolated cwd via sys.path/chdir before step1 fails
    inputs_dir = content_root / "phase2_inputs"
    inputs_dir.mkdir(parents=True, exist_ok=True)
    (inputs_dir / "stage14b_full_final.pt").write_bytes(b"dummy_stage14b_bytes")

    cp2 = subprocess.run(
        [sys.executable, "-u", str(drv_p)],
        cwd=str(iso_cwd),
        env=clean_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp2.returncode != 0
    assert "ModuleNotFoundError" not in cp2.stderr
    assert "ModuleNotFoundError" not in cp2.stdout
    probe_rec = json.loads((pkg_dir / "import_probe.json").read_text(encoding="utf-8"))
    assert Path(probe_rec["cwd"]).resolve() == work_dir.resolve()
    assert any(Path(p).resolve() == work_dir.resolve() for p in probe_rec["sys_path"] if p)
    with tarfile.open(content_root / "phase2_out.tar.gz", "r:gz") as tf:
        assert "remote_exit_code.txt" in tf.getnames()

    # Case 3: REMOTE_PHASE2_DRIVER_TEMPLATE also handles missing ckpt inside try:/finally:
    src_single = _build_src_with_tmp_content(
        launcher_p2._build_remote_driver_source(
            public_cache_dir="/content/public_datasets",
            remote_module="research.stage14_open_signal.phase2_eval",
            remote_argv=["--dry-run"],
            stage14b_sha256="0" * 64,
        ),
        content_root,
    )
    drv_single = iso_cwd / "_driver_single.py"
    drv_single.write_text(src_single, encoding="utf-8")
    cp3 = subprocess.run(
        [sys.executable, "-u", str(drv_single)],
        cwd=str(iso_cwd),
        env=clean_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp3.returncode != 0
    assert "Stage 14B SHA mismatch" in cp3.stdout
    assert (content_root / "phase2_out" / "remote_exit_code.txt").read_text(encoding="utf-8").strip() == "1"


def _build_src_with_tmp_content(src: str, content_root: Path) -> str:
    prefix = content_root.as_posix().rstrip("/") + "/"
    return src.replace("/content/", prefix)


def test_full_pipeline_resume_skips_valid_eval_reports_and_reruns_incomplete(tmp_path: Path) -> None:
    import hashlib

    content_root = tmp_path / "sim_resume_content"
    work_dir = content_root / "phase2_work"
    pkg_dir = work_dir / "research" / "stage14_open_signal"
    out_dir = content_root / "phase2_out"
    ckpt_dir = content_root / "phase2_ckpts"
    inputs_dir = content_root / "phase2_inputs"
    iso_cwd = tmp_path / "iso_resume_cwd"
    for d in (pkg_dir, out_dir, ckpt_dir, inputs_dir, iso_cwd):
        d.mkdir(parents=True, exist_ok=True)

    (work_dir / "research" / "__init__.py").write_text("", encoding="utf-8")
    (pkg_dir / "__init__.py").write_text("", encoding="utf-8")
    s14b_bytes = b"mock_stage14b_ckpt_payload"
    (inputs_dir / "stage14b_full_final.pt").write_bytes(s14b_bytes)
    s14b_sha = hashlib.sha256(s14b_bytes).hexdigest()

    invocations_path = tmp_path / "eval_invocations.jsonl"

    # Mock phase2_ssl_pretrain ensuring all required exported ckpts exist
    (pkg_dir / "phase2_ssl_pretrain.py").write_text(
        "import argparse\n"
        "from pathlib import Path\n"
        "ap = argparse.ArgumentParser()\n"
        "ap.add_argument('--step', required=True)\n"
        "ap.add_argument('--ckpt-dir', required=True)\n"
        "args, _ = ap.parse_known_args()\n"
        "cd = Path(args.ckpt_dir)\n"
        "cd.mkdir(parents=True, exist_ok=True)\n"
        "arm_map = {\n"
        "    'step1': ['qr_rho0', 'const_nuisance', 'rand_nuisance', 'shuffled_mismatch', 'global_recon_only'],\n"
        "    'step2': ['global_recon_plus_op'],\n"
        "    'step3': ['local_only_winning_obj'],\n"
        "    'step4': ['winning_mixed_80_20_real'],\n"
        "}\n"
        "if args.step == 'seed2':\n"
        "    (cd / 'phase2_winner_seed2_s24202_exported.pt').write_bytes(b's2')\n"
        "else:\n"
        "    for a in arm_map.get(args.step, []):\n"
        "        (cd / f'phase2_{a}_s24101_exported.pt').write_bytes(a.encode('utf-8'))\n",
        encoding="utf-8",
    )

    # Mock phase2_eval: supports select_phase2_step_winner_from_report + CLI invocation logging
    (pkg_dir / "phase2_eval.py").write_text(
        f"import argparse, hashlib, json\n"
        f"from pathlib import Path\n"
        f"LOG_P = Path({invocations_path.as_posix()!r})\n"
        "def _sha(p):\n"
        "    return hashlib.sha256(Path(p).read_bytes()).hexdigest()\n"
        "def select_phase2_step_winner_from_report(report_or_path, *, step, **kwargs):\n"
        "    if step == 'step2':\n"
        "        return True\n"
        "    if step == 'step3':\n"
        "        return 'global_4layer'\n"
        "    if step == 'step4':\n"
        "        return True\n"
        "    raise ValueError(step)\n"
        "if __name__ == '__main__':\n"
        "    ap = argparse.ArgumentParser()\n"
        "    ap.add_argument('--candidate-ckpt', required=True)\n"
        "    ap.add_argument('--candidate-seed2-ckpt', default='')\n"
        "    ap.add_argument('--stage14b-ckpt', default='')\n"
        "    ap.add_argument('--extra-candidate-ckpts', nargs='*', default=[])\n"
        "    ap.add_argument('--output-dir', required=True)\n"
        "    ap.add_argument('--eval-split', required=True)\n"
        "    ap.add_argument('--report-stem', required=True)\n"
        "    ap.add_argument('--skip-seed2', action='store_true')\n"
        "    ap.add_argument('--eval-dev-real-transfer', action='store_true')\n"
        "    args, _ = ap.parse_known_args()\n"
        "    with LOG_P.open('a', encoding='utf-8') as wf:\n"
        "        wf.write(json.dumps({'report_stem': args.report_stem, 'eval_split': args.eval_split, 'skip_seed2': args.skip_seed2}) + '\\n')\n"
        "    primary_arm = Path(args.candidate_ckpt).name.replace('phase2_', '').replace('_s24101_exported.pt', '')\n"
        "    arms = [primary_arm]\n"
        "    shas = {primary_arm: _sha(args.candidate_ckpt)}\n"
        "    if args.candidate_seed2_ckpt:\n"
        "        shas[f'{primary_arm}__seed2'] = _sha(args.candidate_seed2_ckpt)\n"
        "    if args.stage14b_ckpt:\n"
        "        shas['__stage14b__'] = _sha(args.stage14b_ckpt)\n"
        "    for spec in args.extra_candidate_ckpts:\n"
        "        ex_arm, ex_p = spec.split('=', 1)\n"
        "        arms.append(ex_arm)\n"
        "        shas[ex_arm] = _sha(ex_p)\n"
        "    pp_name = 'phase2_per_pair_records.json' if args.report_stem == 'phase2_promotion_report' else f'{args.report_stem}_per_pair_records.json'\n"
        "    rep = {\n"
        "        'schema': 'phase2_promotion_report_v1',\n"
        "        'eval_split': args.eval_split,\n"
        "        'report_stem': args.report_stem,\n"
        "        'primary_arm': primary_arm,\n"
        "        'evaluated_ckpt_sha256s': shas,\n"
        "        'verdict': 'SINGLE_SEED_SCREEN_ONLY' if args.skip_seed2 else 'PROMOTE_TO_PHASE3',\n"
        "        'seed2_skipped': bool(args.skip_seed2),\n"
        "        'per_pair_records_file': pp_name,\n"
        "        'arm_results': {a: {'single_seed_passed': True} for a in arms},\n"
        "    }\n"
        "    if args.eval_dev_real_transfer:\n"
        "        rep['dev_real_transfer'] = {'status': 'ok'}\n"
        "    out_p = Path(args.output_dir)\n"
        "    out_p.mkdir(parents=True, exist_ok=True)\n"
        "    (out_p / pp_name).write_text(json.dumps({'schema': 'phase2_per_pair_records_v1'}), encoding='utf-8')\n"
        "    (out_p / f'{args.report_stem}.json').write_text(json.dumps(rep), encoding='utf-8')\n"
        "    (out_p / f'{args.report_stem}.md').write_text('# mock\\n', encoding='utf-8')\n",
        encoding="utf-8",
    )

    # Pre-create all checkpoints in ckpt_dir
    all_s1_arms = (
        "qr_rho0",
        "const_nuisance",
        "rand_nuisance",
        "shuffled_mismatch",
        "global_recon_only",
        "global_recon_plus_op",
        "local_only_winning_obj",
        "winning_mixed_80_20_real",
    )
    arm_shas: dict[str, str] = {}
    for a in all_s1_arms:
        cp_a = ckpt_dir / f"phase2_{a}_s24101_exported.pt"
        cp_a.write_bytes(a.encode("utf-8"))
        arm_shas[a] = hashlib.sha256(a.encode("utf-8")).hexdigest()
    s2_cp = ckpt_dir / "phase2_winner_seed2_s24202_exported.pt"
    s2_cp.write_bytes(b"s2")
    s2_sha = hashlib.sha256(b"s2").hexdigest()

    # Pre-populate 3 valid completed reports and 2 invalid reports (plus 1 missing: step4)
    s12_arms = ("global_recon_only", "qr_rho0", "const_nuisance", "rand_nuisance", "shuffled_mismatch", "global_recon_plus_op")
    (out_dir / "phase2_step12_screen_report.json").write_text(
        json.dumps({
            "schema": "phase2_promotion_report_v1",
            "eval_split": "phase2_promotion",
            "report_stem": "phase2_step12_screen_report",
            "primary_arm": "global_recon_only",
            "evaluated_ckpt_sha256s": {**{a: arm_shas[a] for a in s12_arms}, "__stage14b__": s14b_sha},
            "verdict": "SINGLE_SEED_SCREEN_ONLY",
            "seed2_skipped": True,
            "per_pair_records_file": "phase2_step12_screen_report_per_pair_records.json",
            "arm_results": {a: {"single_seed_passed": True} for a in s12_arms},
        }),
        encoding="utf-8",
    )
    (out_dir / "phase2_step12_screen_report.md").write_text("# s12\n", encoding="utf-8")
    (out_dir / "phase2_step12_screen_report_per_pair_records.json").write_text("{}", encoding="utf-8")

    s3_arms = ("local_only_winning_obj", "global_recon_plus_op", "qr_rho0", "const_nuisance", "rand_nuisance", "shuffled_mismatch")
    (out_dir / "phase2_step3_screen_report.json").write_text(
        json.dumps({
            "schema": "phase2_promotion_report_v1",
            "eval_split": "phase2_promotion",
            "report_stem": "phase2_step3_screen_report",
            "primary_arm": "local_only_winning_obj",
            "evaluated_ckpt_sha256s": {**{a: arm_shas[a] for a in s3_arms}, "__stage14b__": s14b_sha},
            "verdict": "SINGLE_SEED_SCREEN_ONLY",
            "seed2_skipped": True,
            "per_pair_records_file": "phase2_step3_screen_report_per_pair_records.json",
            "arm_results": {a: {"single_seed_passed": True} for a in s3_arms},
        }),
        encoding="utf-8",
    )
    (out_dir / "phase2_step3_screen_report.md").write_text("# s3\n", encoding="utf-8")
    (out_dir / "phase2_step3_screen_report_per_pair_records.json").write_text("{}", encoding="utf-8")

    # phase2_step4_screen_report.json intentionally MISSING -> must run
    # phase2_promotion_report.json valid (incl dev_real_transfer, provenance & non-skip-seed2) -> must skip
    (out_dir / "phase2_promotion_report.json").write_text(
        json.dumps({
            "schema": "phase2_promotion_report_v1",
            "eval_split": "phase2_promotion",
            "report_stem": "phase2_promotion_report",
            "primary_arm": "winning_mixed_80_20_real",
            "evaluated_ckpt_sha256s": {
                **{a: arm_shas[a] for a in all_s1_arms},
                "winning_mixed_80_20_real__seed2": s2_sha,
                "__stage14b__": s14b_sha,
            },
            "verdict": "PROMOTE_TO_PHASE3",
            "seed2_skipped": False,
            "dev_real_transfer": {"status": "ok"},
            "per_pair_records_file": "phase2_per_pair_records.json",
            "arm_results": {a: {"single_seed_passed": True} for a in all_s1_arms},
        }),
        encoding="utf-8",
    )
    (out_dir / "phase2_promotion_report.md").write_text("# promo\n", encoding="utf-8")
    (out_dir / "phase2_per_pair_records.json").write_text("{}", encoding="utf-8")

    # phase2_heldout_tpl_report.json has mismatched eval_split -> must re-run!
    (out_dir / "phase2_heldout_tpl_report.json").write_text(
        json.dumps({
            "schema": "phase2_promotion_report_v1",
            "eval_split": "phase2_promotion",
            "report_stem": "phase2_heldout_tpl_report",
            "primary_arm": "winning_mixed_80_20_real",
            "evaluated_ckpt_sha256s": {
                **{a: arm_shas[a] for a in all_s1_arms},
                "winning_mixed_80_20_real__seed2": s2_sha,
                "__stage14b__": s14b_sha,
            },
            "verdict": "PROMOTE_TO_PHASE3",
            "arm_results": {a: {"single_seed_passed": True} for a in all_s1_arms},
        }),
        encoding="utf-8",
    )
    # phase2_ssl_eval_proxy_report.json has SINGLE_SEED_SCREEN_ONLY -> must re-run!
    (out_dir / "phase2_ssl_eval_proxy_report.json").write_text(
        json.dumps({
            "schema": "phase2_promotion_report_v1",
            "eval_split": "phase2_ssl_eval_proxy",
            "report_stem": "phase2_ssl_eval_proxy_report",
            "primary_arm": "winning_mixed_80_20_real",
            "evaluated_ckpt_sha256s": {
                **{a: arm_shas[a] for a in all_s1_arms},
                "winning_mixed_80_20_real__seed2": s2_sha,
                "__stage14b__": s14b_sha,
            },
            "verdict": "SINGLE_SEED_SCREEN_ONLY",
            "seed2_skipped": True,
            "arm_results": {a: {"single_seed_passed": True} for a in all_s1_arms},
        }),
        encoding="utf-8",
    )

    clean_env = {k: v for k, v in os.environ.items() if k.upper() != "PYTHONPATH"}
    src_resume = _build_src_with_tmp_content(
        launcher_p2._build_full_pipeline_driver_source(
            public_cache_dir="/content/public_datasets",
            cfg_remote="/content/phase2_work/cfg.json",
            enc_seed_1=24101,
            enc_seed_2=24202,
            resume=True,
            stage14b_sha256=s14b_sha,
        ),
        content_root,
    )
    drv_res = iso_cwd / "_driver_resume.py"
    drv_res.write_text(src_resume, encoding="utf-8")
    cp_res = subprocess.run(
        [sys.executable, "-u", str(drv_res)],
        cwd=str(iso_cwd),
        env=clean_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp_res.returncode == 0, f"STDOUT:\n{cp_res.stdout}\nSTDERR:\n{cp_res.stderr}"
    assert "[PHASE2-RESUME] skipping completed eval phase2_step12_screen_report.json" in cp_res.stdout
    assert "[PHASE2-RESUME] skipping completed eval phase2_step3_screen_report.json" in cp_res.stdout
    assert "[PHASE2-RESUME] skipping completed eval phase2_promotion_report.json" in cp_res.stdout

    ran_stems = [
        json.loads(line)["report_stem"]
        for line in invocations_path.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert ran_stems == [
        "phase2_step4_screen_report",
        "phase2_heldout_tpl_report",
        "phase2_ssl_eval_proxy_report",
    ]

    # Flip primary_arm on phase2_promotion_report.json (keeping all 8 arm_results) -> must NOT skip on --resume!
    promo_rep_obj = json.loads((out_dir / "phase2_promotion_report.json").read_text(encoding="utf-8"))
    promo_rep_obj["primary_arm"] = "global_recon_only"
    (out_dir / "phase2_promotion_report.json").write_text(json.dumps(promo_rep_obj), encoding="utf-8")
    invocations_path.unlink()
    cp_stale = subprocess.run(
        [sys.executable, "-u", str(drv_res)],
        cwd=str(iso_cwd),
        env=clean_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp_stale.returncode == 0, f"STDOUT:\n{cp_stale.stdout}\nSTDERR:\n{cp_stale.stderr}"
    assert "[PHASE2-RESUME] skipping completed eval phase2_promotion_report.json" not in cp_stale.stdout
    ran_stale = [
        json.loads(line)["report_stem"]
        for line in invocations_path.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert ran_stale == ["phase2_promotion_report"]
    promo_refreshed = json.loads((out_dir / "phase2_promotion_report.json").read_text(encoding="utf-8"))
    assert promo_refreshed["primary_arm"] == "winning_mixed_80_20_real"

    # Now run with resume=False: must re-run all 6 evals
    invocations_path.unlink()
    src_fresh = _build_src_with_tmp_content(
        launcher_p2._build_full_pipeline_driver_source(
            public_cache_dir="/content/public_datasets",
            cfg_remote="/content/phase2_work/cfg.json",
            enc_seed_1=24101,
            enc_seed_2=24202,
            resume=False,
            stage14b_sha256=s14b_sha,
        ),
        content_root,
    )
    drv_fresh = iso_cwd / "_driver_fresh.py"
    drv_fresh.write_text(src_fresh, encoding="utf-8")
    cp_fresh = subprocess.run(
        [sys.executable, "-u", str(drv_fresh)],
        cwd=str(iso_cwd),
        env=clean_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp_fresh.returncode == 0, f"STDOUT:\n{cp_fresh.stdout}\nSTDERR:\n{cp_fresh.stderr}"
    assert "[PHASE2-RESUME] skipping completed eval" not in cp_fresh.stdout
    ran_fresh = [
        json.loads(line)["report_stem"]
        for line in invocations_path.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert ran_fresh == [
        "phase2_step12_screen_report",
        "phase2_step3_screen_report",
        "phase2_step4_screen_report",
        "phase2_promotion_report",
        "phase2_heldout_tpl_report",
        "phase2_ssl_eval_proxy_report",
    ]


def test_resume_stale_primary_arm_ckpt_sha_missing_provenance_and_sibling_upload(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import hashlib
    import re
    from types import SimpleNamespace

    # 1. Extract _sha256 and _is_completed_eval_report directly from REMOTE_PHASE2_FULL_PIPELINE_DRIVER_TEMPLATE
    tpl = launcher_p2._REMOTE_SYNC_HELPERS_SNIPPET + "\n" + launcher_p2.REMOTE_PHASE2_FULL_PIPELINE_DRIVER_TEMPLATE
    m_sha = re.search(r"def _sha256\(p: Path\) -> str:[\s\S]*?return h\.hexdigest\(\)", tpl)
    m_chk = re.search(r"def _is_completed_eval_report\([\s\S]*?\n\) -> bool:[\s\S]*?\n    return True", tpl)
    assert m_sha is not None and m_chk is not None
    ns: dict[str, Any] = {"hashlib": hashlib, "json": json, "Path": Path}
    exec(m_sha.group(0) + "\n\n" + m_chk.group(0), ns)
    is_completed = ns["_is_completed_eval_report"]

    all_s1_arms = (
        "qr_rho0",
        "const_nuisance",
        "rand_nuisance",
        "shuffled_mismatch",
        "global_recon_only",
        "global_recon_plus_op",
        "local_only_winning_obj",
        "winning_mixed_80_20_real",
    )
    ckpt_dir = tmp_path / "ckpts"
    out_dir = tmp_path / "out"
    ckpt_dir.mkdir(parents=True)
    out_dir.mkdir(parents=True)

    ckpt_paths = {a: ckpt_dir / f"phase2_{a}_s24101_exported.pt" for a in all_s1_arms}
    for a, p in ckpt_paths.items():
        p.write_bytes(f"ckpt_{a}".encode("utf-8"))
    s2_ckpt = ckpt_dir / "phase2_winner_seed2_s24202_exported.pt"
    s2_ckpt.write_bytes(b"ckpt_seed2")
    s14_sha = hashlib.sha256(b"s14").hexdigest()

    shas_old = {a: hashlib.sha256(p.read_bytes()).hexdigest() for a, p in ckpt_paths.items()}
    shas_old["global_recon_only__seed2"] = hashlib.sha256(s2_ckpt.read_bytes()).hexdigest()
    shas_old["__stage14b__"] = s14_sha

    rep_path = out_dir / "phase2_promotion_report.json"
    md_path = out_dir / "phase2_promotion_report.md"
    pp_path = out_dir / "phase2_per_pair_records.json"
    md_path.write_text("# report\n", encoding="utf-8")
    pp_path.write_text("{}", encoding="utf-8")

    base_rep = {
        "schema": "phase2_promotion_report_v1",
        "eval_split": "phase2_promotion",
        "report_stem": "phase2_promotion_report",
        "primary_arm": "global_recon_only",
        "evaluated_ckpt_sha256s": dict(shas_old),
        "verdict": "PROMOTE_TO_PHASE3",
        "seed2_skipped": False,
        "dev_real_transfer": {"status": "ok"},
        "per_pair_records_file": "phase2_per_pair_records.json",
        "arm_results": {a: {"single_seed_passed": True} for a in all_s1_arms},
    }
    rep_path.write_text(json.dumps(base_rep), encoding="utf-8")

    req_arms_old = ["global_recon_only", *[a for a in all_s1_arms if a != "global_recon_only"]]
    req_ckpts = [ckpt_paths[a] for a in all_s1_arms] + [s2_ckpt]
    assert (
        is_completed(
            rep_path,
            expected_eval_split="phase2_promotion",
            expected_report_stem="phase2_promotion_report",
            required_arms=req_arms_old,
            required_ckpts=req_ckpts,
            expected_primary_arm="global_recon_only",
            expected_ckpt_sha256s=shas_old,
            require_seed2=True,
            require_dev_transfer=True,
        )
        is True
    )

    # (a) Mismatched primary_arm even with identical 8 arm_results -> MUST return False!
    req_arms_new = ["global_recon_plus_op", *[a for a in all_s1_arms if a != "global_recon_plus_op"]]
    shas_new = {a: hashlib.sha256(p.read_bytes()).hexdigest() for a, p in ckpt_paths.items()}
    shas_new["global_recon_plus_op__seed2"] = hashlib.sha256(s2_ckpt.read_bytes()).hexdigest()
    shas_new["__stage14b__"] = s14_sha
    stale_primary_arm_bypass = is_completed(
        rep_path,
        expected_eval_split="phase2_promotion",
        expected_report_stem="phase2_promotion_report",
        required_arms=req_arms_new,
        required_ckpts=req_ckpts,
        expected_primary_arm="global_recon_plus_op",
        expected_ckpt_sha256s=shas_new,
        require_seed2=True,
        require_dev_transfer=True,
    )
    assert stale_primary_arm_bypass is False

    # (b) Modified .pt bytes at the same path (SHA-256 mismatch) -> MUST return False!
    s2_ckpt.write_bytes(b"ckpt_seed2_retrained_v2")
    shas_retrained = dict(shas_old)
    shas_retrained["global_recon_only__seed2"] = hashlib.sha256(s2_ckpt.read_bytes()).hexdigest()
    assert (
        is_completed(
            rep_path,
            expected_eval_split="phase2_promotion",
            expected_report_stem="phase2_promotion_report",
            required_arms=req_arms_old,
            required_ckpts=req_ckpts,
            expected_primary_arm="global_recon_only",
            expected_ckpt_sha256s=shas_retrained,
            require_seed2=True,
            require_dev_transfer=True,
        )
        is False
    )
    # Even without explicit expected_ckpt_sha256s, required_ckpts SHA check catches modified bytes
    assert (
        is_completed(
            rep_path,
            expected_eval_split="phase2_promotion",
            expected_report_stem="phase2_promotion_report",
            required_arms=req_arms_old,
            required_ckpts=req_ckpts,
            expected_primary_arm="global_recon_only",
            require_seed2=True,
            require_dev_transfer=True,
        )
        is False
    )
    s2_ckpt.write_bytes(b"ckpt_seed2")

    # (c) Missing primary_arm or missing evaluated_ckpt_sha256s -> MUST return False!
    for missing_key in ("primary_arm", "evaluated_ckpt_sha256s"):
        bad_rep = dict(base_rep)
        bad_rep.pop(missing_key)
        rep_path.write_text(json.dumps(bad_rep), encoding="utf-8")
        assert (
            is_completed(
                rep_path,
                expected_eval_split="phase2_promotion",
                expected_report_stem="phase2_promotion_report",
                required_arms=req_arms_old,
                required_ckpts=req_ckpts,
                expected_primary_arm="global_recon_only",
                expected_ckpt_sha256s=shas_old,
                require_seed2=True,
                require_dev_transfer=True,
            )
            is False
        )
        assert (
            is_completed(
                rep_path,
                expected_eval_split="phase2_promotion",
                expected_report_stem="phase2_promotion_report",
                required_arms=req_arms_old,
                required_ckpts=req_ckpts,
                require_seed2=True,
                require_dev_transfer=True,
            )
            is False
        )

    # (d) Missing sibling .md or per_pair_records_file when recorded -> MUST return False!
    rep_path.write_text(json.dumps(base_rep), encoding="utf-8")
    md_path.unlink()
    assert (
        is_completed(
            rep_path,
            expected_eval_split="phase2_promotion",
            expected_report_stem="phase2_promotion_report",
            required_arms=req_arms_old,
            required_ckpts=req_ckpts,
            expected_primary_arm="global_recon_only",
            expected_ckpt_sha256s=shas_old,
            require_seed2=True,
            require_dev_transfer=True,
        )
        is False
    )
    md_path.write_text("# report\n", encoding="utf-8")
    pp_path.unlink()
    assert (
        is_completed(
            rep_path,
            expected_eval_split="phase2_promotion",
            expected_report_stem="phase2_promotion_report",
            required_arms=req_arms_old,
            required_ckpts=req_ckpts,
            expected_primary_arm="global_recon_only",
            expected_ckpt_sha256s=shas_old,
            require_seed2=True,
            require_dev_transfer=True,
        )
        is False
    )
    pp_path.write_text("{}", encoding="utf-8")

    # 2. Verify full_pipeline --resume prior artifact upload includes .md & *per_pair_records.json
    repo_mock = tmp_path / "repo_mock"
    s14_dir = repo_mock / "research" / "stage14_open_signal" / "configs"
    s14_dir.mkdir(parents=True)
    cfg_src = Path(_REPO_ROOT) / "research" / "stage14_open_signal" / "configs" / "phase2_ssl_screen.json"
    (s14_dir / "phase2_ssl_screen.json").write_text(cfg_src.read_text(encoding="utf-8"), encoding="utf-8")
    for fn in ("__init__.py", "iq_frontend.py", "phase2_relational_encoder.py", "phase2_ssl_data.py", "phase2_ssl_pretrain.py", "phase2_eval.py", "phase1_legibility_probe.py", "phase1_option_a_probe.py", "analytic_sim.py", "atomic_suite.py", "public_datasets.py", "colab_utils.py"):
        (repo_mock / "research" / "stage14_open_signal" / fn).write_text("# stub\n", encoding="utf-8")

    ext_root = tmp_path / "ext_cache"
    s14b_file = ext_root / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
    s14b_file.parent.mkdir(parents=True)
    s14b_file.write_bytes(b"s14b")
    monkeypatch.setattr(launcher_p2, "default_external_cache_dir", lambda *_a, **_k: ext_root)
    monkeypatch.setattr(launcher_p2, "EXPECTED_STAGE14B_FULL_SHA256", hashlib.sha256(b"s14b").hexdigest())
    monkeypatch.setattr(launcher_p2, "resolve_colab_exe", lambda: "colab")

    up_out = tmp_path / "up_out"
    up_out.mkdir(parents=True)
    for fn in (
        "phase2_step12_screen_report.json",
        "phase2_step12_screen_report.md",
        "phase2_step12_screen_report_per_pair_records.json",
        "phase2_promotion_report.json",
        "phase2_promotion_report.md",
        "phase2_per_pair_records.json",
        "train_summary_step1_s24101.json",
    ):
        (up_out / fn).write_text("{}", encoding="utf-8")

    uploaded_batches: list[list[tuple[str, str]]] = []

    class _FakeColabSess:
        def __init__(self, *a: Any, **kw: Any) -> None:
            self.gpu_tier = "L4"
            self.probe_log = []
            self.session = "fake_sess"

        def __enter__(self) -> "_FakeColabSess":
            return self

        def __exit__(self, *a: Any) -> None:
            return None

    def _rec_upload(_exe: Any, _sess: Any, items: list[tuple[Path, str]], **_kw: Any) -> None:
        uploaded_batches.append([(Path(lp).name, rp) for lp, rp in items])

    monkeypatch.setattr(launcher_p2, "ColabBF16Session", _FakeColabSess)
    monkeypatch.setattr(launcher_p2, "setup_remote_cache", lambda *a, **kw: SimpleNamespace(public_cache_dir="/content/public_datasets"))
    monkeypatch.setattr(launcher_p2, "run_remote_prep", lambda *a, **kw: None)
    monkeypatch.setattr(launcher_p2, "upload_tar_bundle_with_retries", lambda *a, **kw: None)
    monkeypatch.setattr(launcher_p2, "upload_files_with_retries", _rec_upload)
    monkeypatch.setattr(launcher_p2, "run_cmd", lambda *a, **kw: subprocess.CompletedProcess([], 0, stdout='__POLL_META__={"offset":0,"done":true,"alive":false,"chunk_b64":"","sync_manifest_b64":""}\n', stderr=""))
    monkeypatch.setattr(launcher_p2, "download_tar_and_extract", lambda *a, **kw: (True, 0))
    monkeypatch.setattr(launcher_p2, "_sync_remote_checkpoints", lambda *a, **kw: [])

    rc_up = launcher_p2.main(
        [
            "--repo-root", str(repo_mock),
            "--out-dir", str(up_out),
            "--step", "full_pipeline",
            "--resume",
        ]
    )
    assert rc_up == 0
    flat_uploaded = {rp for batch in uploaded_batches for _, rp in batch}
    assert "/content/phase2_out/phase2_step12_screen_report.json" in flat_uploaded
    assert "/content/phase2_out/phase2_step12_screen_report.md" in flat_uploaded
    assert "/content/phase2_out/phase2_step12_screen_report_per_pair_records.json" in flat_uploaded
    assert "/content/phase2_out/phase2_promotion_report.json" in flat_uploaded
    assert "/content/phase2_out/phase2_promotion_report.md" in flat_uploaded
    assert "/content/phase2_out/phase2_per_pair_records.json" in flat_uploaded
    assert "/content/phase2_out/train_summary_step1_s24101.json" in flat_uploaded
