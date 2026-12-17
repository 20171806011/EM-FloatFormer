"""CPU-only unit and invariant tests for Phase 2 Complex-Covariant Relational Encoder (F.B1-F.B4)."""
from __future__ import annotations

import math
import os
import subprocess
import sys
from pathlib import Path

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
from research.stage14_open_signal.analytic_sim import _hann_pulse, generate_c5_phase_collision_pairs
from research.stage14_open_signal.iq_frontend import (
    AcquisitionMetadata,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    TOTAL_PAGE_TOKENS,
)
from research.stage14_open_signal.phase1_legibility_probe import generate_phase1_endpoint_suite
from research.stage14_open_signal.phase2_relational_encoder import (
    BF16_UNIT_ROUNDING_U,
    ComplexLinearNoBias,
    ComplexRadialGate,
    ComplexRelationalEncoder,
    EMMAERelationalPretrainer,
    OrthogonalSubspaceProjector,
    Phase2ProtectedRelationalFrontend,
    STAGE14B_FULL_SHA256,
    apply_pre_norm_parent_mask,
    bf16_spectral_inversion_bound,
    compute_directed_complex_edges,
    crop_views_to_common_support,
    heisenberg_weyl_3mask_intersection,
    heisenberg_weyl_apply,
    heisenberg_weyl_compose,
    heisenberg_weyl_consistency_loss,
    invert_relational_summaries,
    invert_spectral_features,
    load_phase2_from_stage14b_checkpoint,
    shift_bool_mask,
    slice_masked_parent_pages,
    verify_subspace_orthogonality,
)
from research.stage14_open_signal.public_datasets import default_external_cache_dir


def _make_synthetic_waveforms(batch_size: int = 4, seed: int = 24777) -> tuple[np.ndarray, list[AcquisitionMetadata]]:
    rng = np.random.default_rng(seed)
    t = np.arange(PAGE_SAMPLES, dtype=np.float64)
    waves = np.zeros((batch_size, PAGE_SAMPLES), dtype=np.complex64)
    metas: list[AcquisitionMetadata] = []
    for b in range(batch_size):
        amp = float(10.0 ** rng.uniform(-1.5, 1.0))
        f0 = float(rng.uniform(-0.32, 0.32))
        ph = float(rng.uniform(-math.pi, math.pi))
        env = _hann_pulse(PAGE_SAMPLES, 1536.0 + 256.0 * b, 1024) + 0.7 * _hann_pulse(
            PAGE_SAMPLES, 5632.0 - 128.0 * b, 1024
        )
        noise = 0.02 * amp * (rng.standard_normal(PAGE_SAMPLES) + 1j * rng.standard_normal(PAGE_SAMPLES))
        waves[b] = (amp * env * np.exp(1j * (2.0 * math.pi * f0 * t + ph)) + noise).astype(np.complex64)
        metas.append(
            AcquisitionMetadata(
                sample_rate_hz=1_000_000.0,
                center_freq_hz=2_450_000_000.0,
                valid_samples=PAGE_SAMPLES,
                is_calibrated=bool(b % 2 == 0),
                cal_scale_dbm_offset=-20.0 if (b % 2 == 0) else None,
                iq_convention="complex64",
            )
        )
    return waves, metas


# ---------------------------------------------------------------------------
# 1. CPU-Import Safety, Non-Mutation & Repo Hygiene
# ---------------------------------------------------------------------------


def test_cpu_import_safety_and_iq_frontend_non_mutation() -> None:
    script = (
        "import os, sys\n"
        "os.environ['KMP_DUPLICATE_LIB_OK'] = 'TRUE'\n"
        "for mod in ('modal', 'transformers', 'peft', 'fla', 'scripts'):\n"
        "    sys.modules[mod] = None\n"
        f"sys.path.insert(0, {_REPO_ROOT.as_posix()!r})\n"
        "import research.stage14_open_signal.phase2_relational_encoder as p2\n"
        "assert hasattr(p2, 'Phase2ProtectedRelationalFrontend')\n"
        "assert hasattr(p2, 'ComplexRelationalEncoder')\n"
        "assert hasattr(p2, 'EMMAERelationalPretrainer')\n"
    )
    cp = subprocess.run(
        [sys.executable, "-I", "-c", script],
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp.returncode == 0, f"Isolated import failed:\nSTDOUT:{cp.stdout}\nSTDERR:{cp.stderr}"

    # Verify iq_frontend.py has zero modifications
    cp_git = subprocess.run(
        ["git", "diff", "--", "research/stage14_open_signal/iq_frontend.py"],
        cwd=str(_REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp_git.returncode == 0
    assert cp_git.stdout.strip() == "", f"iq_frontend.py was unexpectedly modified:\n{cp_git.stdout}"

    # Verify hygiene on new Part B files
    hyg = check_hygiene(
        [
            _REPO_ROOT / "research" / "stage14_open_signal" / "phase2_relational_encoder.py",
            _REPO_ROOT / "research" / "stage14_open_signal" / "tests" / "test_phase2_relational_encoder.py",
        ],
        repo_root=_REPO_ROOT,
    )
    assert hyg["hygiene_hits"] == 0, f"Hygiene violations detected: {hyg['hits']}"


# ---------------------------------------------------------------------------
# 2. F.B1 — Protected Geometry, Joint Subspace Orthogonality & BF16 Bounds
# ---------------------------------------------------------------------------


def test_protected_geometry_and_stage14b_checkpoint_orthogonality() -> None:
    # Dimension feasibility rejection for small D=320 with d_rel=192 in joint mode (642 + 192 = 834 > 320)
    fe_small = ReversibleIQFrontend(hidden_size=320, beta_init=0.65, seed=14001)
    with pytest.raises(ValueError, match="too small"):
        Phase2ProtectedRelationalFrontend(fe_small, rho=0.5, d_rel=192, orth_mode="joint")

    # Test synthetic D=1024 joint subspace geometry + rho=1.0 rejection
    fe_1024 = ReversibleIQFrontend(hidden_size=1024, beta_init=0.655775, seed=14001)
    with pytest.raises(ValueError, match="rho"):
        Phase2ProtectedRelationalFrontend(fe_1024, rho=1.0, d_rel=192, orth_mode="joint")

    p2_1024 = Phase2ProtectedRelationalFrontend(
        fe_1024,
        relational_encoder=ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer"),
        rho=0.5,
        d_rel=192,
        orth_mode="joint",
    )
    orth_1024 = p2_1024.verify_orthogonality(tol=1e-4, raise_on_fail=True)
    assert orth_1024["passed"] is True
    assert orth_1024["max_isometry_error"] < 1e-4
    assert orth_1024["max_cross_u_error"] < 1e-4

    # Test real Stage 14B checkpoint (D=2560)
    ckpt_path = default_external_cache_dir() / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
    assert ckpt_path.is_file(), f"Missing local Stage 14B checkpoint: {ckpt_path.name}"

    p2, ckpt_info = load_phase2_from_stage14b_checkpoint(
        ckpt_path,
        expected_sha256=STAGE14B_FULL_SHA256,
        rho=0.5,
        d_rel=192,
        orth_mode="joint",
    )
    assert ckpt_info["hidden_size"] == 2560
    orth = ckpt_info["orthogonality"]
    assert orth["passed"] is True
    assert orth["err_qr_iso"] < 1e-4
    assert orth["err_qs_iso"] < 1e-4
    assert orth["err_qm_iso"] < 1e-4
    assert orth["err_u_iso"] < 1e-4
    assert orth["cross_qr_u"] < 1e-4
    assert orth["cross_qs_u"] < 1e-4
    assert orth["cross_qm_u"] < 1e-4
    # Confirm legacy Q_r, Q_s, Q_m are genuinely non-orthogonal (proving joint Q_perp is required)
    assert orth["cross_qr_qs"] > 0.1
    assert p2.orth_proj.complement_dim == 2560 - (307 + 271 + 64)  # 1918

    waves, metas = _make_synthetic_waveforms(batch_size=3)
    with torch.inference_mode():
        legacy_bf16 = p2.legacy_frontend(waves, metas, out_dtype=torch.bfloat16)
        legacy_fp32 = p2.legacy_frontend(waves, metas, out_dtype=torch.float32)

        out_bf16 = p2(waves, metas, out_dtype=torch.bfloat16)
        out_fp32 = p2(waves, metas, out_dtype=torch.float32)

    assert out_bf16.shape == (3, TOTAL_PAGE_TOKENS, 2560)
    assert out_bf16.dtype == torch.bfloat16
    assert out_fp32.shape == (3, TOTAL_PAGE_TOKENS, 2560)
    assert out_fp32.dtype == torch.float32

    # 64 raw + 4 meta protected bytes strictly preserved (torch.equal + int16 view)
    assert torch.equal(out_bf16[:, :NUM_RAW_TOKENS, :], legacy_bf16[:, :NUM_RAW_TOKENS, :])
    assert torch.equal(
        out_bf16[:, :NUM_RAW_TOKENS, :].contiguous().view(torch.int16),
        legacy_bf16[:, :NUM_RAW_TOKENS, :].contiguous().view(torch.int16),
    )
    raw_end = NUM_RAW_TOKENS + NUM_SPEC_TOKENS  # 88
    assert torch.equal(out_bf16[:, raw_end:, :], legacy_bf16[:, raw_end:, :])
    assert torch.equal(
        out_bf16[:, raw_end:, :].contiguous().view(torch.int16),
        legacy_bf16[:, raw_end:, :].contiguous().view(torch.int16),
    )

    # Raw analytical inversion identical
    recon_legacy = p2.legacy_frontend.reconstruct_raw_from_embeddings(legacy_bf16)
    recon_p2 = p2.reconstruct_raw_from_embeddings(out_bf16)
    assert torch.equal(recon_p2, recon_legacy)

    # Spectral slots ARE modified when rho=0.5
    assert not torch.equal(out_bf16[:, NUM_RAW_TOKENS:raw_end, :], legacy_bf16[:, NUM_RAW_TOKENS:raw_end, :])

    # FP64/FP32 left-inverse & BF16 quantization error bound + rho=1.0 rejection
    with torch.inference_mode():
        _, spec_feats, _ = p2.legacy_frontend.encode_features(waves, metas)
        q_s = p2.legacy_frontend.spec_proj.orthogonal_weight()
        u = p2.orth_proj.orthogonal_u()
        beta_s = p2.legacy_frontend.spec_proj.beta

        spec_fp32 = out_fp32[:, NUM_RAW_TOKENS:raw_end, :]
        spec_bf16 = out_bf16[:, NUM_RAW_TOKENS:raw_end, :]
        s_hat_fp32 = invert_spectral_features(spec_fp32, q_s, beta_s, rho=0.5)
        s_hat_bf16 = invert_spectral_features(spec_bf16, q_s, beta_s, rho=0.5)
        h_hat_fp32 = invert_relational_summaries(spec_fp32, u, beta_s, rho=0.5)

        fp32_err = (s_hat_fp32 - spec_feats).norm(dim=-1).max().item()
        assert fp32_err < 1e-4

        # Check BF16 error bound: ||s_hat - s||_2 <= u/a + eta_Q + rho * eta_C / a
        bound = bf16_spectral_inversion_bound(
            0.5,
            eta_q=orth["err_qs_iso"],
            eta_c=orth["cross_qs_u"],
            u_bf16=BF16_UNIT_ROUNDING_U,
        )
        bf16_err = (s_hat_bf16 - spec_feats).norm(dim=-1).max().item()
        # Allow tiny FP32 accumulation slack (1e-5) on top of theoretical worst-case BF16 bound
        assert bf16_err <= bound + 1e-5
        assert abs(bf16_spectral_inversion_bound(0.5) - BF16_UNIT_ROUNDING_U / math.sqrt(0.75)) < 1e-12
        assert h_hat_fp32.norm(dim=-1).sub(1.0).abs().max().item() < 1e-4

    with pytest.raises(ValueError):
        invert_spectral_features(spec_fp32, q_s, beta_s, rho=1.0)
    with pytest.raises(ValueError):
        invert_relational_summaries(spec_fp32, u, beta_s, rho=1.0)
    with pytest.raises(ValueError):
        invert_relational_summaries(spec_fp32, u, beta_s, rho=0.0)
    with pytest.raises(ValueError):
        bf16_spectral_inversion_bound(1.0)

    # rho == 0.0 exact legacy delegation (0 divergence, relation_calls == 0)
    p2_rho0 = Phase2ProtectedRelationalFrontend(
        p2.legacy_frontend,
        relational_encoder=p2.relational_encoder,
        rho=0.0,
        d_rel=192,
        orth_mode="joint",
    )
    p2_rho0.reset_call_counters()
    with torch.inference_mode():
        out0_bf16 = p2_rho0(waves, metas, out_dtype=torch.bfloat16)
        out0_fp32 = p2_rho0(waves, metas, out_dtype=torch.float32)
    assert p2_rho0.relation_calls == 0
    assert p2_rho0.orth_mix_calls == 0
    assert torch.equal(out0_bf16, legacy_bf16)
    assert torch.equal(out0_bf16.contiguous().view(torch.int16), legacy_bf16.contiguous().view(torch.int16))
    assert torch.equal(out0_fp32, legacy_fp32)

    # Multi-page forward_pages parity for protected raw+meta tokens
    waves_2p = np.stack([waves[:2], waves[1:3]], axis=1)  # (2, 2, 8192)
    metas_2p = [
        [
            AcquisitionMetadata(valid_samples=PAGE_SAMPLES, page_index=0, total_pages=2, start_sample_offset=0, is_last_page=False),
            AcquisitionMetadata(valid_samples=PAGE_SAMPLES, page_index=1, total_pages=2, start_sample_offset=7168, overlap_samples=1024, is_last_page=True),
        ]
        for _ in range(2)
    ]
    with torch.inference_mode():
        leg_pages = p2.legacy_frontend.forward_pages(waves_2p, metas_2p, out_dtype=torch.bfloat16)
        p2_pages = p2.forward_pages(waves_2p, metas_2p, out_dtype=torch.bfloat16)
    assert p2_pages.shape == (2, 2 * TOTAL_PAGE_TOKENS, 2560)
    assert torch.equal(p2_pages[:, :NUM_RAW_TOKENS, :], leg_pages[:, :NUM_RAW_TOKENS, :])
    assert torch.equal(p2_pages[:, 88:92, :], leg_pages[:, 88:92, :])
    assert torch.equal(p2_pages[:, 92 : 92 + NUM_RAW_TOKENS, :], leg_pages[:, 92 : 92 + NUM_RAW_TOKENS, :])
    assert torch.equal(p2_pages[:, 92 + 88 : 92 + 92, :], leg_pages[:, 92 + 88 : 92 + 92, :])

    # Verify learn_u=True preserves exact joint orthogonality even after AdamW weight-decay step
    p2_learn_u = Phase2ProtectedRelationalFrontend(
        fe_1024,
        relational_encoder=ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer"),
        rho=0.5,
        d_rel=192,
        orth_mode="joint",
        learn_u=True,
    )
    opt = torch.optim.AdamW([p2_learn_u.orth_proj.raw_u_weight], lr=1e-2, weight_decay=0.1)
    opt.zero_grad()
    u_loss = p2_learn_u(waves[:2], metas[:2], out_dtype=torch.float32)[:, NUM_RAW_TOKENS:raw_end, :].pow(2).mean()
    u_loss.backward()
    opt.step()
    orth_post = p2_learn_u.verify_orthogonality(tol=1e-4, raise_on_fail=True)
    assert orth_post["passed"] is True


# ---------------------------------------------------------------------------
# 3. F.B2 — U(1) Gauge Covariance, Antisymmetric Edges & C5 Chirality
# ---------------------------------------------------------------------------


def test_u1_gauge_covariance_and_c5_chirality() -> None:
    torch.manual_seed(24002)
    enc_global = ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer", seed=24101)
    enc_local = ComplexRelationalEncoder(d_rel=192, encoder_mode="local_only", seed=24101)
    enc_local.load_state_dict(enc_global.state_dict(), strict=True)
    enc_global.eval()
    enc_local.eval()

    waves, metas = _make_synthetic_waveforms(batch_size=2, seed=24888)
    iq_t = torch.from_numpy(waves).unsqueeze(1)  # (2, 1, 8192)

    with torch.inference_mode():
        bb_0 = enc_global.encode_backbone(iq_t, metadata_pages=[[m] for m in metas])
        h_0 = enc_global(iq_t, metadata_pages=[[m] for m in metas])

    # Unit norm check on active signals
    h_norms = h_0.norm(dim=-1)
    assert torch.allclose(h_norms, torch.ones_like(h_norms), atol=1e-5)

    # U(1) gauge check across multiple rotations including exact theta = pi (x -> -x)
    for theta in (math.pi, -math.pi / 2.0, 0.73, -2.19):
        phase = torch.complex(torch.tensor(math.cos(theta)), torch.tensor(math.sin(theta)))
        iq_rot = iq_t * phase
        with torch.inference_mode():
            bb_r = enc_global.encode_backbone(iq_rot, metadata_pages=[[m] for m in metas])
            h_r = enc_global(iq_rot, metadata_pages=[[m] for m in metas])

        z0 = torch.complex(bb_0["z_re"], bb_0["z_im"])
        zr = torch.complex(bb_r["z_re"], bb_r["z_im"])
        z_cov_err = (zr - phase * z0).abs().pow(2).sum().sqrt() / z0.abs().pow(2).sum().sqrt().clamp(min=1e-8)
        r_inv_err = (bb_r["r_inv"] - bb_0["r_inv"]).norm() / bb_0["r_inv"].norm().clamp(min=1e-8)
        h_inv_err = (h_r - h_0).norm() / h_0.norm().clamp(min=1e-8)

        assert float(z_cov_err.item()) < 1e-5, f"Z covariance violated at theta={theta}: {z_cov_err.item()}"
        assert float(r_inv_err.item()) < 1e-5, f"R invariance violated at theta={theta}: {r_inv_err.item()}"
        assert float(h_inv_err.item()) < 1e-5, f"h invariance violated at theta={theta}: {h_inv_err.item()}"

    # Directed antisymmetric imaginary edge lane Im(z_i conj(z_j))
    z_rand = torch.complex(torch.randn(2, 16, 64), torch.randn(2, 16, 64))
    vm = torch.ones((2, 16), dtype=torch.bool)
    vm[1, 12:] = False
    e_re, e_im = compute_directed_complex_edges(z_rand, vm, num_heads=4, return_real_and_imag=True)
    # Antisymmetry: E_im[j, i] == -E_im[i, j], diagonal == 0
    assert torch.allclose(e_im, -e_im.transpose(1, 2), atol=1e-6)
    diag = torch.diagonal(e_im, dim1=1, dim2=2)
    assert torch.allclose(diag, torch.zeros_like(diag), atol=1e-7)

    # Anti-conjugacy: z -> conj(z) flips E_im -> -E_im while preserving E_re
    e_re_conj, e_im_conj = compute_directed_complex_edges(torch.conj(z_rand), vm, num_heads=4, return_real_and_imag=True)
    assert torch.allclose(e_im_conj, -e_im, atol=1e-6)
    assert torch.allclose(e_re_conj, e_re, atol=1e-6)

    # U(1) invariance of directed edges
    rot = torch.exp(torch.tensor(1j * 1.37))
    e_re_rot, e_im_rot = compute_directed_complex_edges(z_rand * rot, vm, num_heads=4, return_real_and_imag=True)
    assert torch.allclose(e_im_rot, e_im, atol=1e-5)
    assert torch.allclose(e_re_rot, e_re, atol=1e-5)

    # C5 separated-pulse +-pi/2 chirality: global_4layer >> local_only
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    p1 = _hann_pulse(n, 1536.0, 1024)  # patches 8..15
    p2 = _hann_pulse(n, 5632.0, 1024)  # patches 40..47 (25 patches > 4 * r_loc=12 apart)
    carr = np.exp(1j * (2.0 * math.pi * 0.13 * t + 0.4))
    x_plus = ((p1 + 1j * p2) * carr).astype(np.complex64)
    x_minus = ((p1 - 1j * p2) * carr).astype(np.complex64)
    x_pair = torch.from_numpy(np.stack([x_plus, x_minus], axis=0)).unsqueeze(1)  # (2, 1, 8192)

    with torch.inference_mode():
        h_glob = enc_global(x_pair)
        h_loc = enc_local(x_pair)
        e_glob = enc_global.compute_directed_complex_edges(x_pair)

    glob_sep = float((h_glob[0] - h_glob[1]).norm().item())
    loc_sep = float((h_loc[0] - h_loc[1]).norm().item())
    assert glob_sep > 1e-2, f"Expected nonzero global C5 +-pi/2 separation, got {glob_sep}"
    assert loc_sep < 1e-4, f"Expected local_only blind to separated C5 pulses, got {loc_sep}"
    assert glob_sep > 100.0 * max(loc_sep, 1e-8)
    # Verify encoder directed edge tensor is also strictly antisymmetric
    assert torch.allclose(e_glob, -e_glob.transpose(1, 2), atol=1e-6)

    # Silence and all-masked inputs -> finite unit-norm sentinel (zero NaNs/Infs)
    x_zero = torch.zeros((2, 1, PAGE_SAMPLES), dtype=torch.complex64)
    all_false = torch.zeros((2, 1, PAGE_SAMPLES), dtype=torch.bool)
    with torch.inference_mode():
        h_sil = enc_global(x_zero)
        h_msk = enc_global(x_pair, sample_valid_mask=all_false)
    for h_s in (h_sil, h_msk):
        assert torch.isfinite(h_s).all()
        assert torch.allclose(h_s.norm(dim=-1), torch.ones((2, NUM_SPEC_TOKENS)), atol=1e-6)
        assert torch.equal(h_s[0], h_s[1])


# ---------------------------------------------------------------------------
# 4. F.B3 — power_only Cutoff & Strict BF16 Equality
# ---------------------------------------------------------------------------


def test_power_only_cutoff_and_c5_bf16_equality() -> None:
    fe_base = ReversibleIQFrontend(hidden_size=1024, beta_init=0.655775, ablation_mode="power_only", seed=14001)
    fe_leg_pow = ReversibleIQFrontend(hidden_size=1024, beta_init=0.655775, ablation_mode="power_only", seed=14001)
    fe_leg_pow.load_state_dict(fe_base.state_dict(), strict=True)

    p2_pow = Phase2ProtectedRelationalFrontend(
        fe_base,
        relational_encoder=ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer"),
        rho=0.5,
        d_rel=192,
        orth_mode="joint",
    )
    assert p2_pow.ablation_mode == "power_only"

    hook_calls = 0

    def _rel_hook(_mod, _inp, _out) -> None:
        nonlocal hook_calls
        hook_calls += 1

    handle = p2_pow.relational_encoder.register_forward_hook(_rel_hook)
    try:
        # 1. generate_c5_phase_collision_pairs separated pulses
        c5_dict = generate_c5_phase_collision_pairs(num_pairs=8, seed=14555)
        sp_p, sp_m, sp_meta = c5_dict["separated_pulse_pairs"]

        # 2. Admitted antipodal continuous_c5_phase twins (+-pi/2, random dphi0, and Phase 1 promotion suite)
        n = PAGE_SAMPLES
        t = np.arange(n, dtype=np.float64)
        p1 = _hann_pulse(n, 1536.0, 1024)
        p2 = _hann_pulse(n, 5632.0, 1024)
        anti_0 = np.zeros((4, n), dtype=np.complex64)
        anti_1 = np.zeros((4, n), dtype=np.complex64)
        anti_meta: list[AcquisitionMetadata] = []
        for idx, dphi0 in enumerate((math.pi / 2.0, -math.pi / 2.0, 0.73, -1.89)):
            carr = np.exp(1j * (2.0 * math.pi * 0.27 * t + 0.3 * idx))
            seg1 = 2.5 * p1 * carr
            seg2 = 2.5 * p2 * carr * np.exp(1j * dphi0)
            anti_0[idx] = (seg1 + seg2).astype(np.complex64)
            anti_1[idx] = (seg1 - seg2).astype(np.complex64)
            anti_meta.append(AcquisitionMetadata(sample_rate_hz=1_000_000.0, center_freq_hz=2_450_000_000.0, valid_samples=n))

        c5_suite = generate_phase1_endpoint_suite(
            "continuous_c5_phase",
            split="phase1_promotion",
            num_pairs=16,
            fe_power_check=fe_leg_pow,
        )
        suite_x0 = np.stack([pr.member_0.waveform for pr in c5_suite.pairs], axis=0)
        suite_x1 = np.stack([pr.member_1.waveform for pr in c5_suite.pairs], axis=0)
        suite_meta = [pr.member_0.metadata for pr in c5_suite.pairs]

        with torch.inference_mode():
            p2_pow.reset_call_counters()
            out_sp_p_f32 = p2_pow(sp_p, sp_meta, out_dtype=torch.float32)
            out_sp_m_f32 = p2_pow(sp_m, sp_meta, out_dtype=torch.float32)
            out_sp_p = p2_pow(sp_p, sp_meta, out_dtype=torch.bfloat16)
            out_sp_m = p2_pow(sp_m, sp_meta, out_dtype=torch.bfloat16)
            leg_sp_p = fe_leg_pow(sp_p, sp_meta, out_dtype=torch.bfloat16)
            leg_sp_m = fe_leg_pow(sp_m, sp_meta, out_dtype=torch.bfloat16)

            out_a0 = p2_pow(anti_0, anti_meta, out_dtype=torch.bfloat16)
            out_a1 = p2_pow(anti_1, anti_meta, out_dtype=torch.bfloat16)
            leg_a0 = fe_leg_pow(anti_0, anti_meta, out_dtype=torch.bfloat16)

            out_s0 = p2_pow(suite_x0, suite_meta, out_dtype=torch.bfloat16)
            out_s1 = p2_pow(suite_x1, suite_meta, out_dtype=torch.bfloat16)
            leg_s0 = fe_leg_pow(suite_x0, suite_meta, out_dtype=torch.bfloat16)
    finally:
        handle.remove()

    assert hook_calls == 0
    assert p2_pow.relation_calls == 0
    assert p2_pow.orth_mix_calls == 0

    # Separated pulse collision pairs: exact BF16 parity with legacy power_only + <5e-5 FP32 twin diff
    assert torch.equal(out_sp_p, leg_sp_p)
    assert torch.equal(out_sp_m, leg_sp_m)
    assert torch.equal(out_sp_p.contiguous().view(torch.int16), leg_sp_p.contiguous().view(torch.int16))
    assert float((out_sp_p_f32 - out_sp_m_f32).abs().max().item()) < 5e-5

    # Antipodal C5 twins (+-pi/2 & Phase 1 suite): 100% strict BF16 torch.equal + int16 view
    for x, y, leg in ((out_a0, out_a1, leg_a0), (out_s0, out_s1, leg_s0)):
        assert x.dtype == y.dtype == torch.bfloat16
        assert x.shape[1:] == (TOTAL_PAGE_TOKENS, 1024)
        assert torch.equal(x, y)
        assert torch.equal(x.contiguous().view(torch.int16), y.contiguous().view(torch.int16))
        assert torch.equal(x, leg)
        assert torch.equal(x.contiguous().view(torch.int16), leg.contiguous().view(torch.int16))


# ---------------------------------------------------------------------------
# 5. F.B4 — Heisenberg-Weyl 3-Mask Intersection & Edge Cases
# ---------------------------------------------------------------------------


def test_heisenberg_weyl_3mask_and_edge_cases() -> None:
    rng = np.random.default_rng(24004)

    # 120 random tuples in FP64 (residual < 1e-12) across positive/negative d, holed masks, off-grid nu
    n_len = 37
    for trial in range(120):
        xr = rng.standard_normal(n_len)
        xi = rng.standard_normal(n_len)
        x = torch.complex(torch.from_numpy(xr), torch.from_numpy(xi)).to(dtype=torch.complex128)

        m_src = torch.from_numpy(rng.random(n_len) > 0.25)
        m_mid = torch.from_numpy(rng.random(n_len) > 0.25)
        m_out = torch.from_numpy(rng.random(n_len) > 0.25)

        phi1 = float(rng.uniform(-math.pi, math.pi))
        phi2 = float(rng.uniform(-math.pi, math.pi))
        nu1 = float(rng.uniform(-0.45, 0.45))  # off-grid
        nu2 = float(rng.uniform(-0.45, 0.45))
        d1 = int(rng.integers(-8, 9))
        d2 = int(rng.integers(-8, 9))

        x_mid = heisenberg_weyl_apply(x, phi2, nu2, d2, src_mask=m_src, out_mask=m_mid)
        x_comp = heisenberg_weyl_apply(x_mid, phi1, nu1, d1, out_mask=m_out)

        phi12, nu12, d12 = heisenberg_weyl_compose(phi1, nu1, d1, phi2, nu2, d2)
        v_mask = heisenberg_weyl_3mask_intersection(m_src, m_mid, m_out, d1, d2)
        x_direct = heisenberg_weyl_apply(x, phi12, nu12, d12, out_mask=v_mask)

        res = heisenberg_weyl_consistency_loss(x_comp, x_direct, v_mask)
        if not res["empty_support"]:
            assert res["max_abs_err"] < 1e-12, f"Trial {trial} exceeded FP64 residual: {res['max_abs_err']}"
            assert float(res["loss"].item()) < 1e-24

    # Explicit d1 = -d2 != 0 mid-truncation counterexample
    n_ce = 11
    x_ce = torch.zeros((n_ce,), dtype=torch.complex128)
    x_ce[0] = 3.0 + 1.5j
    x_ce[1] = -2.0 + 0.5j
    x_ce[5] = 1.2 - 0.7j
    all_true = torch.ones((n_ce,), dtype=torch.bool)
    d1_ce, d2_ce = 3, -3  # d12 = 0, naive start/end mask = all_true!
    x_mid_ce = heisenberg_weyl_apply(x_ce, 0.25, 0.13, d2_ce, src_mask=all_true, out_mask=all_true)
    x_comp_ce = heisenberg_weyl_apply(x_mid_ce, -0.4, -0.07, d1_ce, out_mask=all_true)
    phi12_ce, nu12_ce, d12_ce = heisenberg_weyl_compose(-0.4, -0.07, d1_ce, 0.25, 0.13, d2_ce)
    assert d12_ce == 0

    v_ce = heisenberg_weyl_3mask_intersection(all_true, all_true, all_true, d1_ce, d2_ce)
    expected_v = torch.tensor([False, False, False] + [True] * 8, dtype=torch.bool)
    assert torch.equal(v_ce, expected_v)

    x_dir_v = heisenberg_weyl_apply(x_ce, phi12_ce, nu12_ce, d12_ce, out_mask=v_ce)
    x_dir_naive = heisenberg_weyl_apply(x_ce, phi12_ce, nu12_ce, d12_ce, out_mask=all_true)
    res_v = heisenberg_weyl_consistency_loss(x_comp_ce, x_dir_v, v_ce)
    res_naive = heisenberg_weyl_consistency_loss(x_comp_ce, x_dir_naive, all_true)
    assert res_v["max_abs_err"] < 1e-12
    assert res_naive["max_abs_err"] > 1.0  # Naive start/end mask misses truncated indices 0, 1

    # Empty support handling (must return valid_count=0, empty_support=True, loss=0.0, no div-by-zero)
    m_empty_out = torch.zeros((n_ce,), dtype=torch.bool)
    v_empty = heisenberg_weyl_3mask_intersection(all_true, all_true, m_empty_out, 2, -1)
    assert not bool(v_empty.any().item())
    res_empty = heisenberg_weyl_consistency_loss(x_comp_ce, x_dir_v, v_empty)
    assert res_empty["empty_support"] is True
    assert res_empty["valid_count"] == 0
    assert float(res_empty["loss"].item()) == 0.0

    # Off-grid nu time-domain modulation vs naive FFT bin rounding
    n_stft = 256
    t_s = torch.arange(n_stft, dtype=torch.float64)
    x_tone = torch.exp(1j * 2.0 * math.pi * 0.10 * t_s).to(dtype=torch.complex64)
    nu_off = 0.037  # not a multiple of 1/256 = 0.00390625
    x_mod = heisenberg_weyl_apply(x_tone, 0.0, nu_off, 0)
    win = torch.hann_window(64, periodic=True, dtype=torch.float32)
    z_mod = torch.stft(x_mod.unsqueeze(0), n_fft=64, hop_length=16, window=win, center=False, return_complex=True, onesided=False)
    # Exact time-domain modulation of x_tone matches z_mod identically; bin rounding by round(nu_off*64)=2 (2/64=0.03125) differs
    nu_round = round(nu_off * 64) / 64.0
    x_round = heisenberg_weyl_apply(x_tone, 0.0, nu_round, 0)
    z_round = torch.stft(x_round.unsqueeze(0), n_fft=64, hop_length=16, window=win, center=False, return_complex=True, onesided=False)
    assert (z_mod - z_round).abs().max().item() > 1.0

    # Pre-forward common-support crop guarantees U(1) / shift view consistency in ComplexRelationalEncoder
    enc = ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer", seed=24101)
    enc.eval()
    m_a = torch.ones((1, 1, PAGE_SAMPLES), dtype=torch.bool)
    m_a[:, :, :512] = False
    m_b = torch.ones((1, 1, PAGE_SAMPLES), dtype=torch.bool)
    m_b[:, :, -768:] = False
    x_base = torch.from_numpy(_make_synthetic_waveforms(1, seed=24901)[0]).unsqueeze(1)
    x_view1 = x_base.clone()
    x_view1[:, :, :512] = 999.0 + 0j  # corrupted outside m_a
    x_view2 = x_base * torch.exp(torch.tensor(1j * 0.85))
    x_view2[:, :, -768:] = -777.0 + 0j  # corrupted outside m_b
    v1_crop, v2_crop, common_m, is_empty = crop_views_to_common_support(x_view1, m_a, x_view2, m_b)
    assert not is_empty
    with torch.inference_mode():
        h_v1 = enc(v1_crop, sample_valid_mask=common_m)
        h_v2 = enc(v2_crop, sample_valid_mask=common_m)
    assert float((h_v1 - h_v2).norm().item()) < 1e-5


# ---------------------------------------------------------------------------
# 6. F.B4 — Pre-Norm EM-MAE Parent Masking & Nuisance Lane Baselines
# ---------------------------------------------------------------------------


def test_pre_norm_em_mae_parent_masking_and_nuisance_lanes() -> None:
    torch.manual_seed(24006)
    fe_leg = ReversibleIQFrontend(hidden_size=1024, beta_init=0.655775, seed=14001)
    p2 = Phase2ProtectedRelationalFrontend(
        fe_leg,
        relational_encoder=ComplexRelationalEncoder(d_rel=192, encoder_mode="global_4layer", seed=24101),
        rho=0.5,
        d_rel=192,
        orth_mode="joint",
    )
    p2.eval()
    pretrainer = EMMAERelationalPretrainer(p2, decoder_hidden=128)
    pretrainer.eval()

    # Multi-page parent recording (2 overlapping pages: hop=7168, overlap=[7168, 8192))
    parent_len = 15360
    t = np.arange(parent_len, dtype=np.float64)
    x_np = (1.5 * np.exp(1j * (2.0 * math.pi * 0.11 * t + 0.3)) + 0.4 * np.exp(1j * (2.0 * math.pi * -0.23 * t))).astype(
        np.complex64
    )
    x_parent = torch.from_numpy(x_np).unsqueeze(0)  # (1, 15360)

    # Draw parent mask independent of signal truth, spanning the [7168, 8192) overlap boundary!
    parent_keep = torch.ones((1, parent_len), dtype=torch.bool)
    parent_keep[:, 2048:2560] = False
    parent_keep[:, 7500:7900] = False  # inside overlap between page 0 [0..8192) and page 1 [7168..15360)
    parent_keep[:, 11000:11512] = False

    # Verify overlap sample hiding consistency across pages
    sliced = slice_masked_parent_pages(x_parent, parent_keep, adc_fullscale=10.0)
    # Sample 7600 is in page 0 at local 7600 and in page 1 at local 7600 - 7168 = 432
    assert not bool(sliced["keep_pages"][0, 0, 7600].item())
    assert not bool(sliced["keep_pages"][0, 1, 7600 - 7168].item())

    # Mutate hidden samples violently (1e4 spike + phase shift) while holding mask, visible samples, and external cal constant
    x_mut = x_parent.clone()
    x_mut[~parent_keep] = x_mut[~parent_keep] * (1e4 * torch.exp(torch.tensor(1j * 1.23))) + 50.0

    with torch.inference_mode():
        res_a = pretrainer.forward_mae(x_parent, parent_keep, sample_rate_hz=1e6, adc_fullscale=10.0, out_dtype=torch.bfloat16)
        res_b = pretrainer.forward_mae(x_mut, parent_keep, sample_rate_hz=1e6, adc_fullscale=10.0, out_dtype=torch.bfloat16)

    # Bitwise equality across ALL model-visible derived tensors
    for key in ("x_vis_pages", "raw_feats", "spec_feats", "meta_feats", "tokens", "h", "pred_pages"):
        ta = res_a[key]
        tb = res_b[key]
        assert torch.equal(ta, tb), f"Hidden sample leaked into {key}!"
        if ta.dtype == torch.bfloat16:
            assert torch.equal(ta.contiguous().view(torch.int16), tb.contiguous().view(torch.int16))
    assert res_a["metadata_pages"] == res_b["metadata_pages"]

    # Target and MAE loss MUST change (supervision active, not dropped)
    assert not torch.equal(res_a["target_pages"], res_b["target_pages"])
    assert abs(float(res_a["loss"].item()) - float(res_b["loss"].item())) > 1e3

    # Verify pre-norm helper sanitizes immediately
    xv, kv = apply_pre_norm_parent_mask(x_mut, parent_keep)
    assert torch.all(xv[~kv] == 0)

    # Verify EM-MAE auxiliary decoder gradient flows into relational_encoder ONLY (never raw/meta)
    pretrainer.zero_grad()
    res_grad = pretrainer.forward_mae(x_parent, parent_keep, sample_rate_hz=1e6, out_dtype=torch.float32)
    res_grad["loss"].backward()
    rel_grad_norm = sum(
        float(p.grad.norm().item()) for p in p2.relational_encoder.parameters() if p.grad is not None
    )
    assert rel_grad_norm > 0.0
    for p in p2.legacy_frontend.parameters():
        assert p.grad is None

    # Verify shift_bool_mask edge cases (d=0, d>=N, d<=-N)
    m_edge = torch.tensor([True, False, True, True], dtype=torch.bool)
    assert torch.equal(shift_bool_mask(m_edge, 0), m_edge)
    assert not bool(shift_bool_mask(m_edge, 4).any().item())
    assert not bool(shift_bool_mask(m_edge, -4).any().item())
    assert torch.equal(shift_bool_mask(m_edge, -1), torch.tensor([False, True, True, False], dtype=torch.bool))

    # Equal-norm nuisance lane baselines (constant, random, shuffled_mismatch) at rho=0.5
    waves, metas = _make_synthetic_waveforms(batch_size=3, seed=24999)
    beta_s = float(fe_leg.spec_proj.beta.item())
    raw_end = NUM_RAW_TOKENS + NUM_SPEC_TOKENS

    with torch.inference_mode():
        legacy_bf16 = fe_leg(waves, metas, out_dtype=torch.bfloat16)

        for lane in ("constant", "random", "shuffled_mismatch"):
            p2_lane = Phase2ProtectedRelationalFrontend(
                fe_leg,
                relational_encoder=p2.relational_encoder,
                rho=0.5,
                d_rel=192,
                orth_mode="joint",
                lane_mode=lane,  # type: ignore[arg-type]
                nuisance_seed=24501,
            )
            p2_lane.eval()
            out_fp32, h_lane, _ = p2_lane.forward_with_summaries(waves, metas, out_dtype=torch.float32)
            out_bf16 = p2_lane(waves, metas, out_dtype=torch.bfloat16)

            assert h_lane is not None
            assert torch.allclose(h_lane.norm(dim=-1), torch.ones((3, NUM_SPEC_TOKENS)), atol=1e-5)

            # Exact FP32 spectral token norm == beta_s
            spec_norms = out_fp32[:, NUM_RAW_TOKENS:raw_end, :].norm(dim=-1)
            assert torch.allclose(spec_norms, torch.full_like(spec_norms, beta_s), atol=1e-4)

            # Protected 64 raw + 4 meta bytes strictly preserved
            assert torch.equal(out_bf16[:, :NUM_RAW_TOKENS, :], legacy_bf16[:, :NUM_RAW_TOKENS, :])
            assert torch.equal(out_bf16[:, raw_end:, :], legacy_bf16[:, raw_end:, :])

            if lane == "constant":
                assert torch.equal(h_lane[0], h_lane[1])
                assert torch.equal(h_lane[1], h_lane[2])
            elif lane == "random":
                # Same seed + independent of waveform bytes
                _, h_rand_mut, _ = p2_lane.forward_with_summaries(waves * 3.14 + 0.5, metas, out_dtype=torch.float32)
                assert h_rand_mut is not None
                assert torch.equal(h_lane, h_rand_mut)
            elif lane == "shuffled_mismatch":
                _, h_real, _ = p2.forward_with_summaries(waves, metas, out_dtype=torch.float32)
                assert h_real is not None
                assert torch.equal(h_lane[0], h_real[1])
                assert torch.equal(h_lane[1], h_real[2])
                assert torch.equal(h_lane[2], h_real[0])

                with pytest.raises(ValueError, match="batch_size >= 2"):
                    p2_lane(waves[:1], metas[:1], out_dtype=torch.float32)
