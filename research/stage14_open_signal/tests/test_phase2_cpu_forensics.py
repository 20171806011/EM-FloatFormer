"""Unit & Regression Tests for Phase 2 Zero-GPU CPU Forensics."""
from __future__ import annotations

import hashlib
import json
import math
import subprocess
import sys
from pathlib import Path
from typing import Any

import numpy as np
import pytest
import torch
import torch.nn.functional as F

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal.iq_frontend import (
    AcquisitionMetadata,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
)
from research.stage14_open_signal.phase1_legibility_probe import (
    PHASE1_ENDPOINTS,
    Phase1Example,
    Phase1TwinPair,
    build_phase1_coord_features,
    build_phase1_token_valid_mask,
    wrap_pi,
)
from research.stage14_open_signal.phase2_cpu_forensics import (
    ALL_FORENSIC_ARMS,
    ARM_CKPT_FILENAMES,
    compute_e_spec_rel_from_components,
    compute_r_scalars_twin_diffs,
    compute_twin_diff_metrics,
    extract_legacy_spectral_suite,
    extract_relational_h_for_examples,
    fit_and_eval_forensic_probe,
    main as forensics_main,
    summarize_backbone_pair_diffs,
    trace_relational_encoder_stages,
)
from research.stage14_open_signal.phase2_eval import generate_phase2_endpoint_suite
from research.stage14_open_signal.phase2_relational_encoder import (
    ComplexRelationalEncoder,
    Phase2ProtectedRelationalFrontend,
)

_REPO_ROOT = Path(__file__).resolve().parents[3]


def _make_synthetic_phase2_checkpoints(tmp_path: Path, *, hidden_size: int = 896, d_rel: int = 192) -> tuple[Path, str, Path]:
    """Create valid synthetic Stage 14B + all 6 exported Phase 2 SSL checkpoints in tmp_path."""
    qr_fe = ReversibleIQFrontend(hidden_size=hidden_size, beta_init=0.655775, learn_beta=True, seed=14001).eval()
    s14b_path = tmp_path / "stage14b_synth.pt"
    torch.save(
        {
            "schema": "stage14b_frontend_v1",
            "ablation_mode": "full",
            "hidden_size": hidden_size,
            "beta_init": 0.655775,
            "frontend_state_dict": qr_fe.state_dict(),
        },
        s14b_path,
    )
    s14b_sha = hashlib.sha256(s14b_path.read_bytes()).hexdigest()

    ckpt_dir = tmp_path / "phase2_ssl"
    ckpt_dir.mkdir(parents=True, exist_ok=True)

    enc_base = ComplexRelationalEncoder(d_rel=d_rel, seed=24101).eval()
    fe_base = Phase2ProtectedRelationalFrontend(
        qr_fe,
        relational_encoder=enc_base,
        rho=0.5,
        d_rel=d_rel,
        orth_mode="joint",
        lane_mode="relational",
    ).eval()

    arm_specs: dict[str, tuple[float, str, str, int]] = {
        "qr_rho0": (0.0, "relational", "step1", 0),
        "const_nuisance": (0.5, "constant", "step1", 0),
        "rand_nuisance": (0.5, "random", "step1", 0),
        "shuffled_mismatch": (0.5, "shuffled_mismatch", "step1", 0),
        "global_recon_only": (0.5, "relational", "step1", 64),
        "global_recon_plus_op": (0.5, "relational", "step2", 64),
    }

    for arm_name, (rho, lane_mode, step_name, exposures) in arm_specs.items():
        enc = ComplexRelationalEncoder(d_rel=d_rel, seed=24101).eval()
        enc.load_state_dict(enc_base.state_dict(), strict=True)
        if arm_name == "global_recon_only":
            with torch.no_grad():
                enc.read_out.weight.mul_(1.05)
        elif arm_name == "global_recon_plus_op":
            with torch.no_grad():
                enc.read_out.weight.mul_(0.95)
        torch.save(
            {
                "schema": "phase2_ssl_exported_v1",
                "arm_name": arm_name,
                "step_name": step_name,
                "seed": 24101,
                "exposures": exposures,
                "stage14b_sha256": s14b_sha,
                "hidden_size": hidden_size,
                "d_rel": d_rel,
                "rho": rho,
                "orth_mode": "joint",
                "lane_mode": lane_mode,
                "encoder_mode": "global_4layer",
                "r_loc": 3,
                "c_complex": 64,
                "c_real": 64,
                "num_heads": 4,
                "relational_encoder_state_dict": enc.state_dict(),
                "orth_proj_state_dict": fe_base.orth_proj.state_dict(),
                "external_readers_included": False,
                "auxiliary_decoder_stripped": True,
                "screen_metadata": {},
            },
            ckpt_dir / ARM_CKPT_FILENAMES[arm_name],
        )

    return s14b_path, s14b_sha, ckpt_dir


# ---------------------------------------------------------------------------
# 1. Extraction Parity (e_spec_qr, e_spec_rel, backbone trace)
# ---------------------------------------------------------------------------


def test_extraction_parity_and_mixing_identity() -> None:
    hidden_size = 896
    d_rel = 192
    qr_fe = ReversibleIQFrontend(hidden_size=hidden_size, beta_init=0.655775, learn_beta=True, seed=14001).eval()
    enc = ComplexRelationalEncoder(d_rel=d_rel, seed=24101).eval()
    fe = Phase2ProtectedRelationalFrontend(
        qr_fe,
        relational_encoder=enc,
        rho=0.5,
        d_rel=d_rel,
        orth_mode="joint",
        lane_mode="relational",
    ).eval()

    suite = generate_phase2_endpoint_suite("continuous_c5_phase", split="phase2_promotion", num_pairs=16)
    m0 = [p.member_0 for p in suite.pairs]
    m1 = [p.member_1 for p in suite.pairs]

    # Verify e_spec_qr matches qr_fe(iq)[:, 64:88, :]
    leg = extract_legacy_spectral_suite(
        qr_fe, m0, m1, endpoint="continuous_c5_phase", batch_size=8, verify_sample_parity=True
    )
    bx0 = np.stack([ex.waveform for ex in m0], axis=0)
    bm0 = [ex.metadata for ex in m0]
    with torch.inference_mode():
        ref_tok0 = qr_fe(bx0, bm0, out_dtype=torch.float32)[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
    assert torch.allclose(leg.e_spec_qr_m0, ref_tok0, atol=1e-5, rtol=1e-5)

    # Verify e_spec_rel == a * e_spec_qr + rho * beta_s * U h
    h0 = extract_relational_h_for_examples(fe, m0, batch_size=8, verify_sample_parity=True)
    h1 = extract_relational_h_for_examples(fe, m1, batch_size=8, verify_sample_parity=True)
    erel0 = compute_e_spec_rel_from_components(fe, leg.e_spec_qr_m0, h0)
    erel1 = compute_e_spec_rel_from_components(fe, leg.e_spec_qr_m1, h1)

    with torch.inference_mode():
        tok_rel0, h_fw0, _ = fe.forward_with_summaries(bx0, bm0, out_dtype=torch.float32)
    assert h_fw0 is not None
    assert torch.allclose(h0, h_fw0, atol=1e-6, rtol=1e-6)
    assert torch.allclose(erel0, tok_rel0[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :], atol=1e-5, rtol=1e-5)

    # Separated C5 twins must have identical e_spec_qr and exact mixing norm identity
    beta_s = float(qr_fe.spec_proj.beta.item())
    twin_stats = compute_twin_diff_metrics(
        h0,
        h1,
        leg.e_spec_qr_m0,
        leg.e_spec_qr_m1,
        erel0=erel0,
        erel1=erel1,
        beta_s=beta_s,
        rho=0.5,
    )
    assert twin_stats["e_spec_qr_l2"]["max"] < 1e-6
    assert twin_stats["mixing_identity_check"]["passed"] is True
    assert twin_stats["mixing_identity_check"]["max_abs_diff"] < 1e-5

    # Verify backbone intermediate trace parity against encode_backbone & forward
    trace0 = trace_relational_encoder_stages(enc, m0, batch_size=8, verify_sample_parity=True)
    trace1 = trace_relational_encoder_stages(enc, m1, batch_size=8, verify_sample_parity=False)
    assert torch.allclose(trace0["h_out"], h0, atol=1e-6, rtol=1e-6)
    bb_summary = summarize_backbone_pair_diffs(trace0, trace1)
    assert "stem" in bb_summary and "block_3_global" in bb_summary and "h_out" in bb_summary
    assert bb_summary["stem"]["e_im_l2"]["max"] >= 0.0


# ---------------------------------------------------------------------------
# 2. Twin-Diff & Conjugation Norms
# ---------------------------------------------------------------------------


def test_conjugation_and_r_scalar_twin_norms() -> None:
    enc = ComplexRelationalEncoder(d_rel=192, seed=24101).eval()
    suite_c5 = generate_phase2_endpoint_suite("continuous_c5_phase", split="phase2_promotion", num_pairs=16)
    m0 = [p.member_0 for p in suite_c5.pairs]
    conj_m0 = [
        Phase1Example(
            example_id=f"{ex.example_id}_conj",
            split=ex.split,
            endpoint=ex.endpoint,
            parent_group_id=ex.parent_group_id,
            stratum_id=ex.stratum_id,
            template_id=ex.template_id,
            waveform=np.conj(ex.waveform).astype(np.complex64),
            metadata=ex.metadata,
            pair_id=ex.pair_id,
            member_index=ex.member_index,
            polarity=ex.polarity,
            query_intervals=ex.query_intervals,
            target_value=ex.target_value,
            param_signature=ex.param_signature,
        )
        for ex in m0
    ]
    tr_z = trace_relational_encoder_stages(enc, m0, batch_size=8, verify_sample_parity=True)
    tr_cz = trace_relational_encoder_stages(enc, conj_m0, batch_size=8, verify_sample_parity=False)
    conj_diff = (tr_z["h_out"] - tr_cz["h_out"]).flatten(1).norm(dim=-1)
    assert float(conj_diff.mean().item()) > 0.1

    suite_amp = generate_phase2_endpoint_suite("amplitude_ordering", split="phase2_promotion", num_pairs=16)
    amp_r = compute_r_scalars_twin_diffs([p.member_0 for p in suite_amp.pairs], [p.member_1 for p in suite_amp.pairs])
    c5_r = compute_r_scalars_twin_diffs(m0, [p.member_1 for p in suite_c5.pairs])
    assert amp_r["log_patch_rms_l2"]["mean"] > 0.01
    assert c5_r["log_page_rms_l2"]["max"] < 1e-5


# ---------------------------------------------------------------------------
# 3. Synthetic Direct-h & Spectral Probe Training / Scoring
# ---------------------------------------------------------------------------


def _make_synthetic_pairs(endpoint: str, n_pairs: int, seed: int) -> tuple[list[Phase1TwinPair], torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    rng = np.random.default_rng(seed)
    pairs: list[Phase1TwinPair] = []
    h0_list: list[np.ndarray] = []
    h1_list: list[np.ndarray] = []
    meta = AcquisitionMetadata(sample_rate_hz=1e6, center_freq_hz=0.0, valid_samples=PAGE_SAMPLES, is_calibrated=True)

    for i in range(n_pairs):
        pid = f"syn_{endpoint}_{i:04d}"
        w_dummy = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
        if endpoint == "amplitude_ordering":
            pol0 = 1 if (i % 2 == 0) else -1
            pol1 = -pol0
            tv0: Any = pol0
            tv1: Any = pol1
            q_ivs: tuple[tuple[int, int], ...] = ((512, 1536), (4096, 5120))
            v0 = np.zeros((24, 192), dtype=np.float32)
            v1 = np.zeros((24, 192), dtype=np.float32)
            v0[:, 0] = float(pol0)
            v1[:, 0] = float(pol1)
        elif endpoint == "open_signed_frequency":
            nu0 = float(rng.uniform(0.08, 0.35)) * (1.0 if i % 2 == 0 else -1.0)
            nu1 = -nu0
            pol0 = 1 if nu0 > 0 else -1
            pol1 = -pol0
            tv0, tv1 = nu0, nu1
            q_ivs = ()
            v0 = np.zeros((24, 192), dtype=np.float32)
            v1 = np.zeros((24, 192), dtype=np.float32)
            v0[:, 0] = nu0
            v1[:, 0] = nu1
        elif endpoint == "onset_and_offset":
            on0 = int(rng.integers(512, 2048))
            off0 = on0 + int(rng.integers(600, 1200))
            on1 = int(rng.integers(3072, 4608))
            off1 = on1 + (off0 - on0)
            pol0, pol1 = 1, -1
            tv0, tv1 = (on0, off0), (on1, off1)
            q_ivs = ()
            v0 = np.zeros((24, 192), dtype=np.float32)
            v1 = np.zeros((24, 192), dtype=np.float32)
            v0[:, 0] = float(on0) / float(PAGE_SAMPLES)
            v0[:, 1] = float(off0) / float(PAGE_SAMPLES)
            v1[:, 0] = float(on1) / float(PAGE_SAMPLES)
            v1[:, 1] = float(off1) / float(PAGE_SAMPLES)
        else:  # continuous_c5_phase
            dp0 = float(rng.uniform(-math.pi, math.pi))
            dp1 = float(wrap_pi(dp0 + math.pi))
            pol0, pol1 = 1, -1
            tv0, tv1 = dp0, dp1
            q_ivs = ((512, 1536), (4096, 5120))
            v0 = np.zeros((24, 192), dtype=np.float32)
            v1 = np.zeros((24, 192), dtype=np.float32)
            v0[:, 0] = math.cos(dp0)
            v0[:, 1] = math.sin(dp0)
            v1[:, 0] = math.cos(dp1)
            v1[:, 1] = math.sin(dp1)

        # Normalize to unit norm per slot to match ComplexRelationalEncoder output geometry
        v0 += rng.normal(0.0, 0.001, size=v0.shape).astype(np.float32)
        v1 += rng.normal(0.0, 0.001, size=v1.shape).astype(np.float32)
        h0_list.append(v0)
        h1_list.append(v1)

        m0 = Phase1Example(
            example_id=f"{pid}_m0",
            split="syn",
            endpoint=endpoint,
            parent_group_id=pid,
            stratum_id="s0",
            template_id="t0",
            waveform=w_dummy,
            metadata=meta,
            pair_id=pid,
            member_index=0,
            polarity=pol0,
            query_intervals=q_ivs,
            target_value=tv0,
            param_signature=(endpoint, i, 0),
        )
        m1 = Phase1Example(
            example_id=f"{pid}_m1",
            split="syn",
            endpoint=endpoint,
            parent_group_id=pid,
            stratum_id="s0",
            template_id="t0",
            waveform=w_dummy,
            metadata=meta,
            pair_id=pid,
            member_index=1,
            polarity=pol1,
            query_intervals=q_ivs,
            target_value=tv1,
            param_signature=(endpoint, i, 1),
        )
        pairs.append(Phase1TwinPair(pair_id=pid, endpoint=endpoint, split="syn", stratum_id="s0", template_id="t0", member_0=m0, member_1=m1))

    c0 = build_phase1_coord_features([p.member_0 for p in pairs])[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
    c1 = build_phase1_coord_features([p.member_1 for p in pairs])[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
    mk0 = build_phase1_token_valid_mask([p.member_0 for p in pairs])[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS]
    mk1 = build_phase1_token_valid_mask([p.member_1 for p in pairs])[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS]
    t0 = torch.from_numpy(np.stack(h0_list, axis=0))
    t1 = torch.from_numpy(np.stack(h1_list, axis=0))
    return pairs, t0, t1, c0, c1, mk0, mk1


@pytest.mark.parametrize("endpoint", PHASE1_ENDPOINTS)
def test_synthetic_direct_h_probe_training_and_scoring(endpoint: str) -> None:
    tr_pairs, tr_t0, tr_t1, tr_c0, tr_c1, tr_mk0, tr_mk1 = _make_synthetic_pairs(endpoint, n_pairs=128, seed=101)
    ev_pairs, ev_t0, ev_t1, ev_c0, ev_c1, ev_mk0, ev_mk1 = _make_synthetic_pairs(endpoint, n_pairs=16, seed=202)
    tr_exs = [p.member_0 for p in tr_pairs] + [p.member_1 for p in tr_pairs]
    tr_tok = torch.cat([tr_t0, tr_t1], dim=0)
    tr_c = torch.cat([tr_c0, tr_c1], dim=0)
    tr_mk = torch.cat([tr_mk0, tr_mk1], dim=0)

    for pk in ("h_linear", "h_mlp"):
        res = fit_and_eval_forensic_probe(
            endpoint=endpoint,
            probe_kind=pk,
            train_tokens=tr_tok,
            train_coords=tr_c,
            train_mask=tr_mk,
            train_examples=tr_exs,
            eval_pairs=ev_pairs,
            eval_tokens_m0=ev_t0,
            eval_tokens_m1=ev_t1,
            eval_coords_m0=ev_c0,
            eval_coords_m1=ev_c1,
            eval_mask_m0=ev_mk0,
            eval_mask_m1=ev_mk1,
            epochs=50,
            batch_size=32,
            lr=1e-3,
            seed=2241900,
        )
        assert res["fp32"]["both_correct"] >= 0.875
        assert res["bf16"]["both_correct"] >= 0.875
        assert res["fp32"]["no_const_pair"] is True
        assert math.isfinite(res["fp32"]["raw_loss"])
        if endpoint != "amplitude_ordering":
            assert res["fp32"]["corr"] is not None and res["fp32"]["corr"] > 0.90

    # Also test h_shallow_with_coords & h_shallow_no_coords and spec_interval_linear
    sh_res = fit_and_eval_forensic_probe(
        endpoint=endpoint,
        probe_kind="h_shallow_no_coords",
        train_tokens=tr_tok,
        train_coords=tr_c,
        train_mask=tr_mk,
        train_examples=tr_exs,
        eval_pairs=ev_pairs,
        eval_tokens_m0=ev_t0,
        eval_tokens_m1=ev_t1,
        eval_coords_m0=ev_c0,
        eval_coords_m1=ev_c1,
        eval_mask_m0=ev_mk0,
        eval_mask_m1=ev_mk1,
        epochs=5,
        batch_size=16,
        seed=2241900,
    )
    assert "ln_diagnostics" in sh_res["fp32"]
    assert sh_res["fit"]["n_params"] <= 250_000


# ---------------------------------------------------------------------------
# 4. Zero coords[:, :, 10:14] Leak Check on Timing & Frequency
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("endpoint", ("open_signed_frequency", "onset_and_offset"))
def test_zero_coords_10_14_leak_check_and_rejection(endpoint: str) -> None:
    qr_fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, seed=14001).eval()
    suite = generate_phase2_endpoint_suite(endpoint, split="phase2_promotion", num_pairs=16)
    m0 = [p.member_0 for p in suite.pairs]
    m1 = [p.member_1 for p in suite.pairs]

    leg = extract_legacy_spectral_suite(qr_fe, m0, m1, endpoint=endpoint, batch_size=8, verify_sample_parity=True)
    assert leg.coords_10_14_zero_leak_ok is True

    # Tamper query_intervals to inject a leak into coords[:, :, 10:14] and verify rejection
    from dataclasses import replace as dc_replace

    m0_bad = [dc_replace(m0[0], query_intervals=((0, 1024), (2048, 3072))), *m0[1:]]
    c_bad = build_phase1_coord_features(m0_bad)
    # Note build_phase1_coord_features itself guards endpoint in ("amplitude_ordering", "continuous_c5_phase"),
    # so test tampered endpoint string + extract_legacy_spectral_suite check
    m0_tampered = [dc_replace(m0[0], endpoint="amplitude_ordering", query_intervals=((0, 1024), (2048, 3072))), *m0[1:]]
    assert float(build_phase1_coord_features(m0_tampered)[0, :, 10:14].abs().max().item()) > 0.0
    with pytest.raises(AssertionError, match="Non-zero coords"):
        extract_legacy_spectral_suite(qr_fe, m0_tampered, m1, endpoint=endpoint, batch_size=8, verify_sample_parity=False)


# ---------------------------------------------------------------------------
# 5. End-to-End --cpu-smoke & Repo Hygiene
# ---------------------------------------------------------------------------


def test_cpu_smoke_end_to_end_and_hygiene(tmp_path: Path) -> None:
    s14b_path, s14b_sha, ckpt_dir = _make_synthetic_phase2_checkpoints(tmp_path)
    out_json = tmp_path / "phase2_step12_cpu_forensics_smoke.json"

    rc = forensics_main(
        [
            "--stage14b-ckpt",
            str(s14b_path),
            "--expected-stage14b-sha256",
            s14b_sha,
            "--ckpt-dir",
            str(ckpt_dir),
            "--output-path",
            str(out_json),
            "--repo-root",
            str(_REPO_ROOT),
            "--cpu-smoke",
            "--quiet",
        ]
    )
    assert rc == 0
    assert out_json.is_file()

    rep = json.loads(out_json.read_text(encoding="utf-8"))
    assert rep["schema"] == "phase2_step12_cpu_forensics_v1"
    assert rep["gpu_spend_usd"] == 0.0
    assert rep["num_train_pairs"] == 16
    assert rep["num_eval_pairs"] == 16
    assert set(rep["checkpoints"].keys()) == set(ALL_FORENSIC_ARMS)
    assert all(rep["coords_10_14_zero_leak_checks"].values())
    assert rep["part_b_c5_chirality_and_conjugation"]["global_recon_only"]["twin"]["mixing_identity_check"]["passed"] is True
    assert "in_dist_same_regime" in rep["part_a_direct_h_and_spec_readouts"]["onset_and_offset"]["h_space"]["global_recon_only"]["h_linear"]["extra_slices"]
    assert "anomaly_1_amplitude_ordering" in rep["part_c_anomaly_attributions"]
    assert "anomaly_2_open_signed_frequency" in rep["part_c_anomaly_attributions"]

    hyg = check_hygiene(
        [
            _REPO_ROOT / "research/stage14_open_signal/phase2_cpu_forensics.py",
            Path(__file__).resolve(),
            out_json,
        ],
        repo_root=_REPO_ROOT,
    )
    assert hyg["hygiene_hits"] == 0, hyg


@pytest.mark.parametrize("rho", (0.0, 0.5))
@pytest.mark.parametrize("dtype", (torch.float32, torch.bfloat16))
def test_streamed_spectral_probe_parity(rho, dtype):
    """Cross cache boundary, shuffle indices, mix before casting, keep AdamW basis."""
    from research.stage14_open_signal.phase2_cpu_forensics import SpectralRows, _build_forensic_probe

    gen = torch.Generator().manual_seed(311)
    basis = torch.linalg.qr(torch.randn(2560, 448, generator=gen))[0]
    q, u = basis[:, :256], basis[:, 256:]
    s = torch.randn(41, 24, 256, generator=gen)
    h = F.normalize(torch.randn(41, 24, 192, generator=gen), dim=-1)
    beta = 0.655775
    dense = beta * F.linear(s, q)
    if rho:
        dense = math.sqrt(1-rho**2) * dense + (rho*beta) * F.linear(h, u)
    rows = SpectralRows(s, q, beta, h if rho else None, u if rho else None, rho)
    idx = torch.tensor([40, 3, 17, 32, 0, 31, 37])
    coords = torch.rand(7, 24, 16, generator=gen)
    mask = torch.rand(7, 24, generator=gen) > 0.15
    batch_ref = beta * F.linear(s[idx], q)
    if rho:
        batch_ref = math.sqrt(1-rho**2) * batch_ref + (rho*beta) * F.linear(h[idx], u)
    with rows.cached_probe_rows() as cached:
        for batch, reference in ((cached[idx], dense[idx]), (rows[idx], batch_ref)):
            got, ref = batch.to(dtype), reference.to(dtype)
            torch.testing.assert_close(got, ref, atol=1e-5, rtol=0)
            for kind in ("spec_linear", "spec_interval_linear", "spec_shallow_with_coords"):
                probe = _build_forensic_probe(kind, d_in=2560, out_dim=2)
                actual = probe(got, coords, mask)
                expected = probe(ref, coords, mask)
                torch.testing.assert_close(actual, expected, atol=1e-5, rtol=0)
                gradients = lambda y: torch.autograd.grad(y.square().mean(), tuple(probe.parameters()))
                for g, g_ref in zip(gradients(actual), gradients(expected)):
                    torch.testing.assert_close(g, g_ref, atol=1e-5, rtol=0)
