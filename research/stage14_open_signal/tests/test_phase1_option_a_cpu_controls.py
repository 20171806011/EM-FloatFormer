"""Deterministic CPU unit, invariant, smoke, and hygiene tests for Part A CPU controls."""
from __future__ import annotations

import json
import math
import os
import subprocess
import sys
from pathlib import Path

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

import numpy as np
import pytest
import torch

_REPO_ROOT = Path(__file__).resolve().parents[3]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal import phase1_option_a_cpu_controls as cpu_ctrl
from research.stage14_open_signal.iq_frontend import (
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    build_spectral_coherence_features,
)
from research.stage14_open_signal.phase1_legibility_probe import (
    PHASE1_MAX_READER_PARAMS,
    Phase1LinearProbe,
    build_phase1_coord_features,
    build_phase1_token_valid_mask,
    clone_frontend_ablation_modes,
    count_trainable_params,
    wrap_pi,
)
from research.stage14_open_signal.phase1_option_a_probe import (
    OPT_A_PROBE_FIT_SEED,
    CalibratedPhase1ShallowProbe,
    fit_opt_a_probe,
    generate_opt_a_endpoint_suite,
)
from scripts.ci import verify_manifests_and_hygiene as ci_hyg


def test_cpu_controls_import_safety_and_legacy_non_mutation() -> None:
    """Isolated ``python -I`` import check blocking modal/transformers/peft/fla/scripts."""
    script = "\n".join([
        "import sys",
        "for b in ('modal', 'transformers', 'peft', 'fla', 'scripts'):",
        "    sys.modules[b] = None",
        "sys.path.insert(0, '.')",
        "import research.stage14_open_signal.phase1_option_a_cpu_controls as m",
        "assert hasattr(m, 'run_all_cpu_controls')",
        "print('IMPORT_OK')",
    ])
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "1"
    env["MKL_NUM_THREADS"] = "1"
    env["KMP_DUPLICATE_LIB_OK"] = "TRUE"
    proc = subprocess.run(
        [sys.executable, "-I", "-c", script],
        cwd=str(_REPO_ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env,
        timeout=60,
    )
    assert proc.returncode == 0, f"stderr={proc.stderr}\nstdout={proc.stdout}"
    assert "IMPORT_OK" in proc.stdout

    # Verify legacy files remain unmodified in git working tree
    git_res = subprocess.run(
        [
            "git",
            "diff",
            "--name-only",
            "--",
            "research/stage14_open_signal/iq_frontend.py",
            "research/stage14_open_signal/phase1_legibility_probe.py",
            "research/stage14_open_signal/phase1_option_a_probe.py",
            "research/stage14_open_signal/results_phase1",
            "research/stage14_open_signal/results_phase1_option_a",
        ],
        cwd=str(_REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert git_res.returncode == 0
    assert git_res.stdout.strip() == ""


def test_cached_ortho_projector_and_prepool_linear_parity_at_320() -> None:
    """Verify CachedOrthoProjector, prepool_linear_probe_fit, and FastCalibratedShallowProbe parity."""
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
    proj = cpu_ctrl.CachedOrthoProjector(fe)

    su = generate_opt_a_endpoint_suite("amplitude_ordering", split="opt_a_train", num_pairs=16)
    exs = [ex for p in su.pairs for ex in (p.member_0, p.member_1)]
    bx = np.stack([ex.waveform for ex in exs], axis=0)
    bm = [ex.metadata for ex in exs]

    with torch.no_grad():
        emb_ref = fe(bx, bm, out_dtype=torch.float32)
        comp = proj.encode_components(exs, batch_size=16, include_spec=True, include_meta=True)
        emb_fast = torch.cat([comp["raw_emb"], comp["spec_full_emb"], comp["meta_emb"]], dim=1)
    assert torch.allclose(emb_ref, emb_fast, atol=1e-6, rtol=1e-6)

    coords = build_phase1_coord_features(exs)
    mask = build_phase1_token_valid_mask(exs)

    # Routing matrix parity against Phase1LinearProbe.pool_tokens
    lin_ref_model = Phase1LinearProbe(320, 1)
    c_mat = cpu_ctrl.build_linear_probe_routing_matrix(coords, mask)
    pooled_c = torch.bmm(c_mat, emb_fast).reshape(len(exs), -1)
    pooled_ref = lin_ref_model.pool_tokens(emb_fast, coords, mask)
    assert torch.allclose(pooled_c, pooled_ref, atol=1e-6, rtol=1e-6)

    # Pre-pooled linear training parity against fit_opt_a_probe(..., probe_kind="linear")
    p_naive, _ = fit_opt_a_probe(
        endpoint="amplitude_ordering", probe_kind="linear",
        train_tokens=emb_fast, train_coords=coords, train_mask=mask,
        train_examples=exs, d_model=320, epochs=4, batch_size=16, lr=1e-3, seed=OPT_A_PROBE_FIT_SEED,
    )
    p_fast, _ = cpu_ctrl.prepool_linear_probe_fit(
        endpoint="amplitude_ordering",
        train_tokens=emb_fast, train_coords=coords, train_mask=mask,
        train_examples=exs, d_model=320, epochs=4, batch_size=16, lr=1e-3, seed=OPT_A_PROBE_FIT_SEED,
    )
    assert torch.allclose(p_naive.head.weight, p_fast.head.weight, atol=1e-5, rtol=1e-5)
    assert torch.allclose(p_naive.head.bias, p_fast.head.bias, atol=1e-5, rtol=1e-5)

    # FastCalibratedShallowProbe forward + backward parity
    torch.manual_seed(42)
    sp_ref = CalibratedPhase1ShallowProbe(320, 1, coord_scale=0.05)
    sp_fast = cpu_ctrl.FastCalibratedShallowProbe(320, 1, coord_scale=0.05)
    sp_fast.load_state_dict(sp_ref.state_dict(), strict=True)
    y_ref = sp_ref(emb_fast, coords, mask)
    y_fast, _ = sp_fast.forward_with_diagnostics(emb_fast, coords, mask)
    assert torch.allclose(y_ref, y_fast, atol=1e-6, rtol=1e-6)

    y_ref.sum().backward()
    y_fast.sum().backward()
    assert torch.allclose(sp_ref.tok_proj.weight.grad, sp_fast.tok_proj.weight.grad, atol=1e-5, rtol=1e-5)
    assert torch.allclose(sp_ref.self_attn.in_proj_weight.grad, sp_fast.self_attn.in_proj_weight.grad, atol=1e-5, rtol=1e-5)


def test_amplitude_wrows_exact_equivalence_and_route_swap() -> None:
    """Verify W_rows exact float equivalence (<1e-5, 0 flips) for out_dim=1 and 2 + route_swap."""
    su = generate_opt_a_endpoint_suite("amplitude_ordering", split="opt_a_eval", num_pairs=16)
    exs = [ex for p in su.pairs for ex in (p.member_0, p.member_1)]
    coords = build_phase1_coord_features(exs)
    mask = build_phase1_token_valid_mask(exs)

    for d_model, out_dim in ((320, 1), (320, 2), (2560, 1)):
        torch.manual_seed(123 + d_model + out_dim)
        probe = Phase1LinearProbe(d_model, out_dim)
        x_fp32 = torch.randn(len(exs), 92, d_model, dtype=torch.float32) * 0.1
        x_bf16 = x_fp32.to(dtype=torch.bfloat16)

        row_info = cpu_ctrl.extract_linear_probe_row_space(probe)
        assert row_info["w_rows"].shape == (19 * out_dim, d_model)

        with torch.no_grad():
            y_orig_fp32 = probe(x_fp32, coords, mask)
            y_fact_fp32 = cpu_ctrl.factorized_linear_probe_forward(
                x_fp32, coords, mask, row_info["w_rows"], row_info["bias"], out_dim=out_dim
            )
            y_orig_bf16 = probe(x_bf16, coords, mask)
            y_fact_bf16 = cpu_ctrl.factorized_linear_probe_forward(
                x_bf16, coords, mask, row_info["w_rows"], row_info["bias"], out_dim=out_dim
            )

        assert (y_orig_fp32 - y_fact_fp32).abs().max().item() < 1e-5
        assert (y_orig_bf16 - y_fact_bf16).abs().max().item() < 1e-5
        assert int(((y_orig_fp32 >= 0.0) != (y_fact_fp32 >= 0.0)).sum().item()) == 0
        assert int(((y_orig_bf16 >= 0.0) != (y_fact_bf16 >= 0.0)).sum().item()) == 0

    # Orthogonal complement check for Q_rows_64
    q_rows = row_info["q_rows"]
    q_64 = cpu_ctrl.build_orthogonal_complement_basis(q_rows, 64)
    gram = q_64.transpose(0, 1) @ q_64
    assert torch.linalg.matrix_norm(gram - torch.eye(64), ord=2).item() < 1e-4

    # Route-swap antisymmetry on slots 15..18 symmetric readout
    w_sym = torch.zeros((19, 320))
    w_sym[15] = torch.randn(320)
    w_sym[17] = -w_sym[15]
    x_test = torch.randn(len(exs), 92, 320)
    y_a = cpu_ctrl.factorized_linear_probe_forward(x_test, coords, mask, w_sym, torch.zeros(1), out_dim=1)
    y_b = cpu_ctrl.factorized_linear_probe_forward(x_test, cpu_ctrl._swap_ab_coords(coords), mask, w_sym, torch.zeros(1), out_dim=1)
    assert torch.allclose(y_a + y_b, torch.zeros_like(y_a), atol=1e-5)


def test_timing_64block_zero_leakage_param_cap_and_shift_equivariance() -> None:
    """Verify Timing64BlockLocalEdgeProbe zero-leakage, param cap, meta_only, and synthetic convergence."""
    assert count_trainable_params(cpu_ctrl.Timing64BlockLocalEdgeProbe(320)) <= PHASE1_MAX_READER_PARAMS
    assert count_trainable_params(cpu_ctrl.Timing64BlockLocalEdgeProbe(2560)) <= PHASE1_MAX_READER_PARAMS

    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    fe_meta = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="meta_only", seed=14001).eval()
    proj = cpu_ctrl.CachedOrthoProjector(fe)

    tr_su = generate_opt_a_endpoint_suite("onset_and_offset", split="opt_a_train", num_pairs=128, fe_meta_check=fe_meta)
    ev_su = generate_opt_a_endpoint_suite("onset_and_offset", split="opt_a_eval", num_pairs=24, fe_meta_check=fe_meta)

    tr_exs = [ex for p in tr_su.pairs for ex in (p.member_0, p.member_1)]
    tr_c = build_phase1_coord_features(tr_exs)
    tr_mk = build_phase1_token_valid_mask(tr_exs)
    assert float(tr_c[:, :, 10:14].abs().max().item()) == 0.0
    tr_r = proj.encode_components(tr_exs, batch_size=64, include_spec=False, include_meta=False)["raw_emb"]

    probe = cpu_ctrl._fit_timing_64block_probe(320, tr_r, tr_c, tr_mk, tr_exs, epochs=40, batch_size=64, lr=2e-3)

    m0_exs = [p.member_0 for p in ev_su.pairs]
    m1_exs = [p.member_1 for p in ev_su.pairs]
    c0, c1 = build_phase1_coord_features(m0_exs), build_phase1_coord_features(m1_exs)
    mk0, mk1 = build_phase1_token_valid_mask(m0_exs), build_phase1_token_valid_mask(m1_exs)
    assert float(c0[:, :, 10:14].abs().max().item()) == 0.0
    comp0 = proj.encode_components(m0_exs, batch_size=24, include_spec=False, include_meta=True)
    comp1 = proj.encode_components(m1_exs, batch_size=24, include_spec=False, include_meta=True)
    for i in range(len(ev_su.pairs)):
        assert torch.equal(comp0["meta_emb"][i].to(torch.bfloat16), comp1["meta_emb"][i].to(torch.bfloat16))

    res = cpu_ctrl.evaluate_timing_probe_on_pairs(
        probe, ev_su.pairs, comp0["raw_emb"].to(torch.bfloat16), comp1["raw_emb"].to(torch.bfloat16), c0, c1, mk0, mk1
    )
    res_shuf = cpu_ctrl.evaluate_timing_probe_on_pairs(
        probe, ev_su.pairs, comp0["raw_emb"].to(torch.bfloat16), comp1["raw_emb"].to(torch.bfloat16), c0, c1, mk0, mk1,
        mode="shuffled_64_blocks",
    )
    assert res["pair_both_acc"] >= 0.85
    assert res["pair_both_acc"] > res_shuf["pair_both_acc"]


def test_timing_meta_cloning_and_stress_derangement_regression() -> None:
    """Regression: fe_full != (D=320, seed=14001) preserves meta_only/power_only BF16 equality & true 128-pair derangement."""
    fe_999 = ReversibleIQFrontend(
        hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=999
    ).eval()
    proj_999 = cpu_ctrl.CachedOrthoProjector(fe_999)

    tim_res = cpu_ctrl.run_timing_cpu_controls(
        proj_999,
        fe_999,
        num_train_pairs=16,
        num_eval_pairs=16,
        num_heldout_pairs=16,
        num_stress_pairs=16,
        epochs=2,
        batch_size=16,
    )
    for sp_name in ("opt_a_eval", "opt_a_heldout_tpl", "near_boundary_stress"):
        assert tim_res["splits"][sp_name]["meta_only_bf16_torch_equal_all"] is True

    c5_res = cpu_ctrl.run_c5_cpu_controls(
        proj_999,
        fe_999,
        num_train_pairs=16,
        num_eval_pairs=16,
        num_heldout_pairs=16,
        epochs=2,
        batch_size=16,
    )
    for sp_name in ("opt_a_eval", "opt_a_heldout_tpl"):
        assert c5_res["splits"][sp_name]["power_only_bf16_torch_equal_all"] is True

    fe_meta_999 = clone_frontend_ablation_modes(fe_999, device="cpu")["meta_only"]
    stress_128 = cpu_ctrl.build_near_boundary_timing_stress_suite(fe_meta_999, num_pairs=128)
    assert len(stress_128.pairs) == 128
    assert len(stress_128.swapped_pairs) == 128
    assert stress_128.timing_meta_equal_count == 128
    self_maps = sum(
        1 for orig, sw in zip(stress_128.pairs, stress_128.swapped_pairs)
        if sw.member_0.donor_pair_id == orig.pair_id
    )
    unique_donors = len({sw.member_0.donor_pair_id for sw in stress_128.swapped_pairs})
    assert self_maps == 0
    assert unique_donors == 128
    for orig, sw in zip(stress_128.pairs, stress_128.swapped_pairs):
        on0_r, off0_r = orig.member_0.target_value
        on0_d, off0_d = sw.member_0.donor_target_value
        on1_r, off1_r = orig.member_1.target_value
        on1_d, off1_d = sw.member_1.donor_target_value
        assert (abs(on0_d - on0_r) > 256 or abs(off0_d - off0_r) > 256)
        assert (abs(on1_d - on1_r) > 256 or abs(off1_d - off1_r) > 256)


def test_directed_c5_symmetries_cross_block_and_power_only_cutoff() -> None:
    """Verify directed C5 symmetries (rot, conj, swap), cross-block collapse, and power_only torch.equal."""
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    fe_pow = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="power_only", seed=14001).eval()
    proj = cpu_ctrl.CachedOrthoProjector(fe)

    su = generate_opt_a_endpoint_suite("continuous_c5_phase", split="opt_a_eval", num_pairs=16, fe_power_check=fe_pow)
    m0_exs = [p.member_0 for p in su.pairs]
    m1_exs = [p.member_1 for p in su.pairs]
    c0, c1 = build_phase1_coord_features(m0_exs), build_phase1_coord_features(m1_exs)
    comp0 = proj.encode_components(m0_exs, batch_size=16, include_spec=False, include_spec_pow=True, include_meta=False)
    comp1 = proj.encode_components(m1_exs, batch_size=16, include_spec=False, include_spec_pow=True, include_meta=False)

    for i in range(len(su.pairs)):
        assert torch.equal(comp0["spec_pow_emb"][i].to(torch.bfloat16), comp1["spec_pow_emb"][i].to(torch.bfloat16))

    r0 = comp0["raw_emb"].to(torch.bfloat16)
    r1 = comp1["raw_emb"].to(torch.bfloat16)

    lin_c5 = cpu_ctrl.TokenLinearDirectedC5(proj.q_raw, proj.beta_raw, gain_scaled=False)
    res_full = cpu_ctrl._eval_directed_c5_model(lin_c5, su.pairs, r0, r1, c0, c1, cross_block=True)
    res_loc = cpu_ctrl._eval_directed_c5_model(lin_c5, su.pairs, r0, r1, c0, c1, cross_block=False)
    assert res_full["both_correct_acc"] >= 0.90
    assert res_loc["both_correct_acc"] <= 0.40  # cross-block edges necessary!

    # Trainable ConstrainedDirectedC5Probe param cap & symmetries
    c5_probe = cpu_ctrl.ConstrainedDirectedC5Probe(proj.q_raw, proj.beta_raw, channels=32)
    assert count_trainable_params(c5_probe) <= PHASE1_MAX_READER_PARAMS

    # Conjugation & global phase rotation & swap symmetries
    from dataclasses import replace as dc_replace
    conj_exs = [dc_replace(ex, waveform=np.conj(ex.waveform).astype(np.complex64)) for ex in m0_exs]
    rot_exs = [dc_replace(ex, waveform=(ex.waveform * np.exp(1j * math.pi / 2.0)).astype(np.complex64)) for ex in m0_exs]
    r_conj = proj.encode_components(conj_exs, batch_size=16, include_spec=False, include_meta=False)["raw_emb"].to(torch.bfloat16)
    r_rot = proj.encode_components(rot_exs, batch_size=16, include_spec=False, include_meta=False)["raw_emb"].to(torch.bfloat16)

    with torch.no_grad():
        o_orig = c5_probe.forward_directed(r0, c0, cross_block=True)["pred_vec"]
        o_conj = c5_probe.forward_directed(r_conj, c0, cross_block=True)["pred_vec"]
        o_swap = c5_probe.forward_directed(r0, cpu_ctrl._swap_ab_coords(c0), cross_block=True)["pred_vec"]
        o_rot = c5_probe.forward_directed(r_rot, c0, cross_block=True)["pred_vec"]
        o_pow = c5_probe.forward_directed(torch.zeros_like(r0), c0, cross_block=True)["pred_vec"]

    assert float(o_pow.abs().max().item()) == 0.0
    ang_orig = torch.atan2(o_orig[:, 1], o_orig[:, 0])
    ang_conj = torch.atan2(o_conj[:, 1], o_conj[:, 0])
    ang_swap = torch.atan2(o_swap[:, 1], o_swap[:, 0])
    ang_rot = torch.atan2(o_rot[:, 1], o_rot[:, 0])
    for k in range(len(m0_exs)):
        assert abs(float(wrap_pi(float(ang_rot[k] - ang_orig[k])))) < 0.05
        assert abs(float(wrap_pi(float(ang_conj[k] + ang_orig[k])))) < 0.05
        assert abs(float(wrap_pi(float(ang_swap[k] + ang_orig[k])))) < 1e-4


def test_zero_train_hann_l64_h16_96_tones_and_coherence_swap_shuffle() -> None:
    """Verify 96-tone exactness (<1e-12 raw, <1e-3 BF16), repack roundtrip, and swap/shuffle power invariance."""
    fe = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="full", seed=14001).eval()
    proj = cpu_ctrl.CachedOrthoProjector(fe)

    v96 = cpu_ctrl.verify_96_tone_hann_l64_h16(proj)
    assert v96["n_tones"] == 96
    assert v96["raw_fp64_stft_max_abs_err"] < 1e-12
    assert v96["bf16_token_inv_oracle_max_abs_err"] < 1e-3
    assert v96["bf16_token_inv_blind_L1024_max_abs_err"] < 1e-3

    # Extract + repack roundtrip & coherence residual swap power preservation
    exs_a, exs_b, cb_list, _ = cpu_ctrl.build_locked_band_matched_power_swap_suite(num_pairs=16)
    comp_a = proj.encode_components(exs_a, batch_size=16, include_spec=True, include_meta=False, return_spec_feats=True)
    comp_b = proj.encode_components(exs_b, batch_size=16, include_spec=True, include_meta=False, return_spec_feats=True)
    sf_a = comp_a["spec_full_feats"]
    sf_repacked = cpu_ctrl.repack_spec_feats(sf_a)
    assert torch.allclose(sf_a, sf_repacked, atol=1e-6)

    dec_a = cpu_ctrl.extract_spec_subfeatures(sf_a)
    dec_b = cpu_ctrl.extract_spec_subfeatures(comp_b["spec_full_feats"])
    sf_swap = cpu_ctrl.repack_spec_feats(sf_a, coh_t_override=dec_b["coh_t_raw"], coh_f_override=dec_b["coh_f_raw"])
    dec_sw = cpu_ctrl.extract_spec_subfeatures(sf_swap)
    assert torch.equal(dec_a["c1_rel_raw"], dec_sw["c1_rel_raw"])
    assert torch.equal(dec_a["c1_abs_raw"], dec_sw["c1_abs_raw"])
    assert torch.equal(dec_a["c1_val_raw"], dec_sw["c1_val_raw"])
    assert torch.equal(dec_a["header"], dec_sw["header"])

    # Zero-train L=64 H=16 flips residual sign when coh_t/coh_f swapped
    nu_orig, _ = cpu_ctrl.zero_train_hann_time_lag_estimate(
        cpu_ctrl.extract_spec_subfeatures(proj.invert_spec(proj.project_spec(sf_a).to(torch.bfloat16))),
        scale_idx=0, band_select="blind_L64_power",
    )
    nu_sw, _ = cpu_ctrl.zero_train_hann_time_lag_estimate(
        cpu_ctrl.extract_spec_subfeatures(proj.invert_spec(proj.project_spec(sf_swap).to(torch.bfloat16))),
        scale_idx=0, band_select="blind_L64_power",
    )
    cb_arr = np.asarray(cb_list)
    assert float(np.mean((nu_orig - cb_arr) > 0.0)) == 1.0
    assert float(np.mean((nu_sw - cb_arr) < 0.0)) == 1.0


def test_cli_dry_run_cpu_smoke_and_hygiene(tmp_path: Path) -> None:
    """Verify --dry-run creates no out_dir, --cpu-smoke produces clean JSON+MD, and check_hygiene == 0."""
    dry_out = tmp_path / "unused_dry_dir"
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "1"
    env["MKL_NUM_THREADS"] = "1"
    env["KMP_DUPLICATE_LIB_OK"] = "TRUE"

    p_dry = subprocess.run(
        [
            sys.executable, "-m", "research.stage14_open_signal.phase1_option_a_cpu_controls",
            "--dry-run", "--out-dir", str(dry_out),
        ],
        cwd=str(_REPO_ROOT),
        capture_output=True,
        text=True,
        env=env,
        timeout=60,
    )
    assert p_dry.returncode == 0, f"stderr={p_dry.stderr}"
    assert not dry_out.exists()
    plan = json.loads(p_dry.stdout)
    assert plan["schema"] == "phase1_option_a_cpu_controls_dry_run_v1"
    assert plan["gpu_spend_usd"] == 0.0

    smoke_out = tmp_path / "smoke_out"
    p_smk = subprocess.run(
        [
            sys.executable, "-m", "research.stage14_open_signal.phase1_option_a_cpu_controls",
            "--cpu-smoke", "--skip-learned-pool", "--skip-retrained-shallow",
            "--out-dir", str(smoke_out),
        ],
        cwd=str(_REPO_ROOT),
        capture_output=True,
        text=True,
        env=env,
        timeout=240,
    )
    assert p_smk.returncode == 0, f"stderr={p_smk.stderr}\nstdout={p_smk.stdout}"
    files = sorted(p.name for p in smoke_out.iterdir())
    assert files == [
        "phase1_option_a_cpu_controls_report.json",
        "phase1_option_a_cpu_controls_report.md",
    ]
    json_txt = (smoke_out / "phase1_option_a_cpu_controls_report.json").read_text(encoding="utf-8")
    assert "\n" in json_txt  # multiline indent=2 formatting
    rep = json.loads(json_txt)
    assert rep["schema"] == "phase1_option_a_cpu_controls_v1"
    assert rep["gpu_spend_usd"] == 0.0
    assert 0 < rep["items"]["amplitude_row_space_controls"]["linear_probe_refit"]["n_params"] <= PHASE1_MAX_READER_PARAMS
    assert 0 < rep["items"]["timing_64block_controls"]["trainable_params"] <= PHASE1_MAX_READER_PARAMS
    assert 0 < rep["items"]["directed_c5_controls"]["constrained_probe_trainable_params"] <= PHASE1_MAX_READER_PARAMS
    assert rep["items"]["timing_64block_controls"]["splits"]["near_boundary_stress"]["swap_bf16"]["pair_both_acc"] < 0.25
    for sp_n in ("opt_a_eval", "opt_a_heldout_tpl", "near_boundary_stress"):
        assert rep["items"]["timing_64block_controls"]["splits"][sp_n]["meta_only_bf16_torch_equal_all"] is True
    md_txt = (smoke_out / "phase1_option_a_cpu_controls_report.md").read_text(encoding="utf-8")
    assert "meta_only_bf16_torch_equal_all" in md_txt
    smoke_hyg = check_hygiene(
        [
            smoke_out / "phase1_option_a_cpu_controls_report.json",
            smoke_out / "phase1_option_a_cpu_controls_report.md",
        ],
        repo_root=smoke_out,
    )
    assert smoke_hyg["hygiene_hits"] == 0, f"Smoke output hygiene hits: {smoke_hyg}"

    # Check hygiene on source files + this test file
    src_files = [
        _REPO_ROOT / "research" / "stage14_open_signal" / "phase1_option_a_cpu_controls.py",
        _REPO_ROOT / "research" / "stage14_open_signal" / "tests" / "test_phase1_option_a_cpu_controls.py",
    ]
    hyg = check_hygiene(src_files, repo_root=_REPO_ROOT)
    assert hyg["hygiene_hits"] == 0, f"Hygiene hits: {hyg}"
    for sf in src_files:
        rel = sf.relative_to(_REPO_ROOT).as_posix()
        ci_hyg.scan_file_hygiene(_REPO_ROOT, rel)
