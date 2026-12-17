"""Pure-CPU Unit & Integration Dry-Run Test Suite for Stage 8B GPU Bundle (`$0` GPU / `0.00 CU`).

Verifies all mandatory engineering & mathematical invariants before any Colab L4 allocation:
  (a) `stage8b_benchmarks.py`: deterministic `2,816`-packet (`1,024` train / `512` dev / `1,280` test,
      `seed=20260811`) panel with `0` task overlap (`8B-1A` & `8B-1B`), exact 16-byte / 32-token
      connector interface, 50% schema-incomplete split, and native CPU baselines `A1, A2, A3, A4, A7`
      (printing all real baseline metrics!) + `L=12` Bonferroni hard-gate evaluator (`V1, V2, P1-P3`).
  (b) `run_8b0_on_taps_dict`: exact 5-term telescoping identity (`err < 1e-10`), dev temperature
      calibration, whitened singular spectrum / `erank`, exact Theorem T11.3(2) Schur-complement
      SNR identity (including Markov collinear zero-gain check), and multi-tap RMSNorm Schur/BLUE
      fusion `[RMSNorm(h^(16)), RMSNorm(h^(32)), RMSNorm(h^(48))]`.
  (c) `PreCliffBF16Shortcut`: exact parameter counts (`327,681` on 4B, `524,289` on 9B, `655,361`
      / `1.3107 MB` on 27B), `100%` BF16 storage (`0` quantized modules), `0.0` init perturbation,
      and exact non-zero gradient flow under `torch.utils.checkpoint`.
  (d) `ast.parse` clean on all scripts + end-to-end pure-CPU `--mock-tiny --dry-run` execution of
      `run_8b1_colab.py` and `run_8b2_colab.py`.
"""

from __future__ import annotations

import ast
import json
import math
import os

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
os.environ.setdefault("TOKENIZERS_PARALLELISM", "false")

from pathlib import Path
import shutil
import sys
import tempfile
from typing import Any, Dict

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F
from torch.utils.checkpoint import checkpoint as grad_checkpoint

STAGE8B_DIR = Path(__file__).resolve().parent
if str(STAGE8B_DIR) not in sys.path:
    sys.path.insert(0, str(STAGE8B_DIR))

import run_8b0_preflight as m8b0
import stage8b_benchmarks as m8b_bench
import run_8b1_colab as m8b1
import run_8b2_colab as m8b2


def test_d_ast_parse_all_scripts() -> Dict[str, Any]:
    scripts = [
        "run_8b0_preflight.py",
        "stage8b_benchmarks.py",
        "run_8b1_colab.py",
        "run_8b2_colab.py",
        "test_8b_dryrun_cpu.py",
    ]
    parsed_lines: Dict[str, int] = {}
    for fn in scripts:
        fp = STAGE8B_DIR / fn
        assert fp.is_file(), f"Missing Stage 8B file: {fp}"
        src = fp.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(fp))
        assert isinstance(tree, ast.Module)
        parsed_lines[fn] = len(src.splitlines())
    print("[PASS (d1) AST_PARSE]", json.dumps(parsed_lines), flush=True)
    return parsed_lines


def test_a_benchmarks_and_cpu_baselines() -> Dict[str, Any]:
    panel = m8b_bench.build_stage8b1_panel(seed=20260811)
    # Verify determinism (second call produces bit-identical SHA-256)
    panel2 = m8b_bench.build_stage8b1_panel(seed=20260811)
    assert panel["panel_sha256"] == panel2["panel_sha256"], "Panel generator is non-deterministic!"

    assert panel["total_packets"] == 2816
    assert panel["packet_wire_bytes"] == 16
    assert panel["n_soft_tokens"] == 32
    assert panel["p_unseen_M32_n16"] == 0.60171
    assert panel["active_routing_spec"] == {
        "m": 8,
        "K": 2,
        "sigma": 1.0,
        "cos2_theory_threshold": 0.1875,
    }

    tr, dv, te = panel["splits"]["train"], panel["splits"]["dev"], panel["splits"]["test"]
    assert tr["n_packets"] == 1024 and dv["n_packets"] == 512 and te["n_packets"] == 1280
    assert tr["words_8"].shape == (1024, 8) and tr["words_8"].nbytes == 1024 * 16

    # Strict 0% task overlap assertions on 8B-1A & 8B-1B
    assert set(tr["task_1a_ids"]) == set(range(6))
    assert set(dv["task_1a_ids"]) == set(range(6))
    assert set(te["task_1a_ids"]) == set(range(6, 26))
    assert len(set(tr["task_1a_ids"]) & set(te["task_1a_ids"])) == 0

    weights_test_1a = [len(m) for m in panel["masks_1a_test_spec"]]
    assert set(weights_test_1a) == {2, 3, 4} and len(weights_test_1a) == 20

    assert set(tr["task_1b_ids"]) == set(range(16))
    assert set(dv["task_1b_ids"]) == set(range(16))
    assert set(te["task_1b_ids"]) == set(range(16, 32))
    assert len(set(tr["task_1b_ids"]) & set(te["task_1b_ids"])) == 0

    # Exact 50% schema-incomplete split
    assert int(np.sum(tr["is_out_of_schema"])) == 512
    assert int(np.sum(dv["is_out_of_schema"])) == 256
    assert int(np.sum(te["is_out_of_schema"])) == 640

    # Verify 16-byte -> 208-dim -> 32-soft-token orthonormal connector interface
    x_pre = m8b_bench.build_stage8_prehost_features(tr["words_8"][:16], tr["fam_ids"][:16], mode="c16")
    x_er = m8b_bench.build_stage8_prehost_features(tr["words_8"][:16], tr["fam_ids"][:16], mode="erased")
    assert x_pre.shape == (16, 208)
    assert np.all(x_er[:, :192] == 0.0) and np.all(x_er[:, 192:195].sum(axis=-1) == 1.0)
    proj = m8b_bench.build_frozen_ortho_prefix_projector(in_dim=208, n_soft_tokens=32, hidden_size=256)
    assert tuple(proj.shape) == (208, 32, 256)
    soft_out = torch.einsum("bi,isd->bsd", torch.from_numpy(x_pre), proj)
    assert tuple(soft_out.shape) == (16, 32, 256) and torch.isfinite(soft_out).all()

    # Evaluate CPU baselines A1, A2, A3, A4, A7
    arms = m8b_bench.evaluate_cpu_arms_8b1(panel)
    clean_baselines = {
        k: {mk: (round(mv, 4) if isinstance(mv, float) else mv) for mk, mv in v.items() if not mk.startswith("_")}
        for k, v in arms.items()
    }
    print("[PASS (a) STAGE8B1_CPU_BASELINES]", json.dumps(clean_baselines, indent=2), flush=True)

    a1 = arms["A1_direct_task_isolated"]
    a2 = arms["A2_direct_shared_blind_text"]
    a3 = arms["A3_fixed_schema_direct_shared"]
    a4 = arms["A4_direct_shared_oracle_grammar_ceiling"]
    a7 = arms["A7_pure_physical_oracle"]

    # Verify theoretical ordering predicted by Theorems T11.1 & T11.2:
    assert abs(a1["unseen_1a_nll"] - math.log(2.0)) < 0.01, f"A1 must be ~ln(2), got {a1['unseen_1a_nll']}"
    assert a4["unseen_1a_nll"] < a1["unseen_1a_nll"] - 0.30, "A4 ceiling must strongly beat A1!"
    assert a4["unseen_1a_nll"] < a2["unseen_1a_nll"] - 0.30, "A4 ceiling must strongly beat blind-text A2!"
    assert abs(a3["in_schema_1a_nll"] - a4["in_schema_1a_nll"]) < 1e-6, "A3 must match A4 on in-schema slice!"
    assert a3["out_of_schema_1a_nll"] > a4["out_of_schema_1a_nll"] + 0.25, "A3 must degrade on out-of-schema slice!"
    assert a7["unseen_1a_nll"] <= a4["unseen_1a_nll"], "A7 Bayes physical oracle must lower-bound A4!"
    assert abs(a4["active_1b_mean_cos2"] - 1.0) < 1e-6 and abs(a4["active_1b_mean_cond_gain"] - 2.0 / 3.0) < 1e-6

    # Also verify full 16-col signed-axis `sem_logits_by_split` + `evaluate_all_8b1_gates` on noisy host taps!
    rng_h = np.random.default_rng(20260877)
    n_tot = panel["total_packets"]
    d_sim = 224
    w_o, _ = np.linalg.qr(rng_h.standard_normal((d_sim, 208)).astype(np.float32), mode="reduced")  # (224, 208)
    sim_taps = {}
    for mode in ("c16", "erased", "mismatched"):
        xp = m8b_bench.build_stage8_prehost_features(panel["words_all"], panel["fams_all"], mode=mode)
        h_em = xp @ w_o.T + rng_h.standard_normal((n_tot, d_sim)).astype(np.float32) * 0.15
        t4 = rng_h.standard_normal((n_tot, 4, 2, d_sim)).astype(np.float32) * 0.25
        t4[:, 0, 0, :] = h_em
        t4[:, 0, 1, :] = h_em * 0.8 + rng_h.standard_normal((n_tot, d_sim)).astype(np.float32) * 0.20
        sim_taps[mode] = t4.astype(np.float16)

    sem_sim = {}
    for sname in ("train", "dev", "test"):
        sp = panel["splits"][sname]
        n_s = sp["n_packets"]
        ax_pos = (sp["h_1b"] > 0.1).astype(np.float64) * 3.0 - 1.5 + rng_h.normal(0.0, 0.75, size=(n_s, 8))
        ax_neg = (sp["h_1b"] < -0.1).astype(np.float64) * 3.0 - 1.5 + rng_h.normal(0.0, 0.75, size=(n_s, 8))
        sem_sim[sname] = {
            "prim": sp["masks_1a"].astype(np.float64) * 3.2 - 1.6 + rng_h.normal(0.0, 0.70, size=(n_s, 6)),
            "pol": sp["polarity_1a"].astype(np.float64) * 3.2 - 1.6 + rng_h.normal(0.0, 0.70, size=n_s),
            "axis": np.concatenate([ax_pos, ax_neg], axis=-1),
        }

    host_sim = m8b_bench.evaluate_host_arm_from_taps_and_semantics(
        panel, sim_taps["c16"], sim_taps["erased"], sim_taps["mismatched"], sem_logits_by_split=sem_sim
    )
    gate_sim = m8b_bench.evaluate_all_8b1_gates(
        {**arms, **host_sim}, "A6_llm_host_stage8", te["is_out_of_schema"], scale="27b"
    )
    gs = gate_sim["gates"]
    assert all(
        gs[k] for k in (
            "V1_waveform_erasure_and_mismatch_veto_pass",
            "V2_oracle_grammar_ceiling_integrity_pass",
            "P1_strict_advantage_vs_A1_and_A2_pass",
            "P2_out_of_schema_advantage_vs_A3_pass",
            "P3_active_evidence_routing_cos2_and_gain_pass",
            "unlock_next_scale_or_final_pass",
        )
    ), f"Expected noisy-host simulation to pass all V1..P3 gates, got {gs}"

    return {"panel_sha256": panel["panel_sha256"], "baselines": clean_baselines, "sim_host_gates": gs}


def test_b_run_8b0_on_taps_dict() -> Dict[str, Any]:
    # 1. Exact Theorem T11.3(2) Markov zero-gain vs complementary positive-gain unit check
    g_base = np.array([1.2])
    sig_base = np.array([[0.8]])
    # Collinear Markov tap: h_2 = 0.5 * h_1 + indep_noise => g_new = 0.6, b = 0.4, g_new == b * sig^{-1} * g_base = 0.6!
    zero_step = m8b0.schur_complement_snr_step(g_base=g_base, sigma_base=sig_base, g_new=0.6, b_cross=np.array([0.4]), d_new=0.9)
    assert abs(zero_step["schur_gain"]) < 1e-12 and zero_step["identity_abs_err"] < 1e-12

    pos_step = m8b0.schur_complement_snr_step(g_base=g_base, sigma_base=sig_base, g_new=1.1, b_cross=np.array([0.2]), d_new=0.9)
    assert pos_step["schur_gain"] > 0.5 and pos_step["identity_abs_err"] < 1e-12

    # 2. Construct structured synthetic 4-depth x 2-position taps mimicking 27B late-layer overconfidence + complementary mid-tap
    rng = np.random.default_rng(20260899)
    n_tr, n_dv, n_te = 256, 128, 128
    n_tot = n_tr + n_dv + n_te
    d_hid = 64
    states = np.array([i % 16 for i in range(n_tot)], dtype=np.int64)
    rng.shuffle(states)

    class_templates = rng.standard_normal((16, d_hid)).astype(np.float32)
    class_templates /= np.linalg.norm(class_templates, axis=-1, keepdims=True)

    taps_c16 = np.zeros((n_tot, 4, 2, d_hid), dtype=np.float32)
    sig_Clean = class_templates[states]
    # Depth 0 (L16): strong signal on dims 0..31, moderate noise on 32..63
    noise_0 = rng.standard_normal((n_tot, d_hid)).astype(np.float32) * 0.38
    taps_c16[:, 0, 0, :] = 1.4 * sig_Clean * (np.arange(d_hid) < 32)[None, :] + noise_0
    taps_c16[:, 0, 1, :] = 1.1 * sig_Clean * (np.arange(d_hid) < 32)[None, :] + noise_0 * 1.1

    # Depth 1 (L32) & Depth 2 (L48): complementary signal on dims 32..63 (so Schur fusion strictly beats single tap!)
    taps_c16[:, 1, 0, :] = 1.1 * sig_Clean * (np.arange(d_hid) >= 32)[None, :] + rng.standard_normal((n_tot, d_hid)).astype(np.float32) * 0.42
    taps_c16[:, 1, 1, :] = 0.6 * sig_Clean + rng.standard_normal((n_tot, d_hid)).astype(np.float32) * 0.70
    taps_c16[:, 2, 0, :] = 0.9 * sig_Clean * (np.arange(d_hid) >= 32)[None, :] + rng.standard_normal((n_tot, d_hid)).astype(np.float32) * 0.48
    taps_c16[:, 2, 1, :] = 0.20 * sig_Clean + rng.standard_normal((n_tot, d_hid)).astype(np.float32) * 1.30

    # Depth 3 (L64): severe attenuation on prose (`< 0.30` acc)
    taps_c16[:, 3, 0, :] = 0.40 * sig_Clean + rng.standard_normal((n_tot, d_hid)).astype(np.float32) * 1.00
    taps_c16[:, 3, 1, :] = 0.08 * sig_Clean + rng.standard_normal((n_tot, d_hid)).astype(np.float32) * 1.50

    taps_erased = rng.standard_normal((n_tot, 4, 2, d_hid)).astype(np.float32)

    out_8b0 = m8b0.run_8b0_on_taps_dict(
        {
            "taps_c16": taps_c16,
            "taps_erased": taps_erased,
            "depth_indices": [16, 32, 48, 64],
            "positions": ["last_soft", "last_prose"],
            "split_slices": {"train": (0, n_tr), "dev": (n_tr, n_tr + n_dv), "test": (n_tr + n_dv, n_tot)},
            "states_all": states,
        },
        fast_mode=True,
    )

    # Verify all 5-term telescoping identities hold to < 1e-10
    for tk, tv in out_8b0["five_term_telescoping"].items():
        assert tv["telescoping_abs_err"] < 1e-10, f"Telescoping error on {tk}: {tv['telescoping_abs_err']}"

    # Verify whitened erank is well-formed at every tap
    for pk, pv in out_8b0["per_tap_diagnostics"].items():
        er = pv["whitened_spectrum"]["erank_sig_inv_noise"]
        assert 1.0 <= er <= 16.0, f"Invalid whitened erank at {pk}: {er}"
        t1 = pv["tiers"]["tier1_affine"]
        assert t1["temp_cal_dev_nll"] <= t1["raw_dev_nll"] + 1e-7
        assert abs(t1["temp_cal_test_acc"] - t1["raw_test_acc"]) < 1e-12

    # Verify multi-tap Schur/BLUE fusion F1 `[RMSNorm(h16), RMSNorm(h32), RMSNorm(h48)]` strictly beats L16_last_soft!
    f1 = out_8b0["schur_blue_fusion"]["fusion_arms"]["F1_L16_L32_L48_soft"]
    assert f1["state_nll_gain_vs_early_soft"]["ci95"]["mean"] > 0.15, (
        f"Expected positive Schur multi-tap gain on complementary taps, got {f1['state_nll_gain_vs_early_soft']}"
    )
    assert out_8b0["gate_8b0_decision"]["skip_8b2b_shortcut_training"] is False

    summary_b = {
        "early_L16_soft_nll": round(out_8b0["selected_s0_single_tap"]["early_soft_test_state_nll"], 4),
        "schur_F1_nll": round(f1["test_state_nll"], 4),
        "schur_F1_gain_nat": round(f1["state_nll_gain_vs_early_soft"]["ci95"]["mean"], 4),
        "L64_prose_erank": round(out_8b0["per_tap_diagnostics"]["L64_last_prose"]["whitened_spectrum"]["erank_sig_inv_noise"], 3),
        "max_telescoping_err": max(v["telescoping_abs_err"] for v in out_8b0["five_term_telescoping"].values()),
    }
    print("[PASS (b) RUN_8B0_ON_TAPS_DICT]", json.dumps(summary_b), flush=True)
    return summary_b


def test_c_precliff_bf16_shortcut() -> Dict[str, Any]:
    expected = {
        "4b": (2560, 327681, 0.6554),
        "9b": (4096, 524289, 1.0486),
        "27b": (5120, 655361, 1.3107),
    }
    scale_checks: Dict[str, Any] = {}

    for scale, (d_hid, exp_params, exp_mb) in expected.items():
        sc = m8b2.PreCliffBF16Shortcut.for_scale(scale)
        p_cnt = sc.param_count()
        b_cnt = sc.bf16_bytes()
        mb_1e6 = round(b_cnt / 1e6, 4)
        assert p_cnt == exp_params, f"{scale} param mismatch: {p_cnt} != {exp_params}"
        assert mb_1e6 == exp_mb, f"{scale} BF16 MB mismatch: {mb_1e6} != {exp_mb}"

        h_inj = torch.randn((2, 6, d_hid), dtype=torch.bfloat16)
        h_ear = torch.randn((2, 6, d_hid), dtype=torch.bfloat16)
        with torch.no_grad():
            h_out = sc(h_inj, h_ear)
        max_diff = float((h_out.float() - h_inj.float()).abs().max().item())
        assert max_diff == 0.0, f"{scale} init perturbation nonzero: {max_diff}"
        scale_checks[scale] = {"params": p_cnt, "mb_bf16": mb_1e6, "init_max_abs_diff": max_diff}

    # Verify exact gradient flow under `torch.utils.checkpoint` vs uncheckpointed reference!
    torch.manual_seed(1234)
    d_test = 128
    sc_ckpt = m8b2.PreCliffBF16Shortcut(hidden_size=d_test, r_tap=64)
    frozen_blk1 = nn.Linear(d_test, d_test, bias=False, dtype=torch.bfloat16)
    frozen_blk2 = nn.Linear(d_test, d_test, bias=False, dtype=torch.bfloat16)
    for p in list(frozen_blk1.parameters()) + list(frozen_blk2.parameters()):
        p.requires_grad_(False)

    h_p = torch.randn((4, 8, d_test), dtype=torch.bfloat16)
    h_e = torch.randn((4, 8, d_test), dtype=torch.bfloat16)
    target = torch.randn((4, 8, d_test), dtype=torch.float32)

    def _tail_step(idx: int, x: torch.Tensor) -> torch.Tensor:
        blk = frozen_blk1 if idx == 0 else frozen_blk2
        return x + 0.25 * F.silu(blk(x))

    # Step 0 backward: w_up.grad MUST be strictly non-zero even at exact 0.0 init!
    opt_m = m8b2.BF16MasterAdamW(sc_ckpt, lr=5e-3)
    opt_m.zero_grad()
    out0 = m8b2.forward_tail_checkpointed(sc_ckpt(h_p, h_e), [frozen_blk1, frozen_blk2], nn.Identity(), _tail_step, use_ckpt=True)
    loss0 = F.mse_loss(out0.float(), target)
    loss0.backward()
    w_up_g0 = float(sc_ckpt.w_up.weight.grad.float().abs().max().item())
    assert w_up_g0 > 0.0 and math.isfinite(w_up_g0), f"Step 0 w_up.grad must be > 0, got {w_up_g0}"
    opt_m.step()

    # Step 1: compare checkpointed vs uncheckpointed gradients across ALL 3 parameter tensors!
    sc_ref = m8b2.PreCliffBF16Shortcut(hidden_size=d_test, r_tap=64)
    sc_ref.load_state_dict(sc_ckpt.state_dict())

    opt_m.zero_grad()
    out_c = m8b2.forward_tail_checkpointed(sc_ckpt(h_p, h_e), [frozen_blk1, frozen_blk2], nn.Identity(), _tail_step, use_ckpt=True)
    F.mse_loss(out_c.float(), target).backward()

    out_u = m8b2.forward_tail_checkpointed(sc_ref(h_p, h_e), [frozen_blk1, frozen_blk2], nn.Identity(), _tail_step, use_ckpt=False)
    F.mse_loss(out_u.float(), target).backward()

    grad_errs = {}
    grad_norms = {}
    for (n1, p1), (n2, p2) in zip(sc_ckpt.named_parameters(), sc_ref.named_parameters()):
        assert n1 == n2 and p1.grad is not None and p2.grad is not None
        g1, g2 = p1.grad.float(), p2.grad.float()
        gn = float(g1.norm().item())
        ge = float((g1 - g2).abs().max().item())
        assert gn > 0.0 and math.isfinite(gn), f"Zero/non-finite grad on {n1}: {gn}"
        assert ge == 0.0, f"Checkpointed vs uncheckpointed grad mismatch on {n1}: {ge}"
        grad_norms[n1] = round(gn, 6)
        grad_errs[n1] = ge

    res_c = {"scales": scale_checks, "step0_w_up_max_grad": round(w_up_g0, 6), "step1_grad_norms": grad_norms, "ckpt_grad_max_err": grad_errs}
    print("[PASS (c) PRECLIFF_BF16_SHORTCUT]", json.dumps(res_c), flush=True)
    return res_c


def test_d2_end_to_end_mock_runners() -> Dict[str, Any]:
    tmp_dir = Path(tempfile.mkdtemp(prefix="stage8b_cpu_dryrun_"))
    try:
        rc1 = m8b1.main(["--scale", "4b", "--dry-run", "--mock-tiny", "--out-dir", str(tmp_dir)])
        assert rc1 == 0
        j1 = json.loads((tmp_dir / "stage8b1_mock_4b_results.json").read_text(encoding="utf-8"))
        assert len(j1["statistical_audit"]["contrasts"]) == 12

        rc2 = m8b2.main(["--scale", "4b", "--dry-run", "--mock-tiny", "--epochs", "2", "--out-dir", str(tmp_dir)])
        assert rc2 == 0
        j2 = json.loads((tmp_dir / "stage8b2_mock_4b_results.json").read_text(encoding="utf-8"))
        assert set(j2["arms"].keys()) == {
            "S0_single_tap_baseline",
            "S1_temp_cal_L48_L64",
            "S2_multitap_schur_blue_zero_gpu",
            "S3_precliff_L16_to_L48_bf16_shortcut",
            "S4_postcliff_L16_to_L64_neon_neg_ctrl",
            "S5_matched_param_L48_only_t20_ctrl",
        }
        out = {
            "8b1_mock_wall_s": j1["total_wall_s"],
            "8b2_mock_wall_s": j2["total_wall_s"],
            "8b2_mock_nl_drift": j2["nl_preservation_guard"]["abs_nll_drift_nat"],
        }
        print("[PASS (d2) END_TO_END_MOCK_COLAB_RUNNERS]", json.dumps(out), flush=True)
        return out
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def main() -> int:
    ast_res = test_d_ast_parse_all_scripts()
    bench_res = test_a_benchmarks_and_cpu_baselines()
    diag_res = test_b_run_8b0_on_taps_dict()
    sc_res = test_c_precliff_bf16_shortcut()
    e2e_res = test_d2_end_to_end_mock_runners()

    print(
        "\n[ALL_STAGE8B_CPU_DRYRUN_TESTS_100PCT_PASS] "
        f"panel_sha={bench_res['panel_sha256'][:16]} "
        f"A4_nll={bench_res['baselines']['A4_direct_shared_oracle_grammar_ceiling']['unseen_1a_nll']:.4f} "
        f"A7_nll={bench_res['baselines']['A7_pure_physical_oracle']['unseen_1a_nll']:.4f} "
        f"27b_shortcut_params={sc_res['scales']['27b']['params']} "
        f"gpu_cu_spent=0.00",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
