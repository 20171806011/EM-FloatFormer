"""Comprehensive black-box acceptance & contract tests for Stage 19 (Route C + B-Cont)."""
from __future__ import annotations

import json
import math
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import numpy as np
import torch
import torch.nn as nn

from research.stage16_three_tracks.track2_stage3b_bridge.stage3b_trainer_eval import (
    MockCausalLM,
    MockTokenizer,
    load_host_bundle,
)
from research.stage17_route_ab.route_b_operator import (
    PAIR_INDICES,
    encode_operator_state_to_307d_rows,
    extract_prompt_blind_operator_state,
)
from research.stage18_operator_host.thinking_reader import (
    validate_strict_raw_token_output,
)
from research.stage19_routec_bcont import S19_CONTRACT_VERSION, S19_DOMAIN_PREFIX
from research.stage19_routec_bcont.bcont_24_64 import (
    S19_BCONT_PROJ_DIM,
    BCont24To64Frontend,
    audit_bcont_bf16_distinguishability_and_sidechannels,
    build_rnd_64_to_h_projection,
    build_svd_64_to_h_projection,
    compute_frozen_embed_rms,
)
from research.stage19_routec_bcont.lora_s19 import (
    clone_s19_session_cache,
    collect_s19_lora_params,
    extract_s19_cache_tensors,
    hash_cache_bytes,
    inject_s19_lora,
    verify_deceptive_text_native_bypass,
)
from research.stage19_routec_bcont.losses_s19 import (
    build_19a_root_items,
    build_19b_comp_counterfactual_page_and_verify,
    build_19b_counterfactual_pairs,
    compute_19b_pair_loss,
)
from research.stage19_routec_bcont.panels_s19 import (
    BLIND_ABST_TEMPLATES,
    BLIND_ALIAS_SETS,
    BLIND_B1_TEMPLATES,
    BLIND_B2_COMP_TEMPLATES,
    BLIND_B2_JUMP_TEMPLATES,
    NONBLIND_ABST_TEMPLATES,
    NONBLIND_ALIAS_SETS,
    NONBLIND_B1_TEMPLATES,
    NONBLIND_B2_COMP_TEMPLATES,
    NONBLIND_B2_JUMP_TEMPLATES,
    BlockedFeatureMappingError,
    audit_s19_panels_cpu,
    build_s19_abst_panel,
    build_s19_atomic_panel,
    build_s19_b1_panel,
    build_s19_b2_panel,
    build_s19_direction_panel,
    build_s19_selective_eng_panel,
    derive_s19_seed,
    extract_24d_from_307d,
    reconstruct_307d_from_24d,
    rot_q4,
    verify_b2_edge03_algebraic_and_empirical,
    verify_lossless_24_to_307,
)
from research.stage19_routec_bcont.stage19_runner import (
    LOCKED_ARTIFACT_FILENAMES,
    main as s19_main,
)
from research.stage19_routec_bcont.stats_30slot_s19 import (
    ALPHA_SLOT,
    CE_TEXT_BASELINE_BALANCED_BINARY,
    CE_TEXT_BASELINE_EMPIRICAL_2_1,
    binomial_power_at_rate,
    ce_baseline_reference_note,
    evaluate_absolute_30slot,
    evaluate_direction_panel_30slot,
    evaluate_s19_30slot_summary,
    exact_mcnemar_30slot,
)


def _build_qwen35_4b_shaped_meta_model() -> nn.Module:
    """Build a zero-RAM meta-device model matching exact Qwen3.5-4B layer & projection shapes."""
    hidden = 2560
    head_dim = 256
    num_heads = 16
    kv_heads = 4
    interm = 9216
    full_attn_layers = {3, 7, 11, 15, 19, 23, 27, 31}

    class _FullAttn(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.head_dim = head_dim
            self.q_proj = nn.Linear(hidden, 2 * num_heads * head_dim, bias=False, device="meta")
            self.k_proj = nn.Linear(hidden, kv_heads * head_dim, bias=False, device="meta")
            self.v_proj = nn.Linear(hidden, kv_heads * head_dim, bias=False, device="meta")
            self.o_proj = nn.Linear(num_heads * head_dim, hidden, bias=False, device="meta")

    class _MLP(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.gate_proj = nn.Linear(hidden, interm, bias=False, device="meta")
            self.up_proj = nn.Linear(hidden, interm, bias=False, device="meta")
            self.down_proj = nn.Linear(interm, hidden, bias=False, device="meta")

    class _LinearAttn(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.in_proj_a = nn.Linear(hidden, hidden, bias=False, device="meta")
            self.in_proj_b = nn.Linear(hidden, hidden, bias=False, device="meta")
            self.out_proj = nn.Linear(hidden, hidden, bias=False, device="meta")

    class _Layer(nn.Module):
        def __init__(self, idx: int) -> None:
            super().__init__()
            if idx in full_attn_layers:
                self.self_attn = _FullAttn()
            else:
                self.linear_attn = _LinearAttn()
            self.mlp = _MLP()

    class _Qwen35ShapedMeta(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.config = SimpleNamespace(
                text_config=SimpleNamespace(
                    hidden_size=hidden,
                    num_hidden_layers=32,
                    head_dim=head_dim,
                    num_attention_heads=num_heads,
                    layer_types=[
                        "full_attention" if i in full_attn_layers else "linear_attention"
                        for i in range(32)
                    ],
                )
            )
            self.model = nn.Module()
            self.model.layers = nn.ModuleList([_Layer(i) for i in range(32)])

    return _Qwen35ShapedMeta()


class _StrictMockTokenizer:
    def __init__(self) -> None:
        self.id_to_str = {
            1: "A",
            2: "B",
            3: "C",
            4: " ",
            5: "\n",
            6: "tok",
            7: "AB",
            98: "<think>",
            99: "</think>",
            100: "<|im_end|>",
            101: "<|special|>",
        }

    def decode(self, ids, skip_special_tokens=False):
        return "".join(self.id_to_str.get(int(i), "?") for i in ids)


class TestStage19DomainAndLosslessContracts(unittest.TestCase):
    def test_six_domain_isolation_zero_leakage_and_disjoint_pools(self) -> None:
        self.assertEqual(S19_CONTRACT_VERSION, "stage19_routec_bcont_v1")
        self.assertEqual(S19_DOMAIN_PREFIX, "EMFF_STAGE19_ROUTEC_BCONT_V1")

        # Deterministic seed derivation & cross-domain distinctness
        s_fit = derive_s19_seed("B1", "fit", 0, "master")
        s_fit_rep = derive_s19_seed("B1", "fit", 0, "master")
        self.assertEqual(s_fit, s_fit_rep)
        self.assertEqual(
            len(
                {
                    derive_s19_seed("B1", sp, 0, "master")
                    for sp in ("fit", "dev_gate", "calib", "blind")
                }
            ),
            4,
        )
        self.assertNotEqual(
            derive_s19_seed("ATOMIC_DIAG", "atomic_fit", 0, "master"),
            derive_s19_seed("ATOMIC_PROD", "atomic_fit", 0, "master"),
        )

        # Disjoint alias sets & templates between nonblind and blind
        nb_aliases = {a for grp in NONBLIND_ALIAS_SETS for a in grp}
        bl_aliases = {a for grp in BLIND_ALIAS_SETS for a in grp}
        self.assertTrue(nb_aliases.isdisjoint(bl_aliases))
        for nb_tpls, bl_tpls in (
            (NONBLIND_B1_TEMPLATES, BLIND_B1_TEMPLATES),
            (NONBLIND_ABST_TEMPLATES, BLIND_ABST_TEMPLATES),
            (NONBLIND_B2_JUMP_TEMPLATES, BLIND_B2_JUMP_TEMPLATES),
            (NONBLIND_B2_COMP_TEMPLATES, BLIND_B2_COMP_TEMPLATES),
        ):
            self.assertTrue(set(nb_tpls).isdisjoint(set(bl_tpls)))

        domains = {
            "fit": {
                "B1": build_s19_b1_panel("fit", 8),
                "B_ABST": build_s19_abst_panel("fit", 8),
                "B2": build_s19_b2_panel("fit", 8),
            },
            "dev_gate": {
                "B1": build_s19_b1_panel("dev_gate", 8),
                "B_ABST": build_s19_abst_panel("dev_gate", 8),
                "B2": build_s19_b2_panel("dev_gate", 8),
            },
            "calib": {
                "B1": build_s19_b1_panel("calib", 8),
                "B_ABST": build_s19_abst_panel("calib", 8),
                "B2": build_s19_b2_panel("calib", 8),
            },
            "blind": {
                "B1": build_s19_b1_panel("blind", 8),
                "B_ABST": build_s19_abst_panel("blind", 8),
                "B2": build_s19_b2_panel("blind", 8),
            },
            "dir_64": {"DIR": build_s19_direction_panel(8)},
            "eng_8": {"ENG": build_s19_selective_eng_panel(8)},
        }
        at_diag = build_s19_atomic_panel(10, pool_tag="diag")
        at_prod = build_s19_atomic_panel(10, pool_tag="prod")

        audit = audit_s19_panels_cpu(
            domains=domains,
            atomic_diag_roots=at_diag,
            atomic_prod_roots=at_prod,
        )
        self.assertTrue(audit["all_passed"], f"CPU domain audit failed: {audit}")
        self.assertTrue(audit["domain_isolation"]["passed"])
        self.assertEqual(audit["domain_isolation"]["overlaps"], [])
        self.assertTrue(audit["spacings_disjoint"]["passed"])
        self.assertTrue(
            set(audit["spacings_disjoint"]["nonblind_d3"]).isdisjoint(
                set(audit["spacings_disjoint"]["blind_d3"])
            )
        )
        self.assertTrue(
            set(audit["spacings_disjoint"]["nonblind_d4"]).isdisjoint(
                set(audit["spacings_disjoint"]["blind_d4"])
            )
        )

        # Prompt-blind check: user_suffix contains zero split names or oracle tags
        for split_name in ("fit", "dev_gate", "calib", "blind"):
            r0 = domains[split_name]["B1"][0]
            for q in r0.queries_by_page["base"]:
                self.assertNotIn(split_name, q.user_suffix)
                self.assertNotIn("truth", q.user_suffix.lower())
                self.assertNotIn(".json", q.user_suffix.lower())

    def test_lossless_24_to_307_roundtrip_and_fail_closed_blocked(self) -> None:
        b1_r = build_s19_b1_panel("fit", 2)[0]
        b2_r = build_s19_b2_panel("blind", 2)[0]
        for pg in (b1_r.page_base, b2_r.page_clean, b2_r.pages_by_tag["S0"]):
            for mode in ("full", "power_68", "null_68"):
                st = extract_prompt_blind_operator_state(pg, mode=mode)
                res = verify_lossless_24_to_307(st)
                self.assertEqual(res["status"], "OK")
                self.assertEqual(res["max_abs_diff"], 0.0)
                self.assertTrue(res["ieee754_exact"])

                rows_307 = encode_operator_state_to_307d_rows(st)
                rows_24 = extract_24d_from_307d(rows_307)
                self.assertEqual(tuple(rows_24.shape), (10, 24))
                rows_hat = reconstruct_307d_from_24d(rows_24)
                self.assertTrue(torch.equal(rows_hat, rows_307))

        # Fail-closed BLOCKED_FEATURE_MAPPING cases
        base_rows = encode_operator_state_to_307d_rows(
            extract_prompt_blind_operator_state(b2_r.page_clean, mode="full")
        )

        # 1. Zero norm row
        bad_zero = base_rows.clone()
        bad_zero[0].zero_()
        with self.assertRaisesRegex(BlockedFeatureMappingError, "BLOCKED_FEATURE_MAPPING"):
            verify_lossless_24_to_307(bad_zero)

        # 2. Invalid type anchors (col0=col1=0 and col0=col1=1)
        for c0, c1 in ((0.0, 0.0), (1.0, 1.0)):
            bad_anchor = base_rows.clone()
            bad_anchor[0, 0] = c0
            bad_anchor[0, 1] = c1
            with self.assertRaisesRegex(BlockedFeatureMappingError, "BLOCKED_FEATURE_MAPPING"):
                verify_lossless_24_to_307(bad_anchor)

        # 3. Inconsistent pair endpoint two-hot vs pair one-hot
        bad_pair = base_rows.clone()
        bad_pair[4, 12:16] = torch.tensor([0.0, 0.0, 1.0, 1.0], dtype=torch.float32)
        with self.assertRaisesRegex(BlockedFeatureMappingError, "BLOCKED_FEATURE_MAPPING"):
            verify_lossless_24_to_307(bad_pair)

        # 4. Corrupted repeat columns 24..143
        bad_rep = base_rows.clone()
        bad_rep[4, 24] += 0.25
        with self.assertRaisesRegex(BlockedFeatureMappingError, "BLOCKED_FEATURE_MAPPING"):
            verify_lossless_24_to_307(bad_rep)

        # 5. Non-finite value & bad shape
        bad_nan = base_rows.clone()
        bad_nan[1, 18] = float("nan")
        with self.assertRaisesRegex(BlockedFeatureMappingError, "BLOCKED_FEATURE_MAPPING"):
            verify_lossless_24_to_307(bad_nan)
        with self.assertRaisesRegex(BlockedFeatureMappingError, "BLOCKED_FEATURE_MAPPING"):
            extract_24d_from_307d(torch.zeros((10, 306), dtype=torch.float32))

    def test_b2_edge03_algebraic_empirical_and_cpu_baselines(self) -> None:
        b2_dev = build_s19_b2_panel("dev_gate", 16)
        b2_bl = build_s19_b2_panel("blind", 16)
        b2_e03 = verify_b2_edge03_algebraic_and_empirical(b2_dev, b2_bl)

        self.assertTrue(b2_e03["passed"])
        self.assertEqual(b2_e03["total_z4_states"], 256)
        self.assertEqual(b2_e03["joint_16_cells_min"], 16)
        self.assertEqual(b2_e03["joint_16_cells_max"], 16)
        self.assertTrue(b2_e03["comp2_x2_mod2_eq_k03_plus_delta_all_256"])

        c1_alg = b2_e03["algebraic_single_edge_opt_acc_comp1"]
        c2_alg = b2_e03["algebraic_single_edge_opt_acc_comp2"]
        self.assertTrue(all(v == 0.25 for v in c1_alg.values()))
        self.assertEqual(c2_alg["pi0->pi3"], 0.5)
        self.assertTrue(all(v == 0.25 for k, v in c2_alg.items() if k != "pi0->pi3"))
        self.assertIn("comp2_pi0_pi3_known_leak", b2_e03["empirical_dev_gate"])
        self.assertIn("comp2_pi0_pi3_known_leak", b2_e03["empirical_blind"])

        domains = {
            "dev_gate": {"B2": b2_dev},
            "blind": {
                "B1": build_s19_b1_panel("blind", 8),
                "B_ABST": build_s19_abst_panel("blind", 8),
                "B2": b2_bl,
            },
        }
        aud = audit_s19_panels_cpu(domains=domains)
        self.assertTrue(aud["all_passed"])
        self.assertEqual(aud["dual_oracle_and_power68"]["B2"]["n"], 32)
        self.assertEqual(aud["dual_oracle_and_power68"]["B2"]["raw_ok"], 32)
        self.assertEqual(aud["dual_oracle_and_power68"]["B2"]["b0_ok"], 32)
        self.assertEqual(aud["dual_oracle_and_power68"]["B2"]["pow_eq"], 32)

        sr = aud["single_row_10row_baseline"]
        self.assertEqual(sr["B1_single_row_strict_root_ceiling"], 0.0)
        self.assertEqual(sr["B2_jump_single_row_strict_root_ceiling"], 0.0)
        self.assertEqual(sr["B2_comp1_single_row_bound"], 0.25)
        self.assertEqual(sr["B2_comp2_single_row_edge03_bound"], 0.50)

        txt_bl = aud["text_and_legal_structure_baseline"]
        self.assertEqual(txt_bl["B1_strict_roots"], 0)
        self.assertEqual(txt_bl["B_ABST_strict_roots"], 0)
        self.assertEqual(txt_bl["B2_strict_roots"], 0)

        oq = aud["b2_other_question_baseline"]
        self.assertEqual(oq["comp_to_jump_strict_roots"], 0)
        self.assertEqual(oq["jump_chance_given_comp"], 0.20)
        self.assertLessEqual(oq["comp2_from_comp1_acc"], 0.50)


class TestStage19BContAndLoraContracts(unittest.TestCase):
    def test_bcont_rms_anchor_recovery_orthonormality_and_sidechannels(self) -> None:
        model = MockCausalLM(hidden_size=320, num_layers=2, vocab_size=256, seed=19901)
        w64 = model.get_input_embeddings().weight.detach().to(torch.float64)
        expected_c = float(torch.sqrt(w64.pow(2).sum(dim=-1).mean()).item())
        per_elem_rms = float(torch.sqrt(w64.pow(2).mean()).item())
        self.assertNotAlmostEqual(expected_c, per_elem_rms, places=3)

        measured_c = compute_frozen_embed_rms(model)
        self.assertAlmostEqual(measured_c, expected_c, places=10)

        p_svd, t_svd = build_svd_64_to_h_projection(model)
        p_rnd, t_rnd = build_rnd_64_to_h_projection(320)
        self.assertEqual(tuple(p_svd.shape), (320, S19_BCONT_PROJ_DIM))
        self.assertEqual(tuple(p_rnd.shape), (320, S19_BCONT_PROJ_DIM))

        eye = torch.eye(S19_BCONT_PROJ_DIM, dtype=torch.float64)
        svd_err = float(torch.linalg.matrix_norm(p_svd.double().T @ p_svd.double() - eye, ord=2).item())
        rnd_err = float(torch.linalg.matrix_norm(p_rnd.double().T @ p_rnd.double() - eye, ord=2).item())
        self.assertLess(svd_err, 1e-6)
        self.assertLess(rnd_err, 1e-6)
        self.assertIn("sigma_64", t_svd)
        self.assertIn("sigma_65", t_svd)
        self.assertIn("normalized_frob_residual", t_svd)
        self.assertLess(t_rnd["orthonormality_err_l2"], 1e-6)

        # SVD Pythagoras Frobenius residual matches explicit (E_c - (E_c @ V_k) @ V_k.T) to < 1e-12
        e_c = w64 - w64.mean(dim=0, keepdim=True)
        frob_ec = float(torch.linalg.norm(e_c, ord="fro").item())
        v_k64 = p_svd.to(dtype=torch.float64)
        explicit_frob_resid = float(torch.linalg.norm(e_c - (e_c @ v_k64) @ v_k64.T, ord="fro").item()) / frob_ec
        self.assertLess(abs(t_svd["normalized_frob_residual"] - explicit_frob_resid), 1e-12)

        # Canonical sign: max-abs entry in every SVD column is >= 0
        for col_idx in range(S19_BCONT_PROJ_DIM):
            col = p_svd[:, col_idx]
            max_i = int(torch.argmax(col.abs()).item())
            self.assertGreaterEqual(float(col[max_i].item()), 0.0)

        fe_svd = BCont24To64Frontend.from_model(model, proj_variant="svd")
        fe_rnd = BCont24To64Frontend.from_model(model, proj_variant="rnd")

        b1_r = build_s19_b1_panel("fit", 2)
        ab_r = build_s19_abst_panel("fit", 2)
        b2_r = build_s19_b2_panel("fit", 2)

        st = extract_prompt_blind_operator_state(b1_r[0].page_base, mode="full")
        rows_307 = encode_operator_state_to_307d_rows(st)
        u_24 = extract_24d_from_307d(rows_307)
        u_hat, norms = fe_svd.encode_rows_24_to_64_unit(rows_307)
        is_slot = (u_24[:, 0] == 1.0) & (u_24[:, 1] == 0.0)
        scale_hat = 1.0 / torch.where(is_slot, u_hat[:, 0], u_hat[:, 1])
        u_24_rec = u_hat[:, :24] * scale_hat.unsqueeze(-1)
        self.assertLess(float((u_24_rec - u_24).abs().max().item()), 1e-5)
        self.assertLess(float((scale_hat - norms).abs().max().item()), 1e-5)
        self.assertEqual(float(u_hat[:, 24:].abs().max().item()), 0.0)

        # Zero-norm row must raise BlockedFeatureMappingError
        bad_rows = rows_307.clone()
        bad_rows[0].zero_()
        with self.assertRaisesRegex(BlockedFeatureMappingError, "BLOCKED_FEATURE_MAPPING"):
            fe_svd.encode_rows_24_to_64_unit(bad_rows)

        # BF16 and FP32 distinguishability, POWER_68/NULL_68 bit-identity & zero sidechannels
        for fe in (fe_svd, fe_rnd):
            for dt in (torch.float32, torch.bfloat16):
                aud = audit_bcont_bf16_distinguishability_and_sidechannels(
                    fe, b1_roots=b1_r, abst_roots=ab_r, b2_roots=b2_r, out_dtype=dt
                )
                self.assertTrue(aud["passed"], f"BCont audit failed ({fe.proj_variant}, {dt}): {aud}")
                self.assertGreater(aud["min_counterfactual_max_abs_diff"], 0.0)
                self.assertEqual(aud["power_68_max_abs_diff"], 0.0)
                self.assertEqual(aud["null_68_max_abs_diff"], 0.0)
                self.assertEqual(aud["padding_cols_24_63_max_abs"], 0.0)

    def test_lora_exact_qwen35_param_counts_gate_isolation_and_bypass(self) -> None:
        # 1. Exact Qwen3.5-4B parameter counts & q_proj gate isolation on meta-device model
        meta_attn = _build_qwen35_4b_shaped_meta_model()
        wl_attn = inject_s19_lora(meta_attn, arch_variant="attn", print_roster=False)
        self.assertTrue(wl_attn["audit_passed"])
        self.assertEqual(wl_attn["total_trainable_params"], 3_145_728)
        self.assertEqual(wl_attn["role_module_counts"], {"full_attn": 32, "mlp": 0, "other": 0})
        self.assertEqual(wl_attn["q_gate_isolated_layers"], [3, 7, 11, 15, 19, 23, 27, 31])
        self.assertEqual(wl_attn["forbidden_hits"], [])
        self.assertEqual(wl_attn["non_lora_trainable"], [])

        meta_mlp = _build_qwen35_4b_shaped_meta_model()
        wl_mlp = inject_s19_lora(meta_mlp, arch_variant="attn_mlp", print_roster=False)
        self.assertTrue(wl_mlp["audit_passed"])
        self.assertEqual(wl_mlp["total_trainable_params"], 7_667_712)
        self.assertEqual(wl_mlp["role_module_counts"], {"full_attn": 32, "mlp": 24, "other": 0})
        self.assertEqual(wl_mlp["q_gate_isolated_layers"], [3, 7, 11, 15, 19, 23, 27, 31])
        for rec in wl_mlp["wrapped_modules"]:
            if rec["role"] == "full_attn" and rec["proj"] == "q_proj":
                self.assertTrue(rec["q_gate_isolated"])
            else:
                self.assertFalse(rec["q_gate_isolated"])

        # 2. Functional q_proj gate mask isolation (zero delta on gate half; MLP gate_proj unmasked)
        class _GateCheckModel(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.config = SimpleNamespace(hidden_size=16, num_hidden_layers=1, head_dim=8, num_attention_heads=1)
                blk = nn.Module()
                attn = nn.Module()
                attn.head_dim = 8
                attn.q_proj = nn.Linear(16, 16, bias=False)
                attn.k_proj = nn.Linear(16, 8, bias=False)
                attn.v_proj = nn.Linear(16, 8, bias=False)
                attn.o_proj = nn.Linear(8, 16, bias=False)
                mlp = nn.Module()
                mlp.gate_proj = nn.Linear(16, 32, bias=False)
                mlp.up_proj = nn.Linear(16, 32, bias=False)
                mlp.down_proj = nn.Linear(32, 16, bias=False)
                blk.self_attn = attn
                blk.mlp = mlp
                self.layers = nn.ModuleList([blk])

        gm = _GateCheckModel()
        gm_audit = inject_s19_lora(gm, arch_variant="attn_mlp", print_roster=False)
        self.assertEqual(gm_audit["q_gate_isolated_layers"], [0])
        self.assertTrue(gm.layers[0].self_attn.q_proj.q_gate_isolated)
        self.assertFalse(gm.layers[0].mlp.gate_proj.q_gate_isolated)
        with torch.no_grad():
            gm.layers[0].self_attn.q_proj.lora_B.fill_(0.5)
            gm.layers[0].mlp.gate_proj.lora_B.fill_(0.5)
            x_in = torch.ones((1, 2, 16), dtype=torch.float32)
            from research.stage14_open_signal.gated_lora import build_causal_gate_mask, modality_gate_context

            gs, _ = build_causal_gate_mask("ungated", batch_size=1, seq_len=2, device=x_in.device)
            with modality_gate_context(gs):
                q_delta = gm.layers[0].self_attn.q_proj(x_in) - gm.layers[0].self_attn.q_proj.base_layer(x_in)
                m_delta = gm.layers[0].mlp.gate_proj(x_in) - gm.layers[0].mlp.gate_proj.base_layer(x_in)
            self.assertEqual(float(q_delta[..., 8:].abs().max().item()), 0.0)
            self.assertGreater(float(q_delta[..., :8].abs().max().item()), 0.0)
            self.assertGreater(float(m_delta.abs().min().item()), 0.0)

        # 3. Deceptive pure-text native bypass == 0.0
        bundle = load_host_bundle("C", device="cpu", dtype_str="float32", mock=True)
        ref_snaps = verify_deceptive_text_native_bypass(
            bundle.model, bundle.tokenizer, device=bundle.device
        )["snapshots"]

        inject_s19_lora(bundle.model, arch_variant="attn_mlp", seed_base=19100, print_roster=False)
        bypass = verify_deceptive_text_native_bypass(
            bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_snaps
        )
        self.assertTrue(bypass["passed"])
        self.assertEqual(bypass["max_abs_diff"], 0.0)

    def test_hybrid_qwen35_dynamic_cache_clone_linear_len_and_dict_hash_sensitivity(self) -> None:
        from transformers.cache_utils import DynamicCache
        from transformers.models.qwen3_5.configuration_qwen3_5 import Qwen3_5TextConfig

        cfg = Qwen3_5TextConfig(
            hidden_size=64,
            intermediate_size=128,
            num_hidden_layers=2,
            num_attention_heads=2,
            num_key_value_heads=1,
            head_dim=32,
            linear_conv_kernel_dim=4,
            linear_key_head_dim=16,
            linear_value_head_dim=16,
            linear_num_key_heads=2,
            linear_num_value_heads=2,
            layer_types=["linear_attention", "full_attention"],
        )
        src = DynamicCache(config=cfg, offloading=False)
        conv_init = torch.arange(1 * 32 * 4, dtype=torch.float32).reshape(1, 32, 4)
        rec_init = torch.arange(1 * 2 * 16 * 16, dtype=torch.float32).reshape(1, 2, 16, 16)
        k_init = torch.arange(1 * 1 * 12 * 32, dtype=torch.float32).reshape(1, 1, 12, 32)
        v_init = -k_init.clone()

        src.layers[0].update_conv_state(conv_init.clone(), state_idx=0, conv_kernel_size=4)
        src.layers[0].update_recurrent_state(rec_init.clone(), state_idx=0)
        src.layers[0].cumulative_length_linear.fill_(12)
        src.update(k_init.clone(), v_init.clone(), 1)

        self.assertEqual(int(src.get_seq_length()), 12)
        self.assertEqual(int(src.layers[0].cumulative_length_linear), 12)

        tensors = extract_s19_cache_tensors(src)
        self.assertEqual(len(tensors), 4)
        base_hash = hash_cache_bytes(src)

        # Clone preserves seq_len, cumulative_length_linear, and hash; mutating fork does not mutate src
        fork = clone_s19_session_cache(
            src, text_config=cfg, full_attn_layers=frozenset({1}), expected_num_layers=2
        )
        self.assertEqual(int(fork.get_seq_length()), int(src.get_seq_length()))
        self.assertEqual(int(fork.layers[0].cumulative_length_linear), 12)
        self.assertEqual(hash_cache_bytes(fork), base_hash)

        fork.layers[0].conv_states[0][0, 0, 0] += 99.0
        fork.layers[0].cumulative_length_linear.add_(1)
        self.assertEqual(float(src.layers[0].conv_states[0][0, 0, 0].item()), 0.0)
        self.assertEqual(int(src.layers[0].cumulative_length_linear), 12)
        self.assertNotEqual(hash_cache_bytes(fork), base_hash)
        self.assertEqual(hash_cache_bytes(src), base_hash)

        # Single-entry in-place mutations inside dict-valued conv_states/recurrent_states & KV tensors change hash
        for mut_fn in (
            lambda c: c.layers[0].conv_states[0].__setitem__((0, 1, 2), 1234.5),
            lambda c: c.layers[0].recurrent_states[0].__setitem__((0, 1, 3, 4), 1234.5),
            lambda c: c.layers[1].keys.__setitem__((0, 0, 5, 6), 1234.5),
            lambda c: c.layers[1].values.__setitem__((0, 0, 7, 8), 1234.5),
        ):
            cloned = clone_s19_session_cache(
                src, text_config=cfg, full_attn_layers=frozenset({1}), expected_num_layers=2
            )
            mut_fn(cloned)
            self.assertNotEqual(hash_cache_bytes(cloned), base_hash)


class TestStage19LossesAndCounterfactualPairing(unittest.TestCase):
    def test_b1_invariant_and_19a_exact_weights(self) -> None:
        b1_roots = build_s19_b1_panel("fit", 2)
        ab_roots = build_s19_abst_panel("fit", 2)
        b2_roots = build_s19_b2_panel("fit", 2)

        # S19B1Root invariant: strictly 6 formal eval queries + 2 train-only irrelevant stability views
        r0 = b1_roots[0]
        self.assertEqual(sum(len(v) for v in r0.queries_by_page.values()), 6)
        self.assertEqual(sum(len(v) for v in r0.train_irrelevant_queries_by_page.values()), 2)

        bundle = load_host_bundle("C", device="cpu", dtype_str="float32", mock=True)

        # B1 weights: 8 items summing to 1.0, exact 1/4 : 1/2 : 1/4 (base : target_flip : irrelevant_flip)
        b1_items = build_19a_root_items(bundle, panel="B1", root=r0)
        self.assertEqual(len(b1_items), 8)
        self.assertAlmostEqual(sum(it["weight"] for it in b1_items), 1.0, places=9)
        base_w = sum(it["weight"] for it in b1_items if "_base_" in it["query_id"])
        irrel_w = sum(it["weight"] for it in b1_items if "_irrel" in it["query_id"])
        tflip_w = sum(
            it["weight"] for it in b1_items if "_base_" not in it["query_id"] and "_irrel" not in it["query_id"]
        )
        self.assertAlmostEqual(base_w, 0.25, places=9)
        self.assertAlmostEqual(tflip_w, 0.50, places=9)
        self.assertAlmostEqual(irrel_w, 0.25, places=9)

        # B_ABST weights: [1, 2, 1, 2] / 6
        ab_items = build_19a_root_items(bundle, panel="B_ABST", root=ab_roots[0])
        self.assertEqual(len(ab_items), 4)
        self.assertAlmostEqual(sum(it["weight"] for it in ab_items), 1.0, places=9)
        for it, exp_w in zip(ab_items, (1.0 / 6.0, 2.0 / 6.0, 1.0 / 6.0, 2.0 / 6.0)):
            self.assertAlmostEqual(it["weight"], exp_w, places=9)

        # B2 weights: jump 50% (5 * 0.1) + comp 50% (2 * 0.25)
        b2_items = build_19a_root_items(bundle, panel="B2", root=b2_roots[0])
        self.assertEqual(len(b2_items), 7)
        self.assertAlmostEqual(sum(it["weight"] for it in b2_items), 1.0, places=9)
        j_w = sum(it["weight"] for it in b2_items if "_jump_" in it["query_id"])
        c_w = sum(it["weight"] for it in b2_items if "_comp" in it["query_id"])
        self.assertAlmostEqual(j_w, 0.50, places=9)
        self.assertAlmostEqual(c_w, 0.50, places=9)

    def test_19b_counterfactual_pairing_b2_unique_endpoint_power_parity_and_margin_grad(self) -> None:
        bundle = load_host_bundle("C", device="cpu", dtype_str="float32", mock=True)
        inject_s19_lora(bundle.model, arch_variant="attn", seed_base=19100, print_roster=False)
        for _, p in collect_s19_lora_params(bundle.model):
            p.requires_grad_(True)
        fe = BCont24To64Frontend.from_model(bundle.model, proj_variant="svd")

        b1_r = build_s19_b1_panel("fit", 1)
        ab_r = build_s19_abst_panel("fit", 1)
        b2_r = build_s19_b2_panel("fit", 2)

        # Verify B2 comp rotates ONLY entire 512-sample burst of unique endpoint of e1, leaving e2 untouched
        for r in b2_r:
            cqs = [q for q in r.queries_by_page["CLEAN"] if q.meta["task"] == "comp"]
            for cq in cqs:
                e1 = tuple(cq.meta["edge1"])
                e2 = tuple(cq.meta["edge2"])
                for k_rot in (1, 3):
                    pg_cf, cf_val, rot_slot = build_19b_comp_counterfactual_page_and_verify(r, cq, k_rot=k_rot)
                    self.assertIn(rot_slot, e1)
                    self.assertNotIn(rot_slot, e2)
                    self.assertEqual(cf_val, (int(cq.meta["truth_val"]) + (1 if rot_slot == e1[1] else -1) * k_rot) % 4)
                    # Unrotated slots are bitwise identical
                    for s_i, st_blk in enumerate(r.starts):
                        sl = slice(st_blk * 128, st_blk * 128 + 512)
                        if s_i == rot_slot:
                            expected_burst = rot_q4(r.page_clean[sl], k_rot)
                            self.assertTrue(np.array_equal(pg_cf[sl], expected_burst))
                        else:
                            self.assertTrue(np.array_equal(pg_cf[sl], r.page_clean[sl]))

        pairs_full = build_19b_counterfactual_pairs(
            bundle, b1_roots=b1_r, abst_roots=ab_r, b2_roots=b2_r[:1], mode="full"
        )
        pairs_pow = build_19b_counterfactual_pairs(
            bundle, b1_roots=b1_r, abst_roots=ab_r, b2_roots=b2_r[:1], mode="power_68"
        )

        # B1: 2 diff-label target_flip + 2 CE-only irrel_stability
        self.assertEqual(len(pairs_full["B1"]), 4)
        self.assertEqual(sum(1 for x in pairs_full["B1"] if x.is_diff_label), 2)
        self.assertEqual(sum(1 for x in pairs_full["B1"] if not x.is_diff_label), 2)

        # B_ABST: ALL 5 cross-semantic pairs in margin + (k0, k2_pi) CE-only
        self.assertEqual(len(pairs_full["B_ABST"]), 6)
        diff_abst = {(x.meta["pa"], x.meta["pb"]) for x in pairs_full["B_ABST"] if x.is_diff_label}
        self.assertEqual(
            diff_abst,
            {("k0", "k1_pos"), ("k0", "k3_neg"), ("k2_pi", "k1_pos"), ("k2_pi", "k3_neg"), ("k1_pos", "k3_neg")},
        )
        ce_only_abst = [x for x in pairs_full["B_ABST"] if not x.is_diff_label]
        self.assertEqual(len(ce_only_abst), 1)
        self.assertEqual((ce_only_abst[0].meta["pa"], ce_only_abst[0].meta["pb"]), ("k0", "k2_pi"))

        # B2: 4 jump + 2 comp = 6 diff-label pairs
        self.assertEqual(len(pairs_full["B2"]), 6)
        self.assertTrue(all(x.is_diff_label for x in pairs_full["B2"]))

        # POWER_68 parity: identical layout/labels/IDs while rows_a == rows_b
        for pan in ("B1", "B_ABST", "B2"):
            self.assertEqual([x.pair_id for x in pairs_full[pan]], [x.pair_id for x in pairs_pow[pan]])
            self.assertEqual([x.is_diff_label for x in pairs_full[pan]], [x.is_diff_label for x in pairs_pow[pan]])
            self.assertEqual([x.letter_a_id for x in pairs_full[pan]], [x.letter_a_id for x in pairs_pow[pan]])
            self.assertEqual([x.letter_b_id for x in pairs_full[pan]], [x.letter_b_id for x in pairs_pow[pan]])
            for xp in pairs_pow[pan]:
                self.assertTrue(torch.equal(xp.rows_a, xp.rows_b))

        # Step 0 and Step 1 margin_only_grad_norm > 0
        opt = torch.optim.AdamW([p for _, p in collect_s19_lora_params(bundle.model)], lr=2e-4)
        batch = pairs_full["B1"][:2] + pairs_full["B_ABST"][:2] + pairs_full["B2"][:2]
        for stp in (0, 1):
            opt.zero_grad(set_to_none=True)
            res = compute_19b_pair_loss(bundle, fe, batch, backward=True, measure_margin_only_grad=True)
            self.assertIsNotNone(res["margin_only_grad_norm"])
            self.assertGreater(res["margin_only_grad_norm"], 0.0, f"step {stp} margin_only_grad_norm <= 0")
            opt.step()


class TestStage19StatsParserAndCliSmoke(unittest.TestCase):
    def test_locked_30slot_bonferroni_power_and_ce_refs(self) -> None:
        self.assertAlmostEqual(ALPHA_SLOT, 0.05 / 30.0, places=12)

        # Absolute boundaries: 61 PASS, 60 INCONCLUSIVE, 40 FAIL, 41 INCONCLUSIVE
        self.assertEqual(evaluate_absolute_30slot("E61", [True] * 61 + [False] * 3)["verdict"], "PASS")
        self.assertEqual(evaluate_absolute_30slot("E60", [True] * 60 + [False] * 4)["verdict"], "INCONCLUSIVE")
        self.assertEqual(evaluate_absolute_30slot("E41", [True] * 41 + [False] * 23)["verdict"], "INCONCLUSIVE")
        self.assertEqual(evaluate_absolute_30slot("E40", [True] * 40 + [False] * 24)["verdict"], "FAIL")

        # McNemar: 11:0 PASS vs 10:0 NOT significant
        m11 = exact_mcnemar_30slot("M11", [False] * 64, [True] * 11 + [False] * 53)
        m10 = exact_mcnemar_30slot("M10", [False] * 64, [True] * 10 + [False] * 54)
        self.assertTrue(m11["bonferroni_significant_and_material"])
        self.assertFalse(m10["bonferroni_significant_and_material"])

        # DIR-64 pass vs fail boundaries
        dir_pass = evaluate_direction_panel_30slot(
            "DIR_OK",
            [{"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": True}] * 45
            + [{"pos_legal": True, "neg_legal": True, "pos_correct": False, "neg_correct": False}] * 19,
        )
        self.assertEqual(dir_pass["verdict"], "PASS")
        dir_fail_net = evaluate_direction_panel_30slot(
            "DIR_FAIL",
            [{"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": True}] * 31
            + [{"pos_legal": True, "neg_legal": True, "pos_correct": False, "neg_correct": False}] * 17
            + [{"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": False}] * 16,
        )
        self.assertEqual(dir_fail_net["verdict"], "FAIL")

        # Power at p=0.90, k>=61, n=64 (~0.1063) & CE baselines (0.318257 vs 0.346574)
        p90 = binomial_power_at_rate(64, 0.90, 61)
        self.assertAlmostEqual(p90, 0.1063, delta=0.002)
        refs = ce_baseline_reference_note()
        self.assertEqual(refs["empirical_known_2_to_1_half_eos"], CE_TEXT_BASELINE_EMPIRICAL_2_1)
        self.assertEqual(refs["balanced_binary_unseen_half_eos"], CE_TEXT_BASELINE_BALANCED_BINARY)
        self.assertAlmostEqual(CE_TEXT_BASELINE_EMPIRICAL_2_1, 0.318257, places=6)
        self.assertAlmostEqual(CE_TEXT_BASELINE_BALANCED_BINARY, 0.346574, places=6)

        # Full 30-slot NOT_RUN handling (12 + 9 + 2 + 7 = 30, all unrun p=1.0)
        summary_empty = evaluate_s19_30slot_summary()
        self.assertEqual(summary_empty["total_bonferroni_slots"], 30)
        self.assertEqual(len(summary_empty["absolute_12_slots"]), 12)
        self.assertEqual(len(summary_empty["paired_9_slots"]), 9)
        self.assertEqual(len(summary_empty["direction_2_slots"]), 2)
        self.assertEqual(len(summary_empty["placeholder_7_slots"]), 7)
        self.assertTrue(all(s["p_value"] == 1.0 for s in summary_empty["absolute_12_slots"]))
        self.assertTrue(all(s["p_two_sided"] == 1.0 for s in summary_empty["paired_9_slots"].values()))
        self.assertTrue(all(s["p_one_sided_direction"] == 1.0 for s in summary_empty["direction_2_slots"].values()))
        self.assertTrue(all(s["p_value"] == 1.0 for s in summary_empty["placeholder_7_slots"]))

        # Populated 19A + 19B summary: 12+9+2+7 slots + confirmatory decision requires all 3 absolute + DIR + ENG + hard
        good_dir_list = [
            {"pos_legal": True, "neg_legal": True, "pos_correct": True, "neg_correct": True}
        ] * 50 + [{"pos_legal": True, "neg_legal": True, "pos_correct": False, "neg_correct": False}] * 14
        dir_ok_obj = evaluate_direction_panel_30slot("B_DIR", good_dir_list, hard_controls_ok=True)
        arm_b_mock = {
            "hard_controls_ok": True,
            "arms": {
                "B": {
                    "B1": {"root_passes": [True] * 61 + [False] * 3},
                    "B_ABST": {"root_passes": [True] * 62 + [False] * 2},
                    "B2": {"root_passes": [True] * 63 + [False] * 1},
                    "dir_64": dir_ok_obj,
                    "eng_8": {"selective_readout_engineering_accepted": True},
                },
                "B0_ref": {
                    "B1": {"root_passes": [False] * 64},
                    "B_ABST": {"root_passes": [False] * 64},
                    "B2": {"root_passes": [False] * 64},
                },
            },
        }
        summary_b = evaluate_s19_30slot_summary(arm_a_prod=None, arm_b_prod=arm_b_mock)
        self.assertTrue(summary_b["confirmatory_decisions"]["arm_19B_confirmatory_pass"])
        self.assertFalse(summary_b["confirmatory_decisions"]["arm_19A_confirmatory_pass"])
        self.assertEqual(summary_b["confirmatory_decisions"]["arm_19A_status"], "NOT_RUN")
        self.assertTrue(summary_b["paired_9_slots"]["B_vs_B0_B1"]["bonferroni_significant_and_material"])

    def test_strict_raw_token_id_eos_parser(self) -> None:
        tok = _StrictMockTokenizer()
        eos = frozenset({100})
        spec = frozenset({98, 99, 100, 101})

        cases = [
            ("valid_letter_eos", [4, 1, 5, 100], True, "A", None),
            ("think_leaked", [98, 1, 100], False, "INVALID", "THINK_TOKEN_LEAKED_IN_NOTHINK"),
            ("think_close_leaked", [99, 1, 100], False, "INVALID", "THINK_TOKEN_LEAKED_IN_NOTHINK"),
            ("missing_eos", [1], False, "INVALID", "MISSING_EOS_AFTER_ANSWER"),
            ("early_embedded_eos", [1, 100, 2, 100], False, "INVALID", "EARLY_EMBEDDED_EOS"),
            ("unexpected_special", [101, 1, 100], False, "INVALID", "UNEXPECTED_SPECIAL_IN_ANSWER"),
            ("too_many_answer_tokens", [4, 4, 4, 4, 1, 100], False, "INVALID", "ANSWER_TOKEN_COUNT_OUT_OF_RANGE"),
            ("empty_answer", [100], False, "INVALID", "ANSWER_TOKEN_COUNT_OUT_OF_RANGE"),
            ("non_single_letter", [7, 100], False, "INVALID", "NON_SINGLE_LEGAL_LETTER"),
        ]
        for label, ids, exp_legal, exp_parsed, exp_reason in cases:
            with self.subTest(case=label):
                res = validate_strict_raw_token_output(
                    ids,
                    tokenizer=tok,
                    valid_choices=("A", "B", "C"),
                    enable_thinking=False,
                    eos_ids=eos,
                    think_open_id=98,
                    think_close_id=99,
                    special_ids=spec,
                    max_answer_tokens=4,
                )
                self.assertEqual(res["legal"], exp_legal)
                self.assertEqual(res["parsed"], exp_parsed)
                self.assertEqual(res["invalid_reason"], exp_reason)

    def test_mock_cpu_e2e_smoke_across_all_runner_modes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            art = Path(td)

            # 1. cpu_precheck
            self.assertEqual(
                s19_main(["--mode", "cpu_precheck", "--n-blind", "4", "--artifacts-dir", str(art)]),
                0,
            )
            pre = json.loads((art / LOCKED_ARTIFACT_FILENAMES["cpu_precheck"]).read_text(encoding="utf-8"))
            self.assertTrue(pre["all_cpu_prechecks_passed"])

            # 2. bf16_smoke (mock CPU float32)
            self.assertEqual(
                s19_main(
                    [
                        "--mode",
                        "bf16_smoke",
                        "--device",
                        "cpu",
                        "--dtype",
                        "float32",
                        "--mock",
                        "--artifacts-dir",
                        str(art),
                    ]
                ),
                0,
            )
            sm = json.loads((art / LOCKED_ARTIFACT_FILENAMES["bf16_smoke"]).read_text(encoding="utf-8"))
            self.assertTrue(sm["all_smoke_checks_passed"])

            # 3. track19a_diag & track19b_diag (--mock --max-steps-override 2)
            self.assertEqual(
                s19_main(
                    [
                        "--mode",
                        "track19a_diag",
                        "--device",
                        "cpu",
                        "--dtype",
                        "float32",
                        "--mock",
                        "--arch-variant",
                        "attn",
                        "--max-steps-override",
                        "2",
                        "--artifacts-dir",
                        str(art),
                    ]
                ),
                0,
            )
            d19a = json.loads((art / LOCKED_ARTIFACT_FILENAMES["track19a_diag"]).read_text(encoding="utf-8"))
            self.assertIn(d19a["production_decision"], ("GO_TO_PROD", "NOT_RUN_EARLY_GATE"))

            self.assertEqual(
                s19_main(
                    [
                        "--mode",
                        "track19b_diag",
                        "--device",
                        "cpu",
                        "--dtype",
                        "float32",
                        "--mock",
                        "--proj-variant",
                        "svd",
                        "--max-steps-override",
                        "2",
                        "--artifacts-dir",
                        str(art),
                    ]
                ),
                0,
            )
            d19b = json.loads((art / LOCKED_ARTIFACT_FILENAMES["track19b_diag"]).read_text(encoding="utf-8"))
            self.assertIn(d19b["production_decision"], ("GO_TO_PROD", "NOT_RUN_EARLY_GATE"))
            self.assertGreater(d19b["measured_embed_c"], 0.0)

            # 4. track19a_prod & track19b_prod (--mock, tiny splits & 2 steps, patching eng_8=2 for fast CI smoke)
            with patch(
                "research.stage19_routec_bcont.stage19_runner.build_s19_selective_eng_panel",
                side_effect=lambda n=8: build_s19_selective_eng_panel(2),
            ):
                self.assertEqual(
                    s19_main(
                        [
                            "--mode",
                            "track19a_prod",
                            "--device",
                            "cpu",
                            "--dtype",
                            "float32",
                            "--mock",
                            "--arch-variant",
                            "attn",
                            "--n-fit",
                            "2",
                            "--n-calib",
                            "2",
                            "--n-blind",
                            "2",
                            "--max-steps-override",
                            "2",
                            "--artifacts-dir",
                            str(art),
                        ]
                    ),
                    0,
                )
                self.assertEqual(
                    s19_main(
                        [
                            "--mode",
                            "track19b_prod",
                            "--device",
                            "cpu",
                            "--dtype",
                            "float32",
                            "--mock",
                            "--proj-variant",
                            "svd",
                            "--n-fit",
                            "2",
                            "--n-calib",
                            "2",
                            "--n-blind",
                            "2",
                            "--max-steps-override",
                            "2",
                            "--artifacts-dir",
                            str(art),
                        ]
                    ),
                    0,
                )

            # 5. final_report (both populated + graceful NOT_RUN check)
            self.assertEqual(
                s19_main(["--mode", "final_report", "--artifacts-dir", str(art)]),
                0,
            )
            rep = json.loads((art / LOCKED_ARTIFACT_FILENAMES["final_report"]).read_text(encoding="utf-8"))
            self.assertEqual(rep["sources"]["track19a_status"], "EVALUATED")
            self.assertEqual(rep["sources"]["track19b_status"], "EVALUATED")
            self.assertEqual(rep["stats_30slot"]["total_bonferroni_slots"], 30)

            notrun_out = art / "notrun_report.json"
            self.assertEqual(
                s19_main(
                    [
                        "--mode",
                        "final_report",
                        "--track19a-json",
                        str(art / "missing_a.json"),
                        "--track19b-json",
                        str(art / "missing_b.json"),
                        "--out",
                        str(notrun_out),
                    ]
                ),
                0,
            )
            rep_nr = json.loads(notrun_out.read_text(encoding="utf-8"))
            self.assertEqual(rep_nr["sources"]["track19a_status"], "NOT_RUN")
            self.assertEqual(rep_nr["sources"]["track19b_status"], "NOT_RUN")
            self.assertEqual(rep_nr["stats_30slot"]["total_bonferroni_slots"], 30)


if __name__ == "__main__":
    unittest.main()
