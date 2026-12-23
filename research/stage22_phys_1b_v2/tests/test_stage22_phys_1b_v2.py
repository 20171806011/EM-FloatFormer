"""Comprehensive CPU unittest suite for Stage 22B v2 (`research/stage22_phys_1b_v2`).

Uses `torch.set_num_threads(1)` so all tests execute rapidly on CPU.
Covers:
1. Ruling H1 4-part SNR-normalized GLRT MF admission gate (`0/5/10/20 dB` accept,
   low-contrast warning, Witness H / Witness C / `1.15*pi` reject).
2. `Q4` deprecation guard and `T_B0_PHYS_CAL` 0 dB localization recovery.
3. Frozen `EM2 alpha = 0.65` with raw-`G0` vs post-`EM2 G2` holonomy defect readout
   (`1.4142 -> 0.3513` contraction honesty).
4. Co-primary frontends, Row 0 `RuleHost` (`100%` on `T_ORACLE`), prompt-blind isolation,
   and decoupled `canonical_table_sha256` vs `rendered_prompt_sha256`.
5. `1B-T-HOL` 4-subpanel double dissociation (A/B/C/D numerical invariants).
6. Shared `base_split = "s22_1bt_pub128_v1"` pairing (`swapped root_id -> AssertionError`),
   `n_four_distinct_q == 1`, `C3` triangle-cut audit, `POWER_OOD_PERTURB`.
7. Statistical engine (exact 1s McNemar, Clopper-Pearson `0/64, 0/128, 0/256`, Holm `K=2`,
   10,000-resample paired root-clustered bootstrap).
8. Keyed 128-bit SplitMix/SipHash digest (non-XOR check), `repeat_interleave.contiguous()`
   batched decode parity, `ctrl_hit > 0 -> FAIL_CONTROLS`, and `--mock` E2E evaluator with
   `--resume --jsonl-stream`.
9. Package hygiene (pure LF, UTF-8 no BOM, zero host paths/usernames/emails).
"""
from __future__ import annotations

import os

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

import json
import math
from pathlib import Path
import re
import tempfile
import unittest
from unittest import mock

import numpy as np
import torch

torch.set_num_threads(1)

from research.stage20_pairformer_cpu.data_s20c import (
    BURST_LEN,
    centered_tau,
    derive_rng,
    sample_unit_qpsk_pilot,
)
from research.stage20_pairformer_cpu.run_stage20c import assert_all_finite
from research.stage20_rcg_rnd.data_s20 import QuantizedOperatorState, render_s20_struct_table
from research.stage20_rcg_rnd.lora_cache_s20 import (
    build_mock_host_bundle,
    fork_and_generate_s20_strict,
    render_s20_chat_segments,
    verify_parent_intact,
)

from research.stage22_phys_1b_v2 import (
    ALL_FRONTENDS_V2,
    COPRIMARY_FRONTENDS_V2,
    EM2_ALPHA_FROZEN_V2,
    STAGE22_1B_V2_BASE_SPLIT,
    STAGE22_1B_V2_BLIND64_RESERVED_SPLIT,
    STAGE22_1B_V2_DOMAIN_PREFIX,
    STAGE22_1B_V2_Q4_CALIB_SPLIT,
    STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
    verify_disjoint_physical_root_splits as verify_disjoint_from_pkg,
    verify_runtime_bundle_tokenizer_binding as verify_tok_binding_from_pkg,
)
from research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2 import (
    STAGE22_1B_V2_BLIND64_RESERVED_SPLIT as EVAL_BLIND64_RESERVED_SPLIT,
    STAGE22_1B_V2_Q4_CALIB_SPLIT as EVAL_Q4_CALIB_SPLIT,
    STAGE22_1B_V2_Q5_CONFIRM_SPLIT as EVAL_Q5_CONFIRM_SPLIT,
    _prefill_sealed_v2,
    _run_single_sealed_host_eval,
    _serial_no_cache_generate_s20_strict,
    assert_paired_roots_match,
    batched_fork_and_generate_s20_strict,
    build_independent_control_event_summary,
    clopper_pearson_upper_1s,
    clopper_pearson_zero_upper_1s,
    evaluate_1bt_hol_on_frozen_host_v2,
    evaluate_control_summary_verdict,
    exact_mcnemar_1s_greater,
    holm_bonferroni_stepdown,
    keyed_128bit_cache_digest,
    paired_root_clustered_bootstrap,
    run_frozen_host_paired_eval_v2,
    verify_disjoint_physical_root_splits as verify_disjoint_from_eval,
    verify_runtime_bundle_tokenizer_binding,
)
from research.stage22_phys_1b_v2.frontend_1bt_v2 import (
    DeprecatedDerotatorError,
    NonDeployableOracleError,
    OracleDiagnosticMetadata,
    PermittedPhysicalMetadataV2,
    PromptBlindIsolationError,
    PromptBlindPhysicalFrontend1BTV2,
    assert_prompt_blind_invariance_v2,
    audit_holonomy_defect_raw_vs_em2,
    compare_semantic_states,
    evaluate_pair_glrt_admission,
    expected_single_tone_r2,
    extract_all_frontends_shared_pass_v2,
    extract_discrete_physical_state,
    project_and_shrink_cfo_coboundary,
    radial_clamp_unit_disk,
    run_derotator_v2,
    seal_hermitian_gram_pair_v2,
    solve_sealed_table_rule_host,
    theoretical_em2_contraction_factor,
)
from research.stage22_phys_1b_v2.panels_1bt_hol import (
    ALL_PANELS_1BT_V2,
    _derive_root_phases_z4,
    apply_c3_triangle_cut_mask,
    apply_power_ood_perturb,
    build_1bt_hol_suite,
    build_shared_panels_for_cell_v2,
    verify_disjoint_physical_root_splits,
)

PKG_ROOT = Path(__file__).resolve().parents[1]


class TestGLRTGateQ4AndHolonomyDefect(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_h1_glrt_accepts_valid_0_and_5_db_bursts(self) -> None:
        fe = PromptBlindPhysicalFrontend1BTV2()
        for snr_db, exp_r2 in ((0.0, 0.25), (5.0, 0.577)):
            roots = build_shared_panels_for_cell_v2(
                4.0, snr_db, n_roots=8, panels=("B2_NONDEG64",), verify_oracle=True
            )["B2_NONDEG64"]
            for r in roots:
                st = fe.extract_and_seal(
                    r.pages_i16["CLEAN"],
                    PermittedPhysicalMetadataV2(
                        frontend_name="T_EM2",
                        mode="full",
                        pilot_template=r.pilot_template,
                    ),
                )
                glrt = st.diagnostics["glrt_admission"]
                self.assertEqual(glrt["edges_checked"], 6)
                self.assertEqual(glrt["cfo_rejected_edges"], 0)
                self.assertEqual(glrt["edges_admitted"], 6)
                # Expected analytical R^2 is 0.250 @ 0 dB and 0.577 @ 5 dB (why raw R^2>=0.70 fails!)
                self.assertAlmostEqual(expected_single_tone_r2(10.0 ** (-snr_db / 10.0)), exp_r2, delta=0.005)
                self.assertLess(glrt["min_raw_r2_diag"], 0.70)
                self.assertLessEqual(glrt["max_glrt_sec_peak"], glrt["glrt_threshold"])

    def test_h1_glrt_contrast_warning_and_reject(self) -> None:
        tau = centered_tau(BURST_LEN)
        rng = derive_rng("unit_glrt_b", "SYNTH", 0, "p", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        pilot = sample_unit_qpsk_pilot(rng, BURST_LEN)
        c_seq = np.exp(1j * 0.01 * tau)
        # 0.12 -> admitted WITH low_contrast_lt_0p15 warning
        d_warn = evaluate_pair_glrt_admission(
            c_seq,
            nu_hat=0.01,
            mf_b=0.12,
            q_branch=1,
            sigma2_hat=0.01,
            pilot_template=pilot,
        )
        self.assertTrue(d_warn.admitted)
        self.assertTrue(d_warn.low_contrast_lt_0p15)
        # 0.08 -> fail-closed rejected
        d_rej = evaluate_pair_glrt_admission(
            c_seq,
            nu_hat=0.01,
            mf_b=0.08,
            q_branch=1,
            sigma2_hat=0.01,
            pilot_template=pilot,
        )
        self.assertFalse(d_rej.admitted)
        self.assertIn("MF_CONTRAST_LT_0P10", d_rej.reject_reasons)

    def test_q4_deprecated_to_diagnostic_only(self) -> None:
        pooled = torch.ones((1, 4, BURST_LEN), dtype=torch.complex128)
        sv = np.ones((1, 4), dtype=bool)
        with self.assertRaises(DeprecatedDerotatorError):
            run_derotator_v2("Q4", pooled, sv)
        res = run_derotator_v2("Q4", pooled, sv, allow_deprecated_q4_diagnostic=True)
        self.assertEqual(res.name, "Q4")

    def test_raw_g0_defect_vs_post_em2_g2_contraction(self) -> None:
        # Reject retuning frozen EM2 alpha != 0.65
        with self.assertRaises(ValueError):
            PermittedPhysicalMetadataV2(frontend_name="T_EM2", em2_alpha=0.25)
        self.assertEqual(EM2_ALPHA_FROZEN_V2, 0.65)

        # Canonical non_closed_loop_anomaly_01i
        g_def = np.ones((4, 4), dtype=np.complex128) - np.eye(4, dtype=np.complex128)
        g_def[0, 1] = 1j
        g_def[1, 0] = -1j
        g_t = torch.from_numpy(g_def).unsqueeze(0)
        m_all = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
        aud = audit_holonomy_defect_raw_vs_em2(g_t, m_all)
        self.assertAlmostEqual(aud["raw_g0_max_defect"], math.sqrt(2.0), places=6)
        self.assertEqual(aud["raw_g0_status"], "DEFECT")
        self.assertTrue(aud["raw_g0_passes_threshold"])
        self.assertAlmostEqual(aud["post_em2_g2_max_defect"], 0.351293, delta=1e-4)
        self.assertEqual(aud["post_em2_g2_status"], "CLEAN")
        self.assertFalse(aud["post_em2_g2_passes_0p5"])
        self.assertFalse(aud["em2_preserves_non_closed_holonomy_above_0p5"])
        self.assertAlmostEqual(theoretical_em2_contraction_factor(), 0.157528, delta=1e-4)


class TestFrontendsRuleHostAndDecoupledSeal(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_coprimary_frontends_rule_host_100pct_and_decoupled_sha256(self) -> None:
        panels = build_shared_panels_for_cell_v2(
            0.0, 10.0, n_roots=4, panels=ALL_PANELS_1BT_V2, verify_oracle=True
        )
        fe = PromptBlindPhysicalFrontend1BTV2()

        # Verify RuleHost gets 100% on T_ORACLE across ALL 5 panels
        for pname in ALL_PANELS_1BT_V2:
            for r in panels[pname]:
                for ptag, pg_i16 in r.pages_i16.items():
                    st_o = fe.extract_and_seal(
                        pg_i16,
                        PermittedPhysicalMetadataV2(
                            frontend_name="T_ORACLE",
                            mode="full",
                            allow_diagnostic_oracle=True,
                            oracle_diagnostics=OracleDiagnosticMetadata(starts=r.starts, omegas=r.omegas),
                        ),
                    )
                    for q in r.queries_by_page.get(ptag, ()):
                        pred, ok, ms = solve_sealed_table_rule_host(st_o.state, q, r.aliases)
                        self.assertTrue(ok, f"RuleHost failed {pname}/{q.query_id}: pred={pred}")
                        self.assertLess(ms, 50.0)

        # Verify shared-pass matches standalone across all 7 co-primary frontends
        sample = panels["B2_NONDEG64"][0]
        shared = extract_all_frontends_shared_pass_v2(
            sample.pages_i16["CLEAN"],
            oracle_starts=sample.starts,
            oracle_omegas=sample.omegas,
            pilot_template=sample.pilot_template,
            frontends=COPRIMARY_FRONTENDS_V2,  # type: ignore[arg-type]
        )
        self.assertEqual(set(shared.keys()), set(ALL_FRONTENDS_V2))
        for fn in ALL_FRONTENDS_V2:
            solo = fe.extract_and_seal(
                sample.pages_i16["CLEAN"],
                PermittedPhysicalMetadataV2(
                    frontend_name=fn,  # type: ignore[arg-type]
                    mode="full",
                    allow_diagnostic_oracle=(fn == "T_ORACLE"),
                    oracle_diagnostics=(
                        OracleDiagnosticMetadata(starts=sample.starts, omegas=sample.omegas)
                        if fn == "T_ORACLE"
                        else None
                    ),
                    pilot_template=sample.pilot_template,
                ),
            )
            self.assertEqual(shared[fn].canonical_table_sha256, solo.canonical_table_sha256)
            self.assertEqual(shared[fn].rendered_prompt_sha256, solo.rendered_prompt_sha256)

        # Verify T_ORACLE opt-in guard & forbidden-key isolation
        with self.assertRaises(NonDeployableOracleError):
            PermittedPhysicalMetadataV2(frontend_name="T_ORACLE", mode="full")
        with self.assertRaises(PromptBlindIsolationError):
            fe.extract_and_seal(
                sample.pages_i16["CLEAN"],
                {"frontend_name": "T_EM2", "mode": "full", "question": "secret"},
            )

        # Verify decoupled canonical_table_sha256 vs rendered_prompt_sha256
        def _alt_codec(state: QuantizedOperatorState) -> str:
            return "CODEC_V2::" + render_s20_struct_table(state)

        st_def = fe.extract_and_seal(
            sample.pages_i16["CLEAN"],
            PermittedPhysicalMetadataV2(frontend_name="T_EM2", codec_name="legacy_352"),
        )
        st_alt = fe.extract_and_seal(
            sample.pages_i16["CLEAN"],
            PermittedPhysicalMetadataV2(frontend_name="T_EM2", codec_name="alt_test"),
            codec_renderer=_alt_codec,
        )
        self.assertEqual(st_def.canonical_table_sha256, st_alt.canonical_table_sha256)
        self.assertEqual(st_def.state_sha256, st_alt.state_sha256)
        self.assertNotEqual(st_def.rendered_prompt_sha256, st_alt.rendered_prompt_sha256)

        # Prompt-blind invariance check
        pb = assert_prompt_blind_invariance_v2(
            fe,
            sample.pages_i16["CLEAN"],
            PermittedPhysicalMetadataV2(frontend_name="T_EM2", pilot_template=sample.pilot_template),
            query_suffix_1="\n</iq_signal>\nq1\nReply:",
            query_suffix_2="\n</iq_signal>\nq2\nReply:",
        )
        self.assertTrue(pb["passed"])

    def test_t_b0_phys_cal_recovers_0db_localization(self) -> None:
        r0 = build_shared_panels_for_cell_v2(
            0.0, 0.0, n_roots=2, panels=("B2_NONDEG64",), verify_oracle=True
        )["B2_NONDEG64"][0]
        fe = PromptBlindPhysicalFrontend1BTV2()
        b0 = fe.extract_and_seal(r0.pages_i16["CLEAN"], PermittedPhysicalMetadataV2(frontend_name="T_B0_PHYS"))
        b0_cal = fe.extract_and_seal(r0.pages_i16["CLEAN"], PermittedPhysicalMetadataV2(frontend_name="T_B0_PHYS_CAL"))
        self.assertEqual(b0.state.num_detected, 0)
        self.assertEqual(b0_cal.state.num_detected, 4)


class TestPanels1BTHolDoubleDissociation(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_full_1bt_hol_suite_abcd_invariants(self) -> None:
        suite = build_1bt_hol_suite(n_roots_abc=64, n_roots_d=32)
        self.assertTrue(suite["passed"], f"1B-T-HOL failed: {suite}")

        # Subpanel A: sparse fade separates T_EM2 (>=60/64) from T_EDGE (0/64)
        sa = suite["subpanel_a"]
        self.assertEqual(sa["t_edge_z4_correct"], 0)
        self.assertGreaterEqual(sa["t_em2_z4_correct"], 60)

        # Subpanel B: non-closed loop anomaly -> T_SINGER < 1e-12, raw-G0 64/64
        sb = suite["subpanel_b"]
        for k, row in sb["per_angle"].items():
            self.assertEqual(row["raw_g0_detected_count"], 64, k)
            self.assertEqual(row["singer_detected_count"], 0, k)
            self.assertLess(row["singer_max_defect"], 1e-12, k)
        pi2_key = min(sb["per_angle"].keys(), key=lambda k: abs(sb["per_angle"][k]["defect_angle_rad"] - 0.5 * math.pi))
        self.assertAlmostEqual(sb["per_angle"][pi2_key]["post_em2_g2_mean_max_defect"], 0.351293, delta=1e-4)
        self.assertEqual(sb["per_angle"][pi2_key]["post_em2_g2_detected_count"], 0)

        # Subpanel C: un-sliced q127 3blk-QPSK CURVED(+)/(-) + mean-iso-radial aux FLAT(0)
        sc = suite["subpanel_c"]
        self.assertTrue(sc["curved_pos_vs_neg_per_triangle_iso_radial"])
        self.assertFalse(sc["flat_0_k_4_5_29_is_per_triangle_iso_radial"])
        self.assertTrue(sc["flat_0_k_4_5_29_is_mean_iso_radial_aux"])
        self.assertLess(sc["exact_curved_pos_neg_max_tri_radial_diff"], 1e-12)
        self.assertLess(sc["exact_mean_r_mag_diff"], 1e-12)
        self.assertGreaterEqual(sc["q127_mc_abs_delta_phi_rad"], 1.70)
        self.assertAlmostEqual(sc["z4_snapped_pos_phi_rad"], 0.0, places=12)
        self.assertAlmostEqual(sc["dd_unit_neg_ctrl_max_abs_phi_rad"], 0.0, places=12)

        # Subpanel D: 0/32 silent pi-inversions / false admissions
        sd = suite["subpanel_d"]
        self.assertEqual(sd["nyquist_1p15pi"]["ungated_pi_inversions"], 32)
        self.assertEqual(sd["nyquist_1p15pi"]["rejected_by_glrt_gate"], 32)
        self.assertEqual(sd["nyquist_1p15pi"]["silent_pi_inversions"], 0)
        self.assertEqual(sd["witness_h_period128"]["rejected_with_template"], 32)
        self.assertEqual(sd["witness_h_period128"]["rejected_without_template_alias_peak"], 32)
        self.assertEqual(sd["witness_h_period128"]["silent_admitted"], 0)
        self.assertEqual(sd["witness_c_interferer_20dB"]["rejected_by_glrt_sec_peak"], 32)
        self.assertEqual(sd["witness_c_interferer_20dB"]["silent_admitted"], 0)


class TestEvaluatorV2StatsAndFailClosedGates(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_swapped_root_id_raises_assertion_error(self) -> None:
        clean = build_shared_panels_for_cell_v2(
            0.0, 10.0, n_roots=4, panels=("B2_NONDEG64",), verify_oracle=True
        )["B2_NONDEG64"]
        deg = build_shared_panels_for_cell_v2(
            4.0, 5.0, n_roots=4, panels=("B2_NONDEG64",), verify_oracle=True
        )["B2_NONDEG64"]
        assert_paired_roots_match(clean, deg)
        swapped = [deg[1], deg[0], deg[2], deg[3]]
        with self.assertRaises(AssertionError):
            assert_paired_roots_match(clean, swapped)

    def test_ctrl_hit_gt_zero_fails_controls(self) -> None:
        bad_ctrl = {
            "B2_NONDEG64": {
                "all_controls_passed": True,
                "controls": {
                    "power_68": {
                        "T_EM2": {"strict_pass": 1, "passed": True}
                    }
                },
            }
        }
        self.assertFalse(evaluate_control_summary_verdict(bad_ctrl))

    def test_stats_cp_holm_mcnemar_and_bootstrap_10k(self) -> None:
        self.assertAlmostEqual(clopper_pearson_zero_upper_1s(64), 0.04572, delta=1e-4)
        self.assertAlmostEqual(clopper_pearson_zero_upper_1s(128), 0.02313, delta=1e-4)
        self.assertAlmostEqual(clopper_pearson_zero_upper_1s(256), 0.01164, delta=1e-4)

        b = [False] * 64
        p = [True] * 6 + [False] * 58
        mc = exact_mcnemar_1s_greater(b, p)
        self.assertAlmostEqual(mc["exact_p_1s_proposed_gt_baseline"], 1.0 / 64.0, places=12)

        holm = holm_bonferroni_stepdown([0.01, 0.04], fwer_alpha=0.05)
        self.assertTrue(holm[0]["holm_rejected"])
        self.assertTrue(holm[1]["holm_rejected"])
        holm_fail = holm_bonferroni_stepdown([0.03, 0.04], fwer_alpha=0.05)
        self.assertFalse(holm_fail[0]["holm_rejected"])
        self.assertFalse(holm_fail[1]["holm_rejected"])

        boot = paired_root_clustered_bootstrap([False] * 64, [True] * 32 + [False] * 32, n_resamples=10_000)
        self.assertEqual(boot["n_resamples"], 10_000)
        self.assertAlmostEqual(boot["delta_obs"], 0.5, places=12)
        self.assertGreater(boot["lb_1s_95"], 0.35)

    def test_keyed_128b_digest_non_xor_and_batched_decode_parity(self) -> None:
        t_a = [((torch.zeros((1, 4, 8), dtype=torch.float32), torch.zeros((1, 4, 8), dtype=torch.float32)))]
        t_b = [((torch.zeros((1, 4, 8), dtype=torch.float32), torch.zeros((1, 4, 8), dtype=torch.float32)))]
        # Flip the exact same value in two places (plain XOR would cancel to 0!)
        t_b[0][0][0, 0, 0] = 1.0
        t_b[0][0][0, 0, 1] = 1.0
        d_a = keyed_128bit_cache_digest(t_a, token_cursor=16, gate_latched=False)
        d_b = keyed_128bit_cache_digest(t_b, token_cursor=16, gate_latched=False)
        self.assertEqual(len(d_a), 32)
        self.assertNotEqual(d_a, d_b)

        # Batched repeat_interleave.contiguous() matches serial fork_and_generate_s20_strict
        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        roots = build_shared_panels_for_cell_v2(
            0.0, 10.0, n_roots=1, panels=("B2_COMP",), verify_oracle=True
        )["B2_COMP"]
        r0 = roots[0]
        fe = PromptBlindPhysicalFrontend1BTV2()
        st = fe.extract_and_seal(r0.pages_i16["CLEAN"], PermittedPhysicalMetadataV2(frontend_name="T_EM2"))
        parent = _prefill_sealed_v2(bundle, st, gate_mode="frozen")
        qs = r0.queries_by_page["CLEAN"]
        s_ids_l = [
            render_s20_chat_segments(bundle.tokenizer, user_suffix=q.user_suffix, signal_text=None)[2]
            for q in qs
        ]
        if len({len(s) for s in s_ids_l}) == 1:
            batch_res = batched_fork_and_generate_s20_strict(
                bundle.model,
                bundle.tokenizer,
                parent,
                queries=qs,
                suffix_ids_list=s_ids_l,
                device=bundle.device,
                dtype=bundle.dtype,
                verify_parent_immutable=True,
            )
            serial_res = [
                fork_and_generate_s20_strict(
                    bundle.model,
                    bundle.tokenizer,
                    parent,
                    query=q,
                    suffix_ids=s_ids,
                    device=bundle.device,
                    dtype=bundle.dtype,
                    verify_parent_immutable=True,
                )
                for q, s_ids in zip(qs, s_ids_l)
            ]
            for br, sr in zip(batch_res, serial_res):
                self.assertEqual(br["raw_gen_ids"], sr["raw_gen_ids"])
                self.assertTrue(br["parent_cache_intact"])
        self.assertTrue(verify_parent_intact(parent))

    def test_power_ood_perturb_and_c3_cut(self) -> None:
        r0 = build_shared_panels_for_cell_v2(
            0.0, 10.0, n_roots=2, panels=("B2_NONDEG64",), verify_oracle=True
        )["B2_NONDEG64"][0]
        fe = PromptBlindPhysicalFrontend1BTV2()
        st = fe.extract_and_seal(r0.pages_i16["CLEAN"], PermittedPhysicalMetadataV2(frontend_name="T_EM2"))
        pert = apply_power_ood_perturb(st.state, seed_tag="unit_test")
        for v, _sb, p0, p1 in pert.slot_rows:
            if v == 1:
                self.assertTrue(50 <= p0 <= 9999)
                self.assertTrue(50 <= p1 <= 9999)
        for _v, r0q, m0q, r1q, m1q in pert.pair_rows:
            self.assertEqual((r0q, m0q, r1q, m1q), (0, 0, 0, 0))
        c3 = apply_c3_triangle_cut_mask(st.state, keep_triangle=(0, 1, 2))
        self.assertEqual(sum(1 for row in c3.pair_rows if row[0] == 1), 3)
        _, ok, _ = solve_sealed_table_rule_host(c3, r0.queries_by_page["CLEAN"][0], r0.aliases)
        self.assertFalse(ok)

    def test_mock_e2e_evaluator_with_resume_jsonl(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            stream_p = Path(td) / "per_root_predictions.jsonl"
            res1 = run_frozen_host_paired_eval_v2(
                mock=True,
                device="cpu",
                dtype_str="float32",
                n_roots=2,
                ctrl_n=2,
                panels=("B2_COMP", "B2_NONDEG64"),
                frontends=("T_EM2", "T_EDGE", "T_B0_PHYS", "T_B0_PHYS_CAL"),
                base_split=STAGE22_1B_V2_BASE_SPLIT,
                clean_g=0.0,
                clean_snr=10.0,
                degraded_g=4.0,
                degraded_snr=5.0,
                include_controls=True,
                verify_parent_immutable=True,
                use_batched_decode=True,
                jsonl_stream=stream_p,
                resume=False,
            )
            assert_all_finite(res1, "mock_e2e_res1")
            self.assertEqual(res1["verdict"], "PASS_MOCK_DIAGNOSTIC")
            self.assertTrue(res1["passed"])
            self.assertTrue(res1["controls_passed"])
            self.assertTrue(res1["integrity_passed"])
            self.assertTrue(res1["host"]["frozen_weights_immutable"])
            self.assertTrue(res1["c3_triangle_cut_audit"]["passed"])
            self.assertIn("power_ood_perturb", res1["clean"]["controls"]["B2_NONDEG64"]["controls"])
            self.assertIn("text_struct", res1["clean"]["controls"]["B2_NONDEG64"]["controls"])
            indep = res1["independent_control_event_summary"]
            for fam in ("POWER_68", "NULL_68", "TEXT_STRUCT", "POWER_OOD_PERTURB"):
                self.assertIn(fam, indep["by_family"])
                f_row = indep["by_family"][fam]
                self.assertEqual(f_row["n_independent_roots"], 4)
                self.assertEqual(f_row["k_any_false_admission_or_leak_events"], 0)
                self.assertAlmostEqual(
                    f_row["clopper_pearson_1s95_upper"],
                    clopper_pearson_upper_1s(0, 4, 0.05),
                    places=12,
                )
            u_row = indep["overall_unique_root_union"]
            self.assertEqual(u_row["n_independent_roots"], 4)
            self.assertEqual(u_row["k_any_false_admission_or_leak_events"], 0)
            self.assertAlmostEqual(
                u_row["clopper_pearson_1s95_upper"],
                clopper_pearson_upper_1s(0, 4, 0.05),
                places=12,
            )
            self.assertIn(
                "pr_semantic_state_differ_root",
                res1["degraded"]["panels"]["B2_NONDEG64"]["paired"]["EM2_vs_B0_PHYS"],
            )
            self.assertTrue(stream_p.is_file())

            # Resume from populated JSONL stream
            res2 = run_frozen_host_paired_eval_v2(
                mock=True,
                device="cpu",
                dtype_str="float32",
                n_roots=2,
                ctrl_n=2,
                panels=("B2_COMP", "B2_NONDEG64"),
                frontends=("T_EM2", "T_EDGE", "T_B0_PHYS", "T_B0_PHYS_CAL"),
                base_split=STAGE22_1B_V2_BASE_SPLIT,
                clean_g=0.0,
                clean_snr=10.0,
                degraded_g=4.0,
                degraded_snr=5.0,
                include_controls=True,
                verify_parent_immutable=True,
                use_batched_decode=True,
                jsonl_stream=stream_p,
                resume=True,
            )
            assert_all_finite(res2, "mock_e2e_res2")
            self.assertEqual(res2["verdict"], "PASS_MOCK_DIAGNOSTIC")
            self.assertEqual(
                res1["degraded"]["panels"]["B2_NONDEG64"]["frontends"]["T_EM2"]["root_strict_acc"],
                res2["degraded"]["panels"]["B2_NONDEG64"]["frontends"]["T_EM2"]["root_strict_acc"],
            )


    def test_clopper_pearson_upper_1s_exact_nonzero_events(self) -> None:
        for n in (64, 128, 256):
            self.assertAlmostEqual(
                clopper_pearson_upper_1s(0, n, 0.05),
                1.0 - (0.05 ** (1.0 / float(n))),
                places=14,
            )
        cp_1_128 = clopper_pearson_upper_1s(1, 128, 0.05)
        cp_0_128 = clopper_pearson_upper_1s(0, 128, 0.05)
        self.assertGreater(cp_1_128, cp_0_128)
        self.assertAlmostEqual(cp_1_128, 0.036518, delta=1e-4)
        self.assertAlmostEqual(clopper_pearson_upper_1s(2, 128, 0.05), 0.048436, delta=1e-4)
        self.assertEqual(clopper_pearson_upper_1s(128, 128, 0.05), 1.0)
        self.assertEqual(clopper_pearson_upper_1s(0, 0, 0.05), 1.0)
        with self.assertRaises(ValueError):
            clopper_pearson_upper_1s(-1, 128, 0.05)

    def test_independent_control_event_summary_no_double_count_and_partial_hit(self) -> None:
        # Simulate sibling B2_JUMP & B2_COMP sharing physical root r000000, across clean & degraded
        # and 2 arms (T_EM2, T_EDGE), where ONLY T_EDGE on clean power_68 had a partial-query hit
        # (any_query_hit=True, strict_whole_root=False).
        r0_j = "B2|s22_1bt_pub128_v1|r000000|B2_JUMP"
        r0_c = "B2|s22_1bt_pub128_v1|r000000|B2_COMP"
        r1_c = "B2|s22_1bt_pub128_v1|r000001|B2_COMP"
        clean_ctrl = {
            "B2_JUMP": {
                "all_controls_passed": True,
                "controls": {
                    "power_68": {
                        "T_EM2": {
                            "strict_pass": 0,
                            "any_false_admission_or_leak_roots": 0,
                            "passed": True,
                            "root_events": {
                                r0_j: {"any_event": False, "any_query_hit": False, "strict_whole_root": False, "twin_mismatch": False, "cache_mutated": False}
                            },
                        }
                    }
                },
            },
            "B2_COMP": {
                "all_controls_passed": False,
                "controls": {
                    "power_68": {
                        "T_EM2": {
                            "strict_pass": 0,
                            "any_false_admission_or_leak_roots": 0,
                            "passed": True,
                            "root_events": {
                                r0_c: {"any_event": False, "any_query_hit": False, "strict_whole_root": False, "twin_mismatch": False, "cache_mutated": False},
                                r1_c: {"any_event": False, "any_query_hit": False, "strict_whole_root": False, "twin_mismatch": False, "cache_mutated": False},
                            },
                        },
                        "T_EDGE": {
                            "strict_pass": 0,
                            "any_false_admission_or_leak_roots": 1,
                            "passed": False,
                            "root_events": {
                                r0_c: {"any_event": True, "any_query_hit": True, "strict_whole_root": False, "twin_mismatch": False, "cache_mutated": False},
                                r1_c: {"any_event": False, "any_query_hit": False, "strict_whole_root": False, "twin_mismatch": False, "cache_mutated": False},
                            },
                        },
                    },
                    "null_68": {
                        "T_EM2": {
                            "strict_pass": 0,
                            "any_false_admission_or_leak_roots": 0,
                            "passed": True,
                            "root_events": {
                                r0_c: {"any_event": False, "any_query_hit": False, "strict_whole_root": False, "twin_mismatch": False, "cache_mutated": False},
                                r1_c: {"any_event": False, "any_query_hit": False, "strict_whole_root": False, "twin_mismatch": False, "cache_mutated": False},
                            },
                        }
                    },
                },
            },
        }
        deg_ctrl = {
            "B2_COMP": {
                "all_controls_passed": True,
                "controls": {
                    "power_68": {
                        "T_EM2": {
                            "strict_pass": 0,
                            "any_false_admission_or_leak_roots": 0,
                            "passed": True,
                            "root_events": {
                                r0_c: {"any_event": False, "any_query_hit": False, "strict_whole_root": False, "twin_mismatch": False, "cache_mutated": False},
                                r1_c: {"any_event": False, "any_query_hit": False, "strict_whole_root": False, "twin_mismatch": False, "cache_mutated": False},
                            },
                        }
                    }
                },
            }
        }
        self.assertFalse(evaluate_control_summary_verdict(clean_ctrl))
        summary = build_independent_control_event_summary(clean_ctrl, deg_ctrl, alpha_1s=0.05)
        p68 = summary["by_family"]["POWER_68"]
        self.assertEqual(p68["n_independent_roots"], 2)
        self.assertEqual(p68["k_any_false_admission_or_leak_events"], 1)
        self.assertEqual(p68["k_strict_whole_root_diag"], 0)
        self.assertGreater(p68["clopper_pearson_1s95_upper"], clopper_pearson_zero_upper_1s(2, 0.05))
        self.assertAlmostEqual(
            p68["clopper_pearson_1s95_upper"],
            clopper_pearson_upper_1s(1, 2, 0.05),
            places=12,
        )
        union = summary["overall_unique_root_union"]
        self.assertEqual(union["n_independent_roots"], 2)
        self.assertEqual(union["k_any_false_admission_or_leak_events"], 1)
        # Missing families must fail closed to n=0, cp=1.0
        self.assertEqual(summary["by_family"]["TEXT_STRUCT"]["n_independent_roots"], 0)
        self.assertEqual(summary["by_family"]["TEXT_STRUCT"]["clopper_pearson_1s95_upper"], 1.0)

    def test_evaluate_1bt_hol_on_frozen_host_v2_mock_and_alt_codec(self) -> None:
        hol_suite = build_1bt_hol_suite(n_roots_abc=8, n_roots_d=4)
        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)

        def _alt_codec(state: QuantizedOperatorState) -> str:
            return "BASE352_TEST::" + render_s20_struct_table(state)

        res = evaluate_1bt_hol_on_frozen_host_v2(
            bundle,
            hol_suite,
            codec_name="alt_test",
            codec_renderer=_alt_codec,
            gate_mode="frozen",
            max_roots_per_subpanel=4,
        )
        assert_all_finite(res, "hol_frozen_host_eval")
        self.assertTrue(res["host_evaluated"])
        self.assertEqual(res["codec_name"], "alt_test")
        self.assertTrue(res["frozen_weights_immutable"])
        self.assertTrue(res["all_seals_verified"])
        self.assertTrue(res["all_parent_caches_intact"])
        self.assertTrue(res["integrity_passed"])
        self.assertTrue(res["nyquist_rejection_passed"])
        self.assertTrue(res["passed"])

        scopes = res["subpanel_scopes"]
        self.assertEqual(scopes["subpanel_a"], "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE")
        self.assertEqual(scopes["subpanel_b"], "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE")
        self.assertEqual(scopes["subpanel_c"], "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE")
        self.assertEqual(scopes["subpanel_d"], "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE")

        self.assertTrue(res["subpanel_a"]["frozen_host_free_run_eval"]["evaluated_on_host"])
        self.assertTrue(res["subpanel_b"]["frozen_host_free_run_eval"]["evaluated_on_host"])
        self.assertFalse(res["subpanel_c"]["frozen_host_free_run_eval"]["evaluated_on_host"])
        self.assertTrue(res["subpanel_d"]["frozen_host_free_run_eval"]["evaluated_on_host"])
        self.assertFalse(res["subpanel_d"]["frozen_host_free_run_eval"]["witness_h_and_witness_c_evaluated_on_host"])

        va = res["root_binary_vectors"]["subpanel_a"]
        for k in ("em2_host_ok", "edge_host_ok", "b0_host_ok", "rule_host_ok", "edge_rule_host_ok", "b0_rule_host_ok"):
            self.assertEqual(len(va[k]), 4)
            self.assertTrue(all(x in (0, 1) for x in va[k]))
        self.assertEqual(sum(va["edge_rule_host_ok"]), 0)
        self.assertEqual(sum(va["b0_rule_host_ok"]), 0)
        self.assertGreaterEqual(sum(va["rule_host_ok"]), 3)

        vb = res["root_binary_vectors"]["subpanel_b"]
        self.assertEqual(len(vb["em2_host_ok"]), 8)
        self.assertEqual(vb["raw_g0_defect_detected"], [1] * 8)
        self.assertEqual(vb["singer_defect_detected"], [0] * 8)

        vd = res["root_binary_vectors"]["subpanel_d_nyquist_1p15pi"]
        self.assertEqual(vd["glrt_rejected_ok"], [1] * 4)
        self.assertEqual(vd["rule_host_false_admission_flag"], [0] * 4)
        self.assertEqual(len(vd["host_false_admission_flag"]), 4)
        self.assertTrue(all(x in (0, 1) for x in vd["host_false_admission_flag"]))


class TestDot60DisjointSplitsAndSerialHOL(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_disjoint_q4_calib_vs_q5_confirm_and_exports(self) -> None:
        self.assertEqual(STAGE22_1B_V2_BASE_SPLIT, "s22_1bt_pub128_v1")
        self.assertEqual(STAGE22_1B_V2_Q4_CALIB_SPLIT, "stage22_1bt_v2_q4_calib64")
        self.assertEqual(STAGE22_1B_V2_Q5_CONFIRM_SPLIT, "stage22_1bt_v2_q5_pubconfirm128")
        self.assertEqual(STAGE22_1B_V2_BLIND64_RESERVED_SPLIT, "stage22_1bt_v2_blind64_sealed")
        self.assertEqual(EVAL_Q4_CALIB_SPLIT, STAGE22_1B_V2_Q4_CALIB_SPLIT)
        self.assertEqual(EVAL_Q5_CONFIRM_SPLIT, STAGE22_1B_V2_Q5_CONFIRM_SPLIT)
        self.assertEqual(EVAL_BLIND64_RESERVED_SPLIT, STAGE22_1B_V2_BLIND64_RESERVED_SPLIT)
        self.assertIs(verify_disjoint_from_pkg, verify_disjoint_physical_root_splits)
        self.assertIs(verify_disjoint_from_eval, verify_disjoint_physical_root_splits)

        audit = verify_disjoint_physical_root_splits(
            STAGE22_1B_V2_Q4_CALIB_SPLIT,
            STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
        )
        self.assertTrue(audit["disjoint_verified"])
        self.assertEqual(audit["split_a"], STAGE22_1B_V2_Q4_CALIB_SPLIT)
        self.assertEqual(audit["split_b"], STAGE22_1B_V2_Q5_CONFIRM_SPLIT)
        self.assertEqual(audit["n_roots_a"], 64)
        self.assertEqual(audit["n_roots_b"], 128)
        self.assertFalse(audit["split_name_overlap"])
        self.assertEqual(audit["root_id_overlap_count"], 0)
        self.assertEqual(audit["latent_seed_overlap_count"], 0)
        self.assertFalse(audit["blind_split_violation"])
        self.assertEqual(audit["overlap_examples"], [])

        # Confirm deterministic reproducibility and exact derived phases_z4 consistency
        q4_r1 = build_shared_panels_for_cell_v2(
            0.0, 10.0, base_split=STAGE22_1B_V2_Q4_CALIB_SPLIT, n_roots=4, panels=("B2_NONDEG64", "B2_COMP")
        )
        q4_r2 = build_shared_panels_for_cell_v2(
            0.0, 10.0, base_split=STAGE22_1B_V2_Q4_CALIB_SPLIT, n_roots=4, panels=("B2_NONDEG64", "B2_COMP")
        )
        q5_r1 = build_shared_panels_for_cell_v2(
            0.0, 10.0, base_split=STAGE22_1B_V2_Q5_CONFIRM_SPLIT, n_roots=4, panels=("B2_NONDEG64", "B2_COMP")
        )
        for idx in range(4):
            self.assertEqual(q4_r1["B2_NONDEG64"][idx].root_id, q4_r2["B2_NONDEG64"][idx].root_id)
            self.assertEqual(q4_r1["B2_NONDEG64"][idx].starts, q4_r2["B2_NONDEG64"][idx].starts)
            self.assertNotEqual(q4_r1["B2_NONDEG64"][idx].root_id, q5_r1["B2_NONDEG64"][idx].root_id)
            self.assertFalse(
                np.array_equal(q4_r1["B2_NONDEG64"][idx].pilot_template, q5_r1["B2_NONDEG64"][idx].pilot_template)
            )
            for pname in ("B2_NONDEG64", "B2_COMP"):
                root = q4_r1[pname][idx]
                ph = _derive_root_phases_z4(root.base_split, root.panel, idx)
                for q in root.queries_by_page["CLEAN"]:
                    e1 = tuple(int(x) for x in q.expr_spec["e1"])
                    e2 = tuple(int(x) for x in q.expr_spec["e2"])
                    a = (ph[e1[1]] - ph[e1[0]]) % 4
                    b = (ph[e2[1]] - ph[e2[0]]) % 4
                    self.assertEqual((a, b), (int(q.truth_fields["a"]), int(q.truth_fields["b"])))

    def test_disjoint_rejects_same_split_alias_and_latent_collision(self) -> None:
        same = verify_disjoint_physical_root_splits(
            STAGE22_1B_V2_BASE_SPLIT,
            STAGE22_1B_V2_BASE_SPLIT,
            n_roots_a=4,
            n_roots_b=4,
            panels_a=("B2_NONDEG64",),
            panels_b=("B2_NONDEG64", "B2_COMP"),
        )
        self.assertFalse(same["disjoint_verified"])
        self.assertTrue(same["split_name_overlap"])
        self.assertFalse(same["blind_split_violation"])
        self.assertEqual(same["root_id_overlap_count"], 4)
        self.assertGreater(same["latent_seed_overlap_count"], 0)

        alias = verify_disjoint_physical_root_splits(
            STAGE22_1B_V2_BASE_SPLIT,
            f"  {STAGE22_1B_V2_BASE_SPLIT.upper()}  ",
            n_roots_a=2,
            n_roots_b=2,
            panels_a=("B2_NONDEG64",),
            panels_b=("B2_NONDEG64",),
        )
        self.assertFalse(alias["disjoint_verified"])
        self.assertTrue(alias["split_name_overlap"])

        # Two distinct split names yielding identical latent (starts, phases_z4, pilot_sha256) must fail
        real_roots = build_shared_panels_for_cell_v2(
            0.0, 10.0, base_split="synth_a", n_roots=2, panels=("B2_NONDEG64",), verify_oracle=False
        )
        with (
            mock.patch(
                "research.stage22_phys_1b_v2.panels_1bt_hol.build_shared_panels_for_cell_v2",
                side_effect=[real_roots, real_roots],
            ),
            mock.patch(
                "research.stage22_phys_1b_v2.panels_1bt_hol._derive_root_phases_z4",
                return_value=(0, 1, 2, 3),
            ),
        ):
            coll = verify_disjoint_physical_root_splits(
                "alias_name_alpha",
                "alias_name_beta",
                n_roots_a=2,
                n_roots_b=2,
                panels_a=("B2_NONDEG64",),
                panels_b=("B2_NONDEG64",),
            )
        self.assertFalse(coll["disjoint_verified"])
        self.assertFalse(coll["split_name_overlap"])
        self.assertGreater(coll["latent_seed_overlap_count"], 0)

    def test_disjoint_rejects_blind_splits_without_generating(self) -> None:
        blind_cases = (
            STAGE22_1B_V2_BLIND64_RESERVED_SPLIT,
            "blind64",
            "CUSTOM_BLIND64_PROBE",
            "blind128_v2",
            "stage22_BLIND128_holdout",
        )
        with mock.patch(
            "research.stage22_phys_1b_v2.panels_1bt_hol.build_shared_panels_for_cell_v2",
            wraps=build_shared_panels_for_cell_v2,
        ) as spy_gen:
            for b_name in blind_cases:
                res = verify_disjoint_physical_root_splits(STAGE22_1B_V2_Q4_CALIB_SPLIT, b_name)
                self.assertTrue(res["blind_split_violation"], b_name)
                self.assertFalse(res["disjoint_verified"], b_name)
                res_rev = verify_disjoint_physical_root_splits(b_name, STAGE22_1B_V2_Q5_CONFIRM_SPLIT)
                self.assertTrue(res_rev["blind_split_violation"], b_name)
                self.assertFalse(res_rev["disjoint_verified"], b_name)
            self.assertEqual(spy_gen.call_count, 0)

    def test_hol_serial_no_cache_spies_coverage_and_fixture_tags(self) -> None:
        hol_suite = build_1bt_hol_suite(n_roots_abc=4, n_roots_d=2)
        orig_c_keys = set(hol_suite["subpanel_c"].keys())
        orig_wh_keys = set(hol_suite["subpanel_d"]["witness_h_period128"].keys())
        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)

        fwd_calls = 0
        orig_forward = bundle.model.forward

        def _spy_forward(*args, **kwargs):
            nonlocal fwd_calls
            fwd_calls += 1
            self.assertIs(kwargs.get("use_cache"), False)
            self.assertNotIn("past_key_values", kwargs)
            self.assertNotIn("cache", kwargs)
            if kwargs.get("inputs_embeds") is not None:
                self.assertEqual(int(kwargs["inputs_embeds"].shape[0]), 1)
            return orig_forward(*args, **kwargs)

        with (
            mock.patch.object(bundle.model, "forward", side_effect=_spy_forward),
            mock.patch(
                "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2.batched_fork_and_generate_s20_strict",
                wraps=batched_fork_and_generate_s20_strict,
            ) as spy_batched,
            mock.patch(
                "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2._prefill_sealed_v2",
                wraps=_prefill_sealed_v2,
            ) as spy_prefill,
        ):
            res = evaluate_1bt_hol_on_frozen_host_v2(
                bundle,
                hol_suite,
                codec_name="base352",
                gate_mode="prefix_latched",
                max_roots_per_subpanel=2,
                execution_mode_locked="SERIAL_NO_CACHE",
            )
        self.assertEqual(spy_batched.call_count, 0)
        self.assertEqual(spy_prefill.call_count, 0)
        self.assertGreater(fwd_calls, 0)
        assert_all_finite(res, "hol_serial_no_cache")
        self.assertEqual(res["execution_mode_locked"], "SERIAL_NO_CACHE")
        self.assertEqual(res["execution_mode_executed"], "SERIAL_NO_CACHE")
        self.assertFalse(res["used_cached_batched_path"])
        self.assertTrue(res["used_serial_no_cache_path"])
        self.assertTrue(res["q1_execution_mode_honored"])
        self.assertFalse(res["full_coverage_verified"])
        self.assertFalse(res["full_suite_passed"])
        self.assertEqual(res["status"], "PASS_PARTIAL_DIAGNOSTIC")
        self.assertTrue(res["integrity_passed"])
        self.assertTrue(res["nyquist_rejection_passed"])
        self.assertEqual(len(res["common_physical_root_ids"]["subpanel_a"]), 2)
        self.assertEqual(res["expected_n_roots"]["subpanel_a"], 4)
        self.assertEqual(res["evaluated_n_roots"]["subpanel_a"], 2)
        self.assertEqual(len(res["root_binary_vectors"]["subpanel_a"]["em2_host_ok"]), 2)
        self.assertEqual(len(res["root_binary_vectors"]["subpanel_b"]["em2_host_ok"]), 4)
        self.assertEqual(len(res["root_binary_vectors"]["subpanel_d_nyquist_1p15pi"]["glrt_rejected_ok"]), 2)

        # Fixture vs host evidence separation + zero mutation of input hol_suite
        sc_fix = res["subpanel_c"]["frontend_synthetic_fixture_audit"]
        self.assertIs(sc_fix["is_host_evidence"], False)
        self.assertEqual(sc_fix["evidence_scope"], "FRONTEND_SYNTHETIC_FIXTURE_ONLY")
        sd_fix = res["subpanel_d"]["frontend_synthetic_fixture_audit"]
        self.assertIs(sd_fix["is_host_evidence"], False)
        self.assertEqual(sd_fix["evidence_scope"], "FRONTEND_SYNTHETIC_FIXTURE_ONLY")
        for wk in ("witness_h_period128", "witness_c_interferer_20dB"):
            self.assertIs(sd_fix[wk]["is_host_evidence"], False)
            self.assertEqual(sd_fix[wk]["evidence_scope"], "FRONTEND_SYNTHETIC_FIXTURE_ONLY")
        self.assertEqual(set(hol_suite["subpanel_c"].keys()), orig_c_keys)
        self.assertEqual(set(hol_suite["subpanel_d"]["witness_h_period128"].keys()), orig_wh_keys)

        # Full coverage (max_roots_per_subpanel=None) -> full_coverage_verified & full_suite_passed True
        small_suite = build_1bt_hol_suite(n_roots_abc=2, n_roots_d=2)
        full_res = evaluate_1bt_hol_on_frozen_host_v2(
            bundle,
            small_suite,
            gate_mode="frozen",
            max_roots_per_subpanel=None,
            execution_mode_locked="SERIAL_NO_CACHE",
        )
        self.assertTrue(full_res["full_coverage_verified"])
        self.assertTrue(full_res["full_suite_passed"])
        self.assertEqual(full_res["status"], "PASS")
        self.assertEqual(full_res["evaluated_n_roots"], full_res["expected_n_roots"])
        for sub_k in ("subpanel_a", "subpanel_b", "subpanel_d"):
            self.assertTrue(full_res[sub_k]["frozen_host_free_run_eval"]["full_coverage_verified"])
            self.assertFalse(full_res[sub_k]["frozen_host_free_run_eval"]["used_cached_batched_path"])

        # Setting max_roots_per_subpanel even above suite size MUST keep full_suite_passed strictly False
        capped_high = evaluate_1bt_hol_on_frozen_host_v2(
            bundle,
            small_suite,
            gate_mode="frozen",
            max_roots_per_subpanel=10,
            execution_mode_locked="SERIAL_NO_CACHE",
        )
        self.assertFalse(capped_high["full_coverage_verified"])
        self.assertFalse(capped_high["full_suite_passed"])
        self.assertEqual(capped_high["status"], "PASS_PARTIAL_DIAGNOSTIC")

    def test_hol_batched_cached_vs_serial_no_cache_parity(self) -> None:
        from research.stage20_rcg_rnd.lora_cache_s20 import inject_s20_lora

        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        inject_s20_lora(bundle.model, init_seed=22060)
        # Put small non-zero weights into lora_B so prefix_latched diverges meaningfully from frozen
        with torch.no_grad():
            for name, p in bundle.model.named_parameters():
                if name.endswith(".lora_B"):
                    p.fill_(0.05)

        r0 = build_shared_panels_for_cell_v2(
            0.0, 10.0, base_split=STAGE22_1B_V2_Q4_CALIB_SPLIT, n_roots=1, panels=("B2_NONDEG64",), verify_oracle=True
        )["B2_NONDEG64"][0]
        fe = PromptBlindPhysicalFrontend1BTV2()
        st = fe.extract_and_seal(r0.pages_i16["CLEAN"], PermittedPhysicalMetadataV2(frontend_name="T_EM2"))
        q = r0.queries_by_page["CLEAN"][0]

        for gm in ("frozen", "prefix_latched"):
            out_cached = _run_single_sealed_host_eval(
                bundle,
                st,
                q,
                r0.aliases,
                gate_mode=gm,  # type: ignore[arg-type]
                verify_parent_immutable=True,
                execution_mode_locked="BATCHED_CACHED",
            )
            out_serial = _run_single_sealed_host_eval(
                bundle,
                st,
                q,
                r0.aliases,
                gate_mode=gm,  # type: ignore[arg-type]
                verify_parent_immutable=True,
                execution_mode_locked="SERIAL_NO_CACHE",
            )
            self.assertEqual(out_cached, out_serial, f"parity mismatch on gate_mode={gm}")

            # Verify raw token ID and first-choice logit parity directly
            parent = _prefill_sealed_v2(bundle, st, gate_mode=gm)  # type: ignore[arg-type]
            from research.stage22_phys_1b_v2.frontend_1bt_v2 import attach_late_query_v2

            env = attach_late_query_v2(st, q.user_suffix)
            _, _, s_ids = render_s20_chat_segments(
                bundle.tokenizer, user_suffix=env.late_query_suffix, signal_text=None
            )
            c_raw = batched_fork_and_generate_s20_strict(
                bundle.model,
                bundle.tokenizer,
                parent,
                queries=(q,),
                suffix_ids_list=(s_ids,),
                device=bundle.device,
                dtype=bundle.dtype,
                verify_parent_immutable=True,
            )[0]
            s_raw = _serial_no_cache_generate_s20_strict(
                bundle,
                st,
                q,
                gate_mode=gm,  # type: ignore[arg-type]
            )
            self.assertEqual(c_raw["raw_gen_ids"], s_raw["raw_gen_ids"])
            self.assertEqual(c_raw["strict_correct"], s_raw["strict_correct"])
            for sym, val in c_raw["first_choice_logits"].items():
                self.assertAlmostEqual(val, s_raw["first_choice_logits"][sym], delta=1e-4)

        hol_suite = build_1bt_hol_suite(n_roots_abc=2, n_roots_d=2)
        res_c = evaluate_1bt_hol_on_frozen_host_v2(
            bundle, hol_suite, gate_mode="prefix_latched", execution_mode_locked="BATCHED_CACHED"
        )
        res_s = evaluate_1bt_hol_on_frozen_host_v2(
            bundle, hol_suite, gate_mode="prefix_latched", execution_mode_locked="SERIAL_NO_CACHE"
        )
        self.assertTrue(res_c["used_cached_batched_path"])
        self.assertFalse(res_c["used_serial_no_cache_path"])
        self.assertTrue(res_c["q1_execution_mode_honored"])
        self.assertFalse(res_s["used_cached_batched_path"])
        self.assertTrue(res_s["used_serial_no_cache_path"])
        self.assertTrue(res_s["q1_execution_mode_honored"])
        self.assertEqual(res_c["root_binary_vectors"], res_s["root_binary_vectors"])

    def test_hol_invalid_execution_mode_fails_closed(self) -> None:
        hol_suite = build_1bt_hol_suite(n_roots_abc=2, n_roots_d=2)
        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        r0 = build_shared_panels_for_cell_v2(
            0.0, 10.0, base_split=STAGE22_1B_V2_Q4_CALIB_SPLIT, n_roots=1, panels=("B2_NONDEG64",), verify_oracle=True
        )["B2_NONDEG64"][0]
        fe = PromptBlindPhysicalFrontend1BTV2()
        st = fe.extract_and_seal(r0.pages_i16["CLEAN"], PermittedPhysicalMetadataV2(frontend_name="T_EM2"))
        q = r0.queries_by_page["CLEAN"][0]

        for bad_mode in ("SERIAL_B1_UNCACHED", "INVALID_MODE", "", None):
            with self.assertRaises(ValueError):
                evaluate_1bt_hol_on_frozen_host_v2(
                    bundle, hol_suite, execution_mode_locked=bad_mode  # type: ignore[arg-type]
                )
            with self.assertRaises(ValueError):
                _run_single_sealed_host_eval(
                    bundle,
                    st,
                    q,
                    r0.aliases,
                    gate_mode="frozen",
                    verify_parent_immutable=True,
                    execution_mode_locked=bad_mode,  # type: ignore[arg-type]
                )


class TestDot61SerialAllAndRuntimeTokenizerBinding(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_integrated_serial_no_cache_spies_primary_controls_and_hol(self) -> None:
        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        hol_suite = build_1bt_hol_suite(n_roots_abc=2, n_roots_d=2)

        fwd_calls = 0
        orig_forward = bundle.model.forward

        def _spy_forward(*args, **kwargs):
            nonlocal fwd_calls
            fwd_calls += 1
            self.assertIs(kwargs.get("use_cache"), False)
            self.assertNotIn("past_key_values", kwargs)
            self.assertNotIn("cache", kwargs)
            if kwargs.get("inputs_embeds") is not None:
                self.assertEqual(int(kwargs["inputs_embeds"].shape[0]), 1)
            return orig_forward(*args, **kwargs)

        with (
            mock.patch.object(bundle.model, "forward", side_effect=_spy_forward),
            mock.patch(
                "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2._prefill_sealed_v2",
                wraps=_prefill_sealed_v2,
            ) as spy_prefill,
            mock.patch(
                "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2.fork_and_generate_s20_strict",
                wraps=fork_and_generate_s20_strict,
            ) as spy_fork,
            mock.patch(
                "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2.batched_fork_and_generate_s20_strict",
                wraps=batched_fork_and_generate_s20_strict,
            ) as spy_batched,
            mock.patch(
                "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2._serial_no_cache_generate_s20_strict",
                wraps=_serial_no_cache_generate_s20_strict,
            ) as spy_serial,
        ):
            res = run_frozen_host_paired_eval_v2(
                mock=True,
                device="cpu",
                dtype_str="float32",
                n_roots=2,
                ctrl_n=2,
                panels=("B2_COMP", "B2_NONDEG64"),
                frontends=("T_EM2", "T_EDGE", "T_B0_PHYS"),
                base_split=STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
                include_controls=True,
                verify_parent_immutable=True,
                use_batched_decode=True,
                execution_mode_locked="SERIAL_NO_CACHE",
                preloaded_bundle=bundle,
            )
            hol_res = evaluate_1bt_hol_on_frozen_host_v2(
                bundle,
                hol_suite,
                codec_name="base352",
                gate_mode="frozen",
                max_roots_per_subpanel=None,
                verify_parent_immutable=True,
                execution_mode_locked="SERIAL_NO_CACHE",
            )

        # ALL THREE cached paths MUST have call_count == 0 across primary, controls, AND HOL!
        self.assertEqual(spy_prefill.call_count, 0)
        self.assertEqual(spy_fork.call_count, 0)
        self.assertEqual(spy_batched.call_count, 0)
        self.assertGreater(spy_serial.call_count, 0)
        self.assertGreater(fwd_calls, 0)

        assert_all_finite(res, "dot61_serial_primary_controls")
        self.assertEqual(res["execution_mode_locked"], "SERIAL_NO_CACHE")
        self.assertEqual(res["execution_mode_executed"], "SERIAL_NO_CACHE")
        self.assertFalse(res["used_cached_batched_path"])
        self.assertTrue(res["used_serial_no_cache_path"])
        self.assertFalse(res["use_batched_repeat_interleave"])
        self.assertTrue(res["q1_execution_mode_honored"])
        self.assertTrue(res["host"]["preloaded_bundle_reused"])
        self.assertEqual(res["clean"]["inner_loop_keyed_128b_digests_checked"], 0)
        self.assertEqual(res["degraded"]["inner_loop_keyed_128b_digests_checked"], 0)
        self.assertTrue(res["controls_passed"])
        self.assertTrue(res["integrity_passed"])
        self.assertTrue(res["passed"])
        for cond in ("clean", "degraded"):
            self.assertEqual(res[cond]["execution_mode_locked"], "SERIAL_NO_CACHE")
            self.assertEqual(res[cond]["execution_mode_executed"], "SERIAL_NO_CACHE")
            self.assertFalse(res[cond]["used_cached_batched_path"])
            self.assertTrue(res[cond]["used_serial_no_cache_path"])
            for cm in ("power_68", "null_68", "text_struct", "power_ood_perturb"):
                cm_row = res[cond]["controls"]["B2_NONDEG64"]["controls"][cm]["T_EM2"]
                self.assertEqual(cm_row["n_roots_checked"], 2)
                self.assertEqual(cm_row["any_false_admission_or_leak_roots"], 0)
                self.assertEqual(len(cm_row["root_events"]), 2)
                self.assertTrue(cm_row["passed"])

        self.assertEqual(hol_res["execution_mode_locked"], "SERIAL_NO_CACHE")
        self.assertTrue(hol_res["used_serial_no_cache_path"])
        self.assertFalse(hol_res["used_cached_batched_path"])
        self.assertTrue(hol_res["passed"])

        # Alias SERIAL_B1_UNCACHED -> SERIAL_NO_CACHE (forcing use_batched_decode=False)
        # AND execution_mode_locked=None with use_batched_decode=False -> SERIAL_NO_CACHE
        for req_mode, req_batched in (("SERIAL_B1_UNCACHED", True), (None, False)):
            with (
                mock.patch(
                    "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2._prefill_sealed_v2",
                    wraps=_prefill_sealed_v2,
                ) as sp_p,
                mock.patch(
                    "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2.fork_and_generate_s20_strict",
                    wraps=fork_and_generate_s20_strict,
                ) as sp_f,
                mock.patch(
                    "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2.batched_fork_and_generate_s20_strict",
                    wraps=batched_fork_and_generate_s20_strict,
                ) as sp_b,
            ):
                r_alias = run_frozen_host_paired_eval_v2(
                    mock=True,
                    device="cpu",
                    dtype_str="float32",
                    n_roots=1,
                    ctrl_n=1,
                    panels=("B2_COMP",),
                    frontends=("T_EM2",),
                    base_split=STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
                    include_controls=True,
                    use_batched_decode=req_batched,
                    execution_mode_locked=req_mode,
                    preloaded_bundle=bundle,
                )
            self.assertEqual(sp_p.call_count, 0)
            self.assertEqual(sp_f.call_count, 0)
            self.assertEqual(sp_b.call_count, 0)
            self.assertEqual(r_alias["execution_mode_locked"], "SERIAL_NO_CACHE")
            self.assertEqual(r_alias["execution_mode_executed"], "SERIAL_NO_CACHE")
            self.assertFalse(r_alias["used_cached_batched_path"])
            self.assertTrue(r_alias["used_serial_no_cache_path"])
            self.assertFalse(r_alias["use_batched_repeat_interleave"])
            self.assertTrue(r_alias["q1_execution_mode_honored"])

        # Invalid execution_mode_locked MUST fail closed before loading bundle
        with mock.patch(
            "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2.load_frozen_host_with_optional_lora"
        ) as spy_load:
            for bad_mode in ("UNKNOWN_MODE", "", 42):
                with self.assertRaises(ValueError):
                    run_frozen_host_paired_eval_v2(
                        mock=True,
                        device="cpu",
                        dtype_str="float32",
                        execution_mode_locked=bad_mode,  # type: ignore[arg-type]
                    )
            self.assertEqual(spy_load.call_count, 0)

    def test_runtime_bundle_tokenizer_binding_matches_waveb_and_fails_closed(self) -> None:
        import hashlib
        from research.stage22_codecs_v2.codecs_signed_s22r2 import PromptBlindCodecRenderHook
        from research.stage22_waveb_glue.waveb_q0_q5_pipeline import _extract_tokenizer_binding_metadata

        self.assertIs(verify_tok_binding_from_pkg, verify_runtime_bundle_tokenizer_binding)
        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        hol_suite = build_1bt_hol_suite(n_roots_abc=2, n_roots_d=2)
        hook = PromptBlindCodecRenderHook("base352", target="1B-T", allow_disqualified_negctrl=False)

        with tempfile.TemporaryDirectory() as td:
            tok_json = Path(td) / "tokenizer.json"
            tok_json.write_bytes(b'{"version":"1.0","mock":"good"}\n')
            good_sha = hashlib.sha256(tok_json.read_bytes()).hexdigest()
            bundle.tokenizer.name_or_path = td

            waveb_bind = _extract_tokenizer_binding_metadata(
                bundle.tokenizer,
                {"tokenizer_json_sha256": good_sha},
                "base352",
            )
            audit = verify_runtime_bundle_tokenizer_binding(
                bundle.tokenizer,
                expected_binding=waveb_bind,
                codec_name="base352",
                codec_renderer=hook.spec.encode_state,
                require_file_sha256=True,
            )
            self.assertTrue(audit["checked"])
            self.assertTrue(audit["verified"])
            self.assertEqual(audit["codec_splice_sha256"], waveb_bind["codec_splice_sha256"])
            self.assertEqual(audit["tokenizer_json_sha256"], good_sha)
            self.assertEqual(audit["tokenizer_json_sha256_source"], "file")
            self.assertTrue(audit["tokenizer_json_sha256_verified"])
            self.assertTrue(audit["vocab_size_verified"])
            self.assertTrue(audit["eos_token_id_verified"])
            self.assertTrue(audit["codec_splice_sha256_verified"])

            # Valid binding passes in BOTH paired evaluator and HOL evaluator
            ok_eval = run_frozen_host_paired_eval_v2(
                mock=True,
                device="cpu",
                dtype_str="float32",
                n_roots=1,
                ctrl_n=1,
                panels=("B2_COMP",),
                frontends=("T_EM2",),
                base_split=STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
                include_controls=False,
                execution_mode_locked="SERIAL_NO_CACHE",
                codec_name="base352",
                codec_renderer=hook.spec.encode_state,
                expected_tokenizer_binding={
                    **waveb_bind,
                    "expected_tokenizer_id": id(bundle.tokenizer),
                    "require_runtime_tokenizer_file_sha256": True,
                },
                preloaded_bundle=bundle,
            )
            self.assertTrue(ok_eval["runtime_tokenizer_binding_audit"]["verified"])
            ok_hol = evaluate_1bt_hol_on_frozen_host_v2(
                bundle,
                hol_suite,
                codec_name="base352",
                codec_renderer=hook.spec.encode_state,
                gate_mode="frozen",
                execution_mode_locked="SERIAL_NO_CACHE",
                expected_tokenizer_binding={
                    **waveb_bind,
                    "expected_tokenizer_id": id(bundle.tokenizer),
                    "require_runtime_tokenizer_file_sha256": True,
                },
            )
            self.assertTrue(ok_hol["runtime_tokenizer_binding_audit"]["verified"])

            # Helper to assert failure BEFORE any panel build, prefill, or decode call
            def _assert_both_fail_before_eval(
                target_bundle,
                bad_binding,
                regex: str,
                renderer=hook.spec.encode_state,
            ) -> None:
                with (
                    mock.patch(
                        "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2.build_shared_panels_for_cell_v2"
                    ) as spy_panels,
                    mock.patch(
                        "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2._prefill_sealed_v2"
                    ) as spy_prefill,
                    mock.patch(
                        "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2._serial_no_cache_generate_s20_strict"
                    ) as spy_serial,
                    mock.patch(
                        "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2._run_single_sealed_host_eval"
                    ) as spy_hol_eval,
                ):
                    with self.assertRaisesRegex(RuntimeError, regex):
                        run_frozen_host_paired_eval_v2(
                            mock=True,
                            device="cpu",
                            dtype_str="float32",
                            n_roots=1,
                            ctrl_n=1,
                            panels=("B2_COMP",),
                            frontends=("T_EM2",),
                            base_split=STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
                            include_controls=True,
                            execution_mode_locked="SERIAL_NO_CACHE",
                            codec_name="base352",
                            codec_renderer=renderer,
                            expected_tokenizer_binding=bad_binding,
                            preloaded_bundle=target_bundle,
                        )
                    with self.assertRaisesRegex(RuntimeError, regex):
                        evaluate_1bt_hol_on_frozen_host_v2(
                            target_bundle,
                            hol_suite,
                            codec_name="base352",
                            codec_renderer=renderer,
                            gate_mode="frozen",
                            execution_mode_locked="SERIAL_NO_CACHE",
                            expected_tokenizer_binding=bad_binding,
                        )
                    self.assertEqual(spy_panels.call_count, 0)
                    self.assertEqual(spy_prefill.call_count, 0)
                    self.assertEqual(spy_serial.call_count, 0)
                    self.assertEqual(spy_hol_eval.call_count, 0)

            # 1) Runtime vocab_size mismatch
            b_vocab = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
            b_vocab.tokenizer.name_or_path = td
            b_vocab.tokenizer.vocab_size = 512
            _assert_both_fail_before_eval(b_vocab, waveb_bind, "tokenizer_vocab_size")

            # 2) Runtime eos_token_id mismatch
            b_eos = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
            b_eos.tokenizer.name_or_path = td
            b_eos.tokenizer.eos_token_id = 99
            _assert_both_fail_before_eval(b_eos, waveb_bind, "tokenizer_eos_token_id")

            # 3) Runtime codec_splice_sha256 mismatch (changed renderer output)
            _assert_both_fail_before_eval(
                bundle,
                waveb_bind,
                "codec_splice_sha256",
                renderer=lambda st: "DRIFT::" + hook.spec.encode_state(st),
            )

            # 4) Runtime tokenizer_json_sha256 mismatch via real file on disk
            bad_dir = Path(td) / "bad_tok"
            bad_dir.mkdir()
            (bad_dir / "tokenizer.json").write_bytes(b'{"version":"1.0","mock":"tampered"}\n')
            b_file = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
            b_file.tokenizer.name_or_path = str(bad_dir)
            _assert_both_fail_before_eval(b_file, waveb_bind, "tokenizer_json_sha256")

            # 5) Runtime tokenizer_json_sha256 mismatch via attribute (no file)
            b_attr = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
            b_attr.tokenizer.tokenizer_json_sha256 = "0" * 64
            _assert_both_fail_before_eval(b_attr, waveb_bind, "tokenizer_json_sha256")

            # 6) Unverifiable file SHA-256 when require_runtime_tokenizer_file_sha256=True
            b_no_file = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
            _assert_both_fail_before_eval(
                b_no_file,
                {**waveb_bind, "require_runtime_tokenizer_file_sha256": True},
                "tokenizer[.]json",
            )

            # 7) expected_tokenizer_id mismatch (different runtime tokenizer object)
            b_other = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
            b_other.tokenizer.name_or_path = td
            _assert_both_fail_before_eval(
                b_other,
                {**waveb_bind, "expected_tokenizer_id": id(bundle.tokenizer)},
                "expected_tokenizer_id",
            )

            # 8) Internal file vs attribute SHA-256 inconsistency
            b_incons = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
            b_incons.tokenizer.name_or_path = td
            b_incons.tokenizer.tokenizer_json_sha256 = "f" * 64
            _assert_both_fail_before_eval(b_incons, waveb_bind, "internal inconsistency")

            # 9) Strict/live mode requires vocab_size, codec_splice_sha256, and tokenizer_json_sha256
            for missing_key in ("tokenizer_vocab_size", "codec_splice_sha256", "tokenizer_json_sha256"):
                partial = {k: v for k, v in waveb_bind.items() if k != missing_key}
                with self.assertRaisesRegex(RuntimeError, missing_key):
                    verify_runtime_bundle_tokenizer_binding(
                        bundle.tokenizer,
                        expected_binding=partial,
                        codec_name="base352",
                        codec_renderer=hook.spec.encode_state,
                        require_file_sha256=True,
                    )


class TestP03HolV21SealV2P2A1AndGLRTv21W(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_seal_hermitian_gram_pair_v2_independent_h0_h1_radial_clamp_and_non_ortho(self) -> None:
        from research.stage20_pairformer_cpu.operators_s20c import enforce_upper_hermitian, run_em2_single_branch

        m_all = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
        # Distinct h0 (clean) vs h1 (slot-0 pi jump) + Subpanel A fade amplitude overflow (>1.28)
        g_raw0 = np.ones((4, 4), dtype=np.complex128) - np.eye(4, dtype=np.complex128)
        g_raw0[0, 1] = 0.5 * 1j
        g_raw0[1, 0] = -0.5 * 1j
        g_raw1 = g_raw0.copy()
        g_raw1[0, :] *= -1.0
        g_raw1[:, 0] *= -1.0
        g0_t = enforce_upper_hermitian(torch.from_numpy(g_raw0).unsqueeze(0), zero_diag=True)
        g1_t = enforce_upper_hermitian(torch.from_numpy(g_raw1).unsqueeze(0), zero_diag=True)
        em2_0, _, _ = run_em2_single_branch(g0_t, m_all, alphas=(EM2_ALPHA_FROZEN_V2, EM2_ALPHA_FROZEN_V2))
        em2_1, _, _ = run_em2_single_branch(g1_t, m_all, alphas=(EM2_ALPHA_FROZEN_V2, EM2_ALPHA_FROZEN_V2))
        self.assertGreater(float(em2_0[0, 2, 3].abs().item()), 1.25)

        st = seal_hermitian_gram_pair_v2(
            em2_0, em2_1, g0_t, g1_t, m_all, already_unified=False, codec_name="base352"
        )
        self.assertTrue(st.verify_seal())
        self.assertEqual(st.codec_name, "base352")
        rt = st.diagnostics["seal_v2_readout"]
        self.assertLessEqual(rt["max_abs_post_clamp"], 1.0 + 1e-12)
        # h0 != h1 strictly preserved (slot-0 edges negated in h1 vs h0)
        r0_02, m0_02, r1_02, m1_02 = st.state.pair_rows[1][1:]
        self.assertGreater(r0_02, 50)
        self.assertLess(r1_02, -50)

        # Radial clamp preserves exact angle on |z| = 1.2978 (unlike independent Re/Im clamp!)
        z_ov = 1.2978 * np.exp(1j * 0.42)
        z_rc, clipped = radial_clamp_unit_disk(z_ov)
        self.assertTrue(clipped)
        self.assertAlmostEqual(abs(z_rc), 1.0, places=14)
        self.assertAlmostEqual(math.atan2(z_rc.imag, z_rc.real), 0.42, places=14)

        # N_A_NON_ORTHO emitted on NON_ORTHO edges (eliminates +-1 LSB spurious sign_h01 flip!)
        st_a = QuantizedOperatorState(
            mode="full",
            detection_status="OK",
            num_detected=4,
            slot_rows=tuple((1, 16 * i, 100, 100) for i in range(4)),
            pair_rows=((1, 115, 1, 115, 0),) + ((1, 115, 0, 115, 0),) * 5,
            state_sha256="a" * 64,
        )
        st_b = QuantizedOperatorState(
            mode="full",
            detection_status="OK",
            num_detected=4,
            slot_rows=tuple((1, 16 * i, 100, 100) for i in range(4)),
            pair_rows=((1, 115, -1, 115, 0),) + ((1, 115, 0, 115, 0),) * 5,
            state_sha256="b" * 64,
        )
        da = extract_discrete_physical_state(st_a)
        db = extract_discrete_physical_state(st_b)
        self.assertEqual(da["pair_axis_h01"][0], "NON_ORTHO")
        self.assertEqual(da["pair_sign_h01"][0], "N_A_NON_ORTHO")
        self.assertEqual(db["pair_sign_h01"][0], "N_A_NON_ORTHO")
        self.assertFalse(compare_semantic_states(st_a, st_b))

        # Zero-magnitude edge with already_unified=False fails closed via _unified_readout_matrix ok mask
        em2_zero_edge = em2_0.clone()
        em2_zero_edge[0, 0, 1] = 0.0 + 0.0j
        em2_zero_edge[0, 1, 0] = 0.0 + 0.0j
        st_z = seal_hermitian_gram_pair_v2(
            em2_zero_edge, em2_1, g0_t, g1_t, m_all, already_unified=False, codec_name="base352"
        )
        self.assertEqual(st_z.state.pair_rows[0][0], 0)

    def test_hol_v2_1_option_b_rule_host_64_64_and_128_vs_0(self) -> None:
        hol_suite = build_1bt_hol_suite(n_roots_abc=64, n_roots_d=32)
        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)

        # Surrogate frozen host matching RuleHost on legal predictions so all 64+128+32 roots execute
        # through real seal_hermitian_gram_pair_v2, RuleHost, holonomy checks, and GLRT in <5s CPU
        # while also exercising frozen_host_hol_v2_1_passed and Ruling M-5 Layer-3 scoped parity >=0.95!
        def _rule_faithful_host_eval(
            _bundle,
            sealed,
            query,
            aliases,
            *,
            gate_mode,
            verify_parent_immutable,
            execution_mode_locked="BATCHED_CACHED",
        ):
            seal_ok = bool(sealed.verify_seal())
            if not seal_ok:
                return 0, 0, 0, False, False
            rule_pred, rule_ok, _ = solve_sealed_table_rule_host(sealed.state, query, aliases)
            r_int = 1 if bool(rule_ok) else 0
            parity_int = 1 if (rule_pred is not None) else 0
            return r_int, r_int, parity_int, True, True

        with mock.patch(
            "research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2._run_single_sealed_host_eval_detailed",
            side_effect=_rule_faithful_host_eval,
        ):
            res = evaluate_1bt_hol_on_frozen_host_v2(
                bundle,
                hol_suite,
                codec_name="base352",
                gate_mode="frozen",
                max_roots_per_subpanel=None,
                execution_mode_locked="BATCHED_CACHED",
            )
        assert_all_finite(res, "hol_v2_1_full_64_128")
        self.assertEqual(res["hol_schema_version"], "hol_v2_1")
        self.assertTrue(res["full_coverage_verified"])
        self.assertTrue(res["full_suite_passed"])

        # Subpanel A: RuleHost 64/64 on T_EM2 vs 0/64 on T_EDGE, B0 == EDGE at CFO=0, max|z| <= 1.0
        sa_h = res["subpanel_a"]["frozen_host_free_run_eval"]
        self.assertTrue(sa_h["b0_equals_edge_at_cfo0"])
        self.assertLessEqual(sa_h["max_abs_post_clamp"], 1.0 + 1e-12)
        self.assertEqual(sa_h["em2_rule_host_pass"], 64)
        self.assertEqual(sa_h["edge_rule_host_pass"], 0)
        self.assertEqual(sa_h["b0_rule_host_pass"], 0)

        # Subpanel B: RuleHost 128/128 on T_EM2 & T_EDGE vs 0/128 on T_SINGER, chord (2,3) 128/128, max|z| <= 1.0
        sb_h = res["subpanel_b"]["frozen_host_free_run_eval"]
        self.assertTrue(sb_h["b0_equals_edge_at_cfo0"])
        self.assertLessEqual(sb_h["max_abs_post_clamp"], 1.0 + 1e-12)
        self.assertEqual(sb_h["em2_rule_host_pass_total"], 128)
        self.assertEqual(sb_h["edge_rule_host_pass_total"], 128)
        self.assertEqual(sb_h["singer_rule_host_pass_total"], 128)
        self.assertEqual(sb_h["em2_holonomy_rule_host_pass_total"], 128)
        self.assertEqual(sb_h["edge_holonomy_rule_host_pass_total"], 128)
        self.assertEqual(sb_h["singer_holonomy_rule_host_pass_total"], 0)
        self.assertEqual(sb_h["raw_g0_defect_detected_total"], 128)
        self.assertEqual(sb_h["em2_sealed_holonomy_detected_total"], 128)
        self.assertEqual(sb_h["edge_sealed_holonomy_detected_total"], 128)
        self.assertEqual(sb_h["singer_defect_detected_total"], 0)
        self.assertEqual(sb_h["singer_sealed_holonomy_detected_total"], 0)
        self.assertEqual(sb_h["layer3_parity_scope_arms"], ["T_SINGER", "T_EDGE", "T_EM2_CHORD_23"])
        self.assertTrue(sb_h["layer3_scoped_parity_passed"])
        self.assertTrue(sb_h["em2_edge01_diagnostic_telemetry"]["excluded_from_layer3_parity_gate"])
        self.assertEqual(sb_h["em2_edge01_diagnostic_telemetry"]["em2_edge01_rule_host_pass_total"], 0)
        # Dot #67 Item 1: explicit query scope disclosure + pre-locked per-stratum Holm-Bonferroni McNemar
        self.assertFalse(sb_h["query_scope_disclosure"]["legacy_01_23_query_repaired"])
        self.assertTrue(sb_h["query_scope_disclosure"]["h0_h1_same_graph_replicated"])
        self.assertTrue(sb_h["pooled_mcnemar_descriptive_only"])
        self.assertEqual(sb_h["stratified_layer1_non_erasure_holm"]["k_strata"], 2)
        self.assertTrue(sb_h["stratified_layer1_non_erasure_holm"]["all_strata_reject_alpha_0p05"])
        self.assertTrue(sb_h["stratified_em2_sealed_non_erasure_holm"]["all_strata_reject_alpha_0p05"])
        self.assertTrue(sb_h["stratified_em2_sealed_non_erasure_holm"]["all_strata_p_lt_1e6"])
        self.assertTrue(res["hol_v2_1_option_b_summary"]["rule_host_hol_v2_1_passed"])
        self.assertTrue(res["hol_v2_1_option_b_summary"]["frozen_host_hol_v2_1_passed"])
        self.assertLess(
            res["hol_v2_1_option_b_summary"]["subpanel_b_layer1_non_erasure_mcnemar"]["exact_p_1s_proposed_gt_baseline"],
            1e-6,
        )
        sd_nyq = res["subpanel_d"]["frozen_host_free_run_eval"]["nyquist_1p15pi_host_check"]
        self.assertEqual(sd_nyq["glrt_edge01_rejected_count"], 32)
        self.assertEqual(sd_nyq["rule_host_false_admission_count"], 0)
        self.assertEqual(sd_nyq["frozen_host_false_admission_count"], 0)

    def test_p2_a1_coboundary_shrinkage_complete_partial_n8_and_no_p2_a2_bypass(self) -> None:
        # Ruling M-1: P2-A2 alpha_eff=0.0 bypass is strictly rejected
        with self.assertRaises(ValueError):
            PermittedPhysicalMetadataV2(frontend_name="T_EM2", p2_mode="cob_null_shrink_adaptive")  # type: ignore[arg-type]

        # Complex Gram input strictly rejected (hard ban on arg(G_ij) / Block D)
        m4 = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
        with self.assertRaises(ValueError):
            project_and_shrink_cfo_coboundary(torch.zeros((1, 4, 4), dtype=torch.complex128), m4, 0.1)

        # Clean (g=0, 10 dB): P2-A1 shrinks null CFOs while keeping EM2 alpha=0.65 active
        clean_roots = build_shared_panels_for_cell_v2(
            0.0, 10.0, n_roots=8, panels=("B2_NONDEG64",), verify_oracle=False
        )["B2_NONDEG64"]
        fe = PromptBlindPhysicalFrontend1BTV2()
        for r in clean_roots:
            st_p2 = fe.extract_and_seal(
                r.pages_i16["CLEAN"],
                PermittedPhysicalMetadataV2(
                    frontend_name="T_EM2",
                    mode="full",
                    pilot_template=r.pilot_template,
                    p2_mode="cob_null_shrink_p2_a1",
                ),
            )
            self.assertEqual(st_p2.diagnostics["em2_alpha_frozen"], EM2_ALPHA_FROZEN_V2)
            self.assertTrue(st_p2.diagnostics["p2_a1_coboundary"]["shrunk_to_zero"])
            self.assertLess(st_p2.diagnostics["p2_a1_coboundary"]["t_cob"], 21.11)

        # Nonzero CFO (g=0.5, 10 dB): 0/8 false shrink!
        deg_small = build_shared_panels_for_cell_v2(
            0.5, 10.0, n_roots=8, panels=("B2_NONDEG64",), verify_oracle=False
        )["B2_NONDEG64"]
        for r in deg_small:
            st_p2 = fe.extract_and_seal(
                r.pages_i16["CLEAN"],
                PermittedPhysicalMetadataV2(
                    frontend_name="T_EM2",
                    mode="full",
                    pilot_template=r.pilot_template,
                    p2_mode="cob_null_shrink_p2_a1",
                ),
            )
            self.assertFalse(st_p2.diagnostics["p2_a1_coboundary"]["shrunk_to_zero"])
            self.assertGreater(st_p2.diagnostics["p2_a1_coboundary"]["t_cob"], 21.11)

        # Partial support |M|=5 (missing edge (2,3)): exact eigenvalues {4, 4, 2} subspace whitening
        m5 = m4.clone()
        m5[0, 2, 3] = False
        m5[0, 3, 2] = False
        nu_small = torch.zeros((1, 4, 4), dtype=torch.float64)
        nu_small[0, 0, 1] = 1e-4
        nu_small[0, 1, 0] = -1e-4
        nu_p5, info5 = project_and_shrink_cfo_coboundary(nu_small, m5, 0.10, window_len=512)
        self.assertFalse(info5["is_complete_graph"])
        self.assertEqual(info5["active_edges"], 5)
        self.assertEqual(info5["rank_coboundary"], 3)
        self.assertEqual([round(x, 6) for x in sorted(info5["coboundary_eigenvalues"])], [2.0, 4.0, 4.0])
        self.assertTrue(info5["shrunk_to_zero"])
        self.assertEqual(float(nu_p5.abs().max().item()), 0.0)

        # N=8 LoRa (df=7, chi2_thresh ~= 29.88) with shrink_null_cfo=False preserves drift
        m8 = (~torch.eye(8, dtype=torch.bool)).unsqueeze(0)
        omega8 = np.linspace(-0.005, 0.005, 8)
        nu8 = omega8[None, :] - omega8[:, None]
        nu8_out, info8 = project_and_shrink_cfo_coboundary(
            nu8, m8, 0.10, n_nodes=8, window_len=1024, shrink_null_cfo=False
        )
        self.assertEqual(info8["rank_coboundary"], 7)
        self.assertAlmostEqual(info8["chi2_threshold"], 29.8775, delta=1e-3)
        self.assertFalse(info8["shrunk_to_zero"])
        self.assertLess(float(np.max(np.abs(nu8_out.numpy() - nu8))), 1e-12)

    def test_glrt_v21_w_frontend_scale_invariance_pilot_none_and_primary_amp(self) -> None:
        tau = centered_tau(BURST_LEN)
        rng = derive_rng("unit_glrt_scale", "SYNTH", 0, "iq", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        pilot = sample_unit_qpsk_pilot(rng, BURST_LEN)
        sigma_iq = math.sqrt(0.5 * 0.10)  # 10 dB
        n0 = rng.normal(0.0, sigma_iq, size=BURST_LEN) + 1j * rng.normal(0.0, sigma_iq, size=BURST_LEN)
        n1 = rng.normal(0.0, sigma_iq, size=BURST_LEN) + 1j * rng.normal(0.0, sigma_iq, size=BURST_LEN)
        q_unit = rng.normal(0.0, sigma_iq, size=2048) + 1j * rng.normal(0.0, sigma_iq, size=2048)
        nu_true = 0.004
        f0_u = pilot + n0
        f1_u = pilot * np.exp(1j * nu_true * tau) + n1

        sec_peaks: list[float] = []
        thresh_vals: list[float] = []
        s2_effs: list[float] = []
        for p_sig in (0.05, 1.0, 10.0):
            amp = math.sqrt(p_sig)
            f0 = amp * f0_u
            f1 = amp * f1_u
            qv = amp * q_unit
            dec = evaluate_pair_glrt_admission(
                np.conj(f0) * f1,
                nu_hat=nu_true,
                mf_b=0.95,
                q_branch=1,
                sigma2_hat=float(np.mean(np.abs(qv) ** 2)),
                slot_i_mean_power=float(np.mean(np.abs(f0) ** 2)),
                slot_j_mean_power=float(np.mean(np.abs(f1) ** 2)),
                slot_i_iq=f0,
                slot_j_iq=f1,
                quiet_vals=qv,
                pilot_template=pilot,
            )
            self.assertTrue(dec.admitted, dec.reject_reasons)
            sec_peaks.append(dec.glrt_sec_peak)
            thresh_vals.append(dec.glrt_threshold)
            s2_effs.append(dec.sigma2_eff)

        for seq in (sec_peaks, thresh_vals, s2_effs):
            self.assertLess(max(seq) - min(seq), 1e-6)

        # Contiguous frame (quiet_vals empty) must produce nonzero s2_eff ~= 0.10
        dec_contig = evaluate_pair_glrt_admission(
            np.conj(f0_u) * f1_u,
            nu_hat=nu_true,
            mf_b=0.95,
            q_branch=1,
            sigma2_hat=0.0,
            slot_i_mean_power=float(np.mean(np.abs(f0_u) ** 2)),
            slot_j_mean_power=float(np.mean(np.abs(f1_u) ** 2)),
            quiet_vals=np.empty(0, dtype=np.complex128),
            pilot_template=pilot,
        )
        self.assertTrue(dec_contig.admitted, dec_contig.reject_reasons)
        self.assertGreater(dec_contig.sigma2_eff, 0.05)
        self.assertLess(dec_contig.sigma2_eff, 0.15)

        # pilot_template=None MUST NOT default to flat_ok=True on sparse/OOK or PA-clipped waveforms!
        sparse = np.zeros(BURST_LEN, dtype=np.complex128)
        sparse[::16] = math.sqrt(16.0)
        dec_sparse = evaluate_pair_glrt_admission(
            np.conj(sparse) * (sparse * np.exp(1j * 0.002 * tau)),
            nu_hat=0.002,
            mf_b=0.95,
            q_branch=1,
            sigma2_hat=0.0,
            slot_i_iq=sparse,
            slot_j_iq=sparse,
            pilot_template=None,
        )
        self.assertFalse(dec_sparse.admitted)
        self.assertFalse(dec_sparse.pilot_flatness_pass)

        # MIN_PRIMARY_AMP = 0.35 rejects weak/null primary tone
        null_c = 0.05 * np.exp(1j * 0.002 * tau)
        dec_weak = evaluate_pair_glrt_admission(
            null_c,
            nu_hat=0.002,
            mf_b=0.95,
            q_branch=1,
            sigma2_hat=0.01,
            slot_i_mean_power=1.01,
            slot_j_mean_power=1.01,
            pilot_template=pilot,
        )
        self.assertFalse(dec_weak.admitted)
        self.assertIn("PRIMARY_AMP_LT_0P35", dec_weak.reject_reasons)

        # Exact antipodal boundary |nu| == pi/256 rejected fail-closed
        dec_edge_cfo = evaluate_pair_glrt_admission(
            np.conj(f0_u) * f1_u,
            nu_hat=math.pi / 256.0,
            mf_b=0.95,
            q_branch=1,
            sigma2_hat=0.10,
            slot_i_mean_power=float(np.mean(np.abs(f0_u) ** 2)),
            slot_j_mean_power=float(np.mean(np.abs(f1_u) ** 2)),
            quiet_vals=q_unit,
            pilot_template=pilot,
        )
        self.assertFalse(dec_edge_cfo.admitted)
        self.assertIn("CFO_EXCEEDS_SAFE_HALFWIDTH", dec_edge_cfo.reject_reasons)

        # Pure null_noise rejected cleanly without sig_scale underflow to eps
        n_a = rng.normal(0.0, math.sqrt(0.5), size=BURST_LEN) + 1j * rng.normal(0.0, math.sqrt(0.5), size=BURST_LEN)
        n_b = rng.normal(0.0, math.sqrt(0.5), size=BURST_LEN) + 1j * rng.normal(0.0, math.sqrt(0.5), size=BURST_LEN)
        dec_null = evaluate_pair_glrt_admission(
            np.conj(n_a) * n_b,
            nu_hat=0.001,
            mf_b=0.50,
            q_branch=1,
            sigma2_hat=1.0,
            slot_i_mean_power=float(np.mean(np.abs(n_a) ** 2)),
            slot_j_mean_power=float(np.mean(np.abs(n_b) ** 2)),
            pilot_template=pilot,
        )
        self.assertFalse(dec_null.admitted)
        self.assertIn("PRIMARY_AMP_LT_0P35", dec_null.reject_reasons)

    def test_clean_ni_primary_uses_exact_unique_b2_nondeg64_roots(self) -> None:
        from research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2 import _canonical_independent_root_key

        # Reject P2-A2 bypass in run_frozen_host_paired_eval_v2
        with self.assertRaises(ValueError):
            run_frozen_host_paired_eval_v2(
                mock=True,
                n_roots=1,
                panels=("B2_NONDEG64",),
                frontends=("T_EM2",),
                p2_mode="cob_null_shrink_adaptive",  # type: ignore[arg-type]
            )

        bundle_small = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        res = run_frozen_host_paired_eval_v2(
            mock=True,
            device="cpu",
            dtype_str="float32",
            n_roots=2,
            ctrl_n=2,
            panels=("B2_JUMP", "B2_COMP", "B2_NONDEG64"),
            frontends=("T_EM2", "T_B0_PHYS"),
            base_split=STAGE22_1B_V2_BASE_SPLIT,
            include_controls=False,
            verify_parent_immutable=True,
            use_batched_decode=True,
            preloaded_bundle=bundle_small,
        )
        holm = res["holm_k2_summary"]
        self.assertEqual(holm["clean_ni_primary_panel"], "B2_NONDEG64")
        self.assertEqual(holm["clean_ni_primary_n_roots"], 2)
        self.assertEqual(holm["clean_ni_primary_unique_root_count"], 2)
        self.assertEqual(len(set(holm["clean_ni_primary_root_ids"])), 2)
        b2_lb = res["clean"]["panels"]["B2_NONDEG64"]["paired"]["EM2_vs_B0_PHYS"]["bootstrap_10k_root_strict"]["lb_1s_95"]
        self.assertEqual(holm["clean_ni_bootstrap_lb_1s_95"], b2_lb)
        # Across 3 panels x 2 roots = 6 rows, B2_JUMP & B2_COMP share rid_b2 -> exactly 4 unique physical roots!
        self.assertEqual(res["clean"]["pooled"]["n_unique_physical_roots"], 4)
        self.assertEqual(res["clean"]["pooled"]["frontends"]["T_EM2"]["n_roots_pooled_raw_panel_rows"], 6)
        self.assertEqual(res["frontend_config_lock"]["p2_mode"], "frozen_v2")
        self.assertEqual(res["frontend_config_lock"]["em2_alpha_policy"], "FROZEN_0P65")
        self.assertEqual(res["frontend_config_lock"]["hol_schema_version"], "hol_v2_1")

        # Full n=128 pub128 panel audit: exact 128 unique B2_NONDEG64 roots & 512 unique physical roots (not 5x128=640!)
        full_128 = build_shared_panels_for_cell_v2(
            0.0, 10.0, base_split=STAGE22_1B_V2_BASE_SPLIT, n_roots=128, panels=ALL_PANELS_1BT_V2, verify_oracle=False
        )
        b2_rids = [r.root_id_core for r in full_128["B2_NONDEG64"]]
        self.assertEqual(len(b2_rids), 128)
        self.assertEqual(len({_canonical_independent_root_key(rid) for rid in b2_rids}), 128)
        all_rows_640 = [r.root_id_core for p in ALL_PANELS_1BT_V2 for r in full_128[p]]
        self.assertEqual(len(all_rows_640), 640)
        self.assertEqual(len({_canonical_independent_root_key(rid) for rid in all_rows_640}), 512)


class TestPackageHygiene(unittest.TestCase):
    def test_pure_lf_utf8_no_bom_and_no_host_paths(self) -> None:
        bs = chr(92)
        win_tok = "[A-Za-z]:" + bs + bs + "Us" + "ers" + bs + bs
        mac_tok = "/Us" + "ers/"
        lin_tok = "/ho" + "me/"
        pat_win = re.compile(f"{win_tok}|{mac_tok}|{lin_tok}")
        pat_email = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
        for p in sorted(PKG_ROOT.rglob("*")):
            if p.is_dir() or "__pycache__" in p.parts:
                continue
            raw = p.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM in {p.relative_to(PKG_ROOT)}")
            if os.name != "nt" or p.suffix in (".json", ".jsonl"):
                self.assertNotIn(b"\r", raw, f"CRLF in {p.relative_to(PKG_ROOT)}")
            else:
                self.assertNotIn(b"\r", raw.replace(b"\r\n", b""), f"Lone CR in {p.relative_to(PKG_ROOT)}")
            if p.name == "SHA256SUMS":
                continue
            txt = raw.decode("utf-8")
            self.assertIsNone(pat_win.search(txt), f"Host path leak in {p.relative_to(PKG_ROOT)}")
            for m in pat_email.finditer(txt):
                self.fail(f"Email leak {m.group(0)!r} in {p.relative_to(PKG_ROOT)}")
            if p.suffix == ".json":
                obj = json.loads(txt)
                assert_all_finite(obj, str(p.relative_to(PKG_ROOT)))


if __name__ == "__main__":
    unittest.main()
