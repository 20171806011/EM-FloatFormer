"""Independent black-box acceptance & cross-track contract tests for Stage 15/16."""
from __future__ import annotations

import json
import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np
import torch

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage14_open_signal.colab_utils import EXIT_BF16_UNAVAILABLE  # noqa: E402
from research.stage14_open_signal.iq_frontend import (  # noqa: E402
    AcquisitionMetadata,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    PAGE_SAMPLES,
    TOTAL_PAGE_TOKENS,
)
from research.stage15_track_ca.c5_blind.c5_host_runner import (  # noqa: E402
    build_gate0a_prompts,
    compute_binomial_thresholds,
    evaluate_contract_decision,
)
from research.stage15_track_ca.c5_blind.c5_panel import (  # noqa: E402
    SEED_BLIND_MAIN as STAGE15_SEED_BLIND_MAIN,
    build_all_panels as build_stage15_panels,
    raw_cross_burst_im,
)
from research.stage16_three_tracks.ops_models import (  # noqa: E402
    colab_three_tracks_launcher as launcher,
    model_manifest as mm,
)
from research.stage16_three_tracks.track1_frozen_hosts import (  # noqa: E402
    HOST_COLUMNS,
    NestedOrthogonalLift,
    SEED_NESTED_RAW,
    SEED_TRACK1_BLIND_MAIN,
    SEED_TRACK1_ICL_CALIB,
    SEED_TRACK1_TEXT_CALIB,
    build_mock_host_adapter,
    build_nested_generator_matrix,
    build_nested_orthogonal_matrix,
    build_track1_panels,
    calibrate_gate0b_on_calib_pool,
    evaluate_column_admission,
    evaluate_gate0d_external_bridge,
    evaluate_track1_verdict,
    holm_bonferroni,
    paired_contingency_and_mcnemar,
)
from research.stage16_three_tracks.track2_stage3b_bridge.phase_ring_panel import (  # noqa: E402
    BURST_BLOCKS,
    BURST_LEN,
    D_TEST_SPACINGS,
    D_TRAIN_SPACINGS,
    build_abstention_pi_queries,
    build_phase_ring_panels,
    build_phase_ring_root,
    build_root_queries,
    exact_pointwise_power_equal,
    raw_cross_burst_im as ring_raw_cross_burst_im,
)
from research.stage16_three_tracks.track2_stage3b_bridge.raw_only_frontend import (  # noqa: E402
    RAW_ONLY_TOTAL_TOKENS,
    StrictRawOnlyFrontend,
    audit_non_support_invariance,
)
from research.stage16_three_tracks.track2_stage3b_bridge.residual_bridge_307 import (  # noqa: E402
    BRIDGE_PARAM_COUNT,
    SharedRank32ResidualBridge307,
    StaticSoftTokens307,
    capture_pure_text_snapshots,
    verify_text_bypass_bitwise_exact,
)
from research.stage16_three_tracks.track2_stage3b_bridge.stage3b_trainer_eval import (  # noqa: E402
    MockCausalLM,
    MockTokenizer,
    summarize_strict_root_records,
)
from scripts.ci.verify_manifests_and_hygiene import (  # noqa: E402
    BINARY_SUFFIXES,
    scan_file_hygiene,
)

IMMUTABLE_PREFIXES = (
    "research/stage8_math_optimal/",
    "research/stage8_experiments/",
    "research/stage9a/",
    "research/stage9b_",
    "research/stage10/",
    "research/stage11_pilot/",
    "research/stage12_",
    "research/stage13_",
    "research/stage14_open_signal/",
    ".github/workflows/",
)


class TestImmutabilityAndM0Rectification(unittest.TestCase):
    def test_round1_json_preserves_observations_and_rectifies_verdict(self) -> None:
        r1_path = REPO_ROOT / "research/stage15_track_ca/results/c5_first_round_0p5b_blind.json"
        data = json.loads(r1_path.read_text(encoding="utf-8"))

        decision = data["contract_decision"]
        self.assertEqual(decision["verdict"], "UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE")
        self.assertTrue(decision.get("rectification_note"))
        self.assertEqual(decision["n_independent_roots"], 32)
        self.assertEqual(decision["pass_threshold_k"], 30)
        self.assertEqual(decision["fail_threshold_k"], 21)
        self.assertFalse(decision["checks"]["text_numeric_ge_30"])
        self.assertTrue(decision["checks"]["text_direct_ge_30"])
        self.assertEqual(decision["checks"]["primary_zero_shot_k"], 0)
        self.assertEqual(decision["checks"]["separate_icl_k"], 0)

        # Round-1 measured observations remain untouched
        g0 = data["gate0_text_controls"]
        self.assertEqual(g0["text_direct_physical_relation"]["strict_free_roots"], 32)
        self.assertEqual(g0["text_numeric_cross_corr_im"]["strict_free_roots"], 0)
        self.assertEqual(g0["text_uninformative_bias_control"]["strict_free_roots"], 0)
        self.assertEqual(data["gate1_raw_and_byte_exact_power"]["power_only_host_output_identical"], [64, 64])
        self.assertEqual(
            data["gate2_projection_witness_and_layer_survival"]["projected_embedding_analytical_inverse_witness"],
            [32, 32],
        )
        self.assertEqual(data["gate3_frozen_0p5b_blind"]["primary_zero_shot_full_iq"]["strict_free_roots"], 0)
        self.assertEqual(data["wall_seconds"], 1589.08)

    def test_dynamic_thresholds_and_decision_gate(self) -> None:
        self.assertEqual(compute_binomial_thresholds(32, 0.80), (30, 21))
        self.assertEqual(compute_binomial_thresholds(64, 0.80), (57, 45))

        for n_roots, k_pass, k_fail in ((32, 30, 21), (64, 57, 45)):
            dec_unresolved = evaluate_contract_decision(
                n_roots=n_roots,
                blind_power_clean=True,
                raw_ok_blind=n_roots,
                proj_witness_ok=n_roots,
                gate0a_k=n_roots,
                gate0b_k=0,
                primary_k=0,
                icl_k=0,
            )
            self.assertEqual(dec_unresolved["pass_threshold_k"], k_pass)
            self.assertEqual(dec_unresolved["fail_threshold_k"], k_fail)
            self.assertEqual(dec_unresolved["verdict"], "UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE")

            dec_go_diag = evaluate_contract_decision(
                n_roots=n_roots,
                blind_power_clean=True,
                raw_ok_blind=n_roots,
                proj_witness_ok=n_roots,
                gate0a_k=n_roots,
                gate0b_k=k_pass,
                primary_k=k_fail,
                icl_k=k_fail,
            )
            self.assertEqual(dec_go_diag["verdict"], "GO_TO_4B_DIAGNOSTIC_RECOMMENDED")

    def test_gate0a_generates_128_distinct_prompts(self) -> None:
        rows = build_gate0a_prompts(n_roots=32)
        self.assertEqual(len(rows), 128)
        prompts = [r["prompt"] for r in rows]
        self.assertEqual(len(set(prompts)), 128)

    def test_immutable_paths_untouched_in_git_diff(self) -> None:
        proc = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "diff", "--name-only", "HEAD"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
        )
        untracked = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "ls-files", "--others", "--exclude-standard"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
        )
        changed = [p.strip() for p in (proc.stdout.splitlines() + untracked.stdout.splitlines()) if p.strip()]
        for rel in changed:
            for prefix in IMMUTABLE_PREFIXES:
                self.assertFalse(
                    rel.startswith(prefix),
                    f"Immutable boundary violated by {rel} (prefix {prefix})",
                )


class TestTrack1BlackBoxContract(unittest.TestCase):
    def test_seed_disjointness_between_stage15_and_stage16(self) -> None:
        self.assertEqual(STAGE15_SEED_BLIND_MAIN, 1653000)
        self.assertEqual(SEED_TRACK1_TEXT_CALIB, 1661000)
        self.assertEqual(SEED_TRACK1_ICL_CALIB, 1662000)
        self.assertEqual(SEED_TRACK1_BLIND_MAIN, 1663000)

        s15_hashes = {
            h
            for r in build_stage15_panels(n_clean_dev=2, n_icl_calib=2, n_blind_main=32)["blind_main"]
            for h in (r.page_pos_sha256, r.page_neg_sha256)
        }
        t1 = build_track1_panels(n_text_calib=8, n_icl_calib=4, n_blind_main=32)
        t1_hashes = {
            h
            for split in ("text_calib", "icl_calib", "blind_main")
            for r in t1[split]
            for h in (r.page_pos_sha256, r.page_neg_sha256)
        }
        self.assertEqual(len(s15_hashes), 64)
        self.assertEqual(len(t1_hashes), (8 + 4 + 32) * 2)
        self.assertTrue(s15_hashes.isdisjoint(t1_hashes))

    def test_nested_307d_lift_left_inverse_and_within_column_power_only(self) -> None:
        g_max = build_nested_generator_matrix(307, seed=SEED_NESTED_RAW)
        self.assertEqual(tuple(g_max.shape), (2560, 307))
        for h in (896, 2048):
            self.assertTrue(torch.equal(g_max[:h, :], build_nested_generator_matrix(307, seed=SEED_NESTED_RAW)[:h, :]))

        panels = build_track1_panels(n_text_calib=2, n_icl_calib=2, n_blind_main=32, snr_db=10.0)
        blind = panels["blind_main"]
        meta = AcquisitionMetadata(sample_rate_hz=8e6, valid_samples=PAGE_SAMPLES, is_calibrated=False)
        pos_pages = np.stack([r.page_pos for r in blind], axis=0)
        neg_pages = np.stack([r.page_neg for r in blind], axis=0)

        shapes_seen: list[tuple[int, ...]] = []
        for h in (896, 2048, 2560):
            q_h = build_nested_orthogonal_matrix(h, 307, seed=SEED_NESTED_RAW)
            gram = q_h.transpose(0, 1) @ q_h
            ortho_err = float(torch.linalg.matrix_norm(gram - torch.eye(307), ord=2).item())
            self.assertLess(ortho_err, 1e-5)

            lift = NestedOrthogonalLift(hidden_size=h, beta_h=0.015, beta_scale_mode="native_embed_rms")
            self.assertLess(lift.isometry_error()["max"], 1e-5)

            full_pos = lift(pos_pages, meta, ablation_mode="full", out_dtype=torch.float32)
            full_neg = lift(neg_pages, meta, ablation_mode="full", out_dtype=torch.float32)
            shapes_seen.append(tuple(full_pos.shape))
            self.assertEqual(tuple(full_pos.shape), (32, TOTAL_PAGE_TOKENS, h))

            rec_pos = lift.reconstruct_raw_from_embeddings(full_pos).numpy()
            rec_neg = lift.reconstruct_raw_from_embeddings(full_neg).numpy()
            ok = sum(
                raw_cross_burst_im(rec_pos[i], r.start_a, r.start_b, r.burst_len) > 0.0
                and raw_cross_burst_im(rec_neg[i], r.start_a, r.start_b, r.burst_len) < 0.0
                for i, r in enumerate(blind)
            )
            self.assertEqual(ok, 32)

            pow_pos = lift(pos_pages, meta, ablation_mode="power_only", out_dtype=torch.float32)
            pow_neg = lift(neg_pages, meta, ablation_mode="power_only", out_dtype=torch.float32)
            for i in range(32):
                self.assertEqual(pow_pos[i].numpy().tobytes(), pow_neg[i].numpy().tobytes())

        self.assertEqual(len(set(shapes_seen)), 3)

    def test_mcnemar_edge_cases_holm_and_verdict_logic(self) -> None:
        # 0 discordant -> p = 1.0
        same = [True] * 20 + [False] * 12
        res_same = paired_contingency_and_mcnemar(same, same)
        self.assertEqual(res_same["discordant"], 0)
        self.assertEqual(res_same["mcnemar_p_two_sided"], 1.0)

        # Balanced discordant n10 == n01 -> p = 1.0
        a_bal = [True] * 5 + [False] * 5 + [True] * 22
        b_bal = [False] * 5 + [True] * 5 + [True] * 22
        res_bal = paired_contingency_and_mcnemar(a_bal, b_bal)
        self.assertEqual((res_bal["a_only_n10"], res_bal["b_only_n01"]), (5, 5))
        self.assertEqual(res_bal["mcnemar_p_two_sided"], 1.0)

        # One-sided extreme n10=0, n01=16 -> 2 * 0.5^16
        a_ext = [False] * 16 + [True] * 16
        b_ext = [True] * 32
        res_ext = paired_contingency_and_mcnemar(a_ext, b_ext)
        self.assertEqual(res_ext["net_win_b_minus_a"], 16)
        self.assertAlmostEqual(res_ext["mcnemar_p_two_sided"], 2.0 * (0.5**16), places=12)

        # Holm step-down monotonicity
        adj = holm_bonferroni({"c1": 0.004, "c2": 0.02, "c3": 0.03})
        self.assertAlmostEqual(adj["c1"], 0.012, places=12)
        self.assertAlmostEqual(adj["c2"], 0.04, places=12)
        self.assertAlmostEqual(adj["c3"], 0.04, places=12)

        # Verdict logic: A fails 0b while B/C pass 0a & 0b -> TEXT_OR_DIAGNOSTIC_CONTRAST_ONLY
        reports = {
            "A": {
                "n_roots": 32,
                "gate0a_strict": 32,
                "gate0b_strict": 0,
                "raw_witness_ok": 32,
                "proj_witness_ok": 32,
                "power_clean": True,
                "primary_strict": 0,
                "primary_root_passes": [False] * 32,
            },
            "B": {
                "n_roots": 32,
                "gate0a_strict": 32,
                "gate0b_strict": 32,
                "raw_witness_ok": 32,
                "proj_witness_ok": 32,
                "power_clean": True,
                "primary_strict": 30,
                "primary_root_passes": [True] * 30 + [False] * 2,
            },
            "C": {
                "n_roots": 32,
                "gate0a_strict": 32,
                "gate0b_strict": 32,
                "raw_witness_ok": 32,
                "proj_witness_ok": 32,
                "power_clean": True,
                "primary_strict": 31,
                "primary_root_passes": [True] * 31 + [False],
            },
        }
        verdict = evaluate_track1_verdict(reports)
        self.assertEqual(verdict["verdict"], "TEXT_OR_DIAGNOSTIC_CONTRAST_ONLY")

    def test_gate0d_non_native_segregation(self) -> None:
        self.assertEqual(set(HOST_COLUMNS.keys()), {"A", "B", "C"})
        adapter = build_mock_host_adapter("A")
        panels = build_track1_panels(n_text_calib=2, n_icl_calib=2, n_blind_main=4, snr_db=10.0)
        locked_0b = calibrate_gate0b_on_calib_pool(adapter, panels["text_calib"])
        blind = panels["blind_main"]
        rec_pos = np.stack([r.page_pos for r in blind], axis=0)
        rec_neg = np.stack([r.page_neg for r in blind], axis=0)
        g0d = evaluate_gate0d_external_bridge(
            adapter,
            blind_roots=blind,
            reconstructed_pos=rec_pos,
            reconstructed_neg=rec_neg,
            locked_0b_spec=locked_0b,
        )
        self.assertFalse(g0d["is_native_iq_score"])
        self.assertFalse(g0d["is_strict_upper_bound"])
        self.assertFalse(g0d["0d_numeric"]["is_native_iq_score"])
        self.assertFalse(g0d["0d_semantic"]["is_native_iq_score"])

        # Admission check ignores 0d and stays unadmitted when gate0b fails
        adm = evaluate_column_admission(
            gate0a_strict=32,
            gate0b_strict=0,
            raw_witness_ok=32,
            proj_witness_ok=32,
            power_clean=True,
            n_roots=32,
        )
        self.assertFalse(adm["text_and_interface_admitted"])


class TestTrack2Stage3BBlackBoxContract(unittest.TestCase):
    def test_strict_raw_only_68_token_non_support_perturbation_invariance(self) -> None:
        root = build_phase_ring_root(split="blind", root_index=0, seed=1673000, snr_db=10.0)
        unq_slot = root.slots_by_role[root.unqueried_role]
        unq_blocks = list(range(unq_slot.block_start, unq_slot.block_start + BURST_BLOCKS))
        rand_bridge = SharedRank32ResidualBridge307(seed=16499, zero_init_up=False)

        # Mutate an out-of-block single sample as well as the full unqueried 3rd burst
        free_blocks = [
            b
            for b in range(64)
            if not any(s.block_start <= b < s.block_start + BURST_BLOCKS for s in root.slots_by_role.values())
        ]
        mut_blk = free_blocks[0]
        iq_single_mut = root.page_pos.copy()
        iq_single_mut[mut_blk * 128 + 17] = np.complex64(1.25 - 0.75j)

        for h in (896, 2048, 2560):
            fe = StrictRawOnlyFrontend(hidden_size=h, beta_H=0.015, ablation_mode="raw_only")
            emb_full = fe(root.page_pos)
            self.assertEqual(tuple(emb_full.shape), (1, RAW_ONLY_TOTAL_TOKENS, h))
            self.assertEqual(RAW_ONLY_TOTAL_TOKENS, NUM_RAW_TOKENS + NUM_META_TOKENS)

            # All 4 constant meta tokens are invariant to data (zero page vs signal page)
            _, meta_sig = fe.encode_features(root.page_pos)
            _, meta_zero = fe.encode_features(np.zeros(PAGE_SAMPLES, dtype=np.complex64))
            self.assertEqual(meta_sig.numpy().tobytes(), meta_zero.numpy().tobytes())

            audit_unq = audit_non_support_invariance(
                fe,
                root.page_pos,
                root.page_pos_unq_mut,
                perturbed_blocks=unq_blocks,
                bridge=rand_bridge,
            )
            self.assertTrue(audit_unq["passed"])
            self.assertEqual(audit_unq["raw_307d_max_abs_diff"], 0.0)
            self.assertEqual(audit_unq["lifted_raw_max_abs_diff"], 0.0)
            self.assertEqual(audit_unq["lifted_meta_max_abs_diff"], 0.0)
            self.assertTrue(audit_unq["lifted_meta_bytes_identical"])

            audit_single = audit_non_support_invariance(
                fe,
                root.page_pos,
                iq_single_mut,
                perturbed_blocks=[mut_blk],
                bridge=rand_bridge,
            )
            self.assertTrue(audit_single["passed"])
            self.assertEqual(audit_single["lifted_raw_max_abs_diff"], 0.0)

    def test_3_burst_phase_ring_twin_and_pi_pair_abstention_segregation(self) -> None:
        panels = build_phase_ring_panels(n_fit=8, n_calib=4, n_blind=8, snr_db=10.0)
        train_spacings = {d for r in (panels["fit"] + panels["calib"]) for d in r.block_spacings_all_pairs}
        blind_spacings = {d for r in panels["blind"] for d in r.block_spacings_all_pairs}
        self.assertTrue(train_spacings.isdisjoint(blind_spacings))
        self.assertTrue(all(d in D_TRAIN_SPACINGS for r in panels["fit"] for d in r.block_spacings_consecutive))
        self.assertTrue(all(d in D_TEST_SPACINGS for r in panels["blind"] for d in r.block_spacings_consecutive))

        for r in panels["blind"]:
            self.assertTrue(r.pointwise_power_exact_equal)
            self.assertTrue(exact_pointwise_power_equal(r.page_pos, r.page_neg))

            s0 = r.slots_by_role["b_0"].sample_start
            sm = r.slots_by_role["b_mid"].sample_start
            sp = r.slots_by_role["b_pi"].sample_start
            # Twin flips ONLY b_mid_pos <-> b_mid_neg; b_0 and b_pi are byte-identical
            self.assertEqual(r.page_pos[s0 : s0 + BURST_LEN].tobytes(), r.page_neg[s0 : s0 + BURST_LEN].tobytes())
            self.assertEqual(r.page_pos[sp : sp + BURST_LEN].tobytes(), r.page_neg[sp : sp + BURST_LEN].tobytes())
            self.assertTrue(np.array_equal(r.page_neg[sm : sm + BURST_LEN], -r.page_pos[sm : sm + BURST_LEN]))

            # Both adjacent pairs invert +-pi/2 cleanly across twins and direction reversals
            for u_s, v_s in ((s0, sm), (sm, sp)):
                im_p = ring_raw_cross_burst_im(r.page_pos, u_s, v_s)
                im_n = ring_raw_cross_burst_im(r.page_neg, u_s, v_s)
                im_p_rev = ring_raw_cross_burst_im(r.page_pos, v_s, u_s)
                self.assertNotEqual(im_p, 0.0)
                self.assertLess(im_p * im_n, 0.0)
                self.assertLess(im_p * im_p_rev, 0.0)

        # Binary queries exclude (b_0, b_pi); abstention queries strictly segregate (b_0, b_pi)
        binary_q = build_root_queries(panels["blind"], mode="strict_10")
        self.assertEqual(len(binary_q), 8 * 10)
        for q in binary_q:
            self.assertTrue(q.is_binary_identifiable)
            self.assertNotEqual({q.u_role, q.v_role}, {"b_0", "b_pi"})
            self.assertIn(q.truth_letter, ("A", "B"))

        abstain_q = build_abstention_pi_queries(panels["blind"])
        self.assertEqual(len(abstain_q), 8 * 2)
        for q in abstain_q:
            self.assertFalse(q.is_binary_identifiable)
            self.assertEqual({q.u_role, q.v_role}, {"b_0", "b_pi"})
            self.assertEqual(q.truth_sign, "ABSTAIN_PI_DIFF")
            self.assertEqual(q.truth_letter, "ABSTAIN")

    def test_19648_bridge_invariance_power_only_guarantee_and_text_bypass(self) -> None:
        bridge = SharedRank32ResidualBridge307()
        self.assertEqual(BRIDGE_PARAM_COUNT, 19648)
        self.assertEqual(bridge.param_count(), 19648)

        # FP32 retention under bfloat16 cast
        bridge.to(dtype=torch.bfloat16)
        self.assertEqual(bridge.W_down.dtype, torch.float32)
        self.assertEqual(bridge.W_up.dtype, torch.float32)

        z_in = torch.randn((2, 64, 307), dtype=torch.float32)
        self.assertTrue(torch.equal(bridge(z_in), z_in))  # step-0 exact identity

        for h in (896, 2048, 2560):
            q_h = build_nested_orthogonal_matrix(h, 307, seed=SEED_NESTED_RAW)
            emb = bridge.lift_to_host(z_in, q_h, beta_H=0.015, host_dtype=torch.bfloat16)
            self.assertEqual(tuple(emb.shape), (2, 64, h))
            self.assertEqual(emb.dtype, torch.bfloat16)
            self.assertEqual(bridge.param_count(), 19648)

        # power_only mathematical 0/N guarantee
        root = build_phase_ring_root(split="blind", root_index=2, seed=1673002, snr_db=10.0)
        fe_pow = StrictRawOnlyFrontend(hidden_size=896, beta_H=0.015, ablation_mode="power_only")
        rand_bridge = SharedRank32ResidualBridge307(seed=16477, zero_init_up=False)
        soft = StaticSoftTokens307()
        with torch.no_grad():
            soft.tokens.normal_(std=0.1)
            emb_pos = fe_pow(root.page_pos, bridge=rand_bridge, soft_tokens=soft)
            emb_neg = fe_pow(root.page_neg, bridge=rand_bridge, soft_tokens=soft)
        self.assertEqual(emb_pos.detach().numpy().tobytes(), emb_neg.detach().numpy().tobytes())

        # Identical predictions on both twins fail strict root evaluation (0/1)
        q_pos = build_root_queries([root], mode="strict_10")
        forced_same_records = [
            {
                "root_id": q.root_id,
                "query_kind": q.query_kind,
                "sign": q.sign,
                "direction": q.direction,
                "presentation": q.presentation,
                "truth_letter": q.truth_letter,
                "parsed": "A",
                "legal": True,
                "forced_pred": "A",
                "logit_a": 1.0,
                "logit_b": 0.0,
                "thinking_tokens_leaked": 0,
            }
            for q in q_pos
        ]
        summary = summarize_strict_root_records(forced_same_records)
        self.assertEqual(summary["n_roots"], 1)
        self.assertEqual(summary["strict_free_roots"], 0)

        # Pure-text bitwise bypass
        tok = MockTokenizer()
        model = MockCausalLM(hidden_size=320, num_layers=2).eval()
        for p in model.parameters():
            p.requires_grad_(False)
        prompts = ["What is the phase sign? Answer:", "Control pure text prompt 2."]
        ref_snaps = capture_pure_text_snapshots(model, tok, prompts)
        bypass = verify_text_bypass_bitwise_exact(model, tok, prompts, reference_snapshots=ref_snaps)
        self.assertTrue(bypass["passed"])
        self.assertEqual(bypass["max_abs_diff"], 0.0)
        self.assertTrue(bypass["logits_bytes_identical"])
        self.assertTrue(bypass["cache_bytes_identical"])


class TestTrack3LV5BlackBoxContract(unittest.TestCase):
    def test_track3_isolated_bench_matches_spec_section_6_gates(self) -> None:
        bench_path = REPO_ROOT / "research/stage16_three_tracks/results/track3_lv5_isolated_bench.json"
        bench = json.loads(bench_path.read_text(encoding="utf-8"))

        self.assertTrue(bench["all_track3_gates_passed"])
        self.assertFalse(bench["is_hardware_rf"])
        self.assertIsNone(bench["rf_energy_joules"])

        # Hardware probe honesty
        for drv_key in ("pluto", "usrp"):
            probe = bench["hardware_probe"][drv_key]
            self.assertFalse(probe["attached"])
            self.assertEqual(probe["status"], "NO_HARDWARE_SDR_ATTACHED")
            self.assertIsNone(probe["rf_energy_joules"])

        # 6/6 fault-injection fail-closed checks
        faults = bench["fault_injection_audits"]
        self.assertTrue(faults["all_6_fault_modes_passed"])
        self.assertEqual(faults["fault_modes_tested"], 6)
        expected_modes = {
            "missing_or_late_seal_ack": "AUDIT_FAIL_OUT_OF_ORDER_ACK",
            "bit_budget_overrun": "AUDIT_FAIL_BIT_BUDGET_EXCEEDED",
            "frame_crc_or_drop": "AUDIT_FAIL_BAD_FRAME",
            "duplicate_root_retrigger": "AUDIT_FAIL_RETRIGGER_VIOLATION",
            "old_tape_smuggle": "AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE",
            "unauthorized_path_access": "AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS",
        }
        for mode_name, exp_code in expected_modes.items():
            entry = faults["modes"][mode_name]
            self.assertEqual(entry["expected_code"], exp_code)
            self.assertTrue(entry["rejected_fail_closed"])

        # Stage 1 calibration pilot (300-500 roots)
        cal = bench["stage1_calibration_pilot"]
        self.assertTrue(300 <= cal["n_calib"] <= 500)
        self.assertEqual(cal["locked_formal_n_raw"], 4000)
        self.assertEqual(set(cal["regimes"].keys()), {"q=0.02", "q=0.10", "q=0.25"})

        # Stage 2 formal bench (N=4,000 per regime, Holm directional + q=0.10 TOST [-0.02, +0.02])
        formal = bench["stage2_formal_bench"]
        self.assertTrue(formal["all_formal_checks_passed"])
        self.assertEqual(formal["n_formal_per_regime"], 4000)
        self.assertEqual(formal["primary_q_grid"], [0.02, 0.1, 0.25])
        self.assertTrue(all(formal["checks"].values()))

        t_02 = formal["holm_adjusted_directional_tests"]["q0p02_2bp1_gt_3b"]
        self.assertGreater(t_02["delta_mean"], 0.0)
        self.assertTrue(t_02["holm_significant_0p05"])
        self.assertLess(t_02["p_value_holm"], 0.05)

        t_25 = formal["holm_adjusted_directional_tests"]["q0p25_3b_gt_2bp1"]
        self.assertLess(t_25["delta_mean"], 0.0)
        self.assertTrue(t_25["holm_significant_0p05"])
        self.assertLess(t_25["p_value_holm"], 0.05)

        tost = formal["q0p10_tost_equivalence"]
        self.assertEqual(tost["margin"], [-0.02, 0.02])
        self.assertLess(tost["p_tost"], 0.05)
        self.assertTrue(tost["equivalent_declared"])

        for q_key in ("q=0.02", "q=0.10", "q=0.25"):
            reg = formal["regimes"][q_key]
            self.assertEqual(reg["n_roots"], 4000)
            iso = reg["os_isolation_metadata"]
            self.assertEqual(iso["execution_mode"], "4_process_os_subprocess_isolated")
            self.assertTrue(iso["all_subprocesses_zero_exit"])
            self.assertTrue(reg["quarantined_arms"]["external_soft_archive_mrc"]["quarantined"])
            self.assertFalse(reg["quarantined_arms"]["external_soft_archive_mrc"]["strict_bit_compliant"])


class TestM4ModelOpsAndHygiene(unittest.TestCase):
    def test_pinned_model_manifest_and_no_t4_fallback(self) -> None:
        expected = {
            "A": ("Qwen/Qwen2.5-0.5B-Instruct", "7ae557604adf67be50417f59c2c2f167def9a775", 896, 24),
            "B": ("Qwen/Qwen2.5-3B-Instruct", "aa8e72537993ba99e69dfaafa59ed015b17504d1", 2048, 36),
            "C": ("Qwen/Qwen3.5-4B", "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a", 2560, 32),
        }
        for col, (repo_id, rev, hs, nl) in expected.items():
            man = mm.get_model_manifest(col)
            self.assertEqual(man.repo_id, repo_id)
            self.assertEqual(man.revision, rev)
            self.assertEqual(man.hidden_size, hs)
            self.assertEqual(man.num_layers, nl)
            for fspec in man.files:
                self.assertRegex(fspec.sha256, r"^[0-9a-f]{64}$")
                self.assertGreater(fspec.size_bytes, 0)

        # Exact SPEC §7.1 weight/tokenizer digests
        c_files = {f.filename: f for f in mm.get_model_manifest("C").files}
        self.assertEqual(
            c_files["model.safetensors-00001-of-00002.safetensors"].sha256,
            "26a93f066e1916adb13453dae5a0c707c0fbc71299ed98779571a907b8e74c61",
        )
        self.assertEqual(
            c_files["model.safetensors-00002-of-00002.safetensors"].sha256,
            "cb544bd9bfae93dc59b0f22b292f5933573854a7f9b97835c67060d7d910e188",
        )
        self.assertEqual(
            c_files["tokenizer.json"].sha256,
            "5f9e4d4901a92b997e463c1f46055088b6cca5ca61a6522d1b9f64c4bb81cb42",
        )

        # No T4 FP16 fallback in Colab launcher
        self.assertEqual(EXIT_BF16_UNAVAILABLE, 75)
        pool_names = [label for label, _flags, _w in launcher.BF16_POOLS]
        for label in pool_names:
            self.assertNotIn("T4", label.upper())
        for _label, flags, _w in launcher.BF16_POOLS:
            self.assertNotIn("T4", " ".join(flags).upper())

        with tempfile.TemporaryDirectory() as td:
            rc = launcher.main(["--dry-run", "--out-dir", td])
            self.assertEqual(rc, 0)
            plan = json.loads((Path(td) / "colab_dry_run_plan.json").read_text(encoding="utf-8"))
            self.assertTrue(plan["t4_fp16_forbidden"])
            self.assertEqual(plan["exit_bf16_unavailable"], 75)

    def test_pure_lf_and_zero_hygiene_violations_across_stage15_and_stage16(self) -> None:
        roots = (
            REPO_ROOT / "research/stage15_track_ca",
            REPO_ROOT / "research/stage16_three_tracks",
        )
        checked = 0
        for root in roots:
            self.assertTrue(root.is_dir(), f"Missing directory: {root}")
            for p in sorted(root.rglob("*")):
                if not p.is_file() or "__pycache__" in p.parts or p.suffix == ".pyc":
                    continue
                rel = p.relative_to(REPO_ROOT).as_posix()
                if p.suffix.lower() not in BINARY_SUFFIXES:
                    raw = p.read_bytes()
                    self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {rel}")
                    self.assertNotIn(b"\r\n", raw, f"CRLF line ending in {rel}")
                scan_file_hygiene(REPO_ROOT, rel)
                checked += 1
        self.assertGreater(checked, 40)


if __name__ == "__main__":
    unittest.main()
