"""Fast single-thread CPU unit & control tests for `research/stage22_circuit_probe`."""
from __future__ import annotations

import json
import math
from pathlib import Path
import tempfile
import unittest

import numpy as np
import torch
import torch.nn.functional as F

torch.set_num_threads(1)

from research.stage22_circuit_probe import (
    QWEN35_4B_FULL_ATTN_LAYERS,
    QWEN35_4B_FULL_ATTN_LAYER_SET,
    QWEN35_4B_GDN_LAYERS,
    QWEN35_4B_NUM_LAYERS,
)
from research.stage22_circuit_probe.two_hop_circuit_probe import (
    LAYER_TYPE_FA,
    LAYER_TYPE_GDN,
    HybridQwen35MockModel,
    TwoHopSpanMap,
    analyze_matrix_spectrum,
    assert_finite_json,
    build_two_hop_counterfactual_quads,
    canonicalize_cf_view,
    classify_circuit_probe_verdict,
    clopper_pearson_one_sided_bounds,
    compute_attention_head_attribution,
    compute_head_ablation_sensitivity,
    encode_quads_to_tensors,
    exact_mcnemar_test,
    gini_coefficient,
    main as probe_main,
    probe_gdn_recurrent_states,
    profile_model_gradient_energy,
    profile_receipt_gradient_energy,
    roots_from_s22a_v2_items,
    run_causal_activation_patching,
    run_full_mock_probe,
    solve_two_hop_vars,
)

PKG_ROOT = Path(__file__).resolve().parents[1]


class TestCircuitProbeSuite(unittest.TestCase):
    def test_01_topology_stats_and_cf_quad_algebra(self) -> None:
        self.assertEqual(QWEN35_4B_NUM_LAYERS, 32)
        self.assertEqual(len(QWEN35_4B_FULL_ATTN_LAYERS), 8)
        self.assertEqual(len(QWEN35_4B_GDN_LAYERS), 24)
        self.assertEqual(set(QWEN35_4B_FULL_ATTN_LAYERS) | set(QWEN35_4B_GDN_LAYERS), set(range(32)))
        self.assertEqual(set(QWEN35_4B_FULL_ATTN_LAYERS) & set(QWEN35_4B_GDN_LAYERS), set())

        self.assertEqual(canonicalize_cf_view("T12"), "T1&T2")
        self.assertEqual(canonicalize_cf_view("t1&t2"), "T1&T2")
        with self.assertRaises(ValueError):
            canonicalize_cf_view("INVALID_OP")

        # Exact Clopper-Pearson 1-sided 95% upper bounds matching Helium-16 table
        _, u4 = clopper_pearson_one_sided_bounds(0, 4, alpha=0.05)
        _, u64 = clopper_pearson_one_sided_bounds(0, 64, alpha=0.05)
        _, u128 = clopper_pearson_one_sided_bounds(0, 128, alpha=0.05)
        self.assertAlmostEqual(u4, 0.5271, places=3)
        self.assertAlmostEqual(u64, 0.0457, places=3)
        self.assertAlmostEqual(u128, 0.0231, places=3)

        mc = exact_mcnemar_test(6, 0)
        self.assertAlmostEqual(mc["p_one_sided_greater"], 1.0 / 64.0, places=10)
        self.assertAlmostEqual(mc["p_two_sided"], 2.0 / 64.0, places=10)

        self.assertAlmostEqual(gini_coefficient([1.0, 1.0, 1.0, 1.0]), 0.0, places=9)
        self.assertGreater(gini_coefficient([0.0, 0.0, 0.0, 10.0]), 0.7)

        quads = build_two_hop_counterfactual_quads(n_roots=24, seed=22100)
        self.assertEqual(len(quads), 24)
        self.assertTrue(any(q.get("CLEAN").is_b_eq_2 for q in quads))
        self.assertEqual(sum(1 for q in quads if q.structural_class == "four_distinct"), 12)
        self.assertEqual(sum(1 for q in quads if q.structural_class == "shared_node"), 12)
        for q in quads:
            c, t1, t2, t12 = q.get("CLEAN"), q.get("T1"), q.get("T2"), q.get("T1&T2")
            self.assertNotEqual(t1.truth["a"], c.truth["a"])
            self.assertEqual(t1.truth["b"], c.truth["b"])
            self.assertEqual(t2.truth["a"], c.truth["a"])
            self.assertNotEqual(t2.truth["b"], c.truth["b"])
            self.assertNotEqual(t12.truth["a"], c.truth["a"])
            self.assertNotEqual(t12.truth["b"], c.truth["b"])
            recomputed = solve_two_hop_vars(c.phases, c.e1, c.e2, c.delta, c.option_map)
            self.assertEqual(recomputed, c.truth)

    def test_02_gradient_energy_profiler_full_and_sparse_receipt(self) -> None:
        # Full 32-layer live autograd profile
        span_map = TwoHopSpanMap()
        quads = build_two_hop_counterfactual_quads(n_roots=8, seed=22101)
        model = HybridQwen35MockModel(d_model=64, span_map=span_map, circuit_mode="grounded", seed=22101)
        model.train()
        model.zero_grad(set_to_none=True)
        batch = encode_quads_to_tensors(quads, "CLEAN", span_map)
        out = model(batch["inputs_embeds"])
        loss = sum(F.cross_entropy(out[v], batch[v]) for v in ("a", "b", "s", "r", "L")) / 5.0
        loss.backward()

        prof = profile_model_gradient_energy(model.layers, source_label="unit_test")
        assert_finite_json(prof)
        self.assertTrue(prof["is_full_32_layer_profile"])
        self.assertEqual(prof["missing_layers"], [])
        self.assertEqual(prof["by_layer_type"][LAYER_TYPE_GDN]["observed_count"], 24)
        self.assertEqual(prof["by_layer_type"][LAYER_TYPE_FA]["observed_count"], 8)
        g_share = prof["by_layer_type"][LAYER_TYPE_GDN]["energy_share_ratio_of_sums"]
        f_share = prof["by_layer_type"][LAYER_TYPE_FA]["energy_share_ratio_of_sums"]
        self.assertAlmostEqual(g_share + f_share, 1.0, places=9)
        self.assertTrue(prof["l7_over_l31"]["available"])
        self.assertGreater(prof["l7_over_l31"]["temporal_rms_ratio"], 1.0)
        self.assertGreater(prof["early_cluster"]["energy_share_ratio_of_sums"], 0.50)

        # Sparse 8-FA-layer receipt modeled on Stage 22 A-D0R receipts (MUST NOT fabricate GDN!)
        sparse_receipt = {
            "history": [
                {
                    "step": 255,
                    "nonfinite_grad_count": 0,
                    "grad_norm_by_layer": {
                        "3": 0.40, "7": 0.80, "11": 0.30, "15": 0.40,
                        "19": 0.20, "23": 0.10, "27": 0.10, "31": 0.04,
                    },
                },
                {
                    "step": 256,
                    "nonfinite_grad_count": 0,
                    "grad_norm_by_layer": {
                        "3": 0.40, "7": 0.80, "11": 0.30, "15": 0.40,
                        "19": 0.20, "23": 0.10, "27": 0.10, "31": 0.04,
                    },
                },
            ]
        }
        sp = profile_receipt_gradient_energy(sparse_receipt, step_window=(255, 256))
        assert_finite_json(sp)
        self.assertFalse(sp["is_full_32_layer_profile"])
        self.assertEqual(len(sp["observed_layers"]), 8)
        self.assertEqual(len(sp["missing_layers"]), 24)
        self.assertIsNone(sp["by_layer_type"][LAYER_TYPE_GDN]["total_energy"])
        self.assertIsNone(sp["gdn_vs_full_attn_energy_ratio"])
        self.assertAlmostEqual(sp["l7_over_l31"]["mean_norm_ratio"], 20.0, places=9)
        self.assertAlmostEqual(sp["l7_over_l31"]["temporal_rms_ratio"], 20.0, places=9)
        self.assertAlmostEqual(sp["l7_over_l31"]["energy_ratio"], 400.0, places=9)
        self.assertTrue(sp["l7_over_l31"]["exceeds_10x_rms"])

        # Non-finite gradient must fail closed
        bad_mod = torch.nn.Linear(4, 4, bias=False)
        bad_mod.weight.grad = torch.full_like(bad_mod.weight, float("nan"))
        with self.assertRaises(ValueError):
            profile_model_gradient_energy([bad_mod], full_attn_layers=frozenset())

    def test_03_attention_head_attribution_and_ablation(self) -> None:
        span_map = TwoHopSpanMap()
        quads = build_two_hop_counterfactual_quads(n_roots=8, seed=22102)
        model = HybridQwen35MockModel(d_model=64, span_map=span_map, circuit_mode="grounded", seed=22102)
        model.train()
        model.zero_grad(set_to_none=True)
        model.set_capture_attn(True)
        batch = encode_quads_to_tensors(quads, "CLEAN", span_map)
        out = model(batch["inputs_embeds"])
        loss = (F.cross_entropy(out["a"], batch["a"]) + F.cross_entropy(out["b"], batch["b"])) * 0.5
        loss.backward()

        attns = model.get_captured_attns()
        g_attns = {k: v.grad for k, v in attns.items() if v.grad is not None}
        attr = compute_attention_head_attribution(attns, span_map, grad_attn_by_layer=g_attns)
        assert_finite_json(attr)
        self.assertTrue(attr["has_grad_attribution"])
        self.assertEqual(attr["n_full_attn_layers_probed"], 8)
        self.assertEqual(attr["n_heads_total"], 32)

        top_h1 = attr["top_hop1_heads"][0]
        top_h2 = attr["top_hop2_heads"][0]
        top_relay = attr["top_relay_heads"][0]
        self.assertEqual((top_h1["layer_idx"], top_h1["head_idx"]), (7, 0))
        self.assertEqual(top_h1["role"], "hop1_retriever")
        self.assertGreater(top_h1["mass_hop1"], 0.85)
        self.assertEqual((top_h2["layer_idx"], top_h2["head_idx"]), (11, 1))
        self.assertEqual(top_h2["role"], "hop2_retriever")
        self.assertGreater(top_h2["mass_hop2"], 0.85)
        self.assertEqual((top_relay["layer_idx"], top_relay["head_idx"]), (15, 2))
        self.assertEqual(top_relay["role"], "relay_a_to_b")

        # Causal head-ablation cross-check
        model.set_capture_attn(False)
        abl = compute_head_ablation_sensitivity(model, batch, [(7, 0), (11, 1)])
        drop_h1 = abl[0]
        drop_h2 = abl[1]
        self.assertGreater(drop_h1["gold_logit_drop_a"], 1.0)
        self.assertLess(abs(drop_h1["gold_logit_drop_b"]), 0.25)
        self.assertGreater(drop_h2["gold_logit_drop_b"], 1.0)
        self.assertLess(abs(drop_h2["gold_logit_drop_a"]), 0.25)

        # Fail-closed validation: reject GDN layer index and bad attention sums
        dummy_attn = torch.full((1, 2, 24, 24), 1.0 / 24.0)
        with self.assertRaises(ValueError):
            compute_attention_head_attribution({0: dummy_attn}, span_map)
        with self.assertRaises(ValueError):
            compute_attention_head_attribution({7: dummy_attn * 2.0}, span_map)

    def test_04_causal_patching_grounded_vs_negative_controls(self) -> None:
        span_map = TwoHopSpanMap()
        quads = build_two_hop_counterfactual_quads(n_roots=16, seed=22103)

        # Positive control: grounded factored 2-hop circuit
        m_ok = HybridQwen35MockModel(d_model=64, span_map=span_map, circuit_mode="grounded", seed=22103)
        p_a = run_causal_activation_patching(m_ok, m_ok.layers, quads, span_map, patch_site="pos_a")
        p_b = run_causal_activation_patching(m_ok, m_ok.layers, quads, span_map, patch_site="pos_b")
        v_ok = classify_circuit_probe_verdict(p_a)
        assert_finite_json(p_a)
        assert_finite_json(v_ok)
        self.assertEqual(v_ok["status"], "PASS_CAUSAL_FACTORED_TWO_HOP")
        self.assertTrue(v_ok["passed"])
        self.assertEqual(v_ok["t1_flip_a"], 1.0)
        self.assertEqual(v_ok["t1_flip_s"], 1.0)
        self.assertEqual(v_ok["t1_flip_r"], 1.0)
        self.assertEqual(v_ok["t1_flip_L"], 1.0)
        self.assertEqual(v_ok["t1_non_target_b_corrupt"], 0.0)
        self.assertEqual(v_ok["t12_pos_a_b_leak"], 0.0)

        # Patching pos_a on T1&T2 MUST hit factored partial-composition s=(a_donor+b_clean)%4!
        t12_peak = p_a["by_donor_view"]["T1&T2"]["per_layer"][str(p_a["by_donor_view"]["T1&T2"]["peak_layer_a"])]
        self.assertEqual(t12_peak["by_var"]["a"]["flip_to_donor_rate"], 1.0)
        self.assertEqual(t12_peak["by_var"]["b"]["flip_to_donor_rate"], 0.0)
        self.assertEqual(t12_peak["by_var"]["s"]["flip_to_factored_rate"], 1.0)
        self.assertEqual(t12_peak["by_var"]["r"]["flip_to_factored_rate"], 1.0)
        self.assertEqual(t12_peak["by_var"]["L"]["flip_to_factored_rate"], 1.0)

        # Patching pos_b on T2 flips b, s, r, L while keeping a clean!
        t2_b_peak = p_b["by_donor_view"]["T2"]["per_layer"][str(p_b["by_donor_view"]["T2"]["peak_layer_b"])]
        self.assertEqual(t2_b_peak["by_var"]["b"]["flip_to_donor_rate"], 1.0)
        self.assertEqual(t2_b_peak["by_var"]["s"]["flip_to_donor_rate"], 1.0)
        self.assertEqual(t2_b_peak["by_var"]["a"]["non_target_corrupt_rate"], 0.0)

        # Negative control 1: memorizer ignores signal evidence -> fail-closed
        m_mem = HybridQwen35MockModel(d_model=64, span_map=span_map, circuit_mode="memorizer", seed=22103)
        p_mem = run_causal_activation_patching(m_mem, m_mem.layers, quads, span_map, patch_site="pos_a")
        v_mem = classify_circuit_probe_verdict(p_mem)
        self.assertFalse(v_mem["passed"])
        self.assertEqual(v_mem["status"], "CIRCUIT_UNGROUNDED_OR_PRIOR_BOUND")
        self.assertEqual(v_mem["t1_flip_a"], 0.0)

        # Negative control 2: suffix shortcut flips a but breaks s/r/L chain -> fail-closed
        m_sc = HybridQwen35MockModel(d_model=64, span_map=span_map, circuit_mode="shortcut_suffix", seed=22103)
        p_sc = run_causal_activation_patching(m_sc, m_sc.layers, quads, span_map, patch_site="pos_a")
        v_sc = classify_circuit_probe_verdict(p_sc)
        self.assertFalse(v_sc["passed"])
        self.assertEqual(v_sc["status"], "CIRCUIT_SHORTCUT_BROKEN_CHAIN")
        self.assertEqual(v_sc["t1_flip_a"], 1.0)
        self.assertEqual(v_sc["t1_flip_s"], 0.0)

    def test_05_gdn_state_rank_spectrum_identities_and_orthogonality(self) -> None:
        # Rank-1 analytical identity
        u = torch.tensor([[1.0], [2.0], [-1.0], [0.5]], dtype=torch.float64)
        v = torch.tensor([[3.0, -1.0, 2.0, 0.0]], dtype=torch.float64)
        sp_r1 = analyze_matrix_spectrum(u @ v)
        self.assertFalse(sp_r1["is_degenerate"])
        self.assertAlmostEqual(sp_r1["shannon_effective_rank"], 1.0, places=9)
        self.assertAlmostEqual(sp_r1["stable_rank"], 1.0, places=9)
        self.assertAlmostEqual(sp_r1["participation_ratio"], 1.0, places=9)
        self.assertEqual(sp_r1["energy_rank_90"], 1)
        self.assertAlmostEqual(sp_r1["top1_energy_frac"], 1.0, places=9)

        # Identity matrix I_8 analytical identity
        sp_id = analyze_matrix_spectrum(torch.eye(8, dtype=torch.float64))
        self.assertAlmostEqual(sp_id["shannon_effective_rank"], 8.0, places=9)
        self.assertAlmostEqual(sp_id["stable_rank"], 8.0, places=9)
        self.assertAlmostEqual(sp_id["participation_ratio"], 8.0, places=9)
        self.assertAlmostEqual(sp_id["top1_energy_frac"], 0.125, places=9)
        self.assertAlmostEqual(sp_id["condition_number_capped"], 1.0, places=9)

        # Zero matrix must stay finite and flag degenerate
        sp_z = analyze_matrix_spectrum(torch.zeros((6, 6), dtype=torch.float64))
        self.assertTrue(sp_z["is_degenerate"])
        self.assertEqual(sp_z["shannon_effective_rank"], 0.0)
        assert_finite_json(sp_z)

        # Reject NaN/Inf fail-closed and reject Full-Attention layer index
        bad = torch.eye(4, dtype=torch.float64)
        bad[0, 0] = float("inf")
        with self.assertRaises(ValueError):
            analyze_matrix_spectrum(bad)
        with self.assertRaises(ValueError):
            probe_gdn_recurrent_states({7: torch.eye(4)})

        # Orthogonal perturbation sanity check
        s0 = torch.zeros((2, 8, 8), dtype=torch.float64)
        s_t1 = torch.zeros((2, 8, 8), dtype=torch.float64)
        s_t2 = torch.zeros((2, 8, 8), dtype=torch.float64)
        s_t1[:, 0, 0] = 2.0
        s_t2[:, 1, 1] = 2.0
        orth_probe = probe_gdn_recurrent_states({0: s0}, states_by_view={"T1": {0: s_t1}, "T2": {0: s_t2}})
        self.assertAlmostEqual(orth_probe["summary"]["mean_t1_vs_t2_abs_fro_cos"], 0.0, places=9)
        self.assertAlmostEqual(orth_probe["summary"]["mean_t1_vs_t2_principal_cos"], 0.0, places=9)

        # Full 24-layer GDN probe inside mock model
        rep = run_full_mock_probe(n_roots=8, seed=22104, circuit_mode="grounded")
        gp = rep["gdn_state_rank_probe"]
        self.assertTrue(gp["is_full_24_gdn_profile"])
        self.assertEqual(len(gp["observed_gdn_layers"]), 24)
        self.assertEqual(gp["missing_gdn_layers"], [])
        self.assertGreater(gp["summary"]["mean_clean_shannon_erank"], 1.0)
        self.assertIn("trajectory", gp["per_layer"]["0"])

    def test_06_determinism_cli_and_s22a_v2_adapter(self) -> None:
        r1 = run_full_mock_probe(n_roots=8, seed=22105, circuit_mode="grounded")
        r2 = run_full_mock_probe(n_roots=8, seed=22105, circuit_mode="grounded")
        self.assertEqual(r1["report_sha256"], r2["report_sha256"])

        with tempfile.TemporaryDirectory() as tmp:
            out_path = Path(tmp) / "probe_report.json"
            rc = probe_main(["--mock", "--n-roots", "8", "--seed", "22105", "--out-json", str(out_path)])
            self.assertEqual(rc, 0)
            raw = out_path.read_bytes()
            self.assertNotIn(b"\r\n", raw)
            parsed = json.loads(raw.decode("utf-8"))
            assert_finite_json(parsed)
            self.assertEqual(parsed["report_sha256"], r1["report_sha256"])

            # Receipt audit CLI roundtrip
            rec_path = Path(tmp) / "mock_receipt.json"
            rec_out = Path(tmp) / "receipt_report.json"
            rec_obj = {"history": [{"step": 1, "grad_norm_by_layer": {str(l): 0.5 for l in QWEN35_4B_FULL_ATTN_LAYERS}}]}
            rec_path.write_text(json.dumps(rec_obj), encoding="utf-8")
            rc2 = probe_main(["--receipt-json", str(rec_path), "--out-json", str(rec_out)])
            self.assertEqual(rc2, 0)
            parsed_rec = json.loads(rec_out.read_text(encoding="utf-8"))
            assert_finite_json(parsed_rec)
            self.assertFalse(parsed_rec["gradient_energy_profile"]["is_full_32_layer_profile"])

        # Optional interoperability check with Stack v2 items (read-only)
        from research.stage22_host_1a_v2.data_s22a_v2 import build_s22a_v2_d0r_manifest

        d0r = build_s22a_v2_d0r_manifest("a_d0r_fit", n_roots=2, random_z4_page_a=True, verify_oracles=False)
        adapted = roots_from_s22a_v2_items(d0r["eval_4view_sum_items"], max_roots=4)
        self.assertGreater(len(adapted), 0)
        for q in adapted:
            self.assertEqual(set(q.views.keys()), {"CLEAN", "T1", "T2", "T1&T2"})

    def test_07_package_hygiene_lf_utf8_no_host_paths(self) -> None:
        # Build checks programmatically without literal host location strings
        win_drv = chr(67) + chr(58) + chr(92)
        nix_usr = chr(47) + "".join(("U", "s", "e", "r", "s")) + chr(47)
        nix_hm = chr(47) + "".join(("h", "o", "m", "e")) + chr(47)
        mail_g = chr(64) + "".join(("g", "m", "a", "i", "l")) + chr(46) + "com"
        mail_o = chr(64) + "".join(("o", "u", "t", "l", "o", "o", "k")) + chr(46) + "com"
        pyc_dir = "__" + "".join(("p", "y", "c", "a", "c", "h", "e")) + "__"
        banned = (win_drv, nix_usr, nix_hm, mail_g, mail_o, pyc_dir)

        for p in sorted(PKG_ROOT.rglob("*")):
            if p.is_dir():
                self.assertNotEqual(p.name, pyc_dir, f"Unexpected cache dir: {p.name}")
                continue
            raw = p.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM found in {p.name}")
            self.assertNotIn(b"\r\n", raw, f"CRLF found in {p.name}")
            text = raw.decode("utf-8")
            for tok in banned:
                self.assertNotIn(tok, text, f"Forbidden token found in {p.name}")
            if p.suffix == ".json":
                obj = json.loads(text)
                assert_finite_json(obj)


if __name__ == "__main__":
    unittest.main()
