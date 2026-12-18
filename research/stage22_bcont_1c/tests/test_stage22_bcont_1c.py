"""Comprehensive CPU unit & `--mock` E2E test suite for Stage 22C (`research.stage22_bcont_1c`).

Covers:
1. `Q_24` / `U` orthogonality (`Q_24^T Q_24 = I_24`, `U^T U = I_40`, `Q_24^T U = 0 <= 1e-5`) at `H=2560`,
   fail-closed non-orthogonal rejection, and permanent `3b` rejection.
2. `rnd_bal_strong` symmetric geometry (`SameAddress_DifferentPhase` + `DifferentAddress_SamePhase`),
   exact cosine identity `cos(z_+, z_-) = 1 - 2 f_h`, lossless `24 -> 307`, BF16 blind-anchor recovery
   (`<= 0.05`), 100% O2 re-decode, and exact `0.0` `POWER_68` / `NULL_68` / `TEXT_STRUCT`.
3. `3a-residual-orthogonal` (`rnd_bal_3a_orth`): exact `960` FP32 param count, `W_init == 0` exact byte
   equality to `rnd_bal_strong`, post-perturbation `Q_24` readback preservation, exact `0.0` `POWER_68`
   & `NULL_68` & pure-text residual, single-view vs 2-graph exact gradient equivalence (`<= 1e-5`) on
   BOTH LoRA and `frontend.W`, and exact `W.grad[:, :20] == 0.0` / `W.grad[:, 20:24] != 0.0`.
4. Exact `C1`/`C2`/`C5` queue & init equality, exact `C3`/`C4` `4,096` pair exposure equality,
   disjointness across all Stage 22C splits and Stage 20B historical `atomic_val32`.
5. `matched_signal_shuffle` derangement, `alias_equivariance`, and `option_remap_equivariance`.
6. `early_layer_probe_1c` on `--mock` extracting `(Z, X, h0, h1, h2, h3)` across all 5 probe families
   plus fail-closed train/test overlap rejection.
7. Full `--mock` CLI E2E (`preflight -> smoke -> run_c1 -> run_c2 -> run_c5 -> run_early_probes`),
   checkpoint resume verification, and `confirm32` isolation.
8. Strict repository hygiene and committed `results/stage22c_geometry_audit.json` verification.
"""
from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import math
from pathlib import Path
import re
import tempfile
import unittest

import torch

from research.stage20_rcg_rnd.data_s20 import (
    AT_CLASSES,
    encode_s20_state_to_307d_rows,
    extract_s20_operator_state,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    build_mock_host_bundle,
    collect_s20_lora_params,
    hash_lora_snapshot,
    inject_s20_lora,
    reset_s20_lora_weights,
    snapshot_s20_lora_weights,
)

from .. import (
    S22C_3A_ORTH_PARAM_COUNT,
    S22C_ARM_SPECS,
    S22C_BAL_STRONG_DIAG,
    S22C_DOMAIN_PREFIX,
    S22C_HOST_HIDDEN_SIZE,
    S22C_LOCKED_EMBED_C,
    S22C_MATCHED_INIT_SEED,
    S22C_ORTHO_TOL,
    S22C_Q_SEED,
)
from ..data_s22c import (
    audit_s22c_splits_disjoint,
    build_alias_equivariance_roots,
    build_matched_signal_shuffle_roots,
    build_option_remap_equivariance_roots,
    build_s20b_historical_atomic_val32,
    build_s22c_ab_panel,
    build_s22c_at_panel,
    build_s22c_b1_panel,
    build_s22c_b2_panel,
    build_s22c_confirm32,
    build_s22c_dev32,
    build_s22c_step_batches,
    select_atomic_fit_fixed,
)
from ..early_layer_probe_1c import run_early_layer_probes
from ..frontend_s22c import (
    S22CBContFrontend,
    audit_q64_subspace_orthogonality,
    audit_s22c_frontend_invariants,
    build_s22c_q64_verified,
)
from ..geometry_audit_1c import (
    audit_3a_residual_orthogonal,
    run_stage22c_geometry_audit,
)
from ..stage22c_runner import (
    compute_s22c_pair_step_loss,
    load_s22c_host_bundle,
    main as runner_main,
)

PKG_ROOT = Path(__file__).resolve().parents[1]


def _run_cli(argv: list[str]) -> tuple[int, str]:
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = runner_main(argv)
    return rc, buf.getvalue()


class TestStage22CBCont1C(unittest.TestCase):
    """Full unit & mock E2E verification suite for Stage 22C."""

    def test_01_q64_orthogonality_and_forbidden_variants(self) -> None:
        q_64, tele = build_s22c_q64_verified(S22C_HOST_HIDDEN_SIZE, seed=S22C_Q_SEED, ortho_tol=S22C_ORTHO_TOL)
        sub = tele["subspace_audit"]
        self.assertTrue(sub["passed"])
        self.assertLessEqual(sub["q24_gram_max_abs_err_f32"], S22C_ORTHO_TOL)
        self.assertLessEqual(sub["u40_gram_max_abs_err_f32"], S22C_ORTHO_TOL)
        self.assertLessEqual(sub["q24_t_u_max_abs_err_f32"], S22C_ORTHO_TOL)
        self.assertLessEqual(sub["q24_t_u_max_abs_err_f64"], S22C_ORTHO_TOL)

        # Non-orthogonal matrix MUST fail closed
        bad_q = q_64.clone()
        bad_q[:, 24] = bad_q[:, 0]
        with self.assertRaises(RuntimeError):
            audit_q64_subspace_orthogonality(bad_q, ortho_tol=S22C_ORTHO_TOL)

        # 3b (Layers 0-2 LoRA) MUST fail closed
        for bad_var in ("3b", "3b_lora", "layers_0_2_lora", "early_lora"):
            with self.assertRaises(ValueError):
                S22CBContFrontend(q_64, variant=bad_var)  # type: ignore[arg-type]

    def test_02_analytic_bal_strong_symmetric_geometry_and_cosine_identity(self) -> None:
        rep = run_stage22c_geometry_audit(hidden_size=256, n_roots_per_panel=2, out_path=None)
        self.assertTrue(rep["passed"])

        # Exact cosine identity cos(z_+, z_-) = 1 - 2 f_h across both contrast families
        for vkey in ("rnd_raw", "rnd_bal_strong"):
            same = rep[vkey]["SameAddress_DifferentPhase"]["overall"]
            diff = rep[vkey]["DifferentAddress_SamePhase"]["overall"]
            self.assertLessEqual(same["cos_identity_max_abs_err_raw"], 1e-5)
            self.assertLessEqual(diff["cos_identity_max_abs_err_raw"], 1e-5)
            self.assertTrue(rep[vkey]["invariants_bf16"]["passed"])
            self.assertEqual(rep[vkey]["invariants_bf16"]["power_68_max_abs_diff"], 0.0)
            self.assertEqual(rep[vkey]["invariants_bf16"]["null_68_max_abs_diff"], 0.0)
            self.assertLessEqual(rep[vkey]["invariants_bf16"]["blind_anchor_u24_recovery_max_err"], 0.05)
            self.assertEqual(rep[vkey]["trainable_params"], 0)
            self.assertEqual(rep[vkey]["regime"], "B-Cont-Fixed")

        # Symmetric trade-off: SameAddress_DifferentPhase boosted (>1.5x), DifferentAddress_SamePhase shrunk (<0.7x)
        comp = rep["symmetric_comparison"]
        self.assertGreater(comp["SameAddress_DifferentPhase_bf16_l2_gain_ratio"], 1.5)
        self.assertLess(comp["DifferentAddress_SamePhase_bf16_l2_shrinkage_ratio"], 0.7)
        self.assertGreater(rep["rnd_bal_strong"]["DifferentAddress_SamePhase"]["overall"]["min_separable_margin_bf16_l2"], 0.2)

    def test_03_3a_residual_orthogonal_invariants_and_grad_equivalence(self) -> None:
        q_64, _ = build_s22c_q64_verified(128, seed=S22C_Q_SEED)
        b1 = build_s22c_b1_panel("smoke", 2, verify_oracles=True)
        ab = build_s22c_ab_panel("smoke", 2, verify_oracles=True)
        b2 = build_s22c_b2_panel("smoke", 2, verify_oracles=True)

        rep_3a = audit_3a_residual_orthogonal(q_64, b1_roots=b1, ab_roots=ab, b2_roots=b2)
        self.assertTrue(rep_3a["passed"])
        self.assertEqual(rep_3a["trainable_params"], S22C_3A_ORTH_PARAM_COUNT)
        self.assertEqual(rep_3a["regime"], "B-Cont-Adapt")
        self.assertEqual(rep_3a["init_w_zero_diff_f32"], 0.0)
        self.assertEqual(rep_3a["init_w_zero_diff_bf16"], 0.0)
        self.assertTrue(rep_3a["init_w_zero_bf16_bytes_equal_to_bal"])
        for pert in rep_3a["post_perturbation"].values():
            self.assertTrue(pert["passed"])
            self.assertEqual(pert["power_68_residual_max_abs_bf16"], 0.0)
            self.assertEqual(pert["null_68_residual_max_abs_bf16"], 0.0)
            self.assertEqual(pert["pure_text_bypass_max_abs_diff"], 0.0)
            self.assertLessEqual(pert["q24_readback_max_abs_err_f32"], S22C_ORTHO_TOL)
            self.assertLessEqual(pert["blind_anchor_u24_recovery_max_err_bf16"], 0.05)

        # Verify single-view detached-coeff vs 2-graph exact gradient equivalence for BOTH LoRA & frontend.W!
        bundle = load_s22c_host_bundle(device="cpu", dtype_str="float32", mock=True)
        inject_s20_lora(bundle.model, init_seed=S22C_MATCHED_INIT_SEED)
        fe_3a = S22CBContFrontend.from_model(bundle.model, variant="rnd_bal_3a_orth", is_mock=True)
        assert fe_3a.W is not None
        # Non-zero W so both W and LoRA interact non-trivially
        with torch.no_grad():
            g_w = torch.Generator(device="cpu").manual_seed(22099)
            fe_3a.W.copy_(torch.randn((40, 24), generator=g_w) * 0.05)

        at_roots = build_s22c_at_panel("smoke", 2, verify_oracles=True)
        eos_id = int(bundle.tokenizer.eos_token_id)
        batches, _ = build_s22c_step_batches(
            bundle.tokenizer, at_roots, pool_name="smoke", total_steps=1, eos_id=eos_id
        )
        test_pairs = batches[0][:4]
        fixed_rollins = [([pr.view_a.syntax_sets[0][0]], [pr.view_b.syntax_sets[0][0]]) for pr in test_pairs]

        # Path 1: single-view memory-safe
        for _, p in collect_s20_lora_params(bundle.model):
            p.grad = None
        fe_3a.W.grad = None
        res_sv = compute_s22c_pair_step_loss(
            bundle, test_pairs, frontend=fe_3a, backward=True, memory_safe_single_view=True, fixed_rollins=fixed_rollins
        )
        grads_sv_lora = {n: p.grad.detach().clone() for n, p in collect_s20_lora_params(bundle.model) if p.grad is not None}
        grad_sv_w = fe_3a.W.grad.detach().clone()

        # Verify P_phi zeroed static cols 0:20 and activated phase cols 20:24
        self.assertEqual(float(grad_sv_w[:, :20].abs().max().item()), 0.0)
        self.assertGreater(float(grad_sv_w[:, 20:24].abs().max().item()), 0.0)

        # Path 2: direct 2-graph reference
        for _, p in collect_s20_lora_params(bundle.model):
            p.grad = None
        fe_3a.W.grad = None
        res_2g = compute_s22c_pair_step_loss(
            bundle, test_pairs, frontend=fe_3a, backward=True, memory_safe_single_view=False, fixed_rollins=fixed_rollins
        )
        grads_2g_lora = {n: p.grad.detach().clone() for n, p in collect_s20_lora_params(bundle.model) if p.grad is not None}
        grad_2g_w = fe_3a.W.grad.detach().clone()

        self.assertAlmostEqual(res_sv["total_loss"], res_2g["total_loss"], places=5)
        self.assertLessEqual(float((grad_sv_w - grad_2g_w).abs().max().item()), 1e-5)
        for name in grads_sv_lora:
            self.assertLessEqual(float((grads_sv_lora[name] - grads_2g_lora[name]).abs().max().item()), 1e-5)

        # Verify POWER_68 yields exact 0.0 gradient on frontend.W
        batches_pow, _ = build_s22c_step_batches(
            bundle.tokenizer, at_roots, pool_name="smoke", total_steps=1, eos_id=eos_id, mode="power_68"
        )
        fe_3a.W.grad = None
        compute_s22c_pair_step_loss(
            bundle, batches_pow[0][:2], frontend=fe_3a, backward=True, memory_safe_single_view=True
        )
        self.assertEqual(float(fe_3a.W.grad.abs().max().item()), 0.0)

    def test_04_matched_c1_c2_c5_queues_and_c3_c4_4096_exposure_equality(self) -> None:
        # Verify locked spec table exact counts
        self.assertEqual(S22C_ARM_SPECS["c1"]["total_steps"], 256)
        self.assertEqual(S22C_ARM_SPECS["c2"]["total_steps"], 256)
        self.assertEqual(S22C_ARM_SPECS["c5"]["total_steps"], 256)
        self.assertEqual(S22C_ARM_SPECS["c3"]["total_steps"], 512)
        self.assertEqual(S22C_ARM_SPECS["c4"]["total_steps"], 512)
        self.assertEqual(S22C_ARM_SPECS["c3"]["total_pair_exposures"], 4096)
        self.assertEqual(S22C_ARM_SPECS["c4"]["total_pair_exposures"], 4096)
        self.assertEqual(S22C_ARM_SPECS["c1"]["init_seed"], S22C_ARM_SPECS["c2"]["init_seed"])
        self.assertEqual(S22C_ARM_SPECS["c1"]["init_seed"], S22C_ARM_SPECS["c5"]["init_seed"])

        # Exact live queue construction for full 256 vs 512 pools (`verify_oracles=False` for speed here;
        # oracle correctness already verified across full splits in test_05 & preflight)
        tok = build_mock_host_bundle(hidden_size=64, num_layers=2).tokenizer
        eos_id = int(tok.eos_token_id)

        train_512 = build_s22c_at_panel("train_at", 512, verify_oracles=False)
        train_256 = train_512[:1024]
        self.assertEqual(len(train_256), 1024)
        self.assertEqual(len(train_512), 2048)

        b_c1, m_c1 = build_s22c_step_batches(tok, train_256, pool_name="train_256", total_steps=256, eos_id=eos_id)
        b_c2, m_c2 = build_s22c_step_batches(tok, train_256, pool_name="train_256", total_steps=256, eos_id=eos_id)
        b_c5, m_c5 = build_s22c_step_batches(tok, train_256, pool_name="train_256", total_steps=256, eos_id=eos_id)
        b_c3, m_c3 = build_s22c_step_batches(tok, train_256, pool_name="train_256", total_steps=512, eos_id=eos_id)
        _, m_c4 = build_s22c_step_batches(tok, train_512, pool_name="train_512", total_steps=512, eos_id=eos_id)

        # C1 == C2 == C5 exact step-by-step ordered pair equality
        self.assertEqual(m_c1["ordered_pair_ids_sha256"], m_c2["ordered_pair_ids_sha256"])
        self.assertEqual(m_c1["ordered_pair_ids_sha256"], m_c5["ordered_pair_ids_sha256"])
        self.assertEqual(m_c1["total_pair_exposures"], 2048)
        self.assertEqual(m_c1["min_exposures_per_seen_pair"], 2)
        self.assertEqual(m_c1["max_exposures_per_seen_pair"], 2)
        for s_idx in range(256):
            self.assertEqual(
                [p.pair_id for p in b_c1[s_idx]],
                [p.pair_id for p in b_c2[s_idx]],
            )
            self.assertEqual(
                [p.pair_id for p in b_c1[s_idx]],
                [p.pair_id for p in b_c3[s_idx]],
            )
            self.assertEqual(
                [p.pair_id for p in b_c1[s_idx]],
                [p.pair_id for p in b_c5[s_idx]],
            )

        # C3 (256/class x 4 epochs) == C4 (512/class x 2 epochs) == exact 4,096 pair exposures!
        self.assertEqual(m_c3["total_pair_exposures"], 4096)
        self.assertEqual(m_c4["total_pair_exposures"], 4096)
        self.assertEqual(m_c3["unique_pairs_seen"], 1024)
        self.assertEqual(m_c3["min_exposures_per_seen_pair"], 4)
        self.assertEqual(m_c3["max_exposures_per_seen_pair"], 4)
        self.assertEqual(m_c4["unique_pairs_seen"], 2048)
        self.assertEqual(m_c4["min_exposures_per_seen_pair"], 2)
        self.assertEqual(m_c4["max_exposures_per_seen_pair"], 2)

        # Exact LoRA init equality for C1 vs C2
        b1_m = load_s22c_host_bundle(device="cpu", dtype_str="float32", mock=True)
        b2_m = load_s22c_host_bundle(device="cpu", dtype_str="float32", mock=True)
        inject_s20_lora(b1_m.model, init_seed=S22C_MATCHED_INIT_SEED)
        inject_s20_lora(b2_m.model, init_seed=S22C_MATCHED_INIT_SEED)
        self.assertEqual(
            hash_lora_snapshot(snapshot_s20_lora_weights(b1_m.model)),
            hash_lora_snapshot(snapshot_s20_lora_weights(b2_m.model)),
        )

    def test_05_splits_disjoint_and_anti_shortcut_transforms(self) -> None:
        tr = build_s22c_at_panel("train_at", 8, verify_oracles=True)
        fit_fixed = select_atomic_fit_fixed(tr, n_per_class=4)
        dev32 = build_s22c_dev32(8, verify_oracles=True)
        confirm32 = build_s22c_confirm32(8, verify_oracles=True)
        pr_tr = build_s22c_at_panel("probe_train", 4, verify_oracles=True)
        pr_te = build_s22c_at_panel("probe_test", 2, verify_oracles=True)
        s20b_hist = build_s20b_historical_atomic_val32(verify_oracles=True)

        # fit_fixed strictly subset of train_at
        tr_ids = {r.root_id for r in tr}
        self.assertEqual(len(fit_fixed), 16)
        self.assertTrue(all(r.root_id in tr_ids for r in fit_fixed))

        # All other splits strictly disjoint (including historical Stage 20B atomic_val32!)
        iso = audit_s22c_splits_disjoint(
            {
                "train_at": {"AT": tr},
                "atomic_dev32": {"AT": dev32},
                "atomic_confirm32": {"AT": confirm32},
                "probe_train": {"AT": pr_tr},
                "probe_test": {"AT": pr_te},
                "s20b_hist": {"AT": s20b_hist},
            }
        )
        self.assertTrue(iso["passed"])
        self.assertEqual(len(dev32), 32)
        self.assertEqual(len(confirm32), 32)
        self.assertEqual(len(s20b_hist), 32)
        self.assertTrue(dev32[0].provenance["lineage"].startswith(S22C_DOMAIN_PREFIX))

        # matched_signal_shuffle: strictly fixed-point-free within each class
        shuf = build_matched_signal_shuffle_roots(dev32)
        self.assertEqual(len(shuf), 32)
        for orig, sh in zip(dev32, shuf):
            self.assertEqual(orig.atom_class, sh.atom_class)
            self.assertEqual(orig.query_a.user_suffix, sh.query_a.user_suffix)
            self.assertNotEqual(sh.provenance["donor_root_id"], orig.root_id)
            self.assertFalse(bool((orig.page_a == sh.page_a).all()))

        # alias_equivariance: swaps family bijectively, truth unchanged, dual oracles verified
        al = build_alias_equivariance_roots(dev32, verify_oracles=True)
        self.assertEqual(len(al), 32)
        for orig, eq in zip(dev32, al):
            self.assertTrue(set(orig.aliases).isdisjoint(set(eq.aliases)))
            self.assertEqual(orig.query_a.truth_output, eq.query_a.truth_output)
            self.assertEqual(orig.query_b.truth_output, eq.query_b.truth_output)

        # option_remap_equivariance: covers all 24 option-bearing roots, strictly shifts truth letter
        opt = build_option_remap_equivariance_roots(dev32, verify_oracles=True)
        self.assertEqual(len(opt), 24)
        orig_opt = [r for r in dev32 if r.atom_class != "PHASE"]
        for orig, rem in zip(orig_opt, opt):
            self.assertNotEqual(orig.query_a.truth_output, rem.query_a.truth_output)
            self.assertNotEqual(orig.query_b.truth_output, rem.query_b.truth_output)

    def test_06_early_layer_probes_mock(self) -> None:
        bundle = load_s22c_host_bundle(device="cpu", dtype_str="float32", mock=True)
        fe = S22CBContFrontend.from_model(bundle.model, variant="rnd_bal_strong", is_mock=True)
        pr_tr = build_s22c_at_panel("probe_train", 6, verify_oracles=True)
        pr_te = build_s22c_at_panel("probe_test", 3, verify_oracles=True)

        rep = run_early_layer_probes(
            bundle,
            fe,
            probe_train_roots=pr_tr,
            probe_test_roots=pr_te,
            gate_mode="frozen",
            target_layers=(0, 1, 2, 3),
        )
        self.assertTrue(rep["offline_diagnostic_only"])
        self.assertEqual(rep["extracted_layers"], ["Z", "X", "h0", "h1", "h2", "h3"])
        for rk in rep["extracted_layers"]:
            lr = rep["layers"][rk]
            for fam in ("atomic_physical_state", "slot", "directed_edge", "phase_class", "counterfactual_flip"):
                self.assertIn(fam, lr)
        # On Z and X, 10-way row identity and continuous 4D phase should be cleanly decodable!
        self.assertGreater(rep["layers"]["Z"]["slot"]["row_identity_10way"]["test_acc"], 0.95)
        self.assertGreater(rep["layers"]["X"]["slot"]["row_identity_10way"]["test_acc"], 0.95)
        self.assertGreater(rep["layers"]["Z"]["atomic_physical_state"]["continuous_phase_4d_reg"]["test_r2"], 0.90)
        self.assertGreater(rep["layers"]["X"]["atomic_physical_state"]["continuous_phase_4d_reg"]["test_r2"], 0.90)

        # Fail-closed when probe_train and probe_test overlap
        with self.assertRaises(ValueError):
            run_early_layer_probes(bundle, fe, probe_train_roots=pr_tr, probe_test_roots=pr_tr)

    def test_07_full_mock_cli_e2e_pipeline_and_resume(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)

            # 1. preflight
            rc, _ = _run_cli(["preflight", "--out-dir", str(out), "--mock"])
            self.assertEqual(rc, 0)
            pre = json.loads((out / "preflight_receipt.json").read_text(encoding="utf-8"))
            self.assertTrue(pre["passed"])
            self.assertTrue(pre["matched_c1_c2_c5_queue_sha256_equal"])
            self.assertTrue(pre["matched_c3_c4_exposures_equal"])
            self.assertTrue(pre["fit_fixed_subset_of_train256_and_train512"])

            # 2. smoke
            rc, _ = _run_cli(["smoke", "--out-dir", str(out), "--device", "cpu", "--dtype", "bfloat16", "--mock"])
            self.assertEqual(rc, 0)
            smk = json.loads((out / "smoke_receipt.json").read_text(encoding="utf-8"))
            self.assertTrue(smk["passed"])
            self.assertEqual(smk["c5_3a_orth_grad_check"]["trainable_params"], 960)
            self.assertEqual(smk["c5_3a_orth_grad_check"]["w_grad_cols_0_19_max_abs"], 0.0)
            self.assertGreater(smk["c5_3a_orth_grad_check"]["w_grad_cols_20_23_max_abs"], 0.0)
            self.assertEqual(smk["c5_3a_orth_grad_check"]["power_68_post_update_diff_vs_bal"], 0.0)
            self.assertTrue(smk["bypass"]["passed"])

            # 3. run_c1 (`rnd_raw`, B-Cont-Fixed, confirm32 NOT evaluated by default)
            rc, _ = _run_cli(["run_c1", "--out-dir", str(out), "--device", "cpu", "--dtype", "float32", "--mock"])
            self.assertEqual(rc, 0)
            r_c1 = json.loads((out / "arm_C1" / "c1_receipt.json").read_text(encoding="utf-8"))
            self.assertEqual(r_c1["regime"], "B-Cont-Fixed")
            self.assertEqual(r_c1["frontend_trainable_params"], 0)
            self.assertFalse(r_c1["atomic_confirm32_evaluated"])
            self.assertIsNone(r_c1["atomic_confirm32_suite"])
            self.assertTrue(r_c1["hard_controls_passed"])

            # 4. run_c2 (`rnd_bal_strong`, B-Cont-Fixed, exact matched queue & init to C1 + once-only confirm32)
            rc, _ = _run_cli(
                ["run_c2", "--out-dir", str(out), "--device", "cpu", "--dtype", "float32", "--mock", "--eval-confirm"]
            )
            self.assertEqual(rc, 0)
            r_c2 = json.loads((out / "arm_C2" / "c2_receipt.json").read_text(encoding="utf-8"))
            self.assertEqual(r_c2["regime"], "B-Cont-Fixed")
            self.assertEqual(r_c2["frontend_trainable_params"], 0)
            self.assertEqual(r_c1["init_lora_sha256"], r_c2["init_lora_sha256"])
            self.assertEqual(
                r_c1["queue_manifest"]["ordered_pair_ids_sha256"],
                r_c2["queue_manifest"]["ordered_pair_ids_sha256"],
            )
            self.assertTrue(r_c2["atomic_confirm32_evaluated"])
            self.assertIsNotNone(r_c2["atomic_confirm32_suite"])
            self.assertTrue(r_c2["atomic_confirm32_suite"]["hard_controls_passed"])

            # Check rich per-step JSONL telemetry on C2
            step_lines = [
                json.loads(line)
                for line in (out / "arm_C2" / "train_steps.jsonl").read_text(encoding="utf-8").splitlines()
                if line.strip()
            ]
            self.assertEqual(len(step_lines), 2)
            for rec in step_lines:
                for key in (
                    "grad_norm_preclip",
                    "grad_norm_postclip",
                    "optimizer_update_norm",
                    "per_task_ce",
                    "per_task_margin",
                ):
                    self.assertIn(key, rec)
                self.assertLessEqual(rec["grad_norm_postclip"], 1.0 + 1e-5)
                self.assertEqual(set(rec["per_task_ce"].keys()), set(AT_CLASSES))

            # Verify anti-shortcut suite fields
            ds = r_c2["atomic_dev32_suite"]
            for key in (
                "full",
                "matched_signal_shuffle",
                "alias_equivariance",
                "option_remap_equivariance",
                "prefix_hash_invariance",
                "power_68",
                "null_68",
                "bypass",
            ):
                self.assertIn(key, ds)
            self.assertTrue(ds["cache_intact_all"])
            self.assertTrue(ds["prefix_hash_invariance"]["passed"])
            self.assertEqual(ds["power_68"]["strict_pass"], 0)
            self.assertEqual(ds["null_68"]["strict_pass"], 0)
            self.assertEqual(ds["bypass"]["max_abs_diff"], 0.0)

            # Verify verified checkpoint resume on C2 (re-running without --no-resume finishes cleanly)
            rc, _ = _run_cli(["run_c2", "--out-dir", str(out), "--device", "cpu", "--dtype", "float32", "--mock"])
            self.assertEqual(rc, 0)
            r_c2_resumed = json.loads((out / "arm_C2" / "c2_receipt.json").read_text(encoding="utf-8"))
            self.assertEqual(r_c2_resumed["final_lora_sha256"], r_c2["final_lora_sha256"])

            # 5. run_c5 (`rnd_bal_3a_orth`, B-Cont-Adapt, 960 trainable frontend params, matched queue & init)
            rc, _ = _run_cli(["run_c5", "--out-dir", str(out), "--device", "cpu", "--dtype", "float32", "--mock"])
            self.assertEqual(rc, 0)
            r_c5 = json.loads((out / "arm_C5" / "c5_receipt.json").read_text(encoding="utf-8"))
            self.assertEqual(r_c5["regime"], "B-Cont-Adapt")
            self.assertEqual(r_c5["frontend_trainable_params"], 960)
            self.assertEqual(r_c1["init_lora_sha256"], r_c5["init_lora_sha256"])
            self.assertEqual(
                r_c1["queue_manifest"]["ordered_pair_ids_sha256"],
                r_c5["queue_manifest"]["ordered_pair_ids_sha256"],
            )
            # Confirm W actually updated during training while POWER_68/NULL_68/bypass stayed exact!
            self.assertNotEqual(r_c5["init_frontend_sha256"], r_c5["final_frontend_sha256"])
            self.assertTrue(r_c5["hard_controls_passed"])

            # 6. run_early_probes (frozen `rnd_bal_strong` + trained `C5` checkpoint!)
            rc, _ = _run_cli(
                [
                    "run_early_probes",
                    "--out-dir", str(out),
                    "--device", "cpu",
                    "--dtype", "float32",
                    "--mock",
                    "--frontend", "rnd_bal_strong",
                ]
            )
            self.assertEqual(rc, 0)
            p_f = json.loads((out / "early_probes_frozen_rnd_bal_strong.json").read_text(encoding="utf-8"))
            self.assertTrue(p_f["passed"])
            self.assertEqual(p_f["probes"]["extracted_layers"], ["Z", "X", "h0", "h1", "h2", "h3"])

            c5_ckpt = out / r_c5["final_checkpoint_rel"]
            rc, _ = _run_cli(
                [
                    "run_early_probes",
                    "--out-dir", str(out),
                    "--device", "cpu",
                    "--dtype", "float32",
                    "--mock",
                    "--frontend", "rnd_bal_3a_orth",
                    "--checkpoint", str(c5_ckpt),
                    "--tag", "c5_final",
                ]
            )
            self.assertEqual(rc, 0)
            p_c5 = json.loads((out / "early_probes_c5_final.json").read_text(encoding="utf-8"))
            self.assertTrue(p_c5["passed"])
            self.assertEqual(p_c5["checkpoint"]["arm"], "c5")
            self.assertEqual(p_c5["checkpoint"]["frontend_sha256"], r_c5["final_frontend_sha256"])

    def test_08_geometry_audit_artifact_and_package_hygiene(self) -> None:
        audit_json = PKG_ROOT / "results" / "stage22c_geometry_audit.json"
        self.assertTrue(audit_json.is_file(), "Missing results/stage22c_geometry_audit.json")
        doc = json.loads(audit_json.read_text(encoding="utf-8"))
        self.assertTrue(doc["passed"])
        self.assertEqual(doc["hidden_size"], S22C_HOST_HIDDEN_SIZE)
        self.assertEqual(doc["embed_c"], S22C_LOCKED_EMBED_C)
        self.assertEqual(doc["rnd_bal_3a_orth"]["trainable_params"], 960)
        self.assertEqual(doc["rnd_raw"]["trainable_params"], 0)
        self.assertEqual(doc["rnd_bal_strong"]["trainable_params"], 0)
        self.assertEqual(doc["bal_strong_diag"], list(S22C_BAL_STRONG_DIAG))

        # Check every text file in package for pure LF, UTF-8 without BOM, zero drive/private/email patterns
        drive_re = re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/")
        priv_re = re.compile(r"(?i)/(?:users|home|private/var|mnt/data|windows/temp)/")
        email_re = re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}")

        for p in sorted(PKG_ROOT.rglob("*")):
            if not p.is_file() or "__pycache__" in p.parts:
                continue
            raw = p.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {p.name}")
            self.assertNotIn(b"\r\n", raw, f"CRLF line ending in {p.name}")
            text = raw.decode("utf-8")
            norm = text.replace("\\", "/")
            self.assertIsNone(drive_re.search(norm), f"Drive path in {p.name}")
            self.assertIsNone(priv_re.search(norm), f"Private path in {p.name}")
            self.assertIsNone(email_re.search(norm), f"Email pattern in {p.name}")
            if p.suffix == ".json":
                # Strict finite check
                def _check_fin(obj: object) -> None:
                    if isinstance(obj, dict):
                        for v in obj.values():
                            _check_fin(v)
                    elif isinstance(obj, list):
                        for v in obj:
                            _check_fin(v)
                    elif isinstance(obj, float):
                        self.assertTrue(math.isfinite(obj))
                _check_fin(json.loads(text))


if __name__ == "__main__":
    unittest.main()
