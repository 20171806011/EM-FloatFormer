"""Comprehensive unittest suite for Stage 22B (`research/stage22_phys_1b`).

Covers:
1. `B2-comp` algebraic shortcut census:
   - Exact E_12 x E_12 (72/144 = 50% collapsible) & E_16 x E_16 (184/256 = 71.875% collapsible)
   - Class breakdown (`reverse`, `duplicate`, `telescoping`, `shared_node_non_telescoping`, `four_distinct_nodes`)
   - Read-only audit of Stage 19, Stage 20A/B, and Stage 20C actual generators (`comp1`, `comp2`)
   - Empirical noisy-waveform discrete potential identity audit & `B2_NONDEG64` certification
2. CFO vs. node-gauge identifiability audit:
   - Exact `< 1e-14` invariance of edges, triangle Wilson holonomies, and edge-only graph arms
   - Stage 20C intra-burst `MF` gauge-breaking proof
   - `RAW` collapse at `g = 4.0 rad` (exact critical threshold `g_c = pi`) & Nyquist / Q4 aliasing
3. Prompt-blind `1B-T` frontend isolation, non-erasure, and exact `352`-token parity:
   - Cryptographic pre-query seal `table_sha256` invariance: `F_phys(X, q1) == F_phys(X, q2) == F_phys(X)`
   - Fail-closed rejection of forbidden query/truth keys & non-deployable `T_ORACLE` opt-in guard
   - Shared-pass vs standalone bit-for-bit identity across all 5 frontends
   - `ABST` decoy non-erasure, `JUMP` `h0/h1` non-erasure, and `(0,1)*i` non-closed loop anomaly preservation
   - Exact `352`-token constant width and 3-segment BPE splice on real cached `Qwen/Qwen3.5-4B @ 851bf6e8`
   - `POWER_68` C4 twin byte-identity and `NULL_68` input-independence
4. Frozen-host paired evaluator (`eval_1bt_frozen_host.py`):
   - End-to-end CPU `--mock` test with both base host AND temporary saved LoRA checkpoint (`--lora-ckpt`)
   - Exact `Delta_phys`, `Delta_robustness`, deterministic conditional bound, and `POWER_68`/`NULL_68` cache checks
5. Strict repository hygiene & results artifact verification:
   - Pure LF, UTF-8 without BOM, zero host paths/usernames, zero NaN/Infinity, valid Markdown links,
     and valid `results/stage22_1b_cpu_audit.json` / `b2_shortcut_census.json` / `cfo_identifiability_audit.json`.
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

import numpy as np
import torch

from research.stage20_pairformer_cpu.data_s20c import (
    BURST_LEN,
    build_c2_root,
    derive_rng,
    sample_slot_starts,
    sample_unit_qpsk_pilot,
    synthesize_base_quantized_page,
)
from research.stage20_pairformer_cpu.operators_s20c import (
    run_em2_single_branch,
    run_loop_only_single_branch,
    run_singer_single_branch,
)
from research.stage20_pairformer_cpu.run_stage20c import assert_all_finite
from research.stage20_rcg_rnd import S20_INIT_SEEDS
from research.stage20_rcg_rnd.lora_cache_s20 import (
    build_mock_host_bundle,
    inject_s20_lora,
    render_s20_chat_segments,
    snapshot_s20_lora_weights,
)

from research.stage22_phys_1b import (
    ALL_FRONTENDS,
    DEPLOYABLE_FRONTENDS,
    PRIMARY_FRONTEND,
    STAGE22_1B_DOMAIN_PREFIX,
    STAGE22_1B_TABLE_TOKEN_LEN,
)
from research.stage22_phys_1b.b2_shortcut_census import (
    audit_existing_stage_generators,
    build_b2_nondeg64_panel,
    certify_b2_nondeg64_specification,
    classify_directed_edge_pair,
    enumerate_4node_edge_pair_spaces,
    measure_empirical_discrete_potential_identity,
)
from research.stage22_phys_1b.cfo_identifiability_audit import (
    audit_mf_stripping_and_aliasing_collapse,
    audit_stage20c_gauge_breaking_observable,
    prove_edge_only_gauge_nonidentifiability,
)
from research.stage22_phys_1b.eval_1bt_frozen_host import run_frozen_host_paired_eval
from research.stage22_phys_1b.frontend_1bt import (
    NonDeployableOracleError,
    OracleDiagnosticMetadata,
    PermittedPhysicalMetadata,
    PromptBlindIsolationError,
    PromptBlindPhysicalFrontend1BT,
    assert_prompt_blind_invariance,
    attach_late_query,
    compare_sealed_tables,
    extract_all_five_frontends_shared_pass,
    extract_discrete_physical_state,
)
from research.stage22_phys_1b.run_stage22_1b_cpu import load_real_qwen_tokenizer

PKG_ROOT = Path(__file__).resolve().parents[1]


class TestB2ShortcutCensusAndNonDeg64(unittest.TestCase):
    def test_exact_e12_and_e16_algebraic_shortcut_census(self) -> None:
        spaces = enumerate_4node_edge_pair_spaces()
        self.assertTrue(spaces["exact_analytical_identities_verified"])

        e12 = spaces["E12_no_self_loop"]
        self.assertEqual(e12["total_ordered_edge_pairs"], 144)
        self.assertEqual(e12["collapsible_count"], 72)
        self.assertAlmostEqual(e12["collapsible_fraction"], 0.50, places=12)
        b12 = e12["breakdown_by_class"]
        self.assertEqual(b12["reverse"]["count"], 12)
        self.assertEqual(b12["duplicate"]["count"], 12)
        self.assertEqual(b12["telescoping"]["count"], 48)
        self.assertEqual(b12["shared_node_non_telescoping"]["count"], 48)
        self.assertEqual(b12["four_distinct_nodes"]["count"], 24)
        self.assertAlmostEqual(b12["shared_node_non_telescoping"]["max_1edge_bayes_ceiling"], 0.50, places=12)
        self.assertAlmostEqual(b12["four_distinct_nodes"]["max_1edge_bayes_ceiling"], 0.25, places=12)
        self.assertAlmostEqual(b12["four_distinct_nodes"]["max_1edge_mi_bits"], 0.0, places=12)

        e16 = spaces["E16_with_self_loop"]
        self.assertEqual(e16["total_ordered_edge_pairs"], 256)
        self.assertEqual(e16["collapsible_count"], 184)
        self.assertAlmostEqual(e16["collapsible_fraction"], 184.0 / 256.0, places=12)
        self.assertAlmostEqual(e16["collapsible_percent"], 71.875, places=6)

    def test_existing_stage_generators_read_only_audit(self) -> None:
        gen = audit_existing_stage_generators(n_roots_per_stage=16)
        for stage_key in ("stage19_routec_bcont", "stage20_rcg_rnd", "stage20_pairformer_cpu"):
            sub = gen[stage_key]
            self.assertEqual(sub["comp1"]["class_breakdown"], {"four_distinct_nodes": 16})
            self.assertEqual(sub["comp2"]["class_breakdown"], {"shared_node_non_telescoping": 16})
            self.assertEqual(sub["combined"]["fully_collapsible_count"], 0)
            self.assertAlmostEqual(sub["comp1"]["max_1edge_bayes_ceiling"], 0.25, places=12)
            self.assertAlmostEqual(sub["comp2"]["max_1edge_bayes_ceiling"], 0.50, places=12)

    def test_b2_nondeg64_certification_and_bijective_64_roots(self) -> None:
        cert = certify_b2_nondeg64_specification()
        self.assertTrue(cert["passed"])
        self.assertEqual(cert["num_canonical_states"], 64)
        self.assertTrue(cert["exact_uniform_marginals_16_each"])
        self.assertTrue(cert["exact_uniform_1edge_fibers_4_each"])
        self.assertAlmostEqual(cert["max_1edge_bayes_ceiling"], 0.25, places=12)
        self.assertAlmostEqual(cert["max_1edge_mi_bits"], 0.0, places=12)
        self.assertTrue(cert["cross_query_parity_always_coupled_on_same_4node_page"])

        roots = build_b2_nondeg64_panel("test_nondeg", g_rad=2.0, snr_db=5.0, n_roots=64, verify_oracle=True)
        self.assertEqual(len(roots), 64)
        self.assertEqual(len({r.canonical_state_idx for r in roots}), 64)
        for r in roots:
            self.assertEqual(classify_directed_edge_pair(r.query.edge1, r.query.edge2), "four_distinct_nodes")

    def test_empirical_discrete_potential_identity_smoke(self) -> None:
        emp = measure_empirical_discrete_potential_identity(
            snr_grid_db=(0.0, 5.0, 10.0),
            g_grid_rad=(0.0, 4.0),
            n_roots=2,
        )
        by_key = {(c["g_rad"], c["snr_db"]): c["methods"] for c in emp["cells"]}
        # At 0 dB, B0_phys localization collapses while EM2/SINGER/EDGE hold 100%
        self.assertEqual(by_key[(0.0, 0.0)]["B0_phys"]["valid_triple_rate"], 0.0)
        self.assertEqual(by_key[(4.0, 0.0)]["EM2"]["truth_exact_triple_rate"], 1.0)
        # At g=4.0, SNR=10 dB, B0_phys exhibits gauge-shifted coboundary (id=1.0, truth=0.0!)
        self.assertEqual(by_key[(4.0, 10.0)]["B0_phys"]["identity_holds_unconditional_rate"], 1.0)
        self.assertEqual(by_key[(4.0, 10.0)]["B0_phys"]["truth_exact_triple_rate"], 0.0)
        self.assertEqual(by_key[(4.0, 10.0)]["EM2"]["truth_exact_triple_rate"], 1.0)


class TestCFOIdentifiabilityAudit(unittest.TestCase):
    def test_edge_only_gauge_invariance_below_1e_14(self) -> None:
        res = prove_edge_only_gauge_nonidentifiability(n_trials=64, tol=1e-14)
        self.assertTrue(res["passed"])
        self.assertTrue(res["strictly_below_1e_14"])
        self.assertLess(res["overall_max_abs_diff"], 1e-14)
        self.assertLess(res["max_edge_abs_diff_clean"], 1e-14)
        self.assertLess(res["max_holonomy_abs_diff_clean"], 1e-14)
        self.assertLess(res["max_edge_abs_diff_with_defect"], 1e-14)
        self.assertLess(res["max_holonomy_abs_diff_with_defect"], 1e-14)
        self.assertTrue(res["two_world_witness"]["parameters_distinct"])
        self.assertLess(res["two_world_witness"]["edge_max_abs_diff"], 1e-14)

    def test_stage20c_mf_gauge_breaking_and_collapse_audit(self) -> None:
        s20 = audit_stage20c_gauge_breaking_observable()
        self.assertTrue(s20["passed"])
        self.assertLess(s20["noiseless_separation_audit"]["single_snapshot_edge_max_abs_diff"], 1e-14)
        self.assertLess(s20["noiseless_separation_audit"]["mf_world_b_max_nu_err_rad"], 1e-10)

        col = audit_mf_stripping_and_aliasing_collapse(n_roots_sweep=4, n_roots_alias=4)
        self.assertTrue(col["passed"])
        g4_row = next(r for r in col["raw_vs_mf_g_sweep_10dB"] if abs(r["g_rad"] - 4.0) < 1e-9)
        self.assertEqual(g4_row["raw_jump_strict"], 0)
        self.assertEqual(g4_row["mf_jump_strict"], 4)


class TestPromptBlindFrontend1BTAndTokenizerParity(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        torch.set_num_threads(1)
        cls.tokenizer = load_real_qwen_tokenizer()

    def test_prompt_blind_isolation_hash_invariance_and_guards(self) -> None:
        fe = PromptBlindPhysicalFrontend1BT()
        root = build_c2_root("test_pb_iso", 0, g_rad=2.0, snr_db=5.0, verify_oracle=True)
        q1 = "\n</iq_signal>\nBindings: Cedar=S0,Fern=S1,Moss=S2,Reed=S3\nTask: SUM Cedar>Fern Moss>Reed d=0\nA=0;B=1;C=2;D=3\nReply:"
        q2 = "\n</iq_signal>\nBindings: Ruby=S0,Opal=S1,Jade=S2,Onyx=S3\nTask: JUMP\nA=CLEAN;B=Ruby;C=Opal;D=Jade;E=Onyx\nReply:"

        for fn in DEPLOYABLE_FRONTENDS:
            meta = PermittedPhysicalMetadata(frontend_name=fn, mode="full")  # type: ignore[arg-type]
            chk = assert_prompt_blind_invariance(
                fe,
                root.pages_i16["CLEAN"],
                meta,
                query_suffix_1=q1,
                query_suffix_2=q2,
                tokenizer=self.tokenizer,
            )
            self.assertTrue(chk["passed"])
            self.assertTrue(chk["hash_invariant_across_q1_q2_qnone"])
            self.assertTrue(chk["forbidden_key_rejected"])
            self.assertEqual(chk["signal_token_len"], STAGE22_1B_TABLE_TOKEN_LEN)

        # Forbidden query / truth keys must always fail closed
        for bad_key in ("queried_edges", "delta", "options", "labels", "phases_z4", "user_suffix"):
            with self.assertRaises(PromptBlindIsolationError):
                fe.extract_and_seal(root.pages_i16["CLEAN"], {"frontend_name": "T_EM2", bad_key: 1})

        # T_ORACLE must fail closed without explicit allow_diagnostic_oracle=True
        with self.assertRaises(NonDeployableOracleError):
            PermittedPhysicalMetadata(frontend_name="T_ORACLE", mode="full")

        # Deployable frontend must reject oracle_diagnostics
        with self.assertRaises(PromptBlindIsolationError):
            PermittedPhysicalMetadata(
                frontend_name="T_EM2",
                mode="full",
                oracle_diagnostics=OracleDiagnosticMetadata(starts=root.starts, omegas=root.omegas),
            )

    def test_shared_pass_bit_identical_to_standalone_and_352_token_parity(self) -> None:
        fe = PromptBlindPhysicalFrontend1BT()
        root = build_c2_root("test_shared", 0, g_rad=4.0, snr_db=5.0, verify_oracle=True)
        shared = extract_all_five_frontends_shared_pass(
            root.pages_i16["S2"],
            oracle_starts=root.starts,
            oracle_omegas=root.omegas,
            mode="full",
        )
        suf = "\n</iq_signal>\nBindings: Cedar=S0,Fern=S1,Moss=S2,Reed=S3\nTask: JUMP\nA=CLEAN;B=Cedar;C=Fern;D=Moss;E=Reed\nReply:"
        for fn in ALL_FRONTENDS:
            meta = PermittedPhysicalMetadata(
                frontend_name=fn,  # type: ignore[arg-type]
                mode="full",
                allow_diagnostic_oracle=(fn == "T_ORACLE"),
                oracle_diagnostics=(
                    OracleDiagnosticMetadata(starts=root.starts, omegas=root.omegas) if fn == "T_ORACLE" else None
                ),
            )
            solo = fe.extract_and_seal(root.pages_i16["S2"], meta)
            self.assertEqual(shared[fn].table_sha256, solo.table_sha256, f"Mismatch on {fn}")
            self.assertEqual(shared[fn].table_text, solo.table_text)
            self.assertTrue(solo.verify_seal())

            # Real cached Qwen/Qwen3.5-4B 352-token constant width & 3-segment splice check
            _, sig_ids, _ = render_s20_chat_segments(self.tokenizer, user_suffix=suf, signal_text=solo.table_text)
            assert sig_ids is not None
            self.assertEqual(len(sig_ids), STAGE22_1B_TABLE_TOKEN_LEN)

        # At g=4.0, SNR=5 dB: T_EM2 matches T_ORACLE discrete state 100%, while T_B0_PHYS fails!
        cmp_em2 = compare_sealed_tables(shared["T_EM2"], shared["T_ORACLE"])
        cmp_b0 = compare_sealed_tables(shared["T_B0_PHYS"], shared["T_ORACLE"])
        self.assertTrue(cmp_em2["state_exact_match"])
        self.assertFalse(cmp_b0["state_exact_match"])

        # Attach late query verifies cryptographic seal
        env = attach_late_query(shared["T_EM2"], suf)
        self.assertEqual(env.sealed_table.table_sha256, shared["T_EM2"].table_sha256)

    def test_abst_jump_and_nonclosed_loop_non_erasure(self) -> None:
        fe = PromptBlindPhysicalFrontend1BT()

        # 1. JUMP h0/h1 non-erasure on all 5 pages at g=4.0, SNR=0 dB
        root = build_c2_root("test_jump_ne", 0, g_rad=4.0, snr_db=0.0, verify_oracle=True)
        for jt in root.jump_tags:
            sealed = fe.extract_and_seal(
                root.pages_i16[jt], PermittedPhysicalMetadata(frontend_name=PRIMARY_FRONTEND, mode="full")  # type: ignore[arg-type]
            )
            self.assertEqual(extract_discrete_physical_state(sealed.state)["jump_star"], jt)

        # 2. ABST decoy slot non-erasure (2 coherent + 1 independent decoy -> no fabricated decoy edge!)
        rng_lay = derive_rng("test_decoy_ne", "AB", 0, "layout", prefix=STAGE22_1B_DOMAIN_PREFIX)
        rng_p1 = derive_rng("test_decoy_ne", "AB", 0, "p1", prefix=STAGE22_1B_DOMAIN_PREFIX)
        rng_p2 = derive_rng("test_decoy_ne", "AB", 0, "p2", prefix=STAGE22_1B_DOMAIN_PREFIX)
        rng_noi = derive_rng("test_decoy_ne", "AB", 0, "noise", prefix=STAGE22_1B_DOMAIN_PREFIX)
        starts = sample_slot_starts(3, rng_lay)
        p1 = sample_unit_qpsk_pilot(rng_p1, BURST_LEN)
        p2 = sample_unit_qpsk_pilot(rng_p2, BURST_LEN)
        dec_i16 = synthesize_base_quantized_page(starts, p1, (0.0, 0.0, 0.0), 10.0, rng_noi, pilots_per_slot=[p1, p1, p2])
        st_dec = fe.extract_and_seal(dec_i16, PermittedPhysicalMetadata(frontend_name="T_EM2", mode="full"))
        valid_pairs = [idx for idx, r in enumerate(st_dec.state.pair_rows) if r[0] == 1]
        self.assertEqual(valid_pairs, [0])

        # 3. Single-half non-closed defect (0,1)*i: EM2 preserves |1-W| > 0.1 while SINGER forces W=1
        z = np.ones(4, dtype=np.complex128)
        G_def = np.outer(np.conj(z), z)
        np.fill_diagonal(G_def, 0.0)
        G_def[0, 1] *= 1j
        G_def[1, 0] *= -1j
        g_t = torch.from_numpy(G_def).unsqueeze(0)
        m_all = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
        em2_out, _, _ = run_em2_single_branch(g_t, m_all)
        sng_out, _ = run_singer_single_branch(g_t, m_all)
        lo_em2 = run_loop_only_single_branch(em2_out, m_all)
        lo_sng = run_loop_only_single_branch(sng_out, m_all)
        self.assertGreater(float(np.max(np.abs(1.0 - lo_em2.W_vals[0]))), 0.1)
        self.assertLess(float(np.max(np.abs(1.0 - lo_sng.W_vals[0]))), 1e-12)

        # 4. POWER_68 twin byte-identity and NULL_68 input-independence across all deployable frontends
        for fn in DEPLOYABLE_FRONTENDS:
            p_cl = fe.extract_and_seal(root.pages_i16["CLEAN"], PermittedPhysicalMetadata(frontend_name=fn, mode="power_68"))  # type: ignore[arg-type]
            p_s0 = fe.extract_and_seal(root.pages_i16["S0"], PermittedPhysicalMetadata(frontend_name=fn, mode="power_68"))  # type: ignore[arg-type]
            self.assertEqual(p_cl.table_sha256, p_s0.table_sha256, f"POWER_68 twin mismatch on {fn}")
            n_cl = fe.extract_and_seal(root.pages_i16["CLEAN"], PermittedPhysicalMetadata(frontend_name=fn, mode="null_68"))  # type: ignore[arg-type]
            n_s0 = fe.extract_and_seal(root.pages_i16["S0"], PermittedPhysicalMetadata(frontend_name=fn, mode="null_68"))  # type: ignore[arg-type]
            self.assertEqual(n_cl.table_sha256, n_s0.table_sha256, f"NULL_68 mismatch on {fn}")


class TestFrozenHostPairedEvaluatorMock(unittest.TestCase):
    def test_mock_frozen_host_base_and_lora_ckpt(self) -> None:
        torch.set_num_threads(1)
        # 1. Base frozen mock host (no LoRA)
        res_base = run_frozen_host_paired_eval(
            lora_ckpt=None,
            device="cpu",
            dtype_str="float32",
            mock=True,
            n_roots=2,
            panels=("B1", "B2_JUMP", "B2_NONDEG64"),
            frontends=("T_EM2", "T_B0_PHYS"),
            include_controls=True,
        )
        assert_all_finite(res_base, "mock_base")
        self.assertTrue(res_base["passed"])
        self.assertEqual(res_base["host"]["gate_mode"], "frozen")
        self.assertIn("pooled_delta_robustness_root", res_base["delta_robustness_summary"])
        self.assertTrue(res_base["clean"]["pooled"]["paired"]["EM2_vs_B0_PHYS"]["deterministic_bound_satisfied"])
        self.assertTrue(res_base["degraded"]["pooled"]["paired"]["EM2_vs_B0_PHYS"]["deterministic_bound_satisfied"])

        # 2. Frozen Stage 22A LoRA checkpoint loaded via --lora-ckpt
        mock_b = build_mock_host_bundle(dtype=torch.float32)
        inject_s20_lora(mock_b.model, init_seed=S20_INIT_SEEDS["prod"])
        snap = snapshot_s20_lora_weights(mock_b.model)
        with tempfile.TemporaryDirectory() as td:
            ckpt_p = Path(td) / "stage22a_mock_lora.pt"
            torch.save({"lora_weights": snap}, ckpt_p)
            res_lora = run_frozen_host_paired_eval(
                lora_ckpt=ckpt_p,
                device="cpu",
                dtype_str="float32",
                mock=True,
                n_roots=2,
                panels=("B1", "B2_NONDEG64"),
                frontends=("T_EM2", "T_B0_PHYS"),
                include_controls=True,
            )
        assert_all_finite(res_lora, "mock_lora")
        self.assertTrue(res_lora["passed"])
        self.assertTrue(res_lora["host"]["lora_loaded"])
        self.assertEqual(res_lora["host"]["gate_mode"], "prefix_latched")
        self.assertEqual(res_lora["host"]["trainable_params_after_freeze"], 0)


class TestRepoHygieneAndResultsArtifacts(unittest.TestCase):
    HYGIENE_PATTERNS = {
        "drive path": re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/"),
        "private directory": re.compile(r"(?i)/(?:users|home|private/var|mnt/data|windows/temp)/"),
        "network share": re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
        "email": re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}"),
        "credential": re.compile(r"(?:gh[pousr]_|github_pat_|sk-proj-)[A-Za-z0-9_]{16,}"),
        "chat archive": re.compile(r"<(?:USER_REQUEST|conversation_history)>"),
    }

    def test_zero_hygiene_violations_in_package(self) -> None:
        local_user = os.environ.get("USERNAME", "")
        files = [
            p
            for p in PKG_ROOT.rglob("*")
            if p.is_file() and "__pycache__" not in p.parts and not p.name.endswith(".pyc")
        ]
        self.assertGreater(len(files), 0)
        for path in files:
            rel = path.relative_to(PKG_ROOT).as_posix()
            self.assertFalse(path.is_symlink(), f"Symlink forbidden: {rel}")
            raw = path.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM forbidden: {rel}")
            self.assertNotIn(b"\r\n", raw, f"CRLF forbidden (pure LF required): {rel}")
            text = raw.decode("utf-8")
            normalized = text.replace("\\", "/")
            for label, pat in self.HYGIENE_PATTERNS.items():
                self.assertIsNone(pat.search(normalized), f"Hygiene violation ({label}) in {rel}")
            if len(local_user) >= 4 or (local_user and not local_user.isascii()):
                self.assertIsNone(
                    re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", text, re.I),
                    f"Machine username found in {rel}",
                )
            if rel.endswith(".json"):
                def _uniq(pairs: list[tuple[str, object]]) -> dict[str, object]:
                    d = dict(pairs)
                    if len(d) != len(pairs):
                        raise ValueError(f"Duplicate JSON key in {rel}")
                    return d

                parsed = json.loads(text, object_pairs_hook=_uniq)
                assert_all_finite(parsed, rel)
            elif rel.endswith(".md"):
                for target in re.findall(r"\[[^\]\n]+\]\(([^()\s]+)\)", text):
                    if target.startswith(("https://", "http://", "#")):
                        continue
                    t_path = target.partition("#")[0]
                    if not t_path:
                        continue
                    linked = (path.parent / t_path).resolve()
                    self.assertTrue(linked.exists(), f"Missing relative link `{target}` in {rel}")

    def test_cpu_audit_json_artifact_if_present(self) -> None:
        res_path = PKG_ROOT / "results" / "stage22_1b_cpu_audit.json"
        if not res_path.exists():
            self.skipTest("results/stage22_1b_cpu_audit.json not generated yet")
        data = json.loads(res_path.read_text(encoding="utf-8"))
        assert_all_finite(data, "stage22_1b_cpu_audit.json")
        self.assertTrue(data["passed"])
        self.assertEqual(data["primary_frontend"], PRIMARY_FRONTEND)
        self.assertEqual(data["grid_config"]["total_cells"], 12)
        self.assertEqual(data["grid_config"]["snr_grid_db"], [0.0, 5.0, 10.0, 20.0])
        self.assertEqual(data["grid_config"]["g_grid_rad"], [0.0, 2.0, 4.0])
        self.assertTrue(data["tokenizer_352_certification"]["constant_352_token_width_all_tables"])
        self.assertTrue(data["tokenizer_352_certification"]["tokenization_strictly_injective"])
        self.assertAlmostEqual(data["summary"]["T_EM2_min_state_exact_match_rate"], 1.0, places=12)
        self.assertAlmostEqual(data["summary"]["T_EM2_min_rule_host_root_strict_acc"], 1.0, places=12)
        self.assertAlmostEqual(data["summary"]["T_B0_PHYS_min_rule_host_root_strict_acc"], 0.0, places=12)
        self.assertTrue(data["summary"]["controls_power68_and_null68_all_zero_strict"])
        self.assertTrue(data["summary"]["controls_power68_and_null68_all_twin_byte_identical"])


if __name__ == "__main__":
    unittest.main()
