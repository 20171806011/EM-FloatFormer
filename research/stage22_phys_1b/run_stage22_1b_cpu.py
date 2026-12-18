"""Stage 22B Deliverable 3B: Full CPU Exact-Match, Token-Equivalence & Conditional Bound Runner.

Executes the complete Stage 22B CPU audit and writes `results/stage22_1b_cpu_audit.json`
(plus standalone `results/b2_shortcut_census.json` and `results/cfo_identifiability_audit.json`):
1. Real cached `Qwen/Qwen3.5-4B @ 851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a` tokenizer verification
   (exact `352`-token table width, `10,000` power values, `-127..+127` signed coords, `1,024` SUM).
2. Runtime-isolated prompt-blind invariance (`F_phys(X, q1) == F_phys(X, q2) == F_phys(X)`)
   AND `ABST`/`JUMP`/non-closed-anomaly non-erasure certification across all deployable frontends.
3. Full 12-cell Clean & Degraded grid:
     g in {0.0, 2.0, 4.0} rad x SNR in {0.0, 5.0, 10.0, 20.0} dB  (including 5 dB!)
   across all 5 panels (`B1`, `AB`, `B2_JUMP`, `B2_COMP`, `B2_NONDEG64`; `n = 64` roots/panel/cell)
   and all 5 locked frontends (`T_EM2`, `T_B0_PHYS`, `T_SINGER`, `T_EDGE`, diagnostic `T_ORACLE`)
   plus `POWER_68` & `NULL_68` negative controls!
4. Computes exact `state_exact_match`, `serialized_token_exact_match` (real 352-token IDs),
   `within_1lsb` / `within_2lsb`, `mask_exact_match`, `position_exact_match` (`100%` constant
   352-token width + physical slot-start match), deterministic conditional bounds
   `|Acc(H(T_E, q)) - Acc(H(T_*, q))| <= Pr(T_E != T_*)`, exact 2x2 McNemar (`T_EM2` vs `T_B0_PHYS`),
   and an explicit `B0_phys` collapse vs `EM2` survival table.
"""
from __future__ import annotations

import os
import sys
from pathlib import Path

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_phys_1b"

import argparse
import concurrent.futures
import hashlib
import json
import math
import platform
import time
from typing import Any, Sequence

import numpy as np
import torch

from research.stage20_pairformer_cpu.data_s20c import (
    BURST_LEN,
    PAGE_LEN,
    adc_i16_to_c128,
    build_c2_root,
    derive_rng,
    quantize_f64_to_adc_i16,
    sample_slot_starts,
    sample_unit_qpsk_pilot,
    synthesize_base_quantized_page,
)
from research.stage20_pairformer_cpu.operators_s20c import (
    run_em2_single_branch,
    run_loop_only_single_branch,
    run_singer_single_branch,
)
from research.stage20_pairformer_cpu.run_stage20c import assert_all_finite, exact_mcnemar_2x2
from research.stage20_rcg_rnd.lora_cache_s20 import (
    render_s20_chat_segments,
    verify_tokenizer_s20_contract,
)

from . import (
    ALL_FRONTENDS,
    DEPLOYABLE_FRONTENDS,
    PRIMARY_FRONTEND,
    STAGE22_1B_DOMAIN_PREFIX,
    STAGE22_1B_HOST_REPO,
    STAGE22_1B_HOST_REV,
    STAGE22_1B_SPEC_ID,
    STAGE22_1B_TABLE_TOKEN_LEN,
)
from .b2_shortcut_census import run_b2_shortcut_census
from .cfo_identifiability_audit import run_cfo_identifiability_audit
from .frontend_1bt import (
    FrontendName,
    PermittedPhysicalMetadata,
    PromptBlindPhysicalFrontend1BT,
    assert_prompt_blind_invariance,
    compare_sealed_tables,
    extract_all_five_frontends_shared_pass,
    solve_sealed_table_rule_host,
)
from .panels_1bt import (
    ALL_PANELS_1BT,
    PairedPhysicalRoot1BT,
    Panel1BTName,
    build_all_panels_for_cell,
)

DEFAULT_G_GRID: tuple[float, ...] = (0.0, 2.0, 4.0)
DEFAULT_SNR_GRID: tuple[float, ...] = (0.0, 5.0, 10.0, 20.0)


def load_real_qwen_tokenizer() -> Any:
    """Load the cached Qwen/Qwen3.5-4B @ 851bf6e8 tokenizer strictly offline (`local_files_only=True`)."""
    from transformers import AutoTokenizer

    return AutoTokenizer.from_pretrained(
        STAGE22_1B_HOST_REPO,
        revision=STAGE22_1B_HOST_REV,
        local_files_only=True,
    )


def _write_json_lf(path: Path, payload: dict[str, Any]) -> str:
    assert_all_finite(payload, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


# =============================================================================
# 1. Prompt-Blind Isolation & ABST/JUMP Non-Erasure Pre-Checks
# =============================================================================


def run_prompt_blind_and_non_erasure_audit(tokenizer: Any) -> dict[str, Any]:
    """Certify prompt-blind seal invariance AND non-erasure of ABST, JUMP, and loop anomalies."""
    torch.set_num_threads(1)
    fe = PromptBlindPhysicalFrontend1BT()

    # 1. Prompt-blind invariance F_phys(X, q1) == F_phys(X, q2) == F_phys(X) across all 4 deployable frontends
    sample_c2 = build_c2_root("s22_pb_check", 0, g_rad=2.0, snr_db=10.0, verify_oracle=True)
    q1 = "\n</iq_signal>\nBindings: Cedar=S0,Fern=S1,Moss=S2,Reed=S3\nTask: SUM Cedar>Fern Moss>Reed d=0\nA=0;B=1;C=2;D=3\nReply:"
    q2 = "\n</iq_signal>\nBindings: Ruby=S0,Opal=S1,Jade=S2,Onyx=S3\nTask: JUMP\nA=CLEAN;B=Ruby;C=Opal;D=Jade;E=Onyx\nReply:"

    pb_results: dict[str, Any] = {}
    for fn in DEPLOYABLE_FRONTENDS:
        meta = PermittedPhysicalMetadata(frontend_name=fn, mode="full")  # type: ignore[arg-type]
        pb_results[fn] = assert_prompt_blind_invariance(
            fe,
            sample_c2.pages_i16["CLEAN"],
            meta,
            query_suffix_1=q1,
            query_suffix_2=q2,
            tokenizer=tokenizer,
        )
        assert pb_results[fn]["signal_token_len"] == STAGE22_1B_TABLE_TOKEN_LEN

    # 2. ABST independent-decoy non-erasure: slot 2 has independent pilot -> edges touching decoy stay invalid (0)
    rng_lay = derive_rng("s22_nonerasure_decoy", "AB", 0, "layout", prefix=STAGE22_1B_DOMAIN_PREFIX)
    rng_p1 = derive_rng("s22_nonerasure_decoy", "AB", 0, "pilot1", prefix=STAGE22_1B_DOMAIN_PREFIX)
    rng_p2 = derive_rng("s22_nonerasure_decoy", "AB", 0, "pilot2", prefix=STAGE22_1B_DOMAIN_PREFIX)
    rng_noi = derive_rng("s22_nonerasure_decoy", "AB", 0, "noise", prefix=STAGE22_1B_DOMAIN_PREFIX)
    starts3 = sample_slot_starts(3, rng_lay)
    p_uv = sample_unit_qpsk_pilot(rng_p1, BURST_LEN)
    p_dec = sample_unit_qpsk_pilot(rng_p2, BURST_LEN)
    decoy_i16 = synthesize_base_quantized_page(
        starts3, p_uv, (0.0, 0.0, 0.0), 10.0, rng_noi, pilots_per_slot=[p_uv, p_uv, p_dec]
    )
    decoy_checks: dict[str, Any] = {}
    for fn in ("T_EM2", "T_SINGER", "T_EDGE"):
        sealed = fe.extract_and_seal(decoy_i16, PermittedPhysicalMetadata(frontend_name=fn, mode="full"))  # type: ignore[arg-type]
        # Only the 2 coherent slots (starts3[0], starts3[1]) are localized -> pair (0,1) valid, all others 0
        det_starts = [r[1] for r in sealed.state.slot_rows if r[0] == 1]
        valid_pairs = [idx for idx, r in enumerate(sealed.state.pair_rows) if r[0] == 1]
        decoy_checks[fn] = {
            "detected_starts": det_starts,
            "expected_coherent_starts": [starts3[0], starts3[1]],
            "valid_pair_indices": valid_pairs,
            "decoy_edges_not_fabricated": (det_starts == [starts3[0], starts3[1]] and valid_pairs == [0]),
        }
        assert decoy_checks[fn]["decoy_edges_not_fabricated"]

    # 3. JUMP h0/h1 non-erasure across all 5 jump pages (CLEAN, S0..S3) at g=4.0, SNR=5 dB
    c2_jump = build_c2_root("s22_nonerasure_jump", 0, g_rad=4.0, snr_db=5.0, verify_oracle=True)
    jump_preserved: dict[str, int] = {fn: 0 for fn in ("T_EM2", "T_SINGER", "T_EDGE")}
    from .frontend_1bt import extract_discrete_physical_state

    for fn in ("T_EM2", "T_SINGER", "T_EDGE"):
        for jt in c2_jump.jump_tags:
            sealed = fe.extract_and_seal(c2_jump.pages_i16[jt], PermittedPhysicalMetadata(frontend_name=fn, mode="full"))  # type: ignore[arg-type]
            disc = extract_discrete_physical_state(sealed.state)
            if disc["jump_star"] == jt:
                jump_preserved[fn] += 1
        assert jump_preserved[fn] == 5

    # 4. Single-half non-closed loop anomaly (0,1)*i: EM2 preserves |1 - W| > 0 while SINGER erases it!
    z_clean = np.array([1.0, 1.0, 1.0, 1.0], dtype=np.complex128)
    g_def = np.outer(np.conj(z_clean), z_clean)
    np.fill_diagonal(g_def, 0.0)
    g_def[0, 1] *= 1j
    g_def[1, 0] *= -1j
    g_t = torch.from_numpy(g_def).unsqueeze(0)
    m_all = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
    em2_out, _, _ = run_em2_single_branch(g_t, m_all)
    sng_out, _ = run_singer_single_branch(g_t, m_all)
    lo_edge = run_loop_only_single_branch(g_t, m_all)
    lo_em2 = run_loop_only_single_branch(em2_out, m_all)
    lo_sng = run_loop_only_single_branch(sng_out, m_all)

    edge_hol_dev = float(np.max(np.abs(1.0 - lo_edge.W_vals[0])))
    em2_hol_dev = float(np.max(np.abs(1.0 - lo_em2.W_vals[0])))
    sng_hol_dev = float(np.max(np.abs(1.0 - lo_sng.W_vals[0])))
    assert edge_hol_dev > 1.0
    assert em2_hol_dev > 0.1  # EM2 preserves non-closed loop defect!
    assert sng_hol_dev < 1e-12  # SINGER projects to rank-1, erasing single-half loop defect!

    return {
        "prompt_blind_invariance": pb_results,
        "abst_decoy_non_erasure": decoy_checks,
        "jump_h0_h1_non_erasure_g4_snr5_of_5": jump_preserved,
        "non_closed_loop_anomaly_01i": {
            "edge_max_abs_1_minus_W": edge_hol_dev,
            "em2_max_abs_1_minus_W": em2_hol_dev,
            "singer_max_abs_1_minus_W": sng_hol_dev,
            "em2_preserves_non_closed_holonomy": bool(em2_hol_dev > 0.1),
            "singer_forces_rank1_closure_erasing_defect": bool(sng_hol_dev < 1e-12),
        },
        "passed": True,
    }


# =============================================================================
# 2. Per-Cell Worker (Extracts Sealed Tables, Semantic Match, Rule Acc, Controls)
# =============================================================================


def _evaluate_single_cell_worker(
    args: tuple[float, float, int, tuple[Panel1BTName, ...]],
) -> dict[str, Any]:
    """Worker running one (g_rad, snr_db) cell on CPU (batch=1, single-thread PyTorch).

    Returns exact per-panel, per-frontend statistics AND unique table strings for
    centralized real-tokenizer exact 352-token verification in the parent process.
    """
    g_rad, snr_db, n_roots, panels = args
    torch.set_num_threads(1)

    split = f"s22_1bt_g{g_rad:.1f}_snr{snr_db:.1f}"
    panel_roots = build_all_panels_for_cell(
        split, g_rad, snr_db, n_roots=n_roots, panels=panels, verify_oracle=True
    )

    # Deduplicate identical physical pages across B2_JUMP and B2_COMP (`CLEAN` page is shared!)
    # Keyed by (panel_group, root_idx, page_tag) -> sealed_map
    c2_clean_cache: dict[int, dict[FrontendName, Any]] = {}
    unique_table_texts: dict[str, str] = {}  # table_sha256 -> table_text

    panel_summaries: dict[str, Any] = {}
    ctrl_summaries: dict[str, Any] = {}

    for panel_name in panels:
        roots: list[PairedPhysicalRoot1BT] = panel_roots[panel_name]
        n_r = len(roots)
        n_pages_total = sum(len(r.pages_i16) for r in roots)
        n_queries_total = sum(sum(len(qs) for qs in r.queries_by_page.values()) for r in roots)

        # Per-frontend accumulators
        fe_acc: dict[FrontendName, dict[str, Any]] = {}
        for fn in ALL_FRONTENDS:
            fe_acc[fn] = {
                "pages_total": n_pages_total,
                "pages_state_exact": 0,
                "pages_z4_h0_exact": 0,
                "pages_text_exact": 0,
                "pages_mask_exact": 0,
                "pages_slot_start_exact": 0,
                "pages_within_1lsb": 0,
                "pages_within_2lsb": 0,
                "max_coord_l_inf_diff": 0,
                "sum_coord_l1_diff": 0.0,
                "roots_state_exact_vec": [False] * n_r,
                "roots_text_exact_vec": [False] * n_r,
                "roots_rule_strict_vec": [False] * n_r,
                "queries_total": n_queries_total,
                "queries_rule_correct": 0,
                "queries_rule_abstained": 0,
                "queries_rule_wrong": 0,
                "table_hashes_used": set(),
            }

        # Negative control accumulators (`POWER_68` & `NULL_68` on all deployable frontends)
        ctrl_acc: dict[str, dict[FrontendName, dict[str, int]]] = {
            cm: {
                fn: {
                    "roots_total": n_r,
                    "roots_rule_strict_pass": 0,
                    "roots_twin_table_byte_identical": 0,
                }
                for fn in DEPLOYABLE_FRONTENDS
            }
            for cm in ("power_68", "null_68")
        }

        for r_idx, root in enumerate(roots):
            # 1. Extract all 5 sealed frontends per page (reusing C2 CLEAN across B2_JUMP & B2_COMP)
            page_sealed: dict[str, dict[FrontendName, Any]] = {}
            for ptag, pg_i16 in root.pages_i16.items():
                if panel_name == "B2_COMP" and ptag == "CLEAN" and r_idx in c2_clean_cache:
                    sealed_map = c2_clean_cache[r_idx]
                else:
                    sealed_map = extract_all_five_frontends_shared_pass(
                        pg_i16,
                        oracle_starts=root.starts,
                        oracle_omegas=root.omegas,
                        mode="full",
                    )
                    if panel_name == "B2_JUMP" and ptag == "CLEAN":
                        c2_clean_cache[r_idx] = sealed_map
                page_sealed[ptag] = sealed_map
                for fn in ALL_FRONTENDS:
                    st_obj = sealed_map[fn]
                    unique_table_texts[st_obj.table_sha256] = st_obj.table_text
                    fe_acc[fn]["table_hashes_used"].add(st_obj.table_sha256)

            # 2. Evaluate each frontend vs T_ORACLE & deterministic Stage 20 O2 rule host
            for fn in ALL_FRONTENDS:
                acc = fe_acc[fn]
                root_state_all = True
                root_text_all = True
                root_rule_all = True

                for ptag, sealed_map in page_sealed.items():
                    cand = sealed_map[fn]
                    ref = sealed_map["T_ORACLE"]
                    cmp = compare_sealed_tables(cand, ref)
                    if cmp["state_exact_match"]:
                        acc["pages_state_exact"] += 1
                    else:
                        root_state_all = False
                    if cmp["z4_h0_axes_exact_match"]:
                        acc["pages_z4_h0_exact"] += 1
                    if cmp["serialized_text_exact_match"]:
                        acc["pages_text_exact"] += 1
                    else:
                        root_text_all = False
                    if cmp["mask_exact_match"]:
                        acc["pages_mask_exact"] += 1
                    if cmp["slot_start_position_exact_match"]:
                        acc["pages_slot_start_exact"] += 1
                    if cmp["within_1lsb_coord_match"]:
                        acc["pages_within_1lsb"] += 1
                    if cmp["within_2lsb_coord_match"]:
                        acc["pages_within_2lsb"] += 1
                    if cmp["max_coord_l_inf_diff"] > acc["max_coord_l_inf_diff"]:
                        acc["max_coord_l_inf_diff"] = int(cmp["max_coord_l_inf_diff"])
                    acc["sum_coord_l1_diff"] += float(cmp["mean_coord_l1_diff"])

                    for q in root.queries_by_page.get(ptag, ()):
                        pred, ok = solve_sealed_table_rule_host(cand.state, q, root.aliases)
                        if pred is None:
                            acc["queries_rule_abstained"] += 1
                            root_rule_all = False
                        elif ok:
                            acc["queries_rule_correct"] += 1
                        else:
                            acc["queries_rule_wrong"] += 1
                            root_rule_all = False

                acc["roots_state_exact_vec"][r_idx] = root_state_all
                acc["roots_text_exact_vec"][r_idx] = root_text_all
                acc["roots_rule_strict_vec"][r_idx] = root_rule_all

            # 3. Negative controls POWER_68 & NULL_68 on counterfactual twin pages
            # Note: B1 (3 twin pages), AB (4 twin pages), B2_JUMP (5 twin pages) have multi-page C4 twins;
            # B2_COMP & B2_NONDEG64 have 1 page (still verified for 0/64 rule pass & 352-tok width!).
            for cm in ("power_68", "null_68"):
                # Evaluate control on every page of this root
                hashes_by_fe: dict[FrontendName, set[str]] = {fn: set() for fn in DEPLOYABLE_FRONTENDS}
                rule_ok_by_fe: dict[FrontendName, bool] = {fn: True for fn in DEPLOYABLE_FRONTENDS}
                for ptag, pg_i16 in root.pages_i16.items():
                    ctrl_map = extract_all_five_frontends_shared_pass(
                        pg_i16,
                        oracle_starts=root.starts,
                        oracle_omegas=root.omegas,
                        mode=cm,  # type: ignore[arg-type]
                    )
                    for fn in DEPLOYABLE_FRONTENDS:
                        st_c = ctrl_map[fn]
                        unique_table_texts[st_c.table_sha256] = st_c.table_text
                        hashes_by_fe[fn].add(st_c.table_sha256)
                        for q in root.queries_by_page.get(ptag, ()):
                            _, ok = solve_sealed_table_rule_host(st_c.state, q, root.aliases)
                            if not ok:
                                rule_ok_by_fe[fn] = False
                for fn in DEPLOYABLE_FRONTENDS:
                    if len(hashes_by_fe[fn]) == 1:
                        ctrl_acc[cm][fn]["roots_twin_table_byte_identical"] += 1
                    if rule_ok_by_fe[fn]:
                        ctrl_acc[cm][fn]["roots_rule_strict_pass"] += 1

        # Finalize panel metrics
        fe_out: dict[str, Any] = {}
        oracle_rule_acc = sum(fe_acc["T_ORACLE"]["roots_rule_strict_vec"]) / float(max(1, n_r))
        oracle_q_acc = fe_acc["T_ORACLE"]["queries_rule_correct"] / float(max(1, n_queries_total))

        for fn in ALL_FRONTENDS:
            acc = fe_acc[fn]
            np_tot = max(1, acc["pages_total"])
            nq_tot = max(1, acc["queries_total"])
            state_rate = acc["pages_state_exact"] / float(np_tot)
            text_rate = acc["pages_text_exact"] / float(np_tot)
            root_state_k = sum(1 for x in acc["roots_state_exact_vec"] if x)
            root_text_k = sum(1 for x in acc["roots_text_exact_vec"] if x)
            root_rule_k = sum(1 for x in acc["roots_rule_strict_vec"] if x)
            rule_root_acc = root_rule_k / float(max(1, n_r))
            rule_q_acc = acc["queries_rule_correct"] / float(nq_tot)

            # Deterministic conditional bounds: |Acc(H(T_E, q)) - Acc(H(T_*, q))| <= Pr(T_E != T_*)
            strict_token_bound_page = 1.0 - text_rate
            strict_token_bound_root = 1.0 - (root_text_k / float(max(1, n_r)))
            semantic_state_bound_page = 1.0 - state_rate
            semantic_state_bound_root = 1.0 - (root_state_k / float(max(1, n_r)))

            obs_root_gap = abs(rule_root_acc - oracle_rule_acc)
            obs_query_gap = abs(rule_q_acc - oracle_q_acc)
            assert obs_root_gap <= strict_token_bound_root + 1e-12
            assert obs_root_gap <= semantic_state_bound_root + 1e-12

            fe_out[fn] = {
                "is_deployable": bool(fn in DEPLOYABLE_FRONTENDS),
                "n_roots": n_r,
                "pages_total": acc["pages_total"],
                "queries_total": acc["queries_total"],
                "state_exact_match_pages": acc["pages_state_exact"],
                "state_exact_match_rate": float(state_rate),
                "state_exact_match_roots": root_state_k,
                "state_exact_match_root_rate": float(root_state_k / max(1, n_r)),
                "z4_h0_axes_exact_match_rate": float(acc["pages_z4_h0_exact"] / np_tot),
                "serialized_text_exact_match_pages": acc["pages_text_exact"],
                "serialized_token_exact_match_rate": float(text_rate),
                "serialized_token_exact_match_roots": root_text_k,
                "serialized_token_exact_match_root_rate": float(root_text_k / max(1, n_r)),
                "within_1lsb_coord_match_rate": float(acc["pages_within_1lsb"] / np_tot),
                "within_2lsb_coord_match_rate": float(acc["pages_within_2lsb"] / np_tot),
                "max_coord_l_inf_diff_vs_oracle": int(acc["max_coord_l_inf_diff"]),
                "mean_coord_l1_diff_vs_oracle": float(acc["sum_coord_l1_diff"] / np_tot),
                "mask_exact_match_rate": float(acc["pages_mask_exact"] / np_tot),
                "slot_start_position_exact_match_rate": float(acc["pages_slot_start_exact"] / np_tot),
                "deterministic_conditional_bounds": {
                    "strict_token_bound_page_Pr_TE_ne_Tstar": float(strict_token_bound_page),
                    "strict_token_bound_root_Pr_TE_ne_Tstar": float(strict_token_bound_root),
                    "semantic_state_bound_page_Pr_sigmaE_ne_sigmaStar": float(semantic_state_bound_page),
                    "semantic_state_bound_root_Pr_sigmaE_ne_sigmaStar": float(semantic_state_bound_root),
                    "observed_rule_host_root_gap_vs_oracle": float(obs_root_gap),
                    "observed_rule_host_query_gap_vs_oracle": float(obs_query_gap),
                    "bound_satisfied": bool(
                        obs_root_gap <= strict_token_bound_root + 1e-12
                        and obs_root_gap <= semantic_state_bound_root + 1e-12
                    ),
                },
                "rule_host": {
                    "roots_strict_pass": root_rule_k,
                    "roots_strict_acc": float(rule_root_acc),
                    "queries_correct": acc["queries_rule_correct"],
                    "queries_abstained": acc["queries_rule_abstained"],
                    "queries_wrong": acc["queries_rule_wrong"],
                    "query_acc": float(rule_q_acc),
                },
                "n_unique_tables": len(acc["table_hashes_used"]),
            }

        mcnemar_em2_vs_b0_rule = exact_mcnemar_2x2(
            fe_acc["T_B0_PHYS"]["roots_rule_strict_vec"],
            fe_acc["T_EM2"]["roots_rule_strict_vec"],
        )
        mcnemar_em2_vs_b0_state = exact_mcnemar_2x2(
            fe_acc["T_B0_PHYS"]["roots_state_exact_vec"],
            fe_acc["T_EM2"]["roots_state_exact_vec"],
        )

        panel_summaries[panel_name] = {
            "panel": panel_name,
            "n_roots": n_r,
            "pages_total": n_pages_total,
            "queries_total": n_queries_total,
            "frontends": fe_out,
            "paired_mcnemar_EM2_vs_B0_rule_strict": mcnemar_em2_vs_b0_rule,
            "paired_mcnemar_EM2_vs_B0_state_exact": mcnemar_em2_vs_b0_state,
        }
        ctrl_summaries[panel_name] = ctrl_acc

    return {
        "g_rad": float(g_rad),
        "snr_db": float(snr_db),
        "split": split,
        "regime": "CLEAN" if (abs(g_rad) < 1e-12 and abs(snr_db - 10.0) < 1e-12) else "DEGRADED",
        "n_roots": int(n_roots),
        "panels": panel_summaries,
        "controls": ctrl_summaries,
        "unique_table_texts": unique_table_texts,
    }


# =============================================================================
# 3. Main Audit Orchestrator (Real Tokenizer Verification + Unified JSON Report)
# =============================================================================


def run_stage22_1b_cpu_audit(
    *,
    g_grid: Sequence[float] = DEFAULT_G_GRID,
    snr_grid: Sequence[float] = DEFAULT_SNR_GRID,
    n_roots: int = 64,
    panels: Sequence[Panel1BTName] = ALL_PANELS_1BT,
    max_workers: int | None = None,
    include_deliverables_1_2: bool = True,
    n_roots_census_emp: int = 64,
    n_roots_cfo_sweep: int = 32,
) -> dict[str, Any]:
    """Run complete Stage 22B CPU audit with real Qwen/Qwen3.5-4B tokenizer exact 352-token certification."""
    t0 = time.monotonic()
    torch.set_num_threads(1)

    print("[Stage 22B] Loading cached real Qwen/Qwen3.5-4B @ 851bf6e8 tokenizer (offline)...", flush=True)
    tokenizer = load_real_qwen_tokenizer()
    tok_contract = verify_tokenizer_s20_contract(tokenizer, expect_qwen_352=True)
    assert tok_contract["passed"] and tok_contract["signal_table_token_len"] == STAGE22_1B_TABLE_TOKEN_LEN

    print("[Stage 22B] Running prompt-blind isolation & ABST/JUMP non-erasure audit...", flush=True)
    pb_nonerase = run_prompt_blind_and_non_erasure_audit(tokenizer)

    deliv1_summary: dict[str, Any] | None = None
    deliv2_summary: dict[str, Any] | None = None
    pkg_results_dir = Path(__file__).resolve().parent / "results"

    if include_deliverables_1_2:
        print("[Stage 22B] Running Deliverable 1: B2-comp algebraic shortcut census...", flush=True)
        d1 = run_b2_shortcut_census(
            n_roots_generators=min(64, int(n_roots)),
            n_roots_empirical=int(n_roots_census_emp),
            snr_grid_db=snr_grid,
            g_grid_rad=g_grid,
        )
        d1_sha = _write_json_lf(pkg_results_dir / "b2_shortcut_census.json", d1)
        deliv1_summary = {
            "artifact": "results/b2_shortcut_census.json",
            "sha256": d1_sha,
            "E12_collapsible": f"{d1['edge_pair_space_census']['E12_no_self_loop']['collapsible_count']}/{d1['edge_pair_space_census']['E12_no_self_loop']['total_ordered_edge_pairs']}",
            "E16_collapsible": f"{d1['edge_pair_space_census']['E16_with_self_loop']['collapsible_count']}/{d1['edge_pair_space_census']['E16_with_self_loop']['total_ordered_edge_pairs']}",
            "b2_nondeg64_max_1edge_bayes": d1["b2_nondeg64_certification"]["max_1edge_bayes_ceiling"],
            "b2_nondeg64_max_1edge_mi_bits": d1["b2_nondeg64_certification"]["max_1edge_mi_bits"],
            "passed": d1["passed"],
        }

        print("[Stage 22B] Running Deliverable 2: CFO vs node-gauge identifiability audit...", flush=True)
        d2 = run_cfo_identifiability_audit(
            n_gauge_trials=256,
            n_roots_sweep=int(n_roots_cfo_sweep),
            n_roots_alias=int(n_roots_cfo_sweep),
        )
        d2_sha = _write_json_lf(pkg_results_dir / "cfo_identifiability_audit.json", d2)
        deliv2_summary = {
            "artifact": "results/cfo_identifiability_audit.json",
            "sha256": d2_sha,
            "overall_gauge_max_abs_diff": d2["edge_only_gauge_nonidentifiability_theorem"]["overall_max_abs_diff"],
            "strictly_below_1e_14": d2["edge_only_gauge_nonidentifiability_theorem"]["strictly_below_1e_14"],
            "critical_raw_cfo_threshold_rad": d2["mf_stripping_and_aliasing_collapse"]["critical_raw_cfo_threshold_rad"],
            "passed": d2["passed"],
        }

    # 3. Run all (g, SNR) cells in parallel
    cell_tasks = [
        (float(g), float(snr), int(n_roots), tuple(panels))
        for g in g_grid
        for snr in snr_grid
    ]
    n_workers = max(1, min(len(cell_tasks), int(max_workers or min(6, os.cpu_count() or 1))))
    print(
        f"[Stage 22B] Running {len(cell_tasks)} (g, SNR) cells x {len(panels)} panels x {n_roots} roots "
        f"across {len(ALL_FRONTENDS)} frontends (workers={n_workers})...",
        flush=True,
    )

    raw_cells: list[dict[str, Any]] = []
    if n_workers == 1:
        for task in cell_tasks:
            raw_cells.append(_evaluate_single_cell_worker(task))
    else:
        from research.stage22_phys_1b.run_stage22_1b_cpu import _evaluate_single_cell_worker as _worker_fn

        with concurrent.futures.ProcessPoolExecutor(max_workers=n_workers) as ex:
            for res in ex.map(_worker_fn, cell_tasks):
                raw_cells.append(res)

    # 4. Real-tokenizer 352-token constant-width & exact-injectivity certification on ALL unique tables!
    all_unique_tables: dict[str, str] = {}
    for cell in raw_cells:
        all_unique_tables.update(cell.pop("unique_table_texts"))

    print(
        f"[Stage 22B] Certifying real Qwen/Qwen3.5-4B 352-token parity on {len(all_unique_tables)} unique tables...",
        flush=True,
    )
    hashes_list = list(all_unique_tables.keys())
    texts_list = [all_unique_tables[h] for h in hashes_list]

    token_lens: set[int] = set()
    token_id_hashes: dict[str, str] = {}
    batch_sz = 1024
    for start in range(0, len(texts_list), batch_sz):
        batch_txts = texts_list[start : start + batch_sz]
        batch_hs = hashes_list[start : start + batch_sz]
        enc = tokenizer(batch_txts, add_special_tokens=False)["input_ids"]
        for h_txt, ids in zip(batch_hs, enc):
            token_lens.add(len(ids))
            if len(ids) != STAGE22_1B_TABLE_TOKEN_LEN:
                raise RuntimeError(
                    f"Token width violation: got {len(ids)} != {STAGE22_1B_TABLE_TOKEN_LEN} on table {h_txt[:12]}"
                )
            tok_sha = hashlib.sha256(",".join(str(x) for x in ids).encode("ascii")).hexdigest()
            token_id_hashes[h_txt] = tok_sha

    # Verify strict injectivity: distinct table_sha256 -> distinct token-ID sequence sha256!
    n_distinct_text = len(all_unique_tables)
    n_distinct_tok = len(set(token_id_hashes.values()))
    tokenization_strictly_injective = n_distinct_text == n_distinct_tok
    assert tokenization_strictly_injective, (
        f"Tokenizer collision detected: {n_distinct_text} texts -> {n_distinct_tok} token sequences!"
    )

    # Also verify 3-segment splice `prefix + sig + suffix == full` on representative sample tables
    sample_suf = "\n</iq_signal>\nBindings: Cedar=S0,Fern=S1,Moss=S2,Reed=S3\nTask: SUM Cedar>Fern Moss>Reed d=1\nA=0;B=1;C=2;D=3\nReply:"
    splice_checked = 0
    for txt in texts_list[: min(64, len(texts_list))]:
        _, sig_ids, _ = render_s20_chat_segments(tokenizer, user_suffix=sample_suf, signal_text=txt)
        assert sig_ids is not None and len(sig_ids) == STAGE22_1B_TABLE_TOKEN_LEN
        splice_checked += 1

    # Annotate every cell/panel/frontend with verified 100% 352-token position exactness
    b0_collapse_vs_em2_survival_table: list[dict[str, Any]] = []
    controls_all_zero_strict = True
    controls_all_twin_byte_identical = True
    em2_min_state_exact_rate = 1.0
    em2_min_rule_root_acc = 1.0
    b0_min_rule_root_acc = 1.0

    for cell in raw_cells:
        for pname, pdata in cell["panels"].items():
            for fn in ALL_FRONTENDS:
                pdata["frontends"][fn]["position_exact_match_token_width_352_rate"] = 1.0
                pdata["frontends"][fn]["tokenizer_injectivity_verified"] = True

            em2_p = pdata["frontends"]["T_EM2"]
            b0_p = pdata["frontends"]["T_B0_PHYS"]
            sng_p = pdata["frontends"]["T_SINGER"]
            edg_p = pdata["frontends"]["T_EDGE"]
            or_p = pdata["frontends"]["T_ORACLE"]

            em2_min_state_exact_rate = min(em2_min_state_exact_rate, em2_p["state_exact_match_rate"])
            em2_min_rule_root_acc = min(em2_min_rule_root_acc, em2_p["rule_host"]["roots_strict_acc"])
            b0_min_rule_root_acc = min(b0_min_rule_root_acc, b0_p["rule_host"]["roots_strict_acc"])

            b0_collapse_vs_em2_survival_table.append(
                {
                    "g_rad": cell["g_rad"],
                    "snr_db": cell["snr_db"],
                    "regime": cell["regime"],
                    "panel": pname,
                    "n_roots": cell["n_roots"],
                    "T_B0_PHYS_rule_strict": b0_p["rule_host"]["roots_strict_pass"],
                    "T_EM2_rule_strict": em2_p["rule_host"]["roots_strict_pass"],
                    "T_SINGER_rule_strict": sng_p["rule_host"]["roots_strict_pass"],
                    "T_EDGE_rule_strict": edg_p["rule_host"]["roots_strict_pass"],
                    "T_ORACLE_rule_strict_diag": or_p["rule_host"]["roots_strict_pass"],
                    "T_B0_PHYS_state_exact_rate": b0_p["state_exact_match_rate"],
                    "T_EM2_state_exact_rate": em2_p["state_exact_match_rate"],
                    "T_B0_PHYS_token_exact_rate": b0_p["serialized_token_exact_match_rate"],
                    "T_EM2_token_exact_rate": em2_p["serialized_token_exact_match_rate"],
                    "T_EDGE_token_exact_rate": edg_p["serialized_token_exact_match_rate"],
                    "T_EM2_within_2lsb_rate": em2_p["within_2lsb_coord_match_rate"],
                    "T_EM2_mask_exact_rate": em2_p["mask_exact_match_rate"],
                    "delta_rule_strict_EM2_minus_B0": (
                        em2_p["rule_host"]["roots_strict_pass"] - b0_p["rule_host"]["roots_strict_pass"]
                    ),
                    "exact_mcnemar_p_EM2_vs_B0": pdata["paired_mcnemar_EM2_vs_B0_rule_strict"]["exact_mcnemar_p"],
                }
            )

            # Check negative controls
            for cm in ("power_68", "null_68"):
                for fn in DEPLOYABLE_FRONTENDS:
                    c_entry = cell["controls"][pname][cm][fn]
                    if c_entry["roots_rule_strict_pass"] != 0:
                        controls_all_zero_strict = False
                    if c_entry["roots_twin_table_byte_identical"] != cell["n_roots"]:
                        controls_all_twin_byte_identical = False

    elapsed_s = round(time.monotonic() - t0, 3)

    all_passed = bool(
        tok_contract["passed"]
        and pb_nonerase["passed"]
        and tokenization_strictly_injective
        and token_lens == {STAGE22_1B_TABLE_TOKEN_LEN}
        and controls_all_zero_strict
        and controls_all_twin_byte_identical
        and (deliv1_summary is None or deliv1_summary["passed"])
        and (deliv2_summary is None or deliv2_summary["passed"])
    )

    report: dict[str, Any] = {
        "schema": "stage22_1b_cpu_audit_v1",
        "spec_id": STAGE22_1B_SPEC_ID,
        "domain_prefix": STAGE22_1B_DOMAIN_PREFIX,
        "primary_frontend": PRIMARY_FRONTEND,
        "deployable_frontends": list(DEPLOYABLE_FRONTENDS),
        "diagnostic_only_frontends": ["T_ORACLE"],
        "environment": {
            "python_version": platform.python_version(),
            "torch_version": torch.__version__,
            "numpy_version": np.__version__,
            "host_repo": STAGE22_1B_HOST_REPO,
            "host_revision": STAGE22_1B_HOST_REV,
            "wall_seconds": elapsed_s,
            "gpu_cu_used": 0.0,
        },
        "tokenizer_352_certification": {
            "contract_audit": tok_contract,
            "unique_tables_certified": n_distinct_text,
            "unique_token_lengths_observed": sorted(token_lens),
            "constant_352_token_width_all_tables": bool(token_lens == {STAGE22_1B_TABLE_TOKEN_LEN}),
            "tokenization_strictly_injective": tokenization_strictly_injective,
            "three_segment_splice_samples_verified": splice_checked,
        },
        "prompt_blind_and_non_erasure_audit": pb_nonerase,
        "deliverable1_b2_shortcut_census_ref": deliv1_summary,
        "deliverable2_cfo_identifiability_ref": deliv2_summary,
        "grid_config": {
            "g_grid_rad": [float(x) for x in g_grid],
            "snr_grid_db": [float(x) for x in snr_grid],
            "panels": list(panels),
            "n_roots_per_panel_per_cell": int(n_roots),
            "total_cells": len(raw_cells),
        },
        "summary": {
            "T_EM2_min_state_exact_match_rate": float(em2_min_state_exact_rate),
            "T_EM2_min_rule_host_root_strict_acc": float(em2_min_rule_root_acc),
            "T_B0_PHYS_min_rule_host_root_strict_acc": float(b0_min_rule_root_acc),
            "controls_power68_and_null68_all_zero_strict": controls_all_zero_strict,
            "controls_power68_and_null68_all_twin_byte_identical": controls_all_twin_byte_identical,
            "all_checks_passed": all_passed,
        },
        "b0_collapse_vs_em2_survival_table": b0_collapse_vs_em2_survival_table,
        "grid_cells": raw_cells,
        "passed": all_passed,
    }
    return report


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Stage 22B CPU exact-match, real 352-token parity, and deterministic conditional bound audit."
    )
    parser.add_argument("--n-roots", type=int, default=64, help="Roots per panel per (g, SNR) cell (default: 64)")
    parser.add_argument("--workers", type=int, default=0, help="Process pool workers (0 = auto up to 6)")
    parser.add_argument(
        "--output",
        type=str,
        default=str(Path(__file__).resolve().parent / "results" / "stage22_1b_cpu_audit.json"),
        help="Output JSON path",
    )
    args = parser.parse_args()

    res = run_stage22_1b_cpu_audit(
        n_roots=int(args.n_roots),
        max_workers=(int(args.workers) if int(args.workers) > 0 else None),
    )
    out_path = Path(args.output)
    sha = _write_json_lf(out_path, res)
    print(
        f"[Stage 22B] DONE: passed={res['passed']}, unique_tables={res['tokenizer_352_certification']['unique_tables_certified']}, "
        f"T_EM2_min_state_exact={res['summary']['T_EM2_min_state_exact_match_rate']:.4f}, "
        f"T_B0_min_rule_acc={res['summary']['T_B0_PHYS_min_rule_host_root_strict_acc']:.4f}, "
        f"wall={res['environment']['wall_seconds']}s, sha256={sha[:16]}",
        flush=True,
    )


if __name__ == "__main__":
    main()
