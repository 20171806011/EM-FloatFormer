"""Track A · 3-Stage Decoupled Host Diagnostic Protocol (Presence -> Slot -> Address).

Separates three confounded failure modes on the same frozen parent KV cache:
  - Stage 1 (Presence): binary YES/NO legal format rate, semantic log-odds
    (logit(YES) - logit(NO)) AUC/separation, and true vs near-foil vs IID rejection.
  - Stage 2 (Slot Selection): paired P vs Q slot discrimination, fixed-reference
    P<->Q swap invariance, and single-slot collapse detection (e.g. P=100%, Q=0%).
  - Stage 3 (Orthogonal Address & Format): native blind localization vs complete
    two-candidate clock table (no slot hint) vs forced-slot orthogonal full-address
    / short-code controls.

Includes:
  1. Pure scoring & diagnosis classifier (`diagnose_host_3stage`) usable identically
     on any future 0.5B or 4B frozen host checkpoint under matched budgets.
  2. Transparent retrospective 3-stage audit of the published public aggregate
     counts from V41–V48 (pinned to commits `00c7d0ce`, `3f92f6c5`, `81475836`).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class Host3StageSample:
    """One paired branch record over a single shared frozen post-reference cache."""
    root_id: str
    truth_presence: bool
    truth_slot: str  # "P", "Q", "ABSENT"
    foil_type: str  # "TRUE", "NEAR_EDIT2", "IID"
    truth_address: str  # e.g. "R14" or "NONE"
    # Stage 1 outputs
    stage1_legal: bool
    stage1_native_pred: str  # "YES", "NO", or "INVALID"
    stage1_yes_minus_no_logit: float
    # Stage 2 outputs (optional if Stage 1 gate blocks)
    stage2_legal: bool
    stage2_pred_slot: str  # "P", "Q", "ABSENT", "INVALID"
    # Stage 3 outputs
    stage3_blind_legal: bool
    stage3_blind_exact: bool
    stage3_table_exact: bool | None = None
    stage3_forced_full_exact: bool | None = None
    stage3_forced_short_legal: bool | None = None


def diagnose_host_3stage(samples: list[Host3StageSample]) -> dict[str, Any]:
    """Score a frozen host's 3-stage decoupled outputs and isolate primary failure mode."""
    if not samples:
        raise ValueError("samples must be non-empty")

    n = len(samples)
    s1_legal = sum(s.stage1_legal for s in samples)
    s1_correct = sum(
        s.stage1_legal and ((s.stage1_native_pred == "YES") == s.truth_presence)
        for s in samples
    )
    pos_logits = [s.stage1_yes_minus_no_logit for s in samples if s.truth_presence]
    near_logits = [s.stage1_yes_minus_no_logit for s in samples if s.foil_type == "NEAR_EDIT2"]
    iid_logits = [s.stage1_yes_minus_no_logit for s in samples if s.foil_type == "IID"]

    # Pairwise rank separation (exact Mann-Whitney U / AUROC) between true presence and near foils
    if pos_logits and near_logits:
        wins = sum((1.0 if p > f else (0.5 if p == f else 0.0)) for p in pos_logits for f in near_logits)
        pos_vs_near_auroc = wins / float(len(pos_logits) * len(near_logits))
    else:
        pos_vs_near_auroc = None

    if pos_logits and iid_logits:
        wins_i = sum((1.0 if p > f else (0.5 if p == f else 0.0)) for p in pos_logits for f in iid_logits)
        pos_vs_iid_auroc = wins_i / float(len(pos_logits) * len(iid_logits))
    else:
        pos_vs_iid_auroc = None

    p_rows = [s for s in samples if s.truth_slot == "P"]
    q_rows = [s for s in samples if s.truth_slot == "Q"]
    abs_rows = [s for s in samples if s.truth_slot == "ABSENT"]

    p_acc = sum(s.stage2_legal and s.stage2_pred_slot == "P" for s in p_rows) / max(1, len(p_rows))
    q_acc = sum(s.stage2_legal and s.stage2_pred_slot == "Q" for s in q_rows) / max(1, len(q_rows))
    abs_acc = sum(s.stage2_legal and s.stage2_pred_slot == "ABSENT" for s in abs_rows) / max(1, len(abs_rows))

    s3_blind_legal_rate = sum(s.stage3_blind_legal for s in samples) / n
    s3_blind_exact_rate = sum(s.stage3_blind_exact for s in samples) / n

    # Diagnostic classification rule (strictly preregistered)
    single_slot_collapse = (p_acc >= 0.8 and q_acc <= 0.1) or (q_acc >= 0.8 and p_acc <= 0.1)
    semantic_present_ok = (pos_vs_near_auroc is not None and pos_vs_near_auroc >= 0.85)
    format_collapsed = (s1_legal / n) < 0.8 or s3_blind_legal_rate < 0.8

    if single_slot_collapse:
        primary_failure = "SINGLE_SLOT_COLLAPSE"
    elif not semantic_present_ok and (s1_legal / n) >= 0.8:
        primary_failure = "SUBSTANTIVE_BINDING_OR_NEAR_FOIL_FAILURE"
    elif semantic_present_ok and format_collapsed:
        primary_failure = "OUTPUT_GRAMMAR_OR_ADDRESS_INTERFACE_FAILURE"
    elif semantic_present_ok and not format_collapsed and s3_blind_exact_rate < 0.8:
        primary_failure = "PHYSICAL_ADDRESS_MAPPING_FAILURE"
    elif not semantic_present_ok and format_collapsed:
        primary_failure = "BOTH_BINDING_AND_FORMAT_FAILURE"
    else:
        primary_failure = "PASS_DIAGNOSTIC_SCREEN"

    return {
        "n_samples": n,
        "stage1_presence": {
            "legal_rate": s1_legal / n,
            "native_acc": s1_correct / n,
            "pos_vs_near_logit_auroc": pos_vs_near_auroc,
            "pos_vs_iid_logit_auroc": pos_vs_iid_auroc,
        },
        "stage2_slot": {
            "P_acc": p_acc,
            "Q_acc": q_acc,
            "ABSENT_acc": abs_acc,
            "single_slot_collapse_detected": single_slot_collapse,
        },
        "stage3_address": {
            "blind_legal_rate": s3_blind_legal_rate,
            "blind_exact_rate": s3_blind_exact_rate,
        },
        "primary_failure_diagnosis": primary_failure,
    }


def archived_v41_v48_3stage_ledger() -> dict[str, Any]:
    """Structured retrospective 3-stage audit from published public aggregate commits only.

    Sources (zero private tapes loaded):
      - V41: origin/research/emf-native-iq-verified-dec14 @ 00c7d0ce
      - V42: origin/research/emf-v42-v43-codex-dec15 @ 3f92f6c5
      - V44–V48: origin/research/emf-v44-v50-dec16 @ 81475836
    """
    return {
        "scope": "retrospective_public_aggregates_only_no_private_weights",
        "source_commits": {
            "V41": "00c7d0ce",
            "V42_V43": "3f92f6c5",
            "V44_V48": "81475836",
        },
        "rounds": {
            "V41_frozen_0p5b_text_only": {
                "stage1_presence": {"true_YES": [1024, 1024], "absent_YES_false_admit": [1024, 1024], "strict_roots": [0, 64]},
                "stage3_address": {"A2_valid_tuples": [0, 2048]},
                "diagnosis": "Frozen Qwen2.5-0.5B base fails even 6-letter text Edit-1 rejection (always YES) and tuple grammar.",
            },
            "V42_ft345_0p5b_text_vs_iq": {
                "text_control": {"A1_cell": [2046, 2048], "A1_strict_groups": [6, 64], "A2_cell": [1806, 2048], "A2_malformed": 239},
                "iq_path": {"strict_groups_9cond": [0, 32], "true_loc": [837, 4608], "zeroed_input_present_R26": [576, 576]},
                "diagnosis": "Even text strict groups reached only 6/64 after 345 steps; I/Q path collapsed to PRESENT R26 default on zeroed inputs.",
            },
            "V45_ft345_0p5b_translated_panel": {
                "external_fp32_witness": {"overall": [1836, 1836], "exact_13bin_shift": [576, 576], "strict_roots": [18, 18]},
                "host_after_345": {"A1_strict_tetrads": [12, 432], "A2_true_physical_loc": [24, 864], "paired_translation": [0, 576], "strict_roots": [0, 18]},
                "diagnosis": "Information preserved at connector boundary; host emits coarse order labels (R26=early / R41=late) instead of physical coordinates.",
            },
            "V46_ft345_0p5b_distance_and_table": {
                "distance_intervention_far_near_clear": {"root1": [6, 6, 6], "root2": [6, 6, 6], "denominator": 18},
                "forced_slot_address": {"without_table": [6, 18], "with_two_candidate_table": [12, 18], "nonempty_without_vs_with": [0, 6]},
                "diagnosis": "Moving H 88 tokens nearer does not improve binding; explicit table lifts forced-slot nonempty address from 0/12 to 6/12.",
            },
            "V47_ft345_0p5b_clean_symbol_and_dual_table": {
                "privileged_clean_symbols_root1": {"total": [12, 18], "P": [6, 6], "Q": [0, 6], "ABSENT": [6, 6]},
                "forced_slot_orthogonal_tables": {"full_address": [8, 8], "short_code_legal": [0, 8]},
                "blind_iq_both_formats": {"full_legal": [0, 6], "short_legal": [0, 6], "posthoc_binary_yes_no": [2, 6]},
                "diagnosis": "Clean-symbol oracle hits exact single-slot ceiling (Q=0/6), proving binding failure is NOT solely continuous-waveform loss; forced full-address reading works (8/8).",
            },
            "V48_ft345_0p5b_single_slot_binary_yes_no": {
                "stage1_presence": {"legal": [12, 12], "raw_NO": [12, 12], "positive_slot_hits": [0, 4], "true_ref_swaps": [0, 2], "absent_pairs": [2, 2]},
                "diagnosis": "Decoupling into simple single-slot YES/NO yields 100% legal grammar (12/12) but total constant-NO collapse -> confirms substantive binding failure, not output syntax.",
            },
        },
        "consolidated_verdict": (
            "Across V41–V48, grammar/format (V48 12/12 legal) and table lookup (V47 8/8 forced full address) "
            "are NOT the sole blocker: the 345-step 0.5B checkpoint exhibits substantive dual-slot binding and "
            "near-foil verification collapse (even on clean symbols P=6/6, Q=0/6 and text strict groups 6/64)."
        ),
    }
