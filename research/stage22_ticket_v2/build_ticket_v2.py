"""Deterministic Stage 22 Dot2API #58 Gate Ticket V2 generator & verifier.

Generates `R2_GATE_TICKET_V2.json` directly from live repo-locked constants plus
Dot2API #58 (Astra 6.3 Persistent) signed thresholds. Explicitly rejects old V1
tickets (`stage22_r2_gate_ticket_v1`), missing files, duplicate JSON keys, non-finite
numbers (`NaN`/`Infinity`), and any `null` threshold field.

CLI usage:
    python -B research/stage22_ticket_v2/build_ticket_v2.py
    python -B research/stage22_ticket_v2/build_ticket_v2.py --check
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import sys
from typing import Any, Sequence

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_ticket_v2"

from research import stage22_host_1a as s22a
from research import stage22_host_1a_compact as s22c
from research import stage22_phys_1b as s22b
from research.stage20_rcg_rnd.losses_rollin_s20 import (
    W_10_SUM_FRAME,
    W_2_FRAME,
)
from research.stage22_host_1a.train_eval_s22a import S22ATrainConfig
from research.stage22_phys_1b.panels_1bt import ALL_PANELS_1BT
from research.stage22_r2 import S22R2_SPEC_ID

from . import (
    ALL_TICKET_V2_CODECS,
    ARCHIVED_NEG_CTRL_CODECS,
    A_D0R_B_GIVEN_GOLD_A_MIN_PER_16,
    A_D0R_INTERVENTIONS,
    A_D0R_MAX_ABS_FLIP_MINUS_CLEAN_CE,
    A_D0R_MIN_SEED_ROOTS,
    A_D0R_MIN_SUM_ROOTS,
    A_D0R_ROOTS_PER_SEED,
    A_D0R_SEEDS,
    A_D0R_TOTAL_ROOT_DRAWS,
    A_S1_DIAG_BRANCH_STATUS,
    A_S1_FAIL_INTEGRITY_STATUS,
    A_S1_FORMAT_ONLY_STATUS,
    A_S1_GROUNDED_EQUIV_STATUS,
    A_S1_MAX_SAME_PRED_EXCLUSIVE,
    A_S1_MAX_TAIL16_SINGLE_ANS,
    A_S1_MIN_DROP,
    A_S1_MIN_GOLD_LOGIT_DELTA,
    A_S1_PASS_STATUS,
    A_S1_PHASE_DENOM,
    A_S1_PHASE_MIN_CORRECT,
    A_S1_STRICT_PAIR_DENOM,
    A_S1_STRICT_PAIR_MIN_CORRECT,
    A_S1_VACUOUS_EQUIV_STATUS,
    A_S2_CONTROL_DENOM,
    A_S2_ENGINEERING_B2_COMP_DENOM,
    A_S2_ENGINEERING_B2_COMP_MIN,
    A_S2_ENGINEERING_CF64_DENOM,
    A_S2_ENGINEERING_CF64_MIN,
    A_S2_ENGINEERING_ND64_DENOM,
    A_S2_ENGINEERING_ND64_MIN,
    A_S2_ENGINEERING_T12_DENOM,
    A_S2_ENGINEERING_T12_MIN,
    CFO_SAFE_HALF_WIDTH_RAD,
    CFO_TWO_HALF_PERIOD_RAD,
    CONFIRM128_SPLIT,
    DEV_VAL64_SPLIT,
    DOT58_POISON_PILL_IDS,
    DOT58_VERDICT_BANNER,
    E1_HOLD_VERDICT,
    E1_SIX_PACKAGE_KEYS,
    LEDGER_DATA_OBJECT_ROLES,
    ONE_BT_BONFERRONI_ALPHA,
    ONE_BT_CLEAN_NI_BLIND64_LB_GT,
    ONE_BT_CLEAN_NI_PUB128_LB_GT,
    ONE_BT_DEGRADED_DELTA_LB_GT,
    ONE_BT_HOLM_FIRST_ALPHA,
    ONE_BT_HOLM_SECOND_ALPHA,
    PUB128_SPLIT,
    REGRESSION_ENG8_SPLIT,
    S22_TICKET_V2_LAUNCH_SCHEMA,
    S22_TICKET_V2_SCHEMA,
    S22_TICKET_V2_SPEC_ID,
    SPENT_CONFIRM32_SPLIT,
    SUPERSEDED_V1_SCHEMA,
    T_ORACLE_DENOM,
    T_ORACLE_MAX_DROP_VS_MATCHED_10DB,
    T_ORACLE_MIN_ABS_0DB,
    T_ORACLE_MIN_ABS_5DB,
    T_ORACLE_REQUIRED_SNRS_DB,
    V1_ARCHIVED_BASELINE_CODEC,
    V1_BLIND_SPLIT,
    V1_SUFFIX_VERSION,
    V2_BLIND_SPLIT,
    V2_CANDIDATE_CODECS,
    V2_CONDITIONAL_CODECS,
    V2_OPTIONAL_CLASH_CHECK_CODECS,
    V2_SUFFIX_VERSION,
)

DEFAULT_TICKET_V2_PATH: Path = Path(__file__).resolve().parent / "R2_GATE_TICKET_V2.json"


def _binom_pmf(n: int, k: int, q: float) -> float:
    return math.comb(n, k) * (q ** k) * ((1.0 - q) ** (n - k))


def _binom_ge(n: int, k_min: int, q: float) -> float:
    return sum(_binom_pmf(n, k, q) for k in range(k_min, n + 1))


def _exact_3seed_sum44_min13_pass_rate(q: float) -> float:
    pmf = [_binom_pmf(16, k, q) for k in range(17)]
    total = 0.0
    for s0 in range(13, 17):
        for s1 in range(13, 17):
            for s2 in range(13, 17):
                if s0 + s1 + s2 >= 44:
                    total += pmf[s0] * pmf[s1] * pmf[s2]
    return total


def _assert_finite(obj: Any, ctx: str = "ticket_v2") -> None:
    if isinstance(obj, bool):
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError(f"Non-string JSON key at {ctx}: {k!r}")
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj}")


def _assert_no_nulls(obj: Any, ctx: str = "ticket_v2") -> None:
    if obj is None:
        raise ValueError(f"Forbidden null value at {ctx}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_nulls(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_no_nulls(v, f"{ctx}[{idx}]")


def _unique_object_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def load_json_strict(path: Path) -> dict[str, Any]:
    """Load JSON rejecting duplicate keys, NaN/Infinity constants, and non-dict roots."""
    if not path.is_file():
        raise FileNotFoundError(f"Missing JSON file: {path.name}")
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM forbidden in {path.name}")
    if b"\r\n" in raw:
        raise ValueError(f"CRLF line endings forbidden in {path.name}")
    text = raw.decode("utf-8")

    def _reject_const(token: str) -> Any:
        raise ValueError(f"Non-finite JSON constant forbidden in {path.name}: {token}")

    parsed = json.loads(
        text,
        object_pairs_hook=_unique_object_hook,
        parse_constant=_reject_const,
    )
    if not isinstance(parsed, dict):
        raise ValueError(f"JSON root must be an object in {path.name}")
    _assert_finite(parsed, path.name)
    return parsed


def build_ticket_v2() -> dict[str, Any]:
    """Build deterministic Dot2API #58 Gate Ticket V2 from live repo exports."""
    tf_cfg = S22ATrainConfig()

    repo_locked_constants: dict[str, Any] = {
        "provenance": "EXISTING_REPO_LOCKED_CONSTANTS",
        "stage22_host_1a": {
            "S22A_SPEC_ID": s22a.S22A_SPEC_ID,
            "S22A_DOMAIN_PREFIX": s22a.S22A_DOMAIN_PREFIX,
            "S22A_HOST_REPO": s22a.S22A_HOST_REPO,
            "S22A_HOST_REV": s22a.S22A_HOST_REV,
            "S22A_HOST_HIDDEN_SIZE": int(s22a.S22A_HOST_HIDDEN_SIZE),
            "S22A_HOST_NUM_LAYERS": int(s22a.S22A_HOST_NUM_LAYERS),
            "S22A_FULL_ATTN_LAYERS": sorted(int(x) for x in s22a.S22A_FULL_ATTN_LAYERS),
            "S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1": int(s22a.S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1),
            "S22A_GLOBAL_TORCH_SEED": int(s22a.S22A_GLOBAL_TORCH_SEED),
            "S22A_LORA_RANK": int(s22a.S22A_LORA_RANK),
            "S22A_LORA_ALPHA": float(s22a.S22A_LORA_ALPHA),
            "S22A_LORA_DROPOUT": float(s22a.S22A_LORA_DROPOUT),
            "S22A_LORA_TARGETS_ORDERED": list(s22a.S22A_LORA_TARGETS_ORDERED),
            "S22A_INIT_SEEDS": {k: int(v) for k, v in sorted(s22a.S22A_INIT_SEEDS.items())},
            "S22A_S1_TASKS": list(s22a.S22A_S1_TASKS),
            "S22A_S1_ROOTS_PER_TASK": int(s22a.S22A_S1_ROOTS_PER_TASK),
            "S22A_S1_EPOCHS": int(s22a.S22A_S1_EPOCHS),
            "S22A_S1_PAIRS_PER_STEP": int(s22a.S22A_S1_PAIRS_PER_STEP),
            "S22A_S1_TOTAL_STEPS": int(s22a.S22A_S1_TOTAL_STEPS),
            "S22A_D0R_ROOTS_PER_PANEL": int(s22a.S22A_D0R_ROOTS_PER_PANEL),
            "S22A_D0R_PAIRS_PER_STEP": int(s22a.S22A_D0R_PAIRS_PER_STEP),
            "S22A_D0R_DIAG_STEP": int(s22a.S22A_D0R_DIAG_STEP),
            "S22A_D0R_TOTAL_STEPS": int(s22a.S22A_D0R_TOTAL_STEPS),
            "S22A_D0R_PASS_THRESH": int(s22a.S22A_D0R_PASS_THRESH),
            "S22A_S2_FLOWS": list(s22a.S22A_S2_FLOWS),
            "S22A_S2_ROOTS_PER_FLOW": int(s22a.S22A_S2_ROOTS_PER_FLOW),
            "S22A_S2_EPOCHS": int(s22a.S22A_S2_EPOCHS),
            "S22A_S2_PAIRS_PER_STEP": int(s22a.S22A_S2_PAIRS_PER_STEP),
            "S22A_S2_TOTAL_STEPS": int(s22a.S22A_S2_TOTAL_STEPS),
            "S22A_S2_COMP_COMBO_COUNT": int(s22a.S22A_S2_COMP_COMBO_COUNT),
            "S22A_S2_COMP_ROOTS_PER_COMBO": int(s22a.S22A_S2_COMP_ROOTS_PER_COMBO),
            "S22A_LR_PEAK": float(s22a.S22A_LR_PEAK),
            "S22A_LR_END": float(s22a.S22A_LR_END),
            "S22A_WARMUP_STEPS": int(s22a.S22A_WARMUP_STEPS),
            "S22A_MAX_GRAD_NORM": float(s22a.S22A_MAX_GRAD_NORM),
            "S22A_WEIGHT_DECAY": float(s22a.S22A_WEIGHT_DECAY),
            "S22A_ADAM_BETAS": [float(x) for x in s22a.S22A_ADAM_BETAS],
            "S22A_ADAM_EPS": float(s22a.S22A_ADAM_EPS),
            "S22A_STRUCTURED_STOP_CODES": list(s22a.S22A_STRUCTURED_STOP_CODES),
            "S22A_PUBLIC_SPLITS": list(s22a.S22A_PUBLIC_SPLITS),
            "locked_tf_flags": {
                "teacher_forcing": bool(tf_cfg.teacher_forcing),
                "self_roll_in": bool(tf_cfg.self_roll_in),
                "scheduled_sampling": bool(tf_cfg.scheduled_sampling),
                "margin_loss": bool(tf_cfg.margin_loss),
                "enable_thinking": bool(tf_cfg.enable_thinking),
            },
            "W_2_FRAME": [float(x) for x in W_2_FRAME],
            "W_10_SUM_FRAME": [float(x) for x in W_10_SUM_FRAME],
        },
        "stage22_host_1a_compact": {
            "S22C_SPEC_ID": s22c.S22C_SPEC_ID,
            "S22C_MATCHED_BASELINE_SPEC_ID": s22c.S22C_MATCHED_BASELINE_SPEC_ID,
            "S22C_DOMAIN_PREFIX": s22c.S22C_DOMAIN_PREFIX,
            "S22C_BASELINE_TABLE_TOKENS": int(s22c.S22C_BASELINE_TABLE_TOKENS),
            "S22C_CODEC_EXPECTED_TOKENS": {
                k: int(v) for k, v in sorted(s22c.S22C_CODEC_EXPECTED_TOKENS.items())
            },
            "S22C_CERTIFIED_SPACE_ALPHA_255_SHA256": s22c.S22C_CERTIFIED_SPACE_ALPHA_255_SHA256,
            "S22C_CERTIFIED_CHAT_TEMPLATE_SHA256": s22c.S22C_CERTIFIED_CHAT_TEMPLATE_SHA256,
            "S22C_CERTIFIED_TOKENIZER_JSON_SHA256": s22c.S22C_CERTIFIED_TOKENIZER_JSON_SHA256,
        },
        "stage22_phys_1b": {
            "STAGE22_1B_SPEC_ID": s22b.STAGE22_1B_SPEC_ID,
            "STAGE22_1B_DOMAIN_PREFIX": s22b.STAGE22_1B_DOMAIN_PREFIX,
            "STAGE22_1B_TABLE_TOKEN_LEN": int(s22b.STAGE22_1B_TABLE_TOKEN_LEN),
            "PRIMARY_FRONTEND": s22b.PRIMARY_FRONTEND,
            "DEPLOYABLE_FRONTENDS": list(s22b.DEPLOYABLE_FRONTENDS),
            "ALL_FRONTENDS": list(s22b.ALL_FRONTENDS),
            "ALL_PANELS_1BT": list(ALL_PANELS_1BT),
        },
    }

    iid_table: dict[str, dict[str, float]] = {}
    for q in (0.90, 0.95, 0.97):
        old_pass = _binom_ge(16, 15, q) ** 3
        new_pass = _exact_3seed_sum44_min13_pass_rate(q)
        s2_pass = _binom_ge(64, 60, q)
        iid_table[f"q_{q:.2f}"] = {
            "old_3of3_15of16_pass": round(old_pass, 6),
            "old_3of3_15of16_reject": round(1.0 - old_pass, 6),
            "new_sum44_min13_root_only_pass": round(new_pass, 6),
            "a_s2_60of64_pass": round(s2_pass, 6),
        }

    ticket: dict[str, Any] = {
        "schema": S22_TICKET_V2_SCHEMA,
        "spec_id": S22_TICKET_V2_SPEC_ID,
        "launch_ticket_schema": S22_TICKET_V2_LAUNCH_SCHEMA,
        "supersedes_schema": SUPERSEDED_V1_SCHEMA,
        "supersedes_spec_id": S22R2_SPEC_ID,
        "reject_superseded_v1": True,
        "reject_null_thresholds": True,
        "dot58_verdict_banner": DOT58_VERDICT_BANNER,
        "e1_missing_package_verdict": E1_HOLD_VERDICT,
        "provenance_classification": {
            "existing_repo_locked_sections": ["repo_locked_constants"],
            "dot58_locked_amendment_sections": [
                "codec_governance",
                "t_oracle_dual_gate",
                "a_s1_gate",
                "a_d0r_3seed_gate",
                "a_s2_policy",
                "one_bt_policy",
                "confirm128_policy",
                "blind_domain_isolation",
                "e1_six_packages_spec",
                "poison_pill_suite",
            ],
        },
        "repo_locked_constants": repo_locked_constants,
        "codec_governance": {
            "amendment_id": "DOT58_AMEND_1",
            "same_card_baseline_codec": V1_ARCHIVED_BASELINE_CODEC,
            "archived_negative_control_codecs": list(ARCHIVED_NEG_CTRL_CODECS),
            "archived_alpha63_note": (
                "Current space_alpha_bijective_63 is archived as negative control only; "
                "blocked from 1B-T and all blind domains without implying alphabetic encodings "
                "are permanently invalid."
            ),
            "candidate_codecs_in_prereg_order": list(V2_CANDIDATE_CODECS),
            "optional_clash_check_codecs": list(V2_OPTIONAL_CLASH_CHECK_CODECS),
            "conditional_codecs": list(V2_CONDITIONAL_CODECS),
            "all_known_codecs": list(ALL_TICKET_V2_CODECS),
            "blocked_from_1bt_codecs": list(ARCHIVED_NEG_CTRL_CODECS),
            "required_full_prompt_preflight_checks": [
                "reversibility",
                "tokenization",
                "boundary_splice",
                "legal_characters",
                "regime_support",
                "anti_shortcut",
            ],
            "separate_accuracy_reporting_required": [
                "physical_oracle_table_accuracy",
                "serializer_value_fidelity",
                "host_free_paired_root_accuracy_under_oracle_table",
            ],
            "required_diagnostic_controls": [
                "candidate_frequency_or_visible_prompt_baseline",
                "matched_root_clean_t1_t2_t12_free_suffix_interventions",
            ],
            "suffix_version_default_v1": V1_SUFFIX_VERSION,
            "suffix_version_v2_canon": V2_SUFFIX_VERSION,
            "suffix_v2_separate_cache_domain": True,
        },
        "t_oracle_dual_gate": {
            "amendment_id": "DOT58_AMEND_1",
            "denominator": int(T_ORACLE_DENOM),
            "required_snrs_db": [int(x) for x in T_ORACLE_REQUIRED_SNRS_DB],
            "min_abs_0db_of_64": int(T_ORACLE_MIN_ABS_0DB),
            "min_abs_5db_of_64": int(T_ORACLE_MIN_ABS_5DB),
            "max_drop_vs_matched_10db_of_64": int(T_ORACLE_MAX_DROP_VS_MATCHED_10DB),
            "require_matched_root_ids_across_snrs": True,
            "combine_rule": "DUAL_INTERSECTION_ABS_AND_DELTA",
            "example_when_10db_is_64_min_required": 61,
            "example_when_10db_is_60_min_required": 58,
            "both_conditions_distinct": True,
        },
        "a_s1_gate": {
            "amendment_id": "DOT58_AMEND_3",
            "combine_rule": "STRICT_6_CONDITION_INTERSECTION",
            "pass_status": A_S1_PASS_STATUS,
            "format_only_status": A_S1_FORMAT_ONLY_STATUS,
            "diagnostic_branch_status": A_S1_DIAG_BRANCH_STATUS,
            "fail_integrity_status": A_S1_FAIL_INTEGRITY_STATUS,
            "equivariance_grounded_status": A_S1_GROUNDED_EQUIV_STATUS,
            "equivariance_vacuous_status": A_S1_VACUOUS_EQUIV_STATUS,
            "format_init_only_emits_downstream_token": False,
            "diagnostic_branch_emits_downstream_token": False,
            "drop_formula": "full_acc - shuffle_acc",
            "requires_fixed_logit_delta_definition": True,
            "allowed_logit_delta_definitions": ["gold_logit", "gold_margin"],
            "integrity_prerequisites": [
                "legal_outputs",
                "finite_values",
                "complete_denominators",
                "no_leakage",
                "bypass_max_abs_diff_eq_0",
                "cache_intact_all",
                "power68_and_null68_zero_strict_hits",
                "valid_tokens_and_eos",
            ],
            "thresholds": {
                "min_drop_inclusive": float(A_S1_MIN_DROP),
                "min_gold_logit_delta_inclusive": float(A_S1_MIN_GOLD_LOGIT_DELTA),
                "max_same_pred_despite_shuffle_exclusive": float(A_S1_MAX_SAME_PRED_EXCLUSIVE),
                "phase_min_correct": int(A_S1_PHASE_MIN_CORRECT),
                "phase_denominator": int(A_S1_PHASE_DENOM),
                "strict_pair_min_correct": int(A_S1_STRICT_PAIR_MIN_CORRECT),
                "strict_pair_denominator": int(A_S1_STRICT_PAIR_DENOM),
                "max_tail16_single_ans_inclusive": float(A_S1_MAX_TAIL16_SINGLE_ANS),
            },
            "not_a_proof_of_phase_mechanism": True,
        },
        "a_d0r_3seed_gate": {
            "amendment_id": "DOT58_AMEND_2",
            "official_gate_metric": "comp_strict_roots",
            "free_10id_diagnostic_only": True,
            "field_diagnostics_diagnostic_only": True,
            "clamping_cannot_replace_free_strict": True,
            "preregistered_seeds": [int(s) for s in A_D0R_SEEDS],
            "no_best_seed_cherry_picking": True,
            "roots_per_seed": int(A_D0R_ROOTS_PER_SEED),
            "total_root_draws": int(A_D0R_TOTAL_ROOT_DRAWS),
            "min_sum_roots": int(A_D0R_MIN_SUM_ROOTS),
            "min_seed_roots": int(A_D0R_MIN_SEED_ROOTS),
            "b_given_gold_a_min_per_16_per_seed_per_intervention": int(A_D0R_B_GIVEN_GOLD_A_MIN_PER_16),
            "required_interventions": list(A_D0R_INTERVENTIONS),
            "report_3_intervention_joint_root_score_recommended": True,
            "max_abs_flip_minus_clean_ce": float(A_D0R_MAX_ABS_FLIP_MINUS_CLEAN_CE),
            "structured_stop_codes": list(s22a.S22A_STRUCTURED_STOP_CODES),
            "d0r_weights_forbidden_in_a_s2": True,
            "independence_caveat": (
                "IID binomial pass rates do not measure actual misreject probability under shared roots "
                "or seed heterogeneity, and 3x16 does not constitute 48 independent confirmatory roots."
            ),
            "iid_reference_rates_excluding_b_condition": iid_table,
            "per_flow_gradient_rule": {
                "step_1": "task_mean_gradient",
                "step_2": "per_task_l2_clip_0p50",
                "step_3": "weighted_combination_preregistered",
                "step_4": "if_global_clip_runs_record_second_scaling",
            },
            "batch_parity_requirements": [
                "cos_ge_0p9999",
                "norm_ratio_and_relative_error_locked",
                "per_layer_parity_checked",
                "zero_grad_rule_locked",
                "target_and_mask_exact_equality",
                "optimizer_single_step_tolerance_locked",
                "fallback_to_serial_on_mismatch",
            ],
        },
        "a_s2_policy": {
            "amendment_id": "DOT58_AMEND_2",
            "classification": "ENGINEERING_VETO_NOT_SIGNIFICANCE",
            "resume_from": "matching_codec_pass_signal_grounded_a_s1_only",
            "never_from_a_d0r": True,
            "never_from_format_init_only": True,
            "dev_selector_split": DEV_VAL64_SPLIT,
            "dev_selector_role": "DEV_ONLY",
            "dev_selector_cannot_be_confirmatory": True,
            "t12_must_double_flip_and_change_answer_and_stay_legal": True,
            "null_thresholds_forbidden": True,
            "dev_gate64_pass_rule": {
                "defined_in_ticket_v2": True,
                "signed_by": "DOT2API_58_ASTRA_6P3_PERSISTENT",
                "classification": "ENGINEERING_VETO_NOT_SIGNIFICANCE",
                "thresholds": {
                    "b2_comp_min_correct": int(A_S2_ENGINEERING_B2_COMP_MIN),
                    "b2_comp_denominator": int(A_S2_ENGINEERING_B2_COMP_DENOM),
                    "cf64_min_correct": int(A_S2_ENGINEERING_CF64_MIN),
                    "cf64_denominator": int(A_S2_ENGINEERING_CF64_DENOM),
                    "nd64_min_correct": int(A_S2_ENGINEERING_ND64_MIN),
                    "nd64_denominator": int(A_S2_ENGINEERING_ND64_DENOM),
                    "t12_min_correct": int(A_S2_ENGINEERING_T12_MIN),
                    "t12_denominator": int(A_S2_ENGINEERING_T12_DENOM),
                    "power68_max_strict_hits": 0,
                    "null68_max_strict_hits": 0,
                    "control_denominator": int(A_S2_CONTROL_DENOM),
                },
                "zero_of_64_cp_1s_95_ub": round(1.0 - (0.05 ** (1.0 / 64.0)), 6),
            },
        },
        "one_bt_policy": {
            "amendment_id": "DOT58_AMEND_4",
            "public_split": PUB128_SPLIT,
            "pub128_cannot_be_reused_as_confirmatory_if_used_for_dev": True,
            "primary_degraded_contrast_count": 1,
            "primary_degraded_delta_1s_lb_gt": float(ONE_BT_DEGRADED_DELTA_LB_GT),
            "clean_noninf_pub128_1s_lb_gt": float(ONE_BT_CLEAN_NI_PUB128_LB_GT),
            "clean_noninf_blind64_1s_lb_gt": float(ONE_BT_CLEAN_NI_BLIND64_LB_GT),
            "holm_first_alpha": float(ONE_BT_HOLM_FIRST_ALPHA),
            "holm_second_alpha": float(ONE_BT_HOLM_SECOND_ALPHA),
            "bonferroni_each_alpha": float(ONE_BT_BONFERRONI_ALPHA),
            "glrt_threshold_status": "PENDING_CALIBRATION_STATISTIC_NO_UNCALIBRATED_ALPHA",
            "cfo_two_half_period_rad": float(CFO_TWO_HALF_PERIOD_RAD),
            "cfo_safe_half_width_rad_exclusive": float(CFO_SAFE_HALF_WIDTH_RAD),
            "cfo_abs_0p05_is_alias_free": False,
            "q4_pi_alias_must_not_silently_map_to_zero": True,
            "label_uses_raw_g0_and_logs_post_em2_residual": True,
            "zero_of_128_cp_1s_95_ub": round(1.0 - (0.05 ** (1.0 / 128.0)), 6),
            "canonical_table_sha256_separate_from_prompt_sha256": True,
            "minimum_panels": list(ALL_PANELS_1BT),
        },
        "confirm128_policy": {
            "amendment_id": "DOT58_AMEND_5",
            "split_name": CONFIRM128_SPLIT,
            "access_mode": "SINGLE_FROZEN_COMPARISON_ONLY",
            "max_frozen_comparisons": 1,
            "multi_arm_sweeps_forbidden": True,
            "exploratory_tuning_must_use_independent_dev": True,
            "old_confirm32_split": SPENT_CONFIRM32_SPLIT,
            "old_confirm32_status": "SPENT_NON_CONFIRMATORY",
            "regression_split": REGRESSION_ENG8_SPLIT,
            "regression_split_status": "REGRESSION_ONLY",
        },
        "blind_domain_isolation": {
            "amendment_id": "DOT58_AMEND_7",
            "v1_blind_split": V1_BLIND_SPLIT,
            "v1_blind_status": "SEALED_UNTOUCHED",
            "v1_allowed_codecs": [V1_ARCHIVED_BASELINE_CODEC],
            "v1_allowed_suffix_versions": [V1_SUFFIX_VERSION],
            "v2_blind_split": V2_BLIND_SPLIT,
            "v2_blind_status": "SEALED_INDEPENDENT_V2_DOMAIN",
            "v2_required_codecs": list(V2_CANDIDATE_CODECS),
            "v2_suffix_versions": [V2_SUFFIX_VERSION],
            "v2_may_read_v1_blind64": False,
            "v2_may_reevaluate_v1_blind64": False,
            "v2_may_select_on_v1_blind64": False,
            "parent_roots_strictly_disjoint": True,
            "ledger_object_roles": list(LEDGER_DATA_OBJECT_ROLES),
        },
        "e1_six_packages_spec": {
            "missing_any_package_verdict": E1_HOLD_VERDICT,
            "required_package_keys": list(E1_SIX_PACKAGE_KEYS),
            "require_no_post_open_gate_mutation": True,
            "one_c_cannot_substitute_for_1a_or_1b": True,
        },
        "poison_pill_suite": {
            "amendment_id": "DOT58_AMEND_3",
            "required_pill_ids": list(DOT58_POISON_PILL_IDS),
            "require_zero_downstream_launch_ticket_for_all": True,
        },
    }
    _assert_finite(ticket)
    _assert_no_nulls(ticket)
    return ticket


def render_ticket_v2_bytes() -> bytes:
    payload = build_ticket_v2()
    return (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")


def compute_ticket_v2_sha256(ticket: dict[str, Any] | None = None) -> str:
    payload = build_ticket_v2() if ticket is None else ticket
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def write_ticket_v2(path: Path = DEFAULT_TICKET_V2_PATH) -> str:
    raw = render_ticket_v2_bytes()
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def validate_ticket_v2_obj(ticket: Any, *, require_exact_canonical: bool = True) -> tuple[bool, list[str]]:
    """Validate a parsed ticket object, rejecting old V1, null thresholds, or tampered values."""
    errors: list[str] = []
    if not isinstance(ticket, dict):
        return False, ["TICKET_NOT_A_DICT"]
    if ticket.get("schema") == SUPERSEDED_V1_SCHEMA:
        return False, ["REJECTED_OLD_V1_TICKET"]
    if ticket.get("schema") != S22_TICKET_V2_SCHEMA:
        errors.append(f"INVALID_SCHEMA:{ticket.get('schema')!r}")
    if ticket.get("spec_id") != S22_TICKET_V2_SPEC_ID:
        errors.append(f"INVALID_SPEC_ID:{ticket.get('spec_id')!r}")

    try:
        _assert_finite(ticket, "ticket_v2")
    except ValueError as exc:
        errors.append(f"NON_FINITE:{exc}")
        return False, errors

    try:
        _assert_no_nulls(ticket, "ticket_v2")
    except ValueError as exc:
        errors.append(f"REJECTED_NULL_FIELD:{exc}")

    # Specific mandatory structural checks even if caller inspects sub-errors
    s2_rule = (ticket.get("a_s2_policy") or {}).get("dev_gate64_pass_rule")
    if not isinstance(s2_rule, dict):
        errors.append("MISSING_DEV_GATE64_PASS_RULE")
    elif s2_rule.get("exported_thresholds", "__ABSENT__") is None:
        errors.append("REJECTED_NULL_DEV_GATE64_THRESHOLDS")
    elif not isinstance(s2_rule.get("thresholds"), dict):
        errors.append("MISSING_DEV_GATE64_THRESHOLDS")

    if require_exact_canonical and not errors:
        expected = build_ticket_v2()
        if ticket != expected:
            errors.append("TICKET_V2_CONTENT_DRIFT_FROM_CANONICAL")

    return len(errors) == 0, errors


def check_ticket_v2(path: Path = DEFAULT_TICKET_V2_PATH) -> tuple[bool, str]:
    if not path.is_file():
        return False, f"Missing gate ticket V2: {path.name}"
    try:
        parsed = load_json_strict(path)
    except Exception as exc:
        return False, f"Invalid ticket V2 JSON ({path.name}): {exc}"
    ok, errs = validate_ticket_v2_obj(parsed, require_exact_canonical=True)
    if not ok:
        return False, f"Ticket V2 rejected: {', '.join(errs)}"
    expected = render_ticket_v2_bytes()
    actual = path.read_bytes()
    exp_sha = hashlib.sha256(expected).hexdigest()
    if actual != expected:
        got_sha = hashlib.sha256(actual).hexdigest()
        return False, f"R2_GATE_TICKET_V2.json byte drift: expected sha256={exp_sha}, got sha256={got_sha}"
    return True, f"PASS: R2_GATE_TICKET_V2.json matches deterministic generator (sha256={exp_sha})"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="build_ticket_v2",
        description="Generate or verify deterministic Dot2API #58 R2_GATE_TICKET_V2.json.",
    )
    parser.add_argument("--out", type=Path, default=DEFAULT_TICKET_V2_PATH, help="Output JSON ticket path")
    parser.add_argument("--check", action="store_true", help="Verify ticket matches generator byte-for-byte")
    args = parser.parse_args(argv)

    if args.check:
        ok, msg = check_ticket_v2(args.out)
        print(msg, flush=True)
        return 0 if ok else 1

    sha = write_ticket_v2(args.out)
    print(f"Wrote {args.out.name} (sha256={sha})", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
