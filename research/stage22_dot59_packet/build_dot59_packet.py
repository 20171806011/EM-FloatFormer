"""Automated Dot2API #59 `GO_WAVE_B_GPU` Pre-Flight Sign-Off Packet Generator.

Inspects the live repository read-only (zero GPU, network, Colab, `lean`/`lake`/`elan`,
or `blind64` reads), maps every single Dot2API #58 required modification (`1..8`) to
verified file paths, AST-checked Python/Lean symbols, and test suites, audits key
Wave-0 / Round-2 artifacts, and emits deterministic pure-LF outputs:

  - `dot59_checklist.json` (strictly finite JSON)
  - `dot59_waveb_go_packet.md` (crisp, zero-fluff sign-off dossier for Astra 6.3 Persistent)

Verdict semantics (fail-closed):
  - `GO_WAVE_B_GPU` ONLY when all mandatory Wave-B pre-flight gates pass
    (`W01..W10`, `Q11`/`glrt_calibration_table.json`, `Q12`, `Q14`, baseline v3.1,
    `c63` negative control, `SPLIT_REGISTRY_V2.json`, `poison_pill_suite.py` 8/8,
    valid `--lean-ci-url`, passing `--unit-test-log`, hygiene clean, and
    `blind64 == SEALED_UNTOUCHED`).
  - `HOLD_WAVE_B_GPU` whenever any mandatory gate is missing, invalid, or failing.
  - Unconditionally preserves `blind64 = SEALED_UNTOUCHED`, `E1 = HOLD_E1`, and `HOLD_BLIND`.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Mapping, Sequence

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_dot59_packet"

from . import (
    ALLOWED_CLOUD_CI_THEOREMS_BASELINE,
    BLIND128_V2_REQUIRED_STATE,
    BLIND64_REQUIRED_STATUS,
    BLIND_STATUS_LOCK,
    CONFIRM32_REQUIRED_STATUS,
    DOT58_VERDICT_ANCHOR,
    E1_STATUS_LOCK,
    POST_UNWRAP_CI_TARGET_THEOREMS,
    SPEC_ID,
    VERDICT_GO_WAVE_B_GPU,
    VERDICT_HOLD_WAVE_B_GPU,
)

# ---------------------------------------------------------------------------
# Constants & Canonical Rolling-Pool Registry
# ---------------------------------------------------------------------------

BASELINE_V31_REL = "publication/stage22_review_v31/baseline_audit_v31.json"
C63_SUMMARY_REL = (
    "research/stage22_r2_audit/c63_negative_control_receipts/"
    "c63_negative_control_summary.json"
)
SPLIT_REGISTRY_V2_REL = "research/stage22_r2_audit/SPLIT_REGISTRY_V2.json"
VERIFY_SPLITS_V2_REL = "research/stage22_r2_audit/verify_splits_v2.py"
POISON_PILL_REL = "research/stage22_r2_audit/poison_pill_suite.py"
GLRT_CALIB_FILENAME = "glrt_calibration_table.json"
LEAN_UNWRAP_REL = "research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean"
LEAN_WORKFLOW_REL = ".github/workflows/stage22-cfo-unwrap-lean.yml"
LEAN_INDEX_REL = "research/stage22_phys_1b/formal/UNWRAP_THEOREM_INDEX.md"

F1_STATS_REL = "research/stage22_stats_v2/paired_nonzero_inference.py"
F2_HOST1A_REL = "research/stage22_host_1a_v2/train_eval_s22a_v2.py"
F3_PARITY_REL = "research/stage22_parity_strict/batch_gradient_cert.py"
F3_HOL_HOST_REL = "research/stage22_phys_1b_v2/eval_1bt_frozen_host_v2.py"
F4_GLUE_DIR_REL = "research/stage22_waveb_glue"
F4_PIPELINE_REL = "research/stage22_waveb_glue/waveb_q0_q5_pipeline.py"
F4_CE_TEST_REL = "research/stage22_waveb_glue/tests/test_waveb_glue.py"
COLAB_DRIVER_REL = "research/stage22_colab_driver/colab_waveb_driver.py"
REMOTE_TEMPLATES_REL = "research/stage22_colab_driver/remote_stage_templates.py"
PANELS_1BT_REL = "research/stage22_phys_1b_v2/panels_1bt_hol.py"
FORMAL_MAP_V2_REL = "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json"
Q13_GATEKEEPER_REL = "research/stage22_ticket_v2/gatekeeper_v2.py"
Q13_TEST_REL = "research/stage22_ticket_v2/tests/test_ticket_v2.py"
DOT60_SELF_CHECK_NOTE = "LOCAL_PREFLIGHT_ONLY_NOT_SCIENTIFIC_SIGNOFF"

LEAN_193_DISPLAY = "193 (177 frozen + 16 Unwrap cert-verified)"
DOT59_ANCHOR_VERDICT = "HOLD_WAVE_B_GPU / HOLD_E1 / HOLD_BLIND"
EXECUTION_CHOICE_A = "CHOICE_A_Q0_Q5_ONLY_STOP_L4_AFTER_Q5_NO_Q6_Q7_PIGGYBACKING"

GITHUB_RUN_URL_RE = re.compile(
    r"^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/actions/runs/\d+"
    r"(?:/job/\d+)?/?$"
)
WIN_ABS_PATH_RE = re.compile(r"(?<![A-Za-z0-9])[A-Za-z]:(?:\\|/(?!/)[^\s\"'`,;)]*)")
POSIX_HOME_PATH_RE = re.compile(r"(?:^|[\s\"'(`])/(?:home|Users|root)/[^\s\"'`,;)]+")
EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")

# Rolling-pool module descriptors (W01..W10 + Q11..Q22)
WAVE_MODULE_SPECS: tuple[dict[str, Any], ...] = (
    {
        "slot": "W01",
        "label": "Track 1A Stack v2 Harness",
        "kind": "package",
        "paths": ["research/stage22_host_1a_v2"],
        "required": True,
    },
    {
        "slot": "W02",
        "label": "Signed-Decimal Codecs v2 & SUFFIX-CANON-v1",
        "kind": "package",
        "paths": ["research/stage22_codecs_v2"],
        "required": True,
    },
    {
        "slot": "W03",
        "label": "Hardened 1B-T v2 Frontend, GLRT & HOL",
        "kind": "package",
        "paths": ["research/stage22_phys_1b_v2"],
        "required": True,
    },
    {
        "slot": "W04",
        "label": "Additive Stage22_CFO_Unwrap Lean & Cloud-CI Workflow",
        "kind": "files",
        "paths": [LEAN_UNWRAP_REL, LEAN_WORKFLOW_REL, LEAN_INDEX_REL],
        "required": True,
    },
    {
        "slot": "W05",
        "label": "Track 1C-Conjugation v2 (BD-Orth-ConstNorm, confirm128)",
        "kind": "package",
        "paths": ["research/stage22_bcont_1c_v2"],
        "required": True,
    },
    {
        "slot": "W06",
        "label": "Real-RF PB-v2 Replay & LV5-ANG-v1 Coax Spec",
        "kind": "package",
        "paths": ["research/stage21_realrf_v2"],
        "required": True,
    },
    {
        "slot": "W07",
        "label": "S5 Qwen2.5-3B Control & Track 1D Open-Spec NL+RF",
        "kind": "package_pair",
        "paths": ["research/stage22_crossarch", "research/stage22_track1d"],
        "required": True,
    },
    {
        "slot": "W08",
        "label": "M14 Parity-Gated L4 Engine & Wave-B Plan",
        "kind": "package",
        "paths": ["research/stage22_l4_engine"],
        "required": True,
    },
    {
        "slot": "W09",
        "label": "Publication Consistency & Epistemic Verifier v3.1",
        "kind": "package",
        "paths": ["publication/stage22_review_v31"],
        "required": True,
    },
    {
        "slot": "W10",
        "label": "Disjoint Split Registry v2, 8-Pill Suite & c63 Archive",
        "kind": "package",
        "paths": ["research/stage22_r2_audit"],
        "required": True,
    },
)

Q_MODULE_SPECS: tuple[dict[str, Any], ...] = (
    {
        "slot": "Q11",
        "label": "GLRT Tail & Overlap Calibration Table",
        "kind": "glrt_calib",
        "candidate_dirs": ["research/stage22_glrt_calib", "research/stage22_phys_1b_v2"],
        "filename": GLRT_CALIB_FILENAME,
        "required_default": True,
    },
    {
        "slot": "Q12",
        "label": "Non-Zero-Margin Inference & Multi-Seed Power Sim",
        "kind": "package",
        "paths": ["research/stage22_stats_v2"],
        "required_default": True,
    },
    {
        "slot": "Q13",
        "label": "Machine Ticket v2 & Downstream Launch-Ticket Lock",
        "kind": "discovery",
        "candidate_dirs": ["research/stage22_ticket_v2", "research/stage22_tickets_v2"],
        "glob_tokens": ["q13", "ticket_v2", "tickets_v2"],
        "required_default": False,
    },
    {
        "slot": "Q14",
        "label": "Strict Batch-Grad, Clip-Order, EMA & SwiGLU Parity",
        "kind": "package",
        "paths": ["research/stage22_parity_strict"],
        "required_default": True,
    },
    {
        "slot": "Q15",
        "label": "c63 Deep Forensics Package",
        "kind": "discovery",
        "candidate_dirs": ["research/stage22_c63_forensics"],
        "glob_tokens": ["q15", "c63_forensics"],
        "required_default": False,
    },
    {
        "slot": "Q16",
        "label": "Paper A v2 Formal Manuscript",
        "kind": "discovery",
        "candidate_dirs": ["publication/stage22_paper_a_v2"],
        "glob_tokens": ["q16", "paper_a_v2"],
        "required_default": False,
    },
    {
        "slot": "Q17",
        "label": "Paper B v2 Real-RF Manuscript",
        "kind": "discovery",
        "candidate_dirs": ["publication/stage22_paper_b_v2"],
        "glob_tokens": ["q17", "paper_b_v2"],
        "required_default": False,
    },
    {
        "slot": "Q18",
        "label": "Companion Theory Note (Stage12Math C1..C5)",
        "kind": "discovery",
        "candidate_dirs": ["publication/stage22_companion_note"],
        "glob_tokens": ["q18", "companion_note"],
        "required_default": False,
    },
    {
        "slot": "Q19",
        "label": "Main ML Paper v2 Manuscript",
        "kind": "discovery",
        "candidate_dirs": ["publication/stage22_main_ml_v2"],
        "glob_tokens": ["q19", "main_ml_v2"],
        "required_default": False,
    },
    {
        "slot": "Q20",
        "label": "Stage 23 Prototype (BiPrefix / Pause / 1C-Raw)",
        "kind": "discovery",
        "candidate_dirs": [
            "research/stage23_nextgen_proto",
            "research/stage23_proto",
            "research/stage22_stage23_proto",
        ],
        "glob_tokens": ["q20", "stage23_nextgen_proto", "stage23_proto"],
        "required_default": False,
    },
    {
        "slot": "Q21",
        "label": "Wave-B L4 Automated Runner",
        "kind": "discovery",
        "candidate_dirs": ["research/stage22_waveb_runner"],
        "glob_tokens": ["q21", "waveb_runner"],
        "required_default": False,
    },
    {
        "slot": "Q22",
        "label": "Cross-Slot Integration Audit",
        "kind": "discovery",
        "candidate_dirs": ["research/stage22_integration_audit"],
        "glob_tokens": ["q22", "integration_audit"],
        "required_default": False,
    },
)


def _dot58_modification_specs() -> tuple[dict[str, Any], ...]:
    """Canonical mapping of Dot2API #58 modifications (`1..7` + E1 six-pack `#8`)."""
    return (
        {
            "id": 1,
            "title": "c63 Negative-Control Archive & Signed-Decimal Codec Matrix (352/155/209)",
            "dot58_source_ref": "dot_stage22_r2_amend58_reply.md :: 七项签审 #1",
            "dot58_verdict": "APPROVE_WITH_MOD",
            "summary": (
                "Demotes space_alpha_bijective_63 to archived negative control "
                "(OOD_CLIFF_DISQUALIFIED_FOR_1BT; no permanent alpha-encoding ban claimed). "
                "Sets base352 baseline with 155/209 preflight checks (reversibility, BPE, "
                "boundaries, legal chars, SNR regime support, anti-shortcut). Separates "
                "oracle table accuracy, serializer fidelity, and free paired-root accuracy; "
                "requires 0/5 dB >= 58/64 AND net drop <= 3/64 vs 10 dB."
            ),
            "code_refs": [
                {
                    "path": "research/stage22_r2_audit/c63_negative_control_archive.py",
                    "symbols": ["sanitize_c63_a_s1", "sanitize_c63_a_d0r", "build_summary"],
                },
                {
                    "path": C63_SUMMARY_REL,
                    "symbols": [],
                },
                {
                    "path": "research/stage22_codecs_v2/codecs_signed_s22r2.py",
                    "symbols": [
                        "build_codec_registry",
                        "validate_codec_for_target",
                        "assert_roundtrip",
                        "wrap_signal_table_for_prompt",
                        "audit_codec_merges",
                        "audit_snr_shift_token_coverage",
                    ],
                },
                {
                    "path": "research/stage22_host_1a_v2/data_s22a_v2.py",
                    "symbols": ["validate_multisnr_codec", "build_4view_sum_items_from_b2_roots"],
                },
            ],
            "test_dirs": ["research/stage22_codecs_v2", "research/stage22_r2_audit"],
        },
        {
            "id": 2,
            "title": "Single L4, Stack v2, 3-Seed Gate, Clip Order, EMA, WSD & Strict Parity",
            "dot58_source_ref": "dot_stage22_r2_amend58_reply.md :: 七项签审 #2",
            "dot58_verdict": "APPROVE_WITH_MOD",
            "summary": (
                "Replaces false 59.2% miss claim with exact i.i.d. figures "
                "(old [Pr(Bin(16,q)>=15)]^3 = 0.774162 / miss 0.225838 at q=0.97; "
                "new sum>=44 & min>=13 = 0.463266/0.905760/0.984577) plus shared-root "
                "Beta-Binomial warning (never 48 independent confirm roots). Locks "
                "per-task mean -> clip 0.50 -> weighted sum -> optional logged global clip, "
                "7-field lagged train-only EMA W_10^addr, diagnostic beta2=0.98 half-life, "
                "WSD segment integrals, rsLoRA 4/sqrt(r), blind dev-only a_s2_val64, "
                "A-D0R->A-S2 weight isolation, and 6-criterion batch-vs-serial parity with fallback."
            ),
            "code_refs": [
                {
                    "path": "research/stage22_host_1a_v2/train_eval_s22a_v2.py",
                    "symbols": [
                        "rslora_scaling_v2",
                        "P0ActLoRALinear",
                        "DynamicEMAFieldWeighter",
                        "wsd_lr_schedule",
                        "select_wsd_branch_blind",
                        "cap_and_sum_flow_grads",
                        "evaluate_a_d0r_3seed_gate",
                        "evaluate_a_s2_gate_v2",
                    ],
                },
                {
                    "path": "research/stage22_host_1a_v2/data_s22a_v2.py",
                    "symbols": [
                        "build_s22a_v2_d0r_manifest",
                        "build_s22a_v2_s2_pools",
                        "build_s22a_v2_s2_val64",
                        "resample_b2_comp_pair_page_a_z4",
                    ],
                },
                {
                    "path": "research/stage22_stats_v2/multiseed_and_power_sim.py",
                    "symbols": [
                        "exact_binomial_gate_calibration",
                        "exact_shared_root_betabinomial_calibration",
                        "evaluate_multiseed_b_condition",
                    ],
                },
                {
                    "path": "research/stage22_parity_strict/per_flow_clip_order.py",
                    "symbols": [
                        "apply_per_flow_clip_order",
                        "audit_jump_spike_decoupling",
                        "LaggedTrainingOnlyW10EMA",
                        "adamw_beta2_half_life",
                        "wsd_lr_segment_integrals",
                        "rslora_scaling",
                    ],
                },
                {
                    "path": "research/stage22_parity_strict/batch_gradient_cert.py",
                    "symbols": [
                        "verify_target_and_mask_byte_identity",
                        "certify_batch_vs_serial",
                        "certify_factor_ladder_with_fallback",
                        "certify_or_fallback",
                    ],
                },
                {
                    "path": "research/stage22_l4_engine/l4_accel_primitives.py",
                    "symbols": [
                        "lock_backend_tuple",
                        "ActiveOnlyQProjLoRA",
                        "ImmutablePrefixKVCache",
                        "build_right_padded_batch",
                        "fast_grad_norm_and_fused_adamw",
                    ],
                },
            ],
            "test_dirs": [
                "research/stage22_host_1a_v2",
                "research/stage22_stats_v2",
                "research/stage22_parity_strict",
                "research/stage22_l4_engine",
            ],
        },
        {
            "id": 3,
            "title": "Fail-Closed A-S1 Gate, Independent SUFFIX-CANON-v1 & 8 Poison Pills",
            "dot58_source_ref": "dot_stage22_r2_amend58_reply.md :: 七项签审 #3",
            "dot58_verdict": "APPROVE_WITH_MOD",
            "summary": (
                "Enforces strict 6-condition intersection for PASS_SIGNAL_GROUNDED "
                "(drop>=0.30, gold_logit_delta>=1.0, same_pred<0.50, PHASE>=5/8, "
                "strict>=10/40, tail16 single_ans<=0.45 plus legality/finiteness/no-leak). "
                "FORMAT_INIT_ONLY emits zero automatic downstream tickets. Isolates "
                "EMFF-S22A-SUFFIX-CANON-v1 from immutable V1/blind64. Runs all 8 poison "
                "pills (1..8) and audits whether downstream launch-ticket non-issuance "
                "is explicitly asserted (not just status text)."
            ),
            "code_refs": [
                {
                    "path": "research/stage22_host_1a_v2/train_eval_s22a_v2.py",
                    "symbols": ["evaluate_a_s1_gate_v2", "classify_a_d0r_stop_status_v2"],
                },
                {
                    "path": "research/stage22_codecs_v2/codecs_signed_s22r2.py",
                    "symbols": [
                        "format_s22a_user_suffix_canon_v1",
                        "audit_alias_bpe_consistency",
                    ],
                },
                {
                    "path": POISON_PILL_REL,
                    "symbols": [
                        "evaluate_hard_controls",
                        "classify_a_d0r_gate",
                        "evaluate_public_panel_gate",
                        "evaluate_a_s1_gate",
                        "assert_paired_cells_aligned",
                        "score_records_keep_timeouts",
                        "evaluate_legal_wrong_a_causal_chain",
                        "evaluate_4part_glrt_admission",
                        "run_poison_pill_suite",
                    ],
                },
            ],
            "test_dirs": ["research/stage22_host_1a_v2", "research/stage22_r2_audit"],
        },
        {
            "id": 4,
            "title": "Hardened 1B-T, Calibrated GLRT, CFO Aliasing, Raw G0, HOL & Non-Zero Inference",
            "dot58_source_ref": "dot_stage22_r2_amend58_reply.md :: 七项签审 #4",
            "dot58_verdict": "APPROVE_WITH_MOD",
            "summary": (
                "Locks pub128 (ctrl_n=128 -> 2.31% 1s-95% CP UB), flags the raw GLRT "
                "formula as uncalibrated until glrt_calibration_table.json (Q11) lands "
                "(complex variance convention, sub-exp tail, overlapping bins, plug-in "
                "sigma_hat, UNCERTIFIED out-of-bounds rule), documents pi/128 two-half "
                "complex wrapping (<pi/256 safe half-width vs 0.05), deprecates Q4, logs "
                "raw G0 vs post-EM2 G2 defects (alpha=0.65, lambda=0.157528), adds "
                "1B-T-HOL A-D, Row-0 RuleHost, decoupled pre-render table_sha256, and "
                "non-zero-margin paired inference (Tango/exact unconditional/bootstrap-t/"
                "shifted sign-flip; IUT vs Holm K=2 vs Bonferroni)."
            ),
            "code_refs": [
                {
                    "path": "research/stage22_phys_1b_v2/frontend_1bt_v2.py",
                    "symbols": [
                        "DeprecatedDerotatorError",
                        "glrt_secondary_peak_threshold",
                        "evaluate_pair_glrt_admission",
                        "theoretical_em2_contraction_factor",
                        "audit_holonomy_defect_raw_vs_em2",
                        "PromptBlindPhysicalFrontend1BTV2",
                        "solve_sealed_table_rule_host",
                    ],
                },
                {
                    "path": "research/stage22_phys_1b_v2/panels_1bt_hol.py",
                    "symbols": [
                        "build_shared_panels_for_cell_v2",
                        "apply_c3_triangle_cut_mask",
                        "apply_power_ood_perturb",
                        "build_1bt_hol_suite",
                    ],
                },
                {
                    "path": "research/stage22_phys_1b_v2/eval_1bt_frozen_host_v2.py",
                    "symbols": [
                        "keyed_128bit_cache_digest",
                        "hash_frozen_model_weights_sha256",
                        "repeat_interleave_parent_cache_contiguous",
                        "clopper_pearson_zero_upper_1s",
                        "paired_root_clustered_bootstrap",
                        "holm_bonferroni_stepdown",
                        "assert_paired_roots_match",
                        "run_frozen_host_paired_eval_v2",
                    ],
                },
                {
                    "path": "research/stage22_stats_v2/paired_nonzero_inference.py",
                    "symbols": [
                        "exact_mcnemar_zero_diff",
                        "tango_score_test_and_ci",
                        "exact_unconditional_paired_diff_test",
                        "studentized_cluster_bootstrap_ci",
                        "shifted_sign_flip_permutation_test_and_ci",
                        "evaluate_iut_simultaneous",
                        "evaluate_holm_stepdown",
                        "evaluate_bonferroni",
                        "evaluate_primary_k2_family",
                        "evaluate_hol_mechanism_family",
                    ],
                },
            ],
            "test_dirs": ["research/stage22_phys_1b_v2", "research/stage22_stats_v2"],
        },
        {
            "id": 5,
            "title": "Retire Verbatim C6; Post-1B-T 1C-Conjugation (BD-Orth-ConstNorm, SwiGLU, confirm128)",
            "dot58_source_ref": "dot_stage22_r2_amend58_reply.md :: 七项签审 #5",
            "dot58_verdict": "APPROVE_WITH_MOD",
            "summary": (
                "Keeps 1C strictly post-1B-T on disjoint stage22_r2_atomic_confirm128 "
                "(confirm32=SPENT). Enforces BD-Orth-ConstNorm (c_max=2.0, gamma=0.80, "
                "Q_64[:,24], U_39), anti-cheat I1-I6, matched-exit-dtype SwiGLU benchmark, "
                "M2-act vs iso-active M6-act (r=30, +0.67%), split-locked K=16 net=0 "
                "derangements (never inflating n=128 to 2048), independently calibrated "
                "Re-signed Im-blind PGF null, and reproducible confirm128 power simulation "
                "(replaces unsimulated 92.3%-98.6% claim)."
            ),
            "code_refs": [
                {
                    "path": "research/stage22_bcont_1c_v2/frontend_1c_v2.py",
                    "symbols": [
                        "encode_bd_orth_constnorm_64",
                        "encode_herm16_bd_orth_constnorm_64",
                        "check_invariant_i6_lipschitz_so2",
                        "audit_anti_cheat_invariants_i1_i6",
                    ],
                },
                {
                    "path": "research/stage22_bcont_1c_v2/conjugation_gate_r2.py",
                    "symbols": [
                        "SpentSplitError",
                        "assert_split_not_spent",
                        "build_stage22_r2_atomic_confirm128",
                        "build_locked_k16_derangements",
                        "compute_pgf_null_suite",
                        "compute_odd_parity_mcnemar",
                    ],
                },
                {
                    "path": "research/stage22_bcont_1c_v2/runner_1c_v2.py",
                    "symbols": [
                        "compute_qwen35_4b_active_param_counts",
                        "validate_h6_lora_flags",
                        "fp32_fused_swiglu_delta",
                        "wsd80_lr_schedule",
                        "evaluate_confirm128_gate_suite",
                    ],
                },
                {
                    "path": "research/stage22_parity_strict/swiglu_dtype_exit_bench.py",
                    "symbols": ["bf16_ulp_and_half_ulp", "benchmark_regime", "run_benchmark"],
                },
                {
                    "path": "research/stage22_stats_v2/multiseed_and_power_sim.py",
                    "symbols": [
                        "simulate_confirm128_power",
                        "simulate_confirm128_binary_paired_power",
                        "build_resigned_conditional_pgf_null",
                        "verify_split_locked_shuffle_plan",
                    ],
                },
            ],
            "test_dirs": [
                "research/stage22_bcont_1c_v2",
                "research/stage22_parity_strict",
                "research/stage22_stats_v2",
            ],
        },
        {
            "id": 6,
            "title": "Additive Cloud-CI Stage22_CFO_Unwrap.lean, PB-v2 Replay & Optional LV5-ANG-v1",
            "dot58_source_ref": "dot_stage22_r2_amend58_reply.md :: 七项签审 #6",
            "dot58_verdict": "APPROVE_WITH_MOD",
            "summary": (
                "Keeps Stage22_CFO_NonDeg.lean frozen and adds Stage22_CFO_Unwrap.lean "
                "with Cloud-CI workflow (zero local lean/lake/elan). Theorem count "
                "remains 177 until a verified green Cloud-CI URL lands (185 not automatic). "
                "CRT(256,255) tagged HIGH_SNR_ONLY >= 30 dB. PB-v2 fixes L1014 3-loop "
                "confound, Pluto L2, 102/102 batches, 1,024 WOR, adaptive ECE, and VoI "
                "(SER_TAIL_ONLY auto-downgrade). LV5-ANG-v1 remains CONTROLLED_CABLED_RF "
                "spec only (FRESH_SHIELDED_OTA_8_4_8_PENDING=true, ZERO_FABRICATED_JOULES=true)."
            ),
            "code_refs": [
                {
                    "path": LEAN_UNWRAP_REL,
                    "symbols": [
                        "two_half_complex_alias_iff",
                        "full_burst_mf_global_identifiability",
                        "mf_8w_grid_branch_margin_and_concavity",
                        "b2_ksubset_component_homomorphism",
                        "discrete_coboundary_blindness",
                        "em2_k4_holonomy_contraction_factor",
                        "dyadic_ladder_unwrapping",
                        "deterministic_frontend_host_prop1",
                    ],
                    "is_lean": True,
                },
                {"path": LEAN_WORKFLOW_REL, "symbols": []},
                {"path": LEAN_INDEX_REL, "symbols": []},
                {
                    "path": "research/stage21_realrf_v2/pb_v2_replay.py",
                    "symbols": [
                        "run_loop_matched_early_late_replay",
                        "run_pluto_l2_ablation",
                        "evaluate_full_matched_k_wor_and_wilcoxon",
                        "evaluate_2x2_estimator_binning_matrix",
                        "run_nested_5fold_pareto_voi",
                        "run_pb_v2_replay",
                    ],
                },
                {
                    "path": "research/stage21_realrf_v2/lv5_ang_v1_spec.py",
                    "symbols": [
                        "get_protocol_manifest",
                        "run_block_a_bit_budget_verification",
                        "run_block_b_real_tx_phase_flip",
                        "run_block_c_3blk_qpsk_verification",
                        "run_block_d_cfo_and_isi_verification",
                    ],
                },
            ],
            "test_dirs": ["research/stage21_realrf_v2"],
        },
        {
            "id": 7,
            "title": "S5 (Qwen2.5-3B), Track 1D Open-Spec NL+RF, RuleHost Row 0 & V2 Blind Isolation",
            "dot58_source_ref": "dot_stage22_r2_amend58_reply.md :: 七项签审 #7",
            "dot58_verdict": "APPROVE_WITH_MOD",
            "summary": (
                "Discloses closed-DSL RuleHost ceiling alongside LLM rows; frames "
                "<20% vs >=80% on Track 1D as an engineering target (not venue acceptance bar). "
                "Requires unseen specs, equal evidence/budget, abstention, and wrong-root "
                "controls. S5 provides pure-attention Qwen2.5-3B control (banning alpha63 "
                "and piped186). Reserves disjoint stage22_blind128_v2 (unminted) if V2 "
                "codec/suffix supersedes V1, leaving V1 blind64 strictly SEALED_UNTOUCHED."
            ),
            "code_refs": [
                {
                    "path": "research/stage22_crossarch/s5_qwen25_3b_config.py",
                    "symbols": [
                        "BannedCodecError",
                        "validate_s5_codec",
                        "assert_pure_attention_spec",
                        "compute_optimal_dp_star",
                        "compute_cross_arch_rope_comparison",
                    ],
                },
                {
                    "path": "research/stage22_crossarch/s5_runner.py",
                    "symbols": [
                        "BDOrthConstNormProjector",
                        "apply_per_task_l2_cap",
                        "build_split_locked_net0_derangements",
                        "run_s5_crossarch",
                    ],
                },
                {
                    "path": "research/stage22_track1d/track1d_generator.py",
                    "symbols": ["generate_track1d_dataset"],
                },
                {
                    "path": "research/stage22_track1d/rule_host_baseline.py",
                    "symbols": ["ClosedDSLRuleHost", "OracleSemanticInterpreter"],
                },
                {
                    "path": "research/stage22_track1d/eval_track1d.py",
                    "symbols": [
                        "exact_mcnemar_one_sided",
                        "clopper_pearson_upper_1s_95",
                        "evaluate_track1d",
                    ],
                },
                {"path": SPLIT_REGISTRY_V2_REL, "symbols": []},
            ],
            "test_dirs": ["research/stage22_crossarch", "research/stage22_track1d"],
        },
        {
            "id": 8,
            "title": "Checkpoint E1 Six-Pack & Gate-Verdict Lock (blind64 Seal, Verifier v3.1, One-Shot)",
            "dot58_source_ref": (
                "dot_stage22_r2_amend58_reply.md :: 顶层裁决 + Q0–Q5 后 E1 所需六包 (1–6)"
            ),
            "dot58_verdict": "GATE_LOCK_E1_AND_BLIND",
            "summary": (
                "Transparent note: dot_stage22_r2_amend58_reply.md contains 7 numbered "
                "APPROVE_WITH_MOD rulings (#1-#7) plus the binding 6-packet Checkpoint E1 "
                "sign-off section (E1-1..E1-6) and top-level HOLD verdict. Mapped here as "
                "#8: machine tickets/poison pills (E1-1), role/split ledger (E1-2), "
                "post-Wave-B runtime tickets (E1-3, pending Q0-Q5), public 1B-T pack "
                "(E1-4, pending Q5), verifier v3.1 + reproducible stats + Lean CI URL "
                "(E1-5), and independent sign-off + one-shot scorer dry-run (E1-6) keeping "
                "blind64 = SEALED_UNTOUCHED even after GO_WAVE_B_GPU."
            ),
            "code_refs": [
                {
                    "path": "publication/stage22_review_v31/check_cross_paper_consistency_v31.py",
                    "symbols": ["run_audit_v31", "render_markdown_report", "dump_canonical_json"],
                },
                {"path": BASELINE_V31_REL, "symbols": []},
                {
                    "path": VERIFY_SPLITS_V2_REL,
                    "symbols": ["verify_no_pairwise_overlap", "verify_split_registry_v2"],
                },
                {
                    "path": "research/stage22_l4_engine/wave_b_l4_plan.py",
                    "symbols": [
                        "build_default_wave_b_manifest",
                        "validate_wave_b_manifest",
                        "GpuStopSafetyGuard",
                    ],
                },
                {"path": "research/stage22_evidence/CLAIM_LEDGER.md", "symbols": []},
            ],
            "test_dirs": [
                "publication/stage22_review_v31",
                "research/stage22_r2_audit",
                "research/stage22_l4_engine",
            ],
        },
    )


# ---------------------------------------------------------------------------
# Hygiene, JSON, Hashing & Static Inspection Helpers
# ---------------------------------------------------------------------------


def assert_finite_json(obj: Any, context: str = "root") -> None:
    """Fail-closed recursive finiteness check forbidding NaN/Infinity."""
    if obj is None or isinstance(obj, (bool, int, str)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {context}: {obj!r}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise TypeError(f"JSON key must be str at {context}, got {type(k).__name__}")
            assert_finite_json(v, f"{context}.{k}")
        return
    if isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_finite_json(v, f"{context}[{i}]")
        return
    raise TypeError(f"Unsupported JSON value type at {context}: {type(obj).__name__}")


def _reject_nonfinite_constant(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant forbidden: {token}")


def load_json_strict(path: Path) -> tuple[Any, str]:
    """Load UTF-8 JSON while rejecting NaN/Infinity and returning (data, lf_sha256)."""
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM forbidden in {path.name}")
    lf_bytes = raw.replace(b"\r\n", b"\n")
    text = lf_bytes.decode("utf-8")
    data = json.loads(text, parse_constant=_reject_nonfinite_constant)
    assert_finite_json(data, path.name)
    return data, hashlib.sha256(lf_bytes).hexdigest()


def _runtime_username_tokens() -> list[str]:
    """Discover current runtime username dynamically without hardcoding it in source."""
    candidates: set[str] = set()
    for key in ("USERNAME", "USER", "LOGNAME"):
        val = os.environ.get(key, "").strip()
        if len(val) >= 3 and val.lower() not in {"root", "user", "admin", "runner", "ci"}:
            candidates.add(val)
    try:
        home_name = Path.home().name.strip()
        if len(home_name) >= 3 and home_name.lower() not in {"root", "user", "home", "admin", "runner"}:
            candidates.add(home_name)
    except Exception:
        pass
    return sorted(candidates)


def scan_privacy_and_hygiene_text(text: str, *, extra_tokens: Sequence[str] = ()) -> list[str]:
    """Scan output text for host paths, usernames, emails, CRLF, or UTF-8 BOM."""
    issues: list[str] = []
    if "\ufeff" in text:
        issues.append("utf8_bom_detected")
    if "\r" in text:
        issues.append("crlf_or_cr_detected")
    if WIN_ABS_PATH_RE.search(text):
        issues.append("windows_absolute_path_detected")
    if POSIX_HOME_PATH_RE.search(text):
        issues.append("posix_home_path_detected")
    if EMAIL_RE.search(text):
        issues.append("email_address_detected")
    for tok in list(_runtime_username_tokens()) + list(extra_tokens):
        if tok and tok in text:
            issues.append("runtime_username_detected")
            break
    return issues


def write_text_lf(path: Path, text: str) -> str:
    """Write pure-LF UTF-8 (no BOM) text and return raw SHA-256 hex digest."""
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    if not normalized.endswith("\n"):
        normalized += "\n"
    data = normalized.encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return hashlib.sha256(data).hexdigest()


def write_json_lf(path: Path, payload: Mapping[str, Any]) -> str:
    """Validate finiteness + privacy hygiene and write canonical pure-LF JSON."""
    assert_finite_json(payload, path.name)
    text = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"
    issues = scan_privacy_and_hygiene_text(text)
    if issues:
        raise ValueError(f"Hygiene check failed for {path.name}: {issues}")
    return write_text_lf(path, text)


def sha256_lf_bytes(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def verify_package_sha256sums(pkg_dir: Path) -> dict[str, Any]:
    """Verify a package `SHA256SUMS`, distinguishing CRLF checkout drift from true mismatch."""
    sums_path = pkg_dir / "SHA256SUMS"
    if not sums_path.is_file():
        return {
            "exists": False,
            "entry_count": 0,
            "raw_ok": False,
            "lf_ok": False,
            "missing_files": [],
            "mismatched_files": [],
            "crlf_checkout_files": [],
        }

    missing: list[str] = []
    mismatched: list[str] = []
    crlf_files: list[str] = []
    raw_bad = 0
    count = 0
    lines = sums_path.read_text(encoding="utf-8").splitlines()
    for line in lines:
        stripped = line.strip()
        if not stripped:
            continue
        parts = stripped.split("  ", 1)
        if len(parts) != 2:
            mismatched.append(f"<malformed:{stripped[:32]}>")
            count += 1
            continue
        expected_hash, rel = parts
        target = pkg_dir / rel
        count += 1
        if not target.is_file():
            missing.append(rel)
            raw_bad += 1
            continue
        raw = target.read_bytes()
        raw_h = hashlib.sha256(raw).hexdigest()
        lf_h = hashlib.sha256(raw.replace(b"\r\n", b"\n")).hexdigest()
        if raw_h != expected_hash:
            raw_bad += 1
            if lf_h == expected_hash:
                crlf_files.append(rel)
            else:
                mismatched.append(rel)
    return {
        "exists": True,
        "entry_count": count,
        "raw_ok": (count > 0 and raw_bad == 0),
        "lf_ok": (count > 0 and not missing and not mismatched),
        "missing_files": missing,
        "mismatched_files": mismatched,
        "crlf_checkout_files": crlf_files,
    }


def _strip_lean_comments_nested(text: str) -> str:
    """Strip Lean line (`--`) and nested block (`/- ... -/`) comments accurately."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        ch2 = text[i : i + 2]
        if depth == 0 and ch2 == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch2 == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and ch2 == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)


def inspect_lean_file_static(lean_path: Path) -> dict[str, Any]:
    """Read-only static audit of a Lean file (NEVER runs `lean`, `lake`, or `elan`)."""
    raw = lean_path.read_bytes().replace(b"\r\n", b"\n")
    text = raw.decode("utf-8")
    code_only = _strip_lean_comments_nested(text)
    pub_theorems = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", code_only, flags=re.M)
    priv_helpers = re.findall(r"^private\s+(?:theorem|lemma)\s+([A-Za-z0-9_']+)", code_only, flags=re.M)
    print_axioms = re.findall(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)", code_only, flags=re.M)
    banned_hits: dict[str, int] = {}
    for kw in ("sorry", "admit", "native_decide", "bv_decide"):
        hits = len(re.findall(r"\b" + kw + r"\b", code_only))
        if hits > 0:
            banned_hits[kw] = hits
    return {
        "sha256_lf": hashlib.sha256(raw).hexdigest(),
        "lines": len(text.splitlines()),
        "public_theorems": pub_theorems,
        "public_theorem_count": len(pub_theorems),
        "private_helper_count": len(priv_helpers),
        "print_axioms_count": len(print_axioms),
        "banned_code_tokens": banned_hits,
        "static_clean": len(banned_hits) == 0,
    }


def _parse_python_ast(py_path: Path) -> ast.Module | None:
    try:
        src = py_path.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
        return ast.parse(src, filename=py_path.name)
    except Exception:
        return None


def _docstring_expr_ids(tree: ast.AST) -> set[int]:
    """Return `id()` of `ast.Constant` nodes serving as module/class/function docstrings."""
    ids: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            body = getattr(node, "body", None)
            if (
                body
                and isinstance(body[0], ast.Expr)
                and isinstance(body[0].value, ast.Constant)
                and isinstance(body[0].value.value, str)
            ):
                ids.add(id(body[0].value))
    return ids


def _collect_code_strings(tree: ast.AST) -> set[str]:
    """Collect non-docstring string constants appearing in executable AST nodes."""
    doc_ids = _docstring_expr_ids(tree)
    found: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, str) and id(node) not in doc_ids:
            found.add(node.value)
    return found


def _top_level_functions(tree: ast.Module) -> dict[str, ast.FunctionDef | ast.AsyncFunctionDef]:
    return {
        node.name: node
        for node in tree.body
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
    }


def _dict_value_contains_str(node: ast.AST, target: str) -> bool:
    for sub in ast.walk(node):
        if isinstance(sub, ast.Constant) and isinstance(sub.value, str) and sub.value == target:
            return True
    return False


def _dict_value_references_name(node: ast.AST, target: str) -> bool:
    for sub in ast.walk(node):
        if isinstance(sub, ast.Name) and sub.id == target:
            return True
    return False


def inspect_python_symbols(py_path: Path) -> set[str]:
    """Extract top-level function/class/constant names via AST without importing."""
    tree = _parse_python_ast(py_path)
    if tree is None:
        return set()
    names: set[str] = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            names.add(node.name)
        elif isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name):
                    names.add(tgt.id)
    return names


def count_test_methods(pkg_dir: Path) -> dict[str, Any]:
    """Count `def test_*` methods across `test_*.py` under `pkg_dir` via AST."""
    if not pkg_dir.is_dir():
        return {"test_files": [], "test_method_count": 0}
    t_files = sorted(pkg_dir.rglob("test_*.py"))
    rel_files: list[str] = []
    total = 0
    for tf in t_files:
        rel_files.append(tf.relative_to(pkg_dir).as_posix())
        try:
            src = tf.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
            tree = ast.parse(src)
            for node in ast.walk(tree):
                if isinstance(node, ast.FunctionDef) and node.name.startswith("test_"):
                    total += 1
        except Exception:
            pass
    return {"test_files": rel_files, "test_method_count": total}


def _get_git_head_short(repo_root: Path) -> str:
    if not (repo_root / ".git").exists():
        return "untracked"
    try:
        proc = subprocess.run(
            ["git", "rev-parse", "--short", "HEAD"],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            return proc.stdout.strip()
    except Exception:
        pass
    return "unknown"


# ---------------------------------------------------------------------------
# Module & Artifact Audits
# ---------------------------------------------------------------------------


def _find_glrt_calib_file(repo_root: Path, explicit_path: Path | None) -> Path | None:
    if explicit_path is not None:
        return explicit_path if explicit_path.is_file() else None
    preferred = [
        repo_root / "research" / "stage22_glrt_calib" / GLRT_CALIB_FILENAME,
        repo_root / "research" / "stage22_phys_1b_v2" / GLRT_CALIB_FILENAME,
        repo_root / "research" / GLRT_CALIB_FILENAME,
    ]
    for p in preferred:
        if p.is_file():
            return p
    research_dir = repo_root / "research"
    if research_dir.is_dir():
        matches = sorted(research_dir.rglob(GLRT_CALIB_FILENAME))
        if matches:
            return matches[0]
    return None


def _discover_slot_paths(
    repo_root: Path, candidate_dirs: Sequence[str], glob_tokens: Sequence[str]
) -> list[str]:
    found: set[str] = set()
    for rel in candidate_dirs:
        p = repo_root / rel
        if p.exists():
            found.add(rel)
    for base_name in ("research", "publication"):
        base = repo_root / base_name
        if not base.is_dir():
            continue
        for child in sorted(base.iterdir()):
            low = child.name.lower()
            if any(tok in low for tok in glob_tokens):
                found.add(f"{base_name}/{child.name}")
    return sorted(found)


def inspect_pool_modules(
    repo_root: Path, *, glrt_calib_path: Path | None = None
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Inspect merged `W01..W10` and `Q11..Q22` rolling-pool modules."""
    wave_results: list[dict[str, Any]] = []
    for spec in WAVE_MODULE_SPECS:
        paths_info: list[dict[str, Any]] = []
        all_exist = True
        all_sums_ok = True
        total_tests = 0
        for rel in spec["paths"]:
            target = repo_root / rel
            exists = target.exists()
            if not exists:
                all_exist = False
                all_sums_ok = False
                paths_info.append({"path": rel, "exists": False})
                continue
            if spec["kind"] in ("package", "package_pair"):
                sums = verify_package_sha256sums(target)
                if sums["exists"] and not sums["lf_ok"]:
                    all_sums_ok = False
                if not sums["exists"]:
                    all_sums_ok = False
                t_info = count_test_methods(target)
                total_tests += t_info["test_method_count"]
                paths_info.append(
                    {
                        "path": rel,
                        "exists": True,
                        "sha256sums": sums,
                        "test_method_count": t_info["test_method_count"],
                        "test_files": t_info["test_files"],
                    }
                )
            else:
                info: dict[str, Any] = {
                    "path": rel,
                    "exists": True,
                    "sha256_lf": sha256_lf_bytes(target),
                }
                if rel.endswith(".lean"):
                    lean_audit = inspect_lean_file_static(target)
                    info["lean_static"] = lean_audit
                    if not lean_audit["static_clean"]:
                        all_sums_ok = False
                paths_info.append(info)
        status = (
            "PRESENT_VERIFIED"
            if (all_exist and all_sums_ok)
            else ("PRESENT_INTEGRITY_FAIL" if all_exist else "MISSING")
        )
        wave_results.append(
            {
                "slot": spec["slot"],
                "label": spec["label"],
                "required": spec["required"],
                "status": status,
                "paths": paths_info,
                "test_method_count": total_tests,
            }
        )

    q_results: list[dict[str, Any]] = []
    for spec in Q_MODULE_SPECS:
        kind = spec["kind"]
        if kind == "glrt_calib":
            found = _find_glrt_calib_file(repo_root, glrt_calib_path)
            if found is None:
                q_results.append(
                    {
                        "slot": spec["slot"],
                        "label": spec["label"],
                        "required_default": spec["required_default"],
                        "status": "MISSING",
                        "paths": [],
                        "test_method_count": 0,
                    }
                )
            else:
                try:
                    rel_disp = found.relative_to(repo_root).as_posix()
                except ValueError:
                    rel_disp = f"<external>/{found.name}"
                q_results.append(
                    {
                        "slot": spec["slot"],
                        "label": spec["label"],
                        "required_default": spec["required_default"],
                        "status": "PRESENT",
                        "paths": [{"path": rel_disp, "exists": True}],
                        "test_method_count": 0,
                    }
                )
        elif kind == "package":
            rel = spec["paths"][0]
            target = repo_root / rel
            if not target.is_dir():
                q_results.append(
                    {
                        "slot": spec["slot"],
                        "label": spec["label"],
                        "required_default": spec["required_default"],
                        "status": "MISSING",
                        "paths": [{"path": rel, "exists": False}],
                        "test_method_count": 0,
                    }
                )
            else:
                sums = verify_package_sha256sums(target)
                t_info = count_test_methods(target)
                st = "PRESENT_VERIFIED" if sums["lf_ok"] else "PRESENT_INTEGRITY_FAIL"
                q_results.append(
                    {
                        "slot": spec["slot"],
                        "label": spec["label"],
                        "required_default": spec["required_default"],
                        "status": st,
                        "paths": [
                            {
                                "path": rel,
                                "exists": True,
                                "sha256sums": sums,
                                "test_method_count": t_info["test_method_count"],
                                "test_files": t_info["test_files"],
                            }
                        ],
                        "test_method_count": t_info["test_method_count"],
                    }
                )
        else:
            matches = _discover_slot_paths(repo_root, spec["candidate_dirs"], spec["glob_tokens"])
            paths_info = []
            total_tests = 0
            all_ok = True
            for rel in matches:
                target = repo_root / rel
                if target.is_dir():
                    sums = verify_package_sha256sums(target)
                    if sums["exists"] and not sums["lf_ok"]:
                        all_ok = False
                    t_info = count_test_methods(target)
                    total_tests += t_info["test_method_count"]
                    paths_info.append(
                        {
                            "path": rel,
                            "exists": True,
                            "sha256sums": sums,
                            "test_method_count": t_info["test_method_count"],
                        }
                    )
                else:
                    paths_info.append(
                        {"path": rel, "exists": True, "sha256_lf": sha256_lf_bytes(target)}
                    )
            st = (
                "NOT_MERGED_IN_HEAD"
                if not matches
                else ("PRESENT_VERIFIED" if all_ok else "PRESENT_INTEGRITY_FAIL")
            )
            q_results.append(
                {
                    "slot": spec["slot"],
                    "label": spec["label"],
                    "required_default": spec["required_default"],
                    "status": st,
                    "paths": paths_info,
                    "test_method_count": total_tests,
                }
            )
    return wave_results, q_results


def audit_baseline_v31(repo_root: Path) -> dict[str, Any]:
    path = repo_root / BASELINE_V31_REL
    if not path.is_file():
        return {"path": BASELINE_V31_REL, "present": False, "valid": False, "error": "missing"}
    try:
        data, sha = load_json_strict(path)
    except Exception as exc:
        return {"path": BASELINE_V31_REL, "present": True, "valid": False, "error": str(exc)}
    if not isinstance(data, dict):
        return {"path": BASELINE_V31_REL, "present": True, "valid": False, "error": "not_object"}
    blockers = data.get("blockers", [])
    summary = data.get("summary", {}) if isinstance(data.get("summary"), dict) else {}
    verdict = data.get("verdict") or summary.get("verdict")
    pending_count = data.get("pending_count", summary.get("pending_count"))
    if pending_count is None:
        for b in blockers:
            if isinstance(b, dict) and b.get("blocker_id") == "V31-PENDING-CLAIMS":
                pending_count = b.get("hit_count")
    revoked = data.get("camera_ready_pass_revoked", summary.get("camera_ready_pass_revoked"))
    archive_ok = data.get("archive_integrity_ok", summary.get("archive_integrity_ok"))
    blocker_ids = [
        str(b.get("blocker_id")) for b in blockers if isinstance(b, dict) and b.get("blocker_id")
    ]
    return {
        "path": BASELINE_V31_REL,
        "present": True,
        "valid": True,
        "sha256_lf": sha,
        "verdict": verdict,
        "pending_count": pending_count,
        "camera_ready_pass_revoked": revoked,
        "archive_integrity_ok": archive_ok,
        "submission_ready": bool(data.get("submission_ready", summary.get("submission_ready", False))),
        "blocker_count": len(blocker_ids),
        "blocker_ids": blocker_ids,
    }


def audit_c63_negative_control(repo_root: Path) -> dict[str, Any]:
    path = repo_root / C63_SUMMARY_REL
    if not path.is_file():
        return {"path": C63_SUMMARY_REL, "present": False, "valid": False, "error": "missing"}
    try:
        data, sha = load_json_strict(path)
    except Exception as exc:
        return {"path": C63_SUMMARY_REL, "present": True, "valid": False, "error": str(exc)}
    if not isinstance(data, dict):
        return {"path": C63_SUMMARY_REL, "present": True, "valid": False, "error": "not_object"}
    s1 = data.get("c63_a_s1", {}) if isinstance(data.get("c63_a_s1"), dict) else {}
    d0r = data.get("c63_a_d0r", {}) if isinstance(data.get("c63_a_d0r"), dict) else {}
    checks = {
        "disqualified_for_1bt": data.get("codec_disposition") == "OOD_CLIFF_DISQUALIFIED_FOR_1BT",
        "s1_hardened_format_init_only": s1.get("hardened_r2_status") == "FORMAT_INIT_ONLY",
        "s1_false_green_diagnosed": bool(s1.get("false_green_diagnosed") is True),
        "d0r_stop_address": d0r.get("hardened_r2_status") == "STOP_ADDRESS",
        "d0r_b_given_gold_a_32_of_32": d0r.get("B_given_gold_A") == "32/32",
        "privacy_hygiene_verified": bool(data.get("privacy_hygiene_verified") is True),
    }
    return {
        "path": C63_SUMMARY_REL,
        "present": True,
        "valid": all(checks.values()),
        "sha256_lf": sha,
        "codec_name": data.get("codec_name"),
        "codec_disposition": data.get("codec_disposition"),
        "c63_a_s1_raw_status": s1.get("raw_legacy_status"),
        "c63_a_s1_hardened_status": s1.get("hardened_r2_status"),
        "c63_a_s1_strict_pair": s1.get("strict_pair"),
        "c63_a_s1_drop": s1.get("signal_causal_drop"),
        "c63_a_d0r_hardened_status": d0r.get("hardened_r2_status"),
        "c63_a_d0r_b2_comp": d0r.get("B2_comp"),
        "c63_a_d0r_b_given_gold_a": d0r.get("B_given_gold_A"),
        "checks": checks,
    }


def _extract_split_state_map(data: Mapping[str, Any]) -> dict[str, dict[str, Any]]:
    state_map: dict[str, dict[str, Any]] = {}
    for bucket in ("legacy_splits", "new_splits"):
        items = data.get(bucket, [])
        if isinstance(items, list):
            for entry in items:
                if isinstance(entry, dict) and entry.get("split_id"):
                    state_map[str(entry["split_id"])] = entry
    return state_map


def audit_split_registry_v2(repo_root: Path, *, run_live_checks: bool = True) -> dict[str, Any]:
    path = repo_root / SPLIT_REGISTRY_V2_REL
    if not path.is_file():
        return {
            "path": SPLIT_REGISTRY_V2_REL,
            "present": False,
            "valid": False,
            "blind64_status": "UNKNOWN_MISSING_REGISTRY",
            "error": "missing",
        }
    try:
        data, sha = load_json_strict(path)
    except Exception as exc:
        return {
            "path": SPLIT_REGISTRY_V2_REL,
            "present": True,
            "valid": False,
            "blind64_status": "UNKNOWN_INVALID_REGISTRY",
            "error": str(exc),
        }
    if not isinstance(data, dict):
        return {
            "path": SPLIT_REGISTRY_V2_REL,
            "present": True,
            "valid": False,
            "blind64_status": "UNKNOWN_INVALID_REGISTRY",
            "error": "not_object",
        }

    smap = _extract_split_state_map(data)
    banner = data.get("blind64_mde_banner", {}) if isinstance(data.get("blind64_mde_banner"), dict) else {}
    blind64_entry = smap.get("stage22_blind64", {})
    blind64_state = str(
        blind64_entry.get("canonical_state") or banner.get("status") or "UNKNOWN"
    )
    confirm32_state = str(smap.get("stage22_atomic_confirm32", {}).get("canonical_state") or "UNKNOWN")
    blind128_entry = smap.get("stage22_blind128_v2", {})
    blind128_state = str(blind128_entry.get("canonical_state") or "UNKNOWN")
    blind128_minted = bool(blind128_entry.get("minted", False))

    checks = {
        "blind64_sealed_untouched": blind64_state == BLIND64_REQUIRED_STATUS,
        "confirm32_spent": confirm32_state == CONFIRM32_REQUIRED_STATUS,
        "blind128_v2_reserved_unminted": (
            blind128_state == BLIND128_V2_REQUIRED_STATE and not blind128_minted
        ),
        "has_pub128": "stage22_1bt_pub128" in smap,
        "has_confirm128": "stage22_r2_atomic_confirm128" in smap,
        "has_a_s2_val64": "a_s2_val64" in smap,
    }

    live_verifier: dict[str, Any] | None = None
    verifier_script = repo_root / VERIFY_SPLITS_V2_REL
    if run_live_checks and verifier_script.is_file():
        try:
            proc = subprocess.run(
                [sys.executable, "-B", str(verifier_script)],
                cwd=str(repo_root),
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            if proc.returncode == 0 and proc.stdout.strip():
                parsed = json.loads(proc.stdout, parse_constant=_reject_nonfinite_constant)
                assert_finite_json(parsed, "verify_splits_v2")
                live_verifier = parsed
                checks["live_verifier_passed"] = bool(parsed.get("passed") is True)
                checks["live_overlap_zero"] = (
                    parsed.get("overlap_report", {}).get("overlap_count", 1) == 0
                )
            else:
                checks["live_verifier_passed"] = False
                live_verifier = {
                    "passed": False,
                    "returncode": proc.returncode,
                    "stderr_excerpt": (proc.stderr or "").strip()[:240],
                }
        except Exception as exc:
            checks["live_verifier_passed"] = False
            live_verifier = {"passed": False, "error": str(exc)}

    return {
        "path": SPLIT_REGISTRY_V2_REL,
        "present": True,
        "valid": all(checks.values()),
        "sha256_lf": sha,
        "legacy_split_count": data.get("legacy_split_count"),
        "new_split_count": data.get("new_split_count"),
        "blind64_status": blind64_state,
        "confirm32_status": confirm32_state,
        "blind128_v2_state": blind128_state,
        "blind128_v2_minted": blind128_minted,
        "overlap_report": live_verifier.get("overlap_report") if isinstance(live_verifier, dict) else None,
        "live_verifier_executed": live_verifier is not None,
        "checks": checks,
    }


def audit_poison_pill_suite(repo_root: Path, *, run_live_checks: bool = True) -> dict[str, Any]:
    path = repo_root / POISON_PILL_REL
    if not path.is_file():
        return {"path": POISON_PILL_REL, "present": False, "valid": False, "error": "missing"}
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    text = raw.decode("utf-8")
    sha = hashlib.sha256(raw).hexdigest()
    has_ticket_nonissuance = bool(
        re.search(
            r"\b(?:downstream_ticket|launch_ticket|ticket_issued|downstream_launch_ticket|"
            r"no_downstream_ticket|allow_downstream)\b",
            text,
        )
    )
    run_report: dict[str, Any] | None = None
    if run_live_checks:
        try:
            proc = subprocess.run(
                [sys.executable, "-B", str(path), "--json"],
                cwd=str(repo_root),
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            if proc.returncode == 0 and proc.stdout.strip():
                parsed = json.loads(proc.stdout, parse_constant=_reject_nonfinite_constant)
                assert_finite_json(parsed, "poison_pill_suite")
                run_report = parsed
            else:
                run_report = {
                    "all_passed": False,
                    "n_passed": 0,
                    "n_total": 8,
                    "returncode": proc.returncode,
                    "stderr_excerpt": (proc.stderr or "").strip()[:240],
                }
        except Exception as exc:
            run_report = {"all_passed": False, "n_passed": 0, "n_total": 8, "error": str(exc)}
    else:
        run_report = {"skipped": True}

    all_passed = bool(run_report.get("all_passed") is True) if run_live_checks else True
    n_passed = run_report.get("n_passed") if run_live_checks else None
    n_total = run_report.get("n_total") if run_live_checks else 8
    return {
        "path": POISON_PILL_REL,
        "present": True,
        "valid": all_passed and (not run_live_checks or n_total == 8),
        "sha256_lf": sha,
        "all_passed": all_passed,
        "n_passed": n_passed,
        "n_total": n_total,
        "downstream_ticket_assertion_present": has_ticket_nonissuance,
        "fixtures": run_report.get("fixtures") if isinstance(run_report, dict) else None,
        "live_executed": run_live_checks,
    }


def audit_glrt_calibration_table(
    repo_root: Path, *, glrt_calib_path: Path | None = None
) -> dict[str, Any]:
    found = _find_glrt_calib_file(repo_root, glrt_calib_path)
    if found is None:
        return {
            "present": False,
            "valid": False,
            "certified": False,
            "status": "MISSING",
            "path": None,
        }
    try:
        rel_disp = found.relative_to(repo_root).as_posix()
    except ValueError:
        rel_disp = f"<external>/{found.name}"
    try:
        data, sha = load_json_strict(found)
    except Exception as exc:
        return {
            "present": True,
            "valid": False,
            "certified": False,
            "status": "INVALID_JSON",
            "path": rel_disp,
            "error": str(exc),
        }
    if not isinstance(data, dict) or len(data) == 0:
        return {
            "present": True,
            "valid": False,
            "certified": False,
            "status": "EMPTY_OR_NOT_OBJECT",
            "path": rel_disp,
        }
    raw_status = str(data.get("status", data.get("overall_status", "UNKNOWN"))).upper()
    explicit_uncert = (
        raw_status in {"UNCERTIFIED", "FAIL", "FAILED", "HOLD", "PENDING", "INVALID"}
        or data.get("certified") is False
        or data.get("all_passed") is False
    )
    sf = data.get("summary_findings")
    mech_map = sf.get("key_dot58_mechanisms_verified") if isinstance(sf, dict) else None
    q11_schema_certified = (
        data.get("schema_version") == "stage22_glrt_calibration_table_v1"
        and isinstance(data.get("calibration_by_snr"), dict)
        and len(data["calibration_by_snr"]) > 0
        and isinstance(data.get("regime_matrix"), (dict, list))
        and len(data["regime_matrix"]) > 0
        and isinstance(data.get("cfo_safe_halfwidth_bundle"), dict)
        and isinstance(mech_map, dict)
        and len(mech_map) > 0
        and all(bool(v) for v in mech_map.values())
    )
    certified = (not explicit_uncert) and (
        data.get("certified") is True
        or data.get("all_passed") is True
        or raw_status in {"CERTIFIED", "PASS", "CALIBRATED"}
        or q11_schema_certified
    )
    return {
        "present": True,
        "valid": True,
        "certified": certified,
        "status": "CERTIFIED" if certified else ("UNCERTIFIED" if explicit_uncert else "UNVERIFIED_STATUS"),
        "raw_status": raw_status,
        "path": rel_disp,
        "sha256_lf": sha,
        "keys": sorted(data.keys()),
    }


def audit_dot59_blocker_closures(repo_root: Path) -> dict[str, Any]:
    """Read-only verification of Dot #59 blocker resolutions (F1/F2/F3/F4 + Lean 193 + Q13)."""
    # --- F1: Certified BnB global supremum + HOL paired-root family + independent control events
    f1_path = repo_root / F1_STATS_REL
    f1_checks: dict[str, bool] = {
        "file_exists": f1_path.is_file(),
        "exact_unconditional_paired_diff_test": False,
        "exact_unconditional_p_value_certified_bnb": False,
        "certified_global_supremum_in_paired_diff": False,
        "evaluate_hol_paired_root_family": False,
        "evaluate_independent_control_events": False,
    }
    f1_sha: str | None = None
    if f1_path.is_file():
        f1_sha = sha256_lf_bytes(f1_path)
        tree = _parse_python_ast(f1_path)
        if tree is not None:
            funcs = _top_level_functions(tree)
            fn_diff = funcs.get("exact_unconditional_paired_diff_test")
            fn_cert = funcs.get("exact_unconditional_p_value_certified")
            f1_checks["exact_unconditional_paired_diff_test"] = fn_diff is not None
            f1_checks["exact_unconditional_p_value_certified_bnb"] = (
                fn_cert is not None and "certified_global_supremum" in _collect_code_strings(fn_cert)
            )
            f1_checks["certified_global_supremum_in_paired_diff"] = (
                fn_diff is not None and "certified_global_supremum" in _collect_code_strings(fn_diff)
            )
            f1_checks["evaluate_hol_paired_root_family"] = "evaluate_hol_paired_root_family" in funcs
            f1_checks["evaluate_independent_control_events"] = "evaluate_independent_control_events" in funcs
    f1_closed = all(f1_checks.values())
    f1_result: dict[str, Any] = {
        "id": "F1",
        "path": F1_STATS_REL,
        "sha256_lf": f1_sha,
        "closed": f1_closed,
        "status": "CLOSED" if f1_closed else ("NOT_PRESENT" if not f1_path.is_file() else "INCOMPLETE"),
        "checks": f1_checks,
        "missing": [k for k, v in f1_checks.items() if not v],
    }

    # --- F2: Track 1A v2 raw per-view B|gold_A + independent T12/POWER/NULL + single-branch WSD label
    f2_path = repo_root / F2_HOST1A_REL
    f2_required_markers = (
        "t12_independent_eval",
        "power_68_eval",
        "null_68_eval",
        "b_given_gold_a_binary_by_view_4view",
        "FIXED_SINGLE_BRANCH_NOT_MULTI_BRANCH_SELECTION",
    )
    f2_checks: dict[str, bool] = {"file_exists": f2_path.is_file()}
    for mk in f2_required_markers:
        f2_checks[mk] = False
    f2_sha: str | None = None
    if f2_path.is_file():
        f2_sha = sha256_lf_bytes(f2_path)
        tree = _parse_python_ast(f2_path)
        if tree is not None:
            code_strs = _collect_code_strings(tree)
            for mk in f2_required_markers:
                f2_checks[mk] = mk in code_strs
    f2_closed = all(f2_checks.values())
    f2_result: dict[str, Any] = {
        "id": "F2",
        "path": F2_HOST1A_REL,
        "sha256_lf": f2_sha,
        "closed": f2_closed,
        "status": "CLOSED" if f2_closed else ("NOT_PRESENT" if not f2_path.is_file() else "INCOMPLETE"),
        "checks": f2_checks,
        "missing": [k for k, v in f2_checks.items() if not v],
    }

    # --- F3: Live-host 6-criterion parity cert + 1B-T-HOL frozen-host eval + independent control summary
    f3_parity_path = repo_root / F3_PARITY_REL
    f3_hol_path = repo_root / F3_HOL_HOST_REL
    f3_checks: dict[str, bool] = {
        "parity_file_exists": f3_parity_path.is_file(),
        "certify_live_host_batch_vs_serial_6criterion": False,
        "hol_host_file_exists": f3_hol_path.is_file(),
        "evaluate_1bt_hol_on_frozen_host_v2": False,
        "independent_control_event_summary": False,
    }
    f3_parity_sha: str | None = None
    f3_hol_sha: str | None = None
    if f3_parity_path.is_file():
        f3_parity_sha = sha256_lf_bytes(f3_parity_path)
        tree = _parse_python_ast(f3_parity_path)
        if tree is not None:
            f3_checks["certify_live_host_batch_vs_serial_6criterion"] = (
                "certify_live_host_batch_vs_serial_6criterion" in _top_level_functions(tree)
            )
    if f3_hol_path.is_file():
        f3_hol_sha = sha256_lf_bytes(f3_hol_path)
        tree = _parse_python_ast(f3_hol_path)
        if tree is not None:
            f3_checks["evaluate_1bt_hol_on_frozen_host_v2"] = (
                "evaluate_1bt_hol_on_frozen_host_v2" in _top_level_functions(tree)
            )
            f3_checks["independent_control_event_summary"] = (
                "independent_control_event_summary" in _collect_code_strings(tree)
            )
    f3_closed = all(f3_checks.values())
    f3_any_present = f3_parity_path.is_file() or f3_hol_path.is_file()
    f3_result: dict[str, Any] = {
        "id": "F3",
        "paths": [F3_PARITY_REL, F3_HOL_HOST_REL],
        "sha256_lf": {F3_PARITY_REL: f3_parity_sha, F3_HOL_HOST_REL: f3_hol_sha},
        "closed": f3_closed,
        "status": "CLOSED" if f3_closed else ("NOT_PRESENT" if not f3_any_present else "INCOMPLETE"),
        "checks": f3_checks,
        "missing": [k for k, v in f3_checks.items() if not v],
    }

    # --- F4: Read-only inspection of research/stage22_waveb_glue/ fail-closed pipeline defects
    f4_dir = repo_root / F4_GLUE_DIR_REL
    f4_pipe = repo_root / F4_PIPELINE_REL
    f4_defects: list[str] = []
    f4_pipe_sha: str | None = None
    if not f4_pipe.is_file():
        f4_status = "NOT_PRESENT"
        f4_closed = False
    else:
        f4_pipe_sha = sha256_lf_bytes(f4_pipe)
        pipe_tree = _parse_python_ast(f4_pipe)
        all_py_files = [
            p
            for p in sorted(f4_dir.rglob("*.py"))
            if "tests" not in p.relative_to(f4_dir).parts
        ]
        referenced_symbols: set[str] = set()
        for pyf in all_py_files:
            t = _parse_python_ast(pyf)
            if t is None:
                continue
            for node in ast.walk(t):
                if isinstance(node, ast.Name):
                    referenced_symbols.add(node.id)
                elif isinstance(node, ast.Attribute):
                    referenced_symbols.add(node.attr)
                elif isinstance(node, ast.alias):
                    referenced_symbols.add(node.asname or node.name)
        if pipe_tree is None:
            f4_defects.append("pipeline_ast_parse_failed")
        else:
            for node in ast.walk(pipe_tree):
                if isinstance(node, ast.Dict):
                    for k, v in zip(node.keys, node.values):
                        if isinstance(k, ast.Constant) and k.value == "passed":
                            if _dict_value_contains_str(v, "PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT"):
                                if "q0_sign_probe_counted_as_passed" not in f4_defects:
                                    f4_defects.append("q0_sign_probe_counted_as_passed")
                        if isinstance(k, ast.Constant) and k.value == "a_exact":
                            if _dict_value_references_name(v, "hits_by_snr"):
                                if "q4_a_exact_proxies_10db_full_root" not in f4_defects:
                                    f4_defects.append("q4_a_exact_proxies_10db_full_root")
                elif (
                    isinstance(node, ast.Call)
                    and isinstance(node.func, ast.Attribute)
                    and node.func.attr == "get"
                    and len(node.args) >= 2
                    and isinstance(node.args[0], ast.Constant)
                    and node.args[0].value == "execution_mode_locked"
                    and isinstance(node.args[1], ast.Constant)
                    and node.args[1].value == "BATCHED_CACHED"
                ):
                    if "q1_defaults_missing_mode_to_batched" not in f4_defects:
                        f4_defects.append("q1_defaults_missing_mode_to_batched")
            if "certify_live_host_batch_vs_serial_6criterion" not in referenced_symbols:
                f4_defects.append("missing_live_host_6criterion_parity_wire")
            if "evaluate_1bt_hol_on_frozen_host_v2" not in referenced_symbols:
                f4_defects.append("missing_hol_frozen_host_wire")
        f4_closed = len(f4_defects) == 0
        f4_status = "CLOSED" if f4_closed else "PENDING_F4_MERGE"
    f4_result: dict[str, Any] = {
        "id": "F4",
        "path": F4_PIPELINE_REL,
        "sha256_lf": f4_pipe_sha,
        "present": f4_pipe.is_file(),
        "closed": f4_closed,
        "status": f4_status,
        "open_defects": f4_defects,
    }

    # --- Lean 193 Cloud-CI Cert verification (FORMAL_THEOREM_MAP_V2.json)
    fm_path = repo_root / FORMAL_MAP_V2_REL
    lean_result: dict[str, Any] = {
        "id": "LEAN_193",
        "path": FORMAL_MAP_V2_REL,
        "present": fm_path.is_file(),
        "sha256_lf": None,
        "verified_public_declarations_count": ALLOWED_CLOUD_CI_THEOREMS_BASELINE,
        "cert_verified": False,
        "upgraded_193": False,
        "theorem_count_display": str(ALLOWED_CLOUD_CI_THEOREMS_BASELINE),
        "ci_gate_status": None,
        "unwrap_ci_run_id": None,
        "unwrap_ci_url": None,
        "unwrap_cert_sha256": None,
        "verified_public_by_kind": None,
        "closed": False,
        "status": "ABSENT_BASELINE_177",
    }
    if fm_path.is_file():
        try:
            fm_data, fm_sha = load_json_strict(fm_path)
            lean_result["sha256_lf"] = fm_sha
            if isinstance(fm_data, dict):
                acct = fm_data.get("accounting") if isinstance(fm_data.get("accounting"), dict) else {}
                receipt = (
                    fm_data.get("unwrap_ci_receipt")
                    if isinstance(fm_data.get("unwrap_ci_receipt"), dict)
                    else {}
                )
                count_val = acct.get("verified_public_declarations_count")
                receipt_cert_ok = receipt.get("cert_verified") is True
                files_list = fm_data.get("files") if isinstance(fm_data.get("files"), list) else []
                unwrap_file_entries = [
                    fe
                    for fe in files_list
                    if isinstance(fe, dict) and str(fe.get("file_path", "")).endswith("Stage22_CFO_Unwrap.lean")
                ]
                file_cert_ok = all(
                    isinstance(fe.get("ci_provenance"), dict)
                    and fe["ci_provenance"].get("cert_verified") is True
                    for fe in unwrap_file_entries
                )
                cert_ok = bool(receipt_cert_ok and file_cert_ok)
                lean_result["ci_gate_status"] = fm_data.get("ci_gate_status")
                lean_result["cert_verified"] = cert_ok
                lean_result["unwrap_ci_run_id"] = receipt.get("run_id")
                lean_result["unwrap_ci_url"] = receipt.get("url")
                lean_result["unwrap_cert_sha256"] = receipt.get("cert_sha256")
                lean_result["verified_public_by_kind"] = acct.get("verified_public_by_kind")
                if count_val == 193 and cert_ok:
                    lean_result["verified_public_declarations_count"] = 193
                    lean_result["upgraded_193"] = True
                    lean_result["theorem_count_display"] = LEAN_193_DISPLAY
                    lean_result["closed"] = True
                    lean_result["status"] = "CLOSED"
                else:
                    lean_result["status"] = "PENDING_OR_UNVERIFIED_177"
            else:
                lean_result["status"] = "INVALID_JSON_OBJECT"
        except Exception as exc:
            lean_result["status"] = "INVALID_JSON"
            lean_result["error"] = str(exc)

    # --- Q13: Machine Ticket v2 + zero-ticket poison-pill assertions
    gk_path = repo_root / Q13_GATEKEEPER_REL
    qt_path = repo_root / Q13_TEST_REL
    q13_checks: dict[str, bool] = {
        "gatekeeper_exists": gk_path.is_file(),
        "issue_downstream_launch_ticket": False,
        "verify_launch_ticket": False,
        "gatekeeper_zero_ticket_fields": False,
        "test_ticket_v2_exists": qt_path.is_file(),
        "test_asserts_zero_tickets_all_8_pills": False,
    }
    q13_gk_sha: str | None = None
    q13_test_sha: str | None = None
    if gk_path.is_file():
        q13_gk_sha = sha256_lf_bytes(gk_path)
        gk_tree = _parse_python_ast(gk_path)
        if gk_tree is not None:
            gk_funcs = _top_level_functions(gk_tree)
            gk_strs = _collect_code_strings(gk_tree)
            q13_checks["issue_downstream_launch_ticket"] = "issue_downstream_launch_ticket" in gk_funcs
            q13_checks["verify_launch_ticket"] = "verify_launch_ticket" in gk_funcs
            q13_checks["gatekeeper_zero_ticket_fields"] = (
                "total_launch_tickets_issued" in gk_strs and "launch_ticket_issued" in gk_strs
            )
    if qt_path.is_file():
        q13_test_sha = sha256_lf_bytes(qt_path)
        qt_tree = _parse_python_ast(qt_path)
        if qt_tree is not None:
            for node in ast.walk(qt_tree):
                if isinstance(node, ast.FunctionDef) and node.name.startswith("test_"):
                    fn_strs = _collect_code_strings(node)
                    has_zero = any(
                        isinstance(sub, ast.Constant) and type(sub.value) is int and sub.value == 0
                        for sub in ast.walk(node)
                    )
                    if (
                        "total_launch_tickets_issued" in fn_strs
                        and "launch_ticket_issued" in fn_strs
                        and has_zero
                    ):
                        q13_checks["test_asserts_zero_tickets_all_8_pills"] = True
                        break
    q13_closed = all(q13_checks.values())
    q13_any = gk_path.is_file() or qt_path.is_file()
    q13_result: dict[str, Any] = {
        "id": "Q13",
        "paths": [Q13_GATEKEEPER_REL, Q13_TEST_REL],
        "sha256_lf": {Q13_GATEKEEPER_REL: q13_gk_sha, Q13_TEST_REL: q13_test_sha},
        "closed": q13_closed,
        "status": "CLOSED" if q13_closed else ("NOT_PRESENT" if not q13_any else "INCOMPLETE"),
        "checks": q13_checks,
        "missing": [k for k, v in q13_checks.items() if not v],
    }

    return {
        "F1": f1_result,
        "F2": f2_result,
        "F3": f3_result,
        "F4": f4_result,
        "lean_193": lean_result,
        "q13_zero_ticket": q13_result,
        "all_closed": all(
            item["closed"] for item in (f1_result, f2_result, f3_result, f4_result, lean_result, q13_result)
        ),
    }


def audit_dot60_blocker_closures(repo_root: Path) -> dict[str, Any]:
    """Read-only AST audit of Dot2API #60 blocker closures (local preflight != scientific sign-off)."""
    pipe_path = repo_root / F4_PIPELINE_REL
    ce_path = repo_root / F4_CE_TEST_REL
    drv_path = repo_root / COLAB_DRIVER_REL
    panels_path = repo_root / PANELS_1BT_REL
    hol_path = repo_root / F3_HOL_HOST_REL
    stats_path = repo_root / F1_STATS_REL

    def _file_tokens(p: Path) -> tuple[set[str], set[str], set[str]]:
        if not p.is_file():
            return set(), set(), set()
        tree = _parse_python_ast(p)
        if tree is None:
            return set(), set(), set()
        names: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Name):
                names.add(node.id)
            elif isinstance(node, ast.Attribute):
                names.add(node.attr)
            elif isinstance(node, ast.alias):
                names.add(node.asname or node.name)
            elif isinstance(node, ast.arg):
                names.add(node.arg)
        return _top_level_functions(tree), _collect_code_strings(tree), names

    pipe_fn, pipe_str, pipe_nm = _file_tokens(pipe_path)
    ce_fn, _ce_str, _ce_nm = _file_tokens(ce_path)
    if ce_path.is_file():
        ce_tree = _parse_python_ast(ce_path)
        ce_methods = {
            n.name for n in ast.walk(ce_tree) if isinstance(n, ast.FunctionDef)
        } if ce_tree is not None else set()
    else:
        ce_methods = set()
    _drv_fn, drv_str, drv_nm = _file_tokens(drv_path)
    panels_fn, _panels_str, _panels_nm = _file_tokens(panels_path)
    _hol_fn, hol_str, hol_nm = _file_tokens(hol_path)
    _stats_fn, stats_str, stats_nm = _file_tokens(stats_path)

    expected_ce = (
        "test_dot60_ce01_q0_diagnostic_ticket_blocked_by_default_before_q1",
        "test_dot60_ce02_q4_q5_overlapping_splits_blocked_before_paid_eval",
        "test_dot60_ce03_ckpt_codec_and_runtime_tokenizer_mismatch_blocked_before_paid_eval",
        "test_dot60_ce04_missing_or_shrunk_control_ledger_blocks_formal_q5_gate",
        "test_dot60_ce05_hol_partial_or_invalid_or_holm_fail_blocks_q5_formal_pass",
        "test_dot60_ce06_q1_serial_mode_propagates_to_q5_hol_zero_cached_batched",
        "test_dot60_ce07_missing_directed_rounding_cert_blocks_q5",
    )

    items = {
        "item1_q0_gate": {
            "checks": {
                "pipe_verify_q0_gate": "_verify_q0_advancement_gate" in pipe_fn,
                "pipe_authorized_to_advance": "authorized_to_advance" in pipe_str,
                "pipe_production_eligible": "production_eligible" in pipe_str,
                "pipe_opt_in_flag": "allow_diagnostic_q0_no_ckpt" in pipe_nm,
                "driver_opt_in_flag": "allow_q0_sign_probe_only" in drv_nm,
                "driver_authorized_to_advance": "authorized_to_advance" in drv_str,
            }
        },
        "item2_q4_q5_binding_disjoint": {
            "checks": {
                "pipe_q4_calib_split": "STAGE22_1B_V2_Q4_CALIB_SPLIT" in pipe_nm,
                "pipe_q5_confirm_split": "STAGE22_1B_V2_Q5_CONFIRM_SPLIT" in pipe_nm,
                "pipe_disjoint_verifier": "verify_disjoint_physical_root_splits" in pipe_nm,
                "pipe_codec_splice_sha256": "codec_splice_sha256" in pipe_str,
                "pipe_q4_calib_root_ids": "q4_calibration_root_ids" in pipe_str,
                "pipe_disjoint_audit_field": "q4_q5_root_disjoint_audit" in pipe_str,
                "panels_disjoint_fn": "verify_disjoint_physical_root_splits" in panels_fn,
            }
        },
        "item3_hol_verdict_and_mode": {
            "checks": {
                "pipe_mode_mapper": "_map_q1_mode_to_hol_mode" in pipe_fn,
                "pipe_hol_ticket": "hol_preregistered_ticket" in pipe_str,
                "pipe_e1_hol_mechanism_passed": "e1_hol_mechanism_passed" in pipe_str,
                "pipe_serial_no_cache": "SERIAL_NO_CACHE" in pipe_str,
                "pipe_fixture_is_host_evidence": "is_host_evidence" in pipe_str,
                "hol_allowed_modes_const": "ALLOWED_HOL_EXECUTION_MODES_V2" in hol_nm,
                "hol_mode_honored_field": "q1_execution_mode_honored" in hol_str,
            }
        },
        "item4_raw_controls_and_decimal_cert": {
            "checks": {
                "pipe_formal_ctrl_eligible": "formal_control_gate_eligible" in pipe_str,
                "pipe_diag_incomplete_verdict": "DIAGNOSTIC_ONLY_INCOMPLETE_CONTROLS" in pipe_str,
                "pipe_decimal_cert_verifier": "_verify_q5_directed_rounding_cert" in pipe_fn,
                "pipe_zero_float_log_exp_check": "zero_float_log_exp_used" in pipe_str,
                "stats_cert_outward_method": "CERT_OUTWARD_METHOD" in stats_nm,
                "stats_outward_cert_field": "outward_rounding_certificate" in stats_str,
                "stats_valid_outer_ub_field": "valid_outer_upper_bound" in stats_str,
            }
        },
        "item5_stop_guarantee_and_counterexamples": {
            "checks": {
                "driver_allocation_attempted": "allocation_attempted" in drv_nm,
                "driver_allocation_in_flight": "ALLOCATION_IN_FLIGHT" in drv_str,
                "driver_in_stage_cu_budget": "IN_STAGE_CU_BUDGET_EXCEEDED" in drv_str,
                "driver_cleanup_failure_alert": "CLEANUP_FAILURE_ALERT" in drv_str,
                "ce_test_file_exists": ce_path.is_file(),
                **{f"ce_{name[11:15]}_present": (name in ce_methods) for name in expected_ce},
            }
        },
    }
    del ce_fn
    for entry in items.values():
        chks = entry["checks"]
        entry["closed"] = all(chks.values())
        entry["status"] = "CLOSED" if entry["closed"] else "OPEN"
        entry["missing"] = [k for k, v in chks.items() if not v]

    return {
        "self_check_note": DOT60_SELF_CHECK_NOTE,
        "disclaimer": (
            "Static local preflight verification only; packet self-check is NOT "
            "live GPU qualification or independent scientific sign-off."
        ),
        "items": items,
        "all_closed": all(v["closed"] for v in items.values()),
    }


def audit_dot61_blocker_closures(repo_root: Path) -> dict[str, Any]:
    """Read-only AST audit of Dot2API #61 blocker closures (local preflight != scientific sign-off)."""
    pipe_path = repo_root / F4_PIPELINE_REL
    ce_path = repo_root / F4_CE_TEST_REL
    drv_path = repo_root / COLAB_DRIVER_REL
    tmpl_path = repo_root / REMOTE_TEMPLATES_REL
    eval_path = repo_root / F3_HOL_HOST_REL

    def _file_tokens(p: Path) -> tuple[set[str], set[str], set[str]]:
        if not p.is_file():
            return set(), set(), set()
        tree = _parse_python_ast(p)
        if tree is None:
            return set(), set(), set()
        names: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Name):
                names.add(node.id)
            elif isinstance(node, ast.Attribute):
                names.add(node.attr)
            elif isinstance(node, ast.alias):
                names.add(node.asname or node.name)
            elif isinstance(node, ast.arg):
                names.add(node.arg)
        return _top_level_functions(tree), _collect_code_strings(tree), names

    pipe_fn, pipe_str, pipe_nm = _file_tokens(pipe_path)
    _drv_fn, drv_str, drv_nm = _file_tokens(drv_path)
    _tmpl_fn, tmpl_str, _tmpl_nm = _file_tokens(tmpl_path)
    eval_fn, eval_str, _eval_nm = _file_tokens(eval_path)
    if ce_path.is_file():
        ce_tree = _parse_python_ast(ce_path)
        ce_methods = (
            {n.name for n in ast.walk(ce_tree) if isinstance(n, ast.FunctionDef)}
            if ce_tree is not None
            else set()
        )
    else:
        ce_methods = set()

    del pipe_fn
    items = {
        "item1_q0_end_to_end_gate": {
            "checks": {
                "pipe_missing_q0_error": "Q1 live mode blocked: missing q0/q0_receipt.json" in pipe_str,
                "pipe_q0_opt_in_diag_only_key": "q0_opt_in_diagnostic_only" in pipe_str,
                "pipe_q0_receipt_verdict_key": "q0_receipt_verdict" in pipe_str,
                "driver_forwards_q0_opt_in": "--allow-diagnostic-q0-no-ckpt" in drv_str,
                "driver_pre_provision_q0_gate": "q0_has_archived_ckpt" in drv_str,
                "ce01_present": "test_dot61_ce01_live_q1_q0_end_to_end_4cases" in ce_methods,
            }
        },
        "item2_serial_no_cache_all_branches": {
            "checks": {
                "pipe_exec_mode_honored_all": "q1_execution_mode_honored_all_branches" in pipe_str,
                "pipe_primary_exec_mode_executed": "primary_execution_mode_executed" in pipe_str,
                "eval_serial_no_cache_helper": "_serial_no_cache_generate_s20_strict" in eval_fn,
                "eval_used_serial_no_cache_field": "used_serial_no_cache_path" in eval_str,
                "ce02_present": "test_dot61_ce02_integrated_serial_no_cache_primary_controls_and_hol" in ce_methods,
            }
        },
        "item3_runtime_bundle_tokenizer_binding": {
            "checks": {
                "pipe_verifies_runtime_bundle_tok": "verify_runtime_bundle_tokenizer_binding" in pipe_nm,
                "pipe_primary_tok_audit_key": "primary_runtime_tokenizer_binding_audit" in pipe_str,
                "pipe_hol_tok_audit_key": "hol_runtime_tokenizer_binding_audit" in pipe_str,
                "eval_verify_runtime_tok_fn": "verify_runtime_bundle_tokenizer_binding" in eval_fn,
                "ce03_present": "test_dot61_ce03_preflight_tok_ok_but_runtime_bundle_tok_changed_blocks_q5" in ce_methods,
            }
        },
        "item4_frozen_pub128_support_and_verdict_separation": {
            "checks": {
                "pipe_frozen_live_n_roots": "Q5_PREREGISTERED_LIVE_N_ROOTS" in pipe_nm,
                "pipe_frozen_live_ctrl_n": "Q5_PREREGISTERED_LIVE_CTRL_N" in pipe_nm,
                "pipe_formal_pub128_verified": "formal_pub128_support_verified" in pipe_str,
                "pipe_reduced_support_verdict": "DIAGNOSTIC_ONLY_REDUCED_SUPPORT" in pipe_str,
                "pipe_q12_iut_verdict_key": "q12_nonzero_margin_iut_verdict" in pipe_str,
                "pipe_pub_eval_verdict_key": "public_evaluator_gate_verdict" in pipe_str,
                "pipe_hol_zero_margin_verdict_key": "hol_zero_margin_mechanism_verdict" in pipe_str,
                "tmpl_locks_q5_flags": ("--q5-n-roots" in tmpl_str and "--q5-ctrl-n" in tmpl_str),
                "ce04_present": "test_dot61_ce04_reduced_q5_support_blocks_formal_e1_and_separates_verdicts" in ce_methods,
            }
        },
        "item5_deadline_independent_budget_stop": {
            "checks": {
                "driver_cu_safety_reserve": "cu_safety_reserve" in drv_nm,
                "driver_usage_poll_timeout": "usage_poll_timeout_s" in drv_nm,
                "driver_deadline_monitor": "deadline_independent_monitor" in drv_str,
                "driver_semantics_const": "BUDGET_CONTROL_SEMANTICS" in drv_nm,
            }
        },
    }
    for entry in items.values():
        chks = entry["checks"]
        entry["closed"] = all(chks.values())
        entry["status"] = "CLOSED" if entry["closed"] else "OPEN"
        entry["missing"] = [k for k, v in chks.items() if not v]

    return {
        "self_check_note": DOT60_SELF_CHECK_NOTE,
        "disclaimer": (
            "Static local preflight verification only; packet self-check is NOT "
            "live GPU qualification or independent scientific sign-off."
        ),
        "items": items,
        "all_closed": all(v["closed"] for v in items.values()),
    }


def audit_lean_ci_url(
    lean_ci_url: str | None,
    *,
    formal_sync_audit: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    upgraded_193 = bool(formal_sync_audit and formal_sync_audit.get("upgraded_193") is True)
    eff_count = 193 if upgraded_193 else ALLOWED_CLOUD_CI_THEOREMS_BASELINE
    count_disp = LEAN_193_DISPLAY if upgraded_193 else str(ALLOWED_CLOUD_CI_THEOREMS_BASELINE)
    cert_url = formal_sync_audit.get("unwrap_ci_url") if upgraded_193 else None

    if lean_ci_url is None or not lean_ci_url.strip():
        return {
            "provided": False,
            "valid": False,
            "status": "PENDING_CLOUD_CI_RUN",
            "url": None,
            "effective_verified_theorems": eff_count,
            "theorem_count_display": count_disp,
            "formal_map_cert_verified": upgraded_193,
            "formal_map_cert_url": cert_url,
        }
    cleaned = lean_ci_url.strip()
    if any(ch in cleaned for ch in ("?", "#", "@")) or not GITHUB_RUN_URL_RE.match(cleaned):
        return {
            "provided": True,
            "valid": False,
            "status": "INVALID_URL_FORMAT",
            "url": None,
            "reason": "must_match_https_github_actions_run_url_without_query_or_creds",
            "effective_verified_theorems": eff_count,
            "theorem_count_display": count_disp,
            "formal_map_cert_verified": upgraded_193,
            "formal_map_cert_url": cert_url,
        }
    return {
        "provided": True,
        "valid": True,
        "status": "URL_FORMAT_VALID_ATTACHED",
        "url": cleaned,
        "effective_verified_theorems": eff_count,
        "theorem_count_display": count_disp,
        "formal_map_cert_verified": upgraded_193,
        "formal_map_cert_url": cert_url,
        "post_verify_target_theorems": 193 if upgraded_193 else POST_UNWRAP_CI_TARGET_THEOREMS,
        "note": (
            "193 public declarations verified via frozen 177 baseline + 16 Unwrap Cloud-CI cert "
            "(190 theorem, 1 lemma, 2 demoted propositions; 6 hardware assumptions excluded)."
            if upgraded_193
            else "Theorem count advances from 177 only after Cloud-CI cert verification."
        ),
    }


def audit_unit_test_log(unit_test_log_path: Path | None) -> dict[str, Any]:
    if unit_test_log_path is None:
        return {
            "provided": False,
            "valid": False,
            "passed": False,
            "status": "MISSING",
            "log_basename": None,
        }
    if not unit_test_log_path.is_file():
        return {
            "provided": True,
            "valid": False,
            "passed": False,
            "status": "FILE_NOT_FOUND",
            "log_basename": unit_test_log_path.name,
        }
    raw = unit_test_log_path.read_bytes()
    sha = hashlib.sha256(raw.replace(b"\r\n", b"\n")).hexdigest()
    text = raw.replace(b"\r\n", b"\n").decode("utf-8", errors="replace")

    # Parse Python unittest output
    ran_matches = [int(m) for m in re.findall(r"Ran\s+(\d+)\s+tests?\s+in\s+[0-9.]+s", text)]
    fail_counts = [int(m) for m in re.findall(r"failures=(\d+)", text)]
    err_counts = [int(m) for m in re.findall(r"errors=(\d+)", text)]
    has_unittest_ok = bool(re.search(r"^OK(?:\s*\(.*\))?\s*$", text, flags=re.M))
    has_unittest_fail = bool(re.search(r"^FAILED\s*\(", text, flags=re.M))

    # Parse pytest summary fallback
    pt_passed = sum(int(m) for m in re.findall(r"\b(\d+)\s+passed\b", text))
    pt_failed = sum(int(m) for m in re.findall(r"\b(\d+)\s+failed\b", text))
    pt_errors = sum(int(m) for m in re.findall(r"\b(\d+)\s+errors?\b", text))

    if ran_matches:
        executed = sum(ran_matches)
        failures = sum(fail_counts)
        errors = sum(err_counts)
        passed = executed > 0 and failures == 0 and errors == 0 and has_unittest_ok and not has_unittest_fail
        runner = "unittest"
    elif pt_passed > 0 or pt_failed > 0 or pt_errors > 0:
        executed = pt_passed + pt_failed + pt_errors
        failures = pt_failed
        errors = pt_errors
        passed = pt_passed > 0 and pt_failed == 0 and pt_errors == 0
        runner = "pytest"
    else:
        executed = 0
        failures = 0
        errors = 0
        passed = False
        runner = "unrecognized"

    return {
        "provided": True,
        "valid": runner != "unrecognized",
        "passed": passed,
        "status": "PASS" if passed else "FAIL",
        "runner": runner,
        "log_basename": unit_test_log_path.name,
        "sha256_lf": sha,
        "executed_tests": executed,
        "failures": failures,
        "errors": errors,
    }


# ---------------------------------------------------------------------------
# Dot2API #58 Modifications Mapper (1..8)
# ---------------------------------------------------------------------------


def build_dot58_mapping(
    repo_root: Path,
    *,
    glrt_audit: Mapping[str, Any],
    lean_ci_audit: Mapping[str, Any],
    poison_audit: Mapping[str, Any],
    q_modules: Sequence[Mapping[str, Any]],
    dot59_closures: Mapping[str, Any] | None = None,
) -> list[dict[str, Any]]:
    q_by_slot = {row["slot"]: row for row in q_modules}
    q13_verified = bool(
        dot59_closures and dot59_closures.get("q13_zero_ticket", {}).get("closed") is True
    )
    lean_193_verified = bool(
        dot59_closures and dot59_closures.get("lean_193", {}).get("upgraded_193") is True
    )
    mapped: list[dict[str, Any]] = []
    for spec in _dot58_modification_specs():
        evidence_items: list[dict[str, Any]] = []
        any_missing = False
        for ref in spec["code_refs"]:
            rel = ref["path"]
            full = repo_root / rel
            if not full.is_file():
                any_missing = True
                evidence_items.append(
                    {
                        "path": rel,
                        "exists": False,
                        "verified_symbols": [],
                        "missing_symbols": list(ref["symbols"]),
                    }
                )
                continue
            if ref.get("is_lean"):
                lean_info = inspect_lean_file_static(full)
                avail = set(lean_info["public_theorems"])
            elif rel.endswith(".py"):
                avail = inspect_python_symbols(full)
            else:
                avail = set()
            req_syms = list(ref["symbols"])
            verified = [s for s in req_syms if s in avail]
            missing = [s for s in req_syms if s not in avail]
            if missing:
                any_missing = True
            evidence_items.append(
                {
                    "path": rel,
                    "exists": True,
                    "sha256_lf": sha256_lf_bytes(full),
                    "verified_symbols": verified,
                    "missing_symbols": missing,
                }
            )

        test_proofs: list[dict[str, Any]] = []
        for tdir in spec["test_dirs"]:
            t_info = count_test_methods(repo_root / tdir)
            test_proofs.append(
                {
                    "package": tdir,
                    "test_files": t_info["test_files"],
                    "test_method_count": t_info["test_method_count"],
                }
            )

        pending_evidence: list[str] = []
        open_gaps: list[str] = []
        if spec["id"] == 2:
            open_gaps.append(
                "3-seed A-D0R B|gold_A per-seed x per-intervention live receipts pending Wave-B Q3."
            )
        if spec["id"] == 3:
            if not poison_audit.get("downstream_ticket_assertion_present", False) and not q13_verified:
                open_gaps.append(
                    "poison_pill_suite.py asserts status codes; explicit downstream launch-ticket "
                    "non-issuance assertions pending Q13 merge."
                )
            if q_by_slot.get("Q13", {}).get("status") == "NOT_MERGED_IN_HEAD":
                open_gaps.append("Q13 ticket v2 package not yet merged into current HEAD.")
        if spec["id"] == 4:
            if not glrt_audit.get("certified", False):
                pending_evidence.append(
                    f"GLRT calibration table ({GLRT_CALIB_FILENAME}, Q11): {glrt_audit.get('status')}"
                )
        if spec["id"] == 6:
            if not lean_ci_audit.get("valid", False) and not lean_193_verified:
                pending_evidence.append(
                    f"Stage22_CFO_Unwrap.lean Cloud-CI URL: {lean_ci_audit.get('status')}"
                )
            open_gaps.append(
                "PB-v2 committed artifact is synthetic audit (REAL_RF_VERIFIED=false); "
                "LV5-ANG-v1 coax capture remains optional."
            )
        if spec["id"] == 7:
            open_gaps.append(
                "S5 Qwen2.5-3B and Track 1D live GPU runs execute in Wave-B Q7 (CPU mock/unit ready)."
            )
        if spec["id"] == 8:
            if not lean_ci_audit.get("valid", False) and not lean_193_verified:
                pending_evidence.append("E1-5 Cloud Lean CI URL pending.")
            pending_evidence.append("E1-3/E1-4 runtime receipts pending post-Wave-B Q0-Q5.")
            open_gaps.append("E1-6 independent sign-off & one-shot scorer dry-run remain HOLD_E1.")

        if any_missing:
            status = "MISSING_REQUIRED"
        elif pending_evidence:
            status = "CODE_VERIFIED_PENDING_EVIDENCE"
        else:
            status = "CODE_VERIFIED"

        mapped.append(
            {
                "id": spec["id"],
                "title": spec["title"],
                "dot58_source_ref": spec["dot58_source_ref"],
                "dot58_verdict": spec["dot58_verdict"],
                "status": status,
                "summary": spec["summary"],
                "evidence_items": evidence_items,
                "test_proofs": test_proofs,
                "pending_evidence": pending_evidence,
                "open_subclause_gaps": open_gaps,
            }
        )
    return mapped


# ---------------------------------------------------------------------------
# Packet Assembly & Markdown Renderer
# ---------------------------------------------------------------------------


def build_dot59_packet(
    repo_root: Path,
    *,
    lean_ci_url: str | None = None,
    unit_test_log_path: Path | None = None,
    glrt_calib_path: Path | None = None,
    dot58_ref_path: Path | None = None,
    run_live_checks: bool = True,
    require_all_q_slots: bool = False,
    require_dot59_closures: bool = False,
) -> dict[str, Any]:
    """Assemble the complete Dot2API #59/#60 pre-flight checklist JSON dictionary."""
    repo_root = repo_root.resolve()
    git_head = _get_git_head_short(repo_root)

    dot58_sha256: str | None = None
    if dot58_ref_path is not None and dot58_ref_path.is_file():
        dot58_sha256 = sha256_lf_bytes(dot58_ref_path)

    wave_modules, q_modules = inspect_pool_modules(repo_root, glrt_calib_path=glrt_calib_path)
    baseline_audit = audit_baseline_v31(repo_root)
    c63_audit = audit_c63_negative_control(repo_root)
    split_audit = audit_split_registry_v2(repo_root, run_live_checks=run_live_checks)
    poison_audit = audit_poison_pill_suite(repo_root, run_live_checks=run_live_checks)
    glrt_audit = audit_glrt_calibration_table(repo_root, glrt_calib_path=glrt_calib_path)
    dot59_closures = audit_dot59_blocker_closures(repo_root)
    dot60_closures = audit_dot60_blocker_closures(repo_root)
    dot61_closures = audit_dot61_blocker_closures(repo_root)
    lean_ci_audit = audit_lean_ci_url(
        lean_ci_url,
        formal_sync_audit=dot59_closures["lean_193"],
    )
    unit_test_audit = audit_unit_test_log(unit_test_log_path)

    modifications = build_dot58_mapping(
        repo_root,
        glrt_audit=glrt_audit,
        lean_ci_audit=lean_ci_audit,
        poison_audit=poison_audit,
        q_modules=q_modules,
        dot59_closures=dot59_closures,
    )

    # Collect fail-closed blockers
    blockers: list[dict[str, str]] = []

    for mod in wave_modules:
        if mod["required"] and mod["status"] != "PRESENT_VERIFIED":
            blockers.append(
                {
                    "id": f"MOD_{mod['slot']}_{mod['status']}",
                    "severity": "BLOCKER",
                    "owner_slot": mod["slot"],
                    "message": f"{mod['slot']} ({mod['label']}) status={mod['status']}",
                    "remediation": f"Merge or repair {mod['slot']} and verify SHA256SUMS integrity.",
                }
            )

    for mod in q_modules:
        is_req = bool(mod["required_default"] or require_all_q_slots)
        if mod["slot"] == "Q11":
            continue  # handled by glrt_audit below for richer status
        if is_req and mod["status"] != "PRESENT_VERIFIED":
            blockers.append(
                {
                    "id": f"MOD_{mod['slot']}_{mod['status']}",
                    "severity": "BLOCKER",
                    "owner_slot": mod["slot"],
                    "message": f"{mod['slot']} ({mod['label']}) status={mod['status']}",
                    "remediation": f"Merge {mod['slot']} into HEAD with verified SHA256SUMS.",
                }
            )

    if not baseline_audit.get("valid", False):
        blockers.append(
            {
                "id": "ARTIFACT_BASELINE_V31_INVALID",
                "severity": "BLOCKER",
                "owner_slot": "W09",
                "message": f"{BASELINE_V31_REL} missing or invalid.",
                "remediation": "Run verifier v3.1 to regenerate baseline_audit_v31.json.",
            }
        )

    if not c63_audit.get("valid", False):
        blockers.append(
            {
                "id": "ARTIFACT_C63_SUMMARY_INVALID",
                "severity": "BLOCKER",
                "owner_slot": "W10",
                "message": f"{C63_SUMMARY_REL} missing or failed integrity assertions.",
                "remediation": "Restore sanitized c63 negative-control archive summary.",
            }
        )

    blind64_status = str(split_audit.get("blind64_status", "UNKNOWN"))
    if blind64_status != BLIND64_REQUIRED_STATUS:
        blockers.append(
            {
                "id": "CRITICAL_BLIND64_SEAL",
                "severity": "CRITICAL_BLOCKER",
                "owner_slot": "W10/E1",
                "message": f"stage22_blind64 status is {blind64_status!r} (expected {BLIND64_REQUIRED_STATUS!r}).",
                "remediation": "HALT immediately; do not proceed until blind64 seal integrity is restored.",
            }
        )
    if not split_audit.get("valid", False):
        blockers.append(
            {
                "id": "ARTIFACT_SPLIT_REGISTRY_V2_INVALID",
                "severity": "BLOCKER",
                "owner_slot": "W10",
                "message": f"{SPLIT_REGISTRY_V2_REL} missing or failed verification.",
                "remediation": "Run verify_splits_v2.py and resolve all split/overlap failures.",
            }
        )

    if not poison_audit.get("valid", False):
        blockers.append(
            {
                "id": "ARTIFACT_POISON_PILL_SUITE_FAIL",
                "severity": "BLOCKER",
                "owner_slot": "W10",
                "message": (
                    f"{POISON_PILL_REL} failed "
                    f"({poison_audit.get('n_passed')}/{poison_audit.get('n_total')})."
                ),
                "remediation": "Fix failing poison-pill gate(s) until 8/8 PASS.",
            }
        )

    if not glrt_audit.get("present", False):
        blockers.append(
            {
                "id": "MISSING_GLRT_CALIBRATION_TABLE",
                "severity": "BLOCKER",
                "owner_slot": "Q11",
                "message": f"{GLRT_CALIB_FILENAME} not found in repository.",
                "remediation": "Merge Q11 glrt_calibration_table.json (or pass --glrt-calib-json).",
            }
        )
    elif not glrt_audit.get("valid", False) or not glrt_audit.get("certified", False):
        blockers.append(
            {
                "id": "GLRT_CALIBRATION_UNCERTIFIED",
                "severity": "BLOCKER",
                "owner_slot": "Q11",
                "message": f"{GLRT_CALIB_FILENAME} status={glrt_audit.get('status')}.",
                "remediation": "Provide a finite, certified glrt_calibration_table.json covering all noise/overlap regimes.",
            }
        )

    if not lean_ci_audit.get("valid", False):
        blockers.append(
            {
                "id": "MISSING_OR_INVALID_LEAN_CI_URL",
                "severity": "BLOCKER",
                "owner_slot": "W04_CLOUD_CI",
                "message": f"Cloud Lean CI URL status={lean_ci_audit.get('status')}.",
                "remediation": "Run Stage22_CFO_Unwrap Cloud-CI workflow and pass --lean-ci-url https://github.com/<org>/<repo>/actions/runs/<id>.",
            }
        )

    if not unit_test_audit.get("passed", False):
        blockers.append(
            {
                "id": "MISSING_OR_FAILING_UNIT_TEST_LOG",
                "severity": "BLOCKER",
                "owner_slot": "CI/Q22",
                "message": (
                    f"Unit test log status={unit_test_audit.get('status')} "
                    f"(provided={unit_test_audit.get('provided')})."
                ),
                "remediation": "Execute merged single-thread CPU unit tests and pass --unit-test-log <log>.",
            }
        )

    for m in modifications:
        if m["status"] == "MISSING_REQUIRED":
            blockers.append(
                {
                    "id": f"DOT58_MOD_{m['id']}_MISSING_REFS",
                    "severity": "BLOCKER",
                    "owner_slot": f"DOT58_#{m['id']}",
                    "message": f"Dot #58 modification #{m['id']} has missing files or AST symbols.",
                    "remediation": "Restore missing file(s)/symbol(s) mapped in dot58_modifications.",
                }
            )

    f4_info = dot59_closures["F4"]
    if f4_info["present"] and not f4_info["closed"]:
        blockers.append(
            {
                "id": "DOT59_F4_WAVEB_GLUE_PENDING",
                "severity": "BLOCKER",
                "owner_slot": "F4",
                "message": (
                    f"{F4_PIPELINE_REL} has open Dot #59 defects: "
                    + ", ".join(f4_info["open_defects"])
                ),
                "remediation": (
                    "Merge F4 fail-closed waveb_q0_q5_pipeline.py fixes (Q0 sign-probe gate, "
                    "Q1 strict mode lock, F3 live parity & HOL host wiring, true Q4 A-field metrics)."
                ),
            }
        )
    if require_dot59_closures:
        for key in ("F1", "F2", "F3", "F4", "lean_193", "q13_zero_ticket"):
            item = dot59_closures[key]
            if not item["closed"] and not (key == "F4" and f4_info["present"]):
                blockers.append(
                    {
                        "id": f"DOT59_{item['id']}_NOT_CLOSED",
                        "severity": "BLOCKER",
                        "owner_slot": item["id"],
                        "message": f"Dot #59 closure check {item['id']} status={item['status']}.",
                        "remediation": f"Complete and merge {item['id']} blocker resolution.",
                    }
                )

    verdict = VERDICT_GO_WAVE_B_GPU if len(blockers) == 0 else VERDICT_HOLD_WAVE_B_GPU
    e1_1_ready = bool(
        poison_audit.get("downstream_ticket_assertion_present", False)
        or dot59_closures["q13_zero_ticket"]["closed"]
    )
    e1_5_ready = bool(
        lean_ci_audit.get("valid") or dot59_closures["lean_193"]["upgraded_193"]
    )

    checklist: dict[str, Any] = {
        "spec_id": SPEC_ID,
        "packet_target": "Dot2API #60 (GPT-6.3 Astra Persistent)",
        "packet_lineage": "Dot2API #59 -> Dot2API #60",
        "dot58_anchor_verdict": DOT58_VERDICT_ANCHOR,
        "dot59_anchor_verdict": DOT59_ANCHOR_VERDICT,
        "execution_choice": EXECUTION_CHOICE_A,
        "dot58_reply_sha256_lf": dot58_sha256,
        "git_head_short": git_head,
        "require_all_q_slots": bool(require_all_q_slots),
        "require_dot59_closures": bool(require_dot59_closures),
        "verdict": verdict,
        "wave_b_unlock_only": True,
        "blind64_status": blind64_status,
        "e1_status": E1_STATUS_LOCK,
        "blind_status": BLIND_STATUS_LOCK,
        "blocker_count": len(blockers),
        "blockers": blockers,
        "wave_modules_present_verified": sum(
            1 for m in wave_modules if m["status"] == "PRESENT_VERIFIED"
        ),
        "wave_modules_total": len(wave_modules),
        "q_modules_present_verified": sum(
            1 for m in q_modules if m["status"] in ("PRESENT_VERIFIED", "PRESENT")
        ),
        "q_modules_total": len(q_modules),
        "wave_modules": wave_modules,
        "q_modules": q_modules,
        "dot59_blocker_closures": dot59_closures,
        "dot60_blocker_closures": dot60_closures,
        "dot61_blocker_closures": dot61_closures,
        "self_check_note": DOT60_SELF_CHECK_NOTE,
        "artifacts": {
            "baseline_audit_v31": baseline_audit,
            "c63_negative_control": c63_audit,
            "split_registry_v2": split_audit,
            "poison_pill_suite": poison_audit,
            "glrt_calibration_table": glrt_audit,
            "lean_ci_url": lean_ci_audit,
            "unit_test_log": unit_test_audit,
        },
        "dot58_modifications": modifications,
        "checkpoint_e1_six_pack_status": [
            {
                "pack_id": "E1-1",
                "title": "Machine tickets, exact thresholds & 8 poison pills",
                "pre_wave_b_state": "READY_PREFLIGHT" if e1_1_ready else "PARTIAL_Q13_PENDING",
            },
            {
                "pack_id": "E1-2",
                "title": "Role & data ledger (SPLIT_REGISTRY_V2, confirm32=SPENT, ENG-8 reg-only)",
                "pre_wave_b_state": "READY_PREFLIGHT" if split_audit.get("valid") else "HOLD",
            },
            {
                "pack_id": "E1-3",
                "title": "A-S1/D0R/S2 live runtime tickets, multi-seed strict & parity receipts",
                "pre_wave_b_state": "PENDING_WAVE_B_Q0_Q5",
            },
            {
                "pack_id": "E1-4",
                "title": "1B-T pub128 public pack (GLRT, raw G0, HOL A-D, ctrl 0/128, Holm K=2)",
                "pre_wave_b_state": "PENDING_WAVE_B_Q5",
            },
            {
                "pack_id": "E1-5",
                "title": "Reproducible stats, verifier v3.1, PB-v2 replay & green Lean CI URL",
                "pre_wave_b_state": (
                    "READY_FOR_WAVE_B" if e1_5_ready else "PENDING_LEAN_CI_URL"
                ),
            },
            {
                "pack_id": "E1-6",
                "title": "Independent sign-off & one-shot scorer dry-run (blind64 sealed)",
                "pre_wave_b_state": "HOLD_E1_BLIND64_SEALED_UNTOUCHED",
            },
        ],
        "hygiene": {
            "pure_lf": True,
            "utf8_no_bom": True,
            "finite_json_verified": True,
            "local_lean_executed": False,
            "gpu_or_network_touched": False,
            "blind64_accessed": False,
        },
    }
    assert_finite_json(checklist, "dot59_checklist")
    return checklist


def render_dot59_markdown(checklist: Mapping[str, Any]) -> str:
    """Render the zero-fluff evidence-backed Dot2API #59 Markdown sign-off dossier."""
    lines: list[str] = []
    verdict = checklist["verdict"]
    blind64 = checklist["blind64_status"]
    e1 = checklist["e1_status"]
    blind = checklist["blind_status"]
    arts = checklist["artifacts"]

    lines.append("# Dot2API #60 Wave-B GPU Pre-Flight Sign-Off Packet")
    lines.append("")
    lines.append(
        f"**Packet Verdict: `{verdict}`** | "
        f"`blind64 = {blind64}` | `{e1}` | `{blind}`"
    )
    lines.append("")
    lines.append(f"- **Spec ID:** `{checklist['spec_id']}`")
    lines.append(f"- **Target Reviewer:** `{checklist['packet_target']}`")
    lines.append(f"- **Dot #58 Anchor Verdict:** `{checklist['dot58_anchor_verdict']}`")
    lines.append(f"- **Dot #59 Anchor Verdict:** `{checklist.get('dot59_anchor_verdict', DOT59_ANCHOR_VERDICT)}`")
    lines.append(f"- **Execution Choice:** **Choice A** (`Q0-Q5` only; stop L4 immediately after `Q5` and deliver E1 six-pack; **NO `Q6`/`Q7` piggybacking**)")
    lines.append(f"- **Repository HEAD:** `{checklist['git_head_short']}`")
    if checklist.get("dot58_reply_sha256_lf"):
        lines.append(f"- **Dot #58 Reply SHA-256 (LF):** `{checklist['dot58_reply_sha256_lf']}`")
    lines.append(
        f"- **Pool Coverage:** `W01..W10 = {checklist['wave_modules_present_verified']}/"
        f"{checklist['wave_modules_total']}` | `Q11..Q22 = "
        f"{checklist['q_modules_present_verified']}/{checklist['q_modules_total']}` "
        f"(`require_all_q_slots = {checklist['require_all_q_slots']}`)"
    )
    lines.append(
        "- **Scope Guard (Choice A):** Even upon `GO_WAVE_B_GPU`, approval unlocks Wave-B public L4 "
        "execution (`Q0–Q5`) ONLY. Stop L4 immediately after `Q5`; no `Q6`/`Q7` piggybacking. "
        "`blind64` stays strictly `SEALED_UNTOUCHED`; `1C` stays post-`1B-T`; `E1` requires a separate "
        "post-`Q0–Q5` sign-off (`HOLD_E1`, `HOLD_BLIND`)."
    )
    lines.append("")

    # 1. Blockers
    lines.append("## 1. Pre-Flight Blockers")
    lines.append("")
    blockers = checklist["blockers"]
    if not blockers:
        lines.append("None. All mandatory Wave-B pre-flight software and audit gates PASS.")
    else:
        lines.append("| Blocker ID | Severity | Owner | Issue | Remediation |")
        lines.append("| :--- | :--- | :--- | :--- | :--- |")
        for b in blockers:
            lines.append(
                f"| `{b['id']}` | `{b['severity']}` | `{b['owner_slot']}` | "
                f"{b['message']} | {b['remediation']} |"
            )
    lines.append("")

    # 1b. Dot #59 Blocker Resolution Audit (F1/F2/F3/F4 + Lean 193 + Q13)
    closures = checklist.get("dot59_blocker_closures")
    if isinstance(closures, Mapping):
        lines.append("## 1b. Dot #59 Blocker Resolution Audit (`F1/F2/F3/F4` + `Lean 193` + `Q13`)")
        lines.append("")
        lines.append("| Item | Status | Target File(s) | Detail |")
        lines.append("| :--- | :--- | :--- | :--- |")
        for key in ("F1", "F2", "F3", "F4", "lean_193", "q13_zero_ticket"):
            item = closures.get(key, {})
            if not isinstance(item, Mapping):
                continue
            paths_str = (
                ", ".join(f"`{p}`" for p in item["paths"])
                if item.get("paths")
                else f"`{item.get('path', '—')}`"
            )
            if key == "F4":
                detail = (
                    "no open defects"
                    if item.get("closed")
                    else (
                        "open: " + ", ".join(f"`{d}`" for d in item.get("open_defects", []))
                        if item.get("open_defects")
                        else "absent"
                    )
                )
            elif key == "lean_193":
                detail = (
                    f"theorems=`{item.get('theorem_count_display')}`, "
                    f"cert_verified=`{item.get('cert_verified')}`, "
                    f"run_id=`{item.get('unwrap_ci_run_id')}`"
                )
            else:
                miss = item.get("missing", [])
                detail = "all checks passed" if not miss else "missing: " + ", ".join(f"`{m}`" for m in miss)
            lines.append(
                f"| `{item.get('id', key)}` | `{item.get('status')}` | {paths_str} | {detail} |"
            )
        lines.append("")

    # 1c. Dot #60 Blocker Closure Preflight Audit (NOT scientific sign-off)
    d60 = checklist.get("dot60_blocker_closures")
    if isinstance(d60, Mapping):
        lines.append("## 1c. Dot #60 Blocker Closure Preflight (`LOCAL_PREFLIGHT_ONLY_NOT_SCIENTIFIC_SIGNOFF`)")
        lines.append("")
        lines.append(
            f"> **Honest Disclaimer:** `{d60.get('self_check_note', DOT60_SELF_CHECK_NOTE)}` — "
            f"{d60.get('disclaimer', 'Local static preflight != scientific sign-off.')}"
        )
        lines.append("")
        lines.append("| Dot #60 Item | Status | Missing Checks |")
        lines.append("| :--- | :--- | :--- |")
        for ikey, ival in (d60.get("items") or {}).items():
            if not isinstance(ival, Mapping):
                continue
            miss = ival.get("missing") or []
            miss_txt = "none" if not miss else ", ".join(f"`{m}`" for m in miss)
            lines.append(f"| `{ikey}` | `{ival.get('status')}` | {miss_txt} |")
        lines.append("")

    # 1d. Dot #61 Blocker Closure Preflight Audit (NOT scientific sign-off)
    d61 = checklist.get("dot61_blocker_closures")
    if isinstance(d61, Mapping):
        lines.append("## 1d. Dot #61 Blocker Closure Preflight (`LOCAL_PREFLIGHT_ONLY_NOT_SCIENTIFIC_SIGNOFF`)")
        lines.append("")
        lines.append(
            f"> **Honest Disclaimer:** `{d61.get('self_check_note', DOT60_SELF_CHECK_NOTE)}` — "
            f"{d61.get('disclaimer', 'Local static preflight != scientific sign-off.')}"
        )
        lines.append("")
        lines.append("| Dot #61 Item | Status | Missing Checks |")
        lines.append("| :--- | :--- | :--- |")
        for ikey, ival in (d61.get("items") or {}).items():
            if not isinstance(ival, Mapping):
                continue
            miss = ival.get("missing") or []
            miss_txt = "none" if not miss else ", ".join(f"`{m}`" for m in miss)
            lines.append(f"| `{ikey}` | `{ival.get('status')}` | {miss_txt} |")
        lines.append("")

    # 2. Dot #58 Modification Matrix (1..8)
    lines.append("## 2. Dot2API #58 Required Modifications Mapping (`1..8`)")
    lines.append("")
    lines.append(
        "Note: `dot_stage22_r2_amend58_reply.md` records `7` numbered `APPROVE_WITH_MOD` "
        "rulings (`#1–#7` under `七项签审`) plus the binding `6`-packet `E1` sign-off section "
        "(`E1-1..E1-6`) and top-level `HOLD` verdict, mapped below as `#8`."
    )
    lines.append("")
    lines.append("| # | Modification | Dot #58 Verdict | Repo Status | Verified Code Refs | Tests (Methods) |")
    lines.append("| :-: | :--- | :--- | :--- | :--- | ---: |")
    for m in checklist["dot58_modifications"]:
        refs_str = "; ".join(
            f"`{it['path']}` ({len(it['verified_symbols'])}/{len(it['verified_symbols'])+len(it['missing_symbols'])} syms)"
            if it["exists"]
            else f"`{it['path']}` (MISSING)"
            for it in m["evidence_items"]
        )
        t_total = sum(tp["test_method_count"] for tp in m["test_proofs"])
        lines.append(
            f"| **{m['id']}** | {m['title']} | `{m['dot58_verdict']}` | `{m['status']}` | "
            f"{refs_str} | {t_total} |"
        )
    lines.append("")

    for m in checklist["dot58_modifications"]:
        lines.append(f"### Mod #{m['id']}: {m['title']}")
        lines.append(f"- **Source:** `{m['dot58_source_ref']}` | **Status:** `{m['status']}`")
        lines.append(f"- **Contract:** {m['summary']}")
        for it in m["evidence_items"]:
            sym_txt = ", ".join(f"`{s}`" for s in it["verified_symbols"]) if it["verified_symbols"] else "artifact/spec"
            miss_txt = (
                f" | **MISSING:** {', '.join(f'`{s}`' for s in it['missing_symbols'])}"
                if it["missing_symbols"]
                else ""
            )
            state_tag = "OK" if (it["exists"] and not it["missing_symbols"]) else "MISSING"
            lines.append(f"  - [{state_tag}] `{it['path']}` — {sym_txt}{miss_txt}")
        for p_ev in m["pending_evidence"]:
            lines.append(f"  - **PENDING_EVIDENCE:** {p_ev}")
        for gap in m["open_subclause_gaps"]:
            lines.append(f"  - **OPEN_GAP:** {gap}")
        lines.append("")

    # 3. Rolling Pool Inventory
    lines.append("## 3. Rolling Pool Module Inventory (`W01..W10` & `Q11..Q22`)")
    lines.append("")
    lines.append("| Slot | Label | Status | Tests | Primary Path(s) |")
    lines.append("| :--- | :--- | :--- | ---: | :--- |")
    for row in list(checklist["wave_modules"]) + list(checklist["q_modules"]):
        p_txt = ", ".join(f"`{p['path']}`" for p in row["paths"]) if row["paths"] else "—"
        lines.append(
            f"| `{row['slot']}` | {row['label']} | `{row['status']}` | "
            f"{row['test_method_count']} | {p_txt} |"
        )
    lines.append("")

    # 4. Key Artifact Audit
    lines.append("## 4. Key Artifact & External Receipt Audit")
    lines.append("")
    b31 = arts["baseline_audit_v31"]
    c63 = arts["c63_negative_control"]
    sp2 = arts["split_registry_v2"]
    pp = arts["poison_pill_suite"]
    glrt = arts["glrt_calibration_table"]
    lci = arts["lean_ci_url"]
    utl = arts["unit_test_log"]

    lines.append("| Artifact / Input | Status | Key Verified Facts |")
    lines.append("| :--- | :--- | :--- |")
    lines.append(
        f"| `{BASELINE_V31_REL}` | `{'VALID' if b31.get('valid') else 'INVALID'}` | "
        f"verdict=`{b31.get('verdict')}`, pending=`{b31.get('pending_count')}`, "
        f"CAMERA_READY_PASS_revoked=`{b31.get('camera_ready_pass_revoked')}`, "
        f"blockers=`{b31.get('blocker_count')}` |"
    )
    lines.append(
        f"| `{C63_SUMMARY_REL}` | `{'VALID' if c63.get('valid') else 'INVALID'}` | "
        f"disposition=`{c63.get('codec_disposition')}`, "
        f"A-S1=`{c63.get('c63_a_s1_raw_status')}->{c63.get('c63_a_s1_hardened_status')}` "
        f"(`{c63.get('c63_a_s1_strict_pair')}`), "
        f"A-D0R=`{c63.get('c63_a_d0r_hardened_status')}` "
        f"(B2_comp=`{c63.get('c63_a_d0r_b2_comp')}`, B|gold_A=`{c63.get('c63_a_d0r_b_given_gold_a')}`) |"
    )
    ov = sp2.get("overlap_report") or {}
    lines.append(
        f"| `{SPLIT_REGISTRY_V2_REL}` | `{'VALID' if sp2.get('valid') else 'INVALID'}` | "
        f"legacy=`{sp2.get('legacy_split_count')}`, new=`{sp2.get('new_split_count')}`, "
        f"blind64=`{sp2.get('blind64_status')}`, confirm32=`{sp2.get('confirm32_status')}`, "
        f"blind128_v2_minted=`{sp2.get('blind128_v2_minted')}`, "
        f"overlaps=`{ov.get('overlap_count', 'not_run')}` |"
    )
    lines.append(
        f"| `{POISON_PILL_REL}` | `{'PASS' if pp.get('valid') else 'FAIL'}` | "
        f"passed=`{pp.get('n_passed')}/{pp.get('n_total')}`, "
        f"downstream_ticket_assertion=`{pp.get('downstream_ticket_assertion_present')}` |"
    )
    lines.append(
        f"| `{GLRT_CALIB_FILENAME}` (`Q11`) | `{glrt.get('status')}` | "
        f"path=`{glrt.get('path')}`, certified=`{glrt.get('certified')}` |"
    )
    lean_disp = lci.get("theorem_count_display", lci.get("effective_verified_theorems"))
    lines.append(
        f"| `--lean-ci-url` (`W04`) | `{lci.get('status')}` | "
        f"url=`{lci.get('url')}`, verified_theorems=`{lean_disp}` |"
    )
    lines.append(
        f"| `--unit-test-log` | `{utl.get('status')}` | "
        f"file=`{utl.get('log_basename')}`, executed=`{utl.get('executed_tests', 0)}`, "
        f"failures=`{utl.get('failures', 0)}`, errors=`{utl.get('errors', 0)}` |"
    )
    lines.append("")

    # 5. Checkpoint E1 Six-Pack
    lines.append("## 5. Checkpoint E1 Six-Pack Status (Post-Wave-B Only)")
    lines.append("")
    lines.append("| Pack | Requirement | Pre-Wave-B State |")
    lines.append("| :--- | :--- | :--- |")
    for row in checklist["checkpoint_e1_six_pack_status"]:
        lines.append(f"| `{row['pack_id']}` | {row['title']} | `{row['pre_wave_b_state']}` |")
    lines.append("")

    # 6. Decision Request
    lines.append("## 6. Cloud Dot (Astra 6.3 Persistent) Sign-Off Request — Dot2API #60")
    lines.append("")
    if verdict == VERDICT_GO_WAVE_B_GPU:
        lines.append(
            "All mandatory pre-flight checks PASS. Requesting explicit **`GO_WAVE_B_GPU`** "
            "under **Choice A** (`Q0–Q5` only; stop L4 immediately after `Q5` and deliver the E1 "
            "six-pack; no `Q6`/`Q7` piggybacking), keeping **`blind64 = SEALED_UNTOUCHED`**, "
            "**`HOLD_E1`**, and **`HOLD_BLIND`**."
        )
    else:
        lines.append(
            "Automated pre-flight emitted **`HOLD_WAVE_B_GPU`** due to the blocker(s) in "
            "Section 1. Do NOT launch Wave-B L4 GPU runs until every blocker clears and "
            "this packet regenerates `GO_WAVE_B_GPU` under **Choice A** (`Q0–Q5` only; stop L4 "
            "after `Q5`; no `Q6`/`Q7` piggybacking). `blind64` remains **`SEALED_UNTOUCHED`**, "
            "`E1 = HOLD_E1`, and `HOLD_BLIND`."
        )
    lines.append("")

    text = "\n".join(lines)
    issues = scan_privacy_and_hygiene_text(text)
    if issues:
        raise ValueError(f"Markdown hygiene check failed: {issues}")
    return text


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Build Dot2API #59 GO_WAVE_B_GPU pre-flight sign-off packet."
    )
    default_repo = Path(__file__).resolve().parents[2]
    default_out = Path(__file__).resolve().parent
    parser.add_argument("--repo-root", type=Path, default=default_repo)
    parser.add_argument("--out-dir", type=Path, default=default_out)
    parser.add_argument("--lean-ci-url", type=str, default=None)
    parser.add_argument("--unit-test-log", type=Path, default=None)
    parser.add_argument("--glrt-calib-json", type=Path, default=None)
    parser.add_argument("--dot58-ref", type=Path, default=None)
    parser.add_argument("--skip-live-checks", action="store_true")
    parser.add_argument("--require-all-q-slots", action="store_true")
    parser.add_argument(
        "--require-dot59-closures",
        action="store_true",
        help="Require all Dot #59 closures (F1/F2/F3/F4/Lean 193/Q13) to be CLOSED.",
    )
    parser.add_argument(
        "--allow-hold",
        action="store_true",
        help="Exit 0 even when verdict is HOLD_WAVE_B_GPU (snapshot mode).",
    )
    args = parser.parse_args(argv)

    checklist = build_dot59_packet(
        args.repo_root,
        lean_ci_url=args.lean_ci_url,
        unit_test_log_path=args.unit_test_log,
        glrt_calib_path=args.glrt_calib_json,
        dot58_ref_path=args.dot58_ref,
        run_live_checks=not args.skip_live_checks,
        require_all_q_slots=args.require_all_q_slots,
        require_dot59_closures=args.require_dot59_closures,
    )
    markdown = render_dot59_markdown(checklist)

    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    json_path = out_dir / "dot59_checklist.json"
    md_path = out_dir / "dot59_waveb_go_packet.md"
    json_sha = write_json_lf(json_path, checklist)
    md_sha = write_text_lf(md_path, markdown)

    print(
        json.dumps(
            {
                "spec_id": checklist["spec_id"],
                "verdict": checklist["verdict"],
                "blind64_status": checklist["blind64_status"],
                "blocker_count": checklist["blocker_count"],
                "dot59_checklist_sha256": json_sha,
                "dot59_waveb_go_packet_sha256": md_sha,
            },
            sort_keys=True,
            allow_nan=False,
        )
    )
    if checklist["verdict"] == VERDICT_GO_WAVE_B_GPU or args.allow_hold:
        return 0
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
