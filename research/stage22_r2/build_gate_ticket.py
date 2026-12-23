"""Deterministic machine-locked Stage 22 Round-2 pre-registration gate ticket generator.

Exports exact locked constants directly from `research.stage22_host_1a`,
`research.stage22_host_1a_compact`, and `research.stage22_phys_1b`, clearly
distinguishing existing repo-locked constants from newly pre-registered Round-2
policy parameters (Cloud Dot2API #57). Never fabricates unexported thresholds.

CLI usage:
    python -B research/stage22_r2/build_gate_ticket.py
    python -B research/stage22_r2/build_gate_ticket.py --check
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
    __package__ = "research.stage22_r2"

from research.stage20_rcg_rnd.losses_rollin_s20 import (
    W_10_SUM_FRAME,
    W_2_FRAME,
)
from research import stage22_host_1a as s22a
from research import stage22_host_1a_compact as s22c
from research import stage22_phys_1b as s22b
from research.stage22_host_1a.train_eval_s22a import S22ATrainConfig
from research.stage22_phys_1b.panels_1bt import ALL_PANELS_1BT

from . import (
    S22R2_A_D0R_PASS_THRESH_PER_16,
    S22R2_A_D0R_ROOT_GATE_METRIC,
    S22R2_A_S2_ENGINEERING_CKPT_STEP,
    S22R2_A_S2_FIXED_CEILING_STEP,
    S22R2_BLIND64_STATUS,
    S22R2_CODEC_EXPECTED_TOKENS,
    S22R2_EXECUTION_ORDER,
    S22R2_SPEC_ID,
    S22R2_STRONG_HOST_ALPHA_ONE_SIDED,
    S22R2_STRONG_HOST_CANDIDATE_PRIORITY,
    S22R2_STRONG_HOST_CLEAN_CELL,
    S22R2_STRONG_HOST_CLEAN_NONINF_MARGIN,
    S22R2_STRONG_HOST_MIN_EFFECT_DELTA_ROOT,
    S22R2_STRONG_HOST_PRIMARY_DEGRADED_CELLS,
    S22R2_SUPPORTED_CODECS,
    S22R2_TRACK_1C_CONFIRM32_STATUS,
    S22R2_TRACK_1C_FUTURE_CONFIRM_SPLIT,
)

DEFAULT_TICKET_PATH: Path = Path(__file__).resolve().parent / "R2_GATE_TICKET.json"


def _assert_finite(obj: Any, ctx: str = "ticket") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj}")


def _lookup_repo_dev_gate64_thresholds() -> dict[str, Any] | None:
    """Inspect repo exports for any pre-existing dev_gate64 pass threshold constant (never invent)."""
    candidate_names = (
        "S22A_DEV_GATE64_PASS_THRESHOLDS",
        "S22A_DEV_GATE64_THRESHOLDS",
        "DEV_GATE64_PASS_RULE",
        "S22C_DEV_GATE64_PASS_THRESHOLDS",
    )
    for mod in (s22a, s22c):
        for name in candidate_names:
            val = getattr(mod, name, None)
            if val is not None:
                return dict(val) if isinstance(val, dict) else {"value": val}
    return None


def build_r2_gate_ticket() -> dict[str, Any]:
    """Construct deterministic Stage 22 Round-2 pre-registration ticket from live repo exports."""
    tf_cfg = S22ATrainConfig()
    exported_dev_gate = _lookup_repo_dev_gate64_thresholds()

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
            "S22C_DEFAULT_CODEC": s22c.S22C_DEFAULT_CODEC,
            "S22C_SUPPORTED_CODECS": list(s22c.S22C_SUPPORTED_CODECS),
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

    ticket: dict[str, Any] = {
        "schema": "stage22_r2_gate_ticket_v1",
        "spec_id": S22R2_SPEC_ID,
        "provenance_classification": {
            "existing_repo_locked_sections": ["repo_locked_constants"],
            "newly_preregistered_round2_policy_sections": [
                "execution_order",
                "a_d0r_gate",
                "a_s2_policy",
                "strong_host_1bt_policy",
                "track_1c_policy",
                "blind64_status",
            ],
        },
        "supported_codecs": list(S22R2_SUPPORTED_CODECS),
        "codec_expected_signal_tokens": {
            k: int(v) for k, v in sorted(S22R2_CODEC_EXPECTED_TOKENS.items())
        },
        "repo_locked_constants": repo_locked_constants,
        "execution_order": list(S22R2_EXECUTION_ORDER),
        "a_d0r_gate": {
            "policy_provenance": "REPO_LOCKED_THRESHOLD_WITH_R2_METRIC_CLARIFICATION",
            "root_gate_metric": S22R2_A_D0R_ROOT_GATE_METRIC,
            "pass_thresh_per_16": int(S22R2_A_D0R_PASS_THRESH_PER_16),
            "roots_per_panel": int(s22a.S22A_D0R_ROOTS_PER_PANEL),
            "free_10id_diagnostic_only": True,
            "field_diagnostics_diagnostic_only": True,
            "structured_stop_codes": list(s22a.S22A_STRUCTURED_STOP_CODES),
            "triage_thresholds_rd_only_not_release_gate": {
                "rd_triage_only_not_release_gate": True,
                "first_hop_priority_triage_rescue_fraction_clamp_a_ge": 0.50,
            },
        },
        "a_s2_policy": {
            "policy_provenance": "NEWLY_PREREGISTERED_ROUND2_POLICY",
            "resume_from": "matching_codec_a_s1_only",
            "never_from_a_d0r": True,
            "engineering_checkpoint_step": int(S22R2_A_S2_ENGINEERING_CKPT_STEP),
            "fixed_ceiling_step": int(S22R2_A_S2_FIXED_CEILING_STEP),
            "dev_gate64_pass_rule": {
                "defined_in_repo_constants": exported_dev_gate is not None,
                "exported_thresholds": exported_dev_gate,
                "must_be_signed_before_blind": True,
                "note": (
                    "Exact exported dev_gate64 pass thresholds from repo constants "
                    "(null when undefined in research.stage22_host_1a / research.stage22_host_1a_compact); "
                    "numeric thresholds must be signed before any blind64 release."
                ),
            },
        },
        "strong_host_1bt_policy": {
            "policy_provenance": "NEWLY_PREREGISTERED_ROUND2_POLICY",
            "candidate_priority": list(S22R2_STRONG_HOST_CANDIDATE_PRIORITY),
            "primary_degraded_cells": [
                {"g_rad": float(g), "snr_db": float(snr)}
                for g, snr in S22R2_STRONG_HOST_PRIMARY_DEGRADED_CELLS
            ],
            "holm_correction": True,
            "clean_cell": {
                "g_rad": float(S22R2_STRONG_HOST_CLEAN_CELL[0]),
                "snr_db": float(S22R2_STRONG_HOST_CLEAN_CELL[1]),
            },
            "pre_registered_min_effect_delta_root": float(S22R2_STRONG_HOST_MIN_EFFECT_DELTA_ROOT),
            "clean_noninferiority_margin": float(S22R2_STRONG_HOST_CLEAN_NONINF_MARGIN),
            "alpha_one_sided": float(S22R2_STRONG_HOST_ALPHA_ONE_SIDED),
            "canonical_table_sha256_separate_from_prompt_sha256": True,
            "minimum_panels": list(ALL_PANELS_1BT),
            "frontends_compared": ["T_EM2", "T_B0_PHYS"],
            "diagnostic_oracle_reference": "T_ORACLE",
        },
        "track_1c_policy": {
            "policy_provenance": "NEWLY_PREREGISTERED_ROUND2_POLICY",
            "deferred_option_iii": True,
            "confirm32_status": S22R2_TRACK_1C_CONFIRM32_STATUS,
            "future_confirm_split": S22R2_TRACK_1C_FUTURE_CONFIRM_SPLIT,
        },
        "blind64_status": S22R2_BLIND64_STATUS,
    }
    _assert_finite(ticket)
    return ticket


def render_r2_gate_ticket_bytes() -> bytes:
    payload = build_r2_gate_ticket()
    return (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")


def write_r2_gate_ticket(path: Path = DEFAULT_TICKET_PATH) -> str:
    raw = render_r2_gate_ticket_bytes()
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def check_r2_gate_ticket(path: Path = DEFAULT_TICKET_PATH) -> tuple[bool, str]:
    expected = render_r2_gate_ticket_bytes()
    exp_sha = hashlib.sha256(expected).hexdigest()
    if not path.is_file():
        return False, f"Missing gate ticket: {path.name}"
    actual = path.read_bytes()
    if actual != expected:
        got_sha = hashlib.sha256(actual).hexdigest()
        return False, f"R2_GATE_TICKET.json drift detected: expected sha256={exp_sha}, got sha256={got_sha}"
    return True, f"PASS: R2_GATE_TICKET.json matches deterministic generator (sha256={exp_sha})"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="build_gate_ticket",
        description="Generate or verify deterministic Stage 22 Round-2 pre-registration gate ticket.",
    )
    parser.add_argument("--out", type=Path, default=DEFAULT_TICKET_PATH, help="Output JSON ticket path")
    parser.add_argument("--check", action="store_true", help="Verify existing ticket matches generator byte-for-byte")
    args = parser.parse_args(argv)

    if args.check:
        ok, msg = check_r2_gate_ticket(args.out)
        print(msg, flush=True)
        return 0 if ok else 1

    sha = write_r2_gate_ticket(args.out)
    print(f"Wrote {args.out.name} (sha256={sha})", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
