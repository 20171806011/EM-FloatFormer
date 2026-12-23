"""Unified Dot #59-Hardened Post-E1 Wave-B Q7 Execution Glue Pipeline.

Orchestrates both post-E1 `Q7` arms strictly read-only over the four merged
Stage 22 packages (`stage22_crossarch`, `stage22_track1d`,
`stage22_track1d_eval_suite`, `stage22_stats_v2`):

1. **Dot #59 Choice A gate**: live execution (`not mock`) requires a separate
   post-E1 `q7_authorization_ticket` JSON (`host_change_acknowledged=True`,
   `task_contract_acknowledged=True`, `is_mock=False`,
   `blind64_status="SEALED_UNTOUCHED"`, separate positive `q7_cu_budget_cap`).
   A `Q0-Q5` or `Q6` ticket is rejected fail-closed before any paid backend call.
2. **Blind isolation**: unconditionally keeps `blind64 = SEALED_UNTOUCHED` and
   refuses to mint, read, or touch `blind128_v2`.
3. **S5 arm (`Qwen/Qwen2.5-3B` pure-attention cross-arch control)**: hard-bans
   `alpha63` and `piped186` (and all `S5_BANNED_CODECS`), checks
   `assert_pure_attention_spec`, invokes `run_s5_crossarch`, and executes F1's
   certified branch-and-bound global supremum test.
4. **Track 1D-Hard arm**: evaluates `StrongRuleHost` adversary, Row-0
   `ClosedDSLRuleHost`, `HardOracleSemanticInterpreter` (plus
   `OracleSemanticInterpreter` on v1 leak/closed-DSL sanity checks), and
   frozen/trained LLM arms under identical sealed evidence, abstention contract,
   and decoding token budget on unseen specs + abstention + `POWER_68`/
   `NULL_68`/`WRONG_ROOT` negative controls using F1's
   `evaluate_independent_control_events` and certified paired tests.
   Per Dot #58 #7, `<20%` vs `>=80%` is framed strictly as an engineering target.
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
    __package__ = "research.stage22_q7_waveb_glue"

import argparse
from collections import Counter
import hashlib
import json
import math
import time
from typing import Any, Callable, Mapping, Sequence

import numpy as np

# Read-only imports from merged Stage 22 packages.
from research.stage22_crossarch import (
    S5_ALLOWED_CODECS,
    S5_BANNED_CODECS,
    S5_HOST_REPO,
    S5_SPEC_ID,
)
from research.stage22_crossarch.s5_qwen25_3b_config import (
    ArchitectureSpecError,
    BannedCodecError,
    QWEN25_3B_SPEC,
    TransformerArchSpec,
    assert_pure_attention_spec,
    build_s5_config,
    validate_s5_codec,
)
from research.stage22_crossarch.s5_runner import run_s5_crossarch
from research.stage22_phys_1b.frontend_1bt import attach_late_query
from research.stage22_stats_v2 import STATS_V2_SPEC_ID
from research.stage22_stats_v2.paired_nonzero_inference import (
    assert_finite_json_obj,
    clopper_pearson_bounds,
    evaluate_independent_control_events,
    exact_mcnemar_zero_diff,
    exact_unconditional_paired_diff_test,
)
from research.stage22_track1d import TRACK1D_DOMAIN_PREFIX, TRACK1D_TASK_FAMILIES
from research.stage22_track1d.rule_host_baseline import (
    ClosedDSLRuleHost,
    OracleSemanticInterpreter,
)
from research.stage22_track1d.track1d_generator import (
    DEV_ALIAS_FAMILIES,
    HELDOUT_ALIAS_FAMILIES,
    generate_track1d_dataset,
)
from research.stage22_track1d_eval_suite import (
    ABSTAIN_GOLD_MAX_FRAC,
    LLM_ENGINEERING_TARGET_ACC,
    ORACLE_REQUIRED_ACC,
    STRONG_RULE_MAX_ACC,
    SUITE_SPEC_ID,
    TRACK1D_HARD_DOMAIN_PREFIX,
    TRACK1D_HARD_FAMILIES,
    TRACK1D_HARD_SPEC_ID,
)
from research.stage22_track1d_eval_suite.strong_rule_host_adversary import (
    StrongRuleHost,
    _audit_closed_dsl,
    _audit_stage22_track1d_leaks,
)
from research.stage22_track1d_eval_suite.track1d_hard_suite import (
    HARD_ALIAS_FAMILIES,
    HARD_SPACING_TUPLES,
    HardOracleSemanticInterpreter,
    Track1DHardDataset,
    audit_prose_completeness,
    classify_prediction_outcome,
    find_abstention_letter,
    generate_track1d_hard_dataset,
    is_degenerate_table,
)

from . import (
    Q7_ALLOWED_AUTH_STAGE_TAGS,
    Q7_AUTH_TICKET_SCHEMA,
    Q7_AUTH_TICKET_TYPE,
    Q7_DEFAULT_FEWSHOT_COUNT,
    Q7_DEFAULT_MAX_NEW_TOKENS,
    Q7_DISALLOWED_CORE_STAGES,
    Q7_DOT58_7_FRAMING,
    Q7_DOT59_RULING,
    Q7_EST_CU_BY_STAGE,
    Q7_GLUE_SPEC_ID,
    Q7_MAX_CU_REFERENCE,
    Q7_REQUIRED_BLIND128_STATUS,
    Q7_REQUIRED_BLIND64_STATUS,
    Q7_SEALED_BLIND_MARKERS,
)

_S5_BANNED_SUBSTRINGS: tuple[str, ...] = (
    "alpha63",
    "space_alpha_bijective_63",
    "compact63",
    "piped186",
    "piped_signed_decimal_186",
)
_INVALID_SIGNOFF_PLACEHOLDERS: frozenset[str] = frozenset(
    {"", "none", "n/a", "na", "pending", "hold", "hold_e1", "mock", "tbd", "null"}
)
_VALID_STAGES: frozenset[str] = frozenset({"s5", "track1d", "all"})
_DEFAULT_BNB_TOL: float = 1e-4
_DEFAULT_CI_TOL: float = 2e-3


# ---------------------------------------------------------------------------
# Fail-Closed Exceptions
# ---------------------------------------------------------------------------


class Q7PolicyError(RuntimeError):
    """Base exception for fail-closed Dot #59 / Q7 policy rejections."""


class Q7AuthTicketError(Q7PolicyError):
    """Raised when live Q7 execution lacks a valid separate post-E1 auth ticket."""


class DeviceModeConflictError(Q7PolicyError):
    """Raised when `--mock` is combined with CUDA or an unsupported device."""


class BlindSplitViolationError(Q7PolicyError):
    """Raised when `blind64` status is tampered or `blind128_v2` is touched/minted."""


class Q7BackendExecutionError(Q7PolicyError):
    """Raised when required offline live model weights or outputs are missing."""


# ---------------------------------------------------------------------------
# Hygiene & Finite JSON Helpers (Pure LF, UTF-8 No BOM, No Host Paths)
# ---------------------------------------------------------------------------


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_obj(payload: Mapping[str, Any]) -> str:
    assert_finite_json_obj(payload, "sha256_obj")
    canonical = json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
        ensure_ascii=True,
    )
    return _sha256_bytes(canonical.encode("utf-8"))


def _unique_object_hook(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON key rejected")
    return obj


def _reject_nonfinite_token(token: str) -> Any:
    raise ValueError(f"Non-finite JSON token rejected: {token!r}")


def write_finite_json_lf(path: Path, payload: Mapping[str, Any]) -> str:
    """Atomically write UTF-8 (no BOM), pure-LF, strictly finite JSON."""
    assert_finite_json_obj(payload, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (
        json.dumps(payload, indent=2, sort_keys=True, allow_nan=False, ensure_ascii=True)
        + "\n"
    ).encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    with tmp.open("wb") as fh:
        fh.write(raw)
        fh.flush()
    os.replace(tmp, path)
    return _sha256_bytes(raw)


def read_finite_json(path: Path) -> tuple[dict[str, Any], str]:
    """Read UTF-8 (no BOM) strictly finite JSON rejecting duplicate keys."""
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM rejected in JSON file: {path.name}")
    data = json.loads(
        raw.decode("utf-8"),
        parse_constant=_reject_nonfinite_token,
        object_pairs_hook=_unique_object_hook,
    )
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {path.name}, got {type(data).__name__}")
    assert_finite_json_obj(data, path.name)
    return data, _sha256_bytes(raw)


def _normalize_sep(value: Path | str) -> str:
    return str(value).replace(chr(92), "/").lower()


# ---------------------------------------------------------------------------
# Guardrails: Device/Mode, Blind Isolation, Dot #59 Choice A Ticket, S5 Spec
# ---------------------------------------------------------------------------


def validate_device_and_mode(*, mock: bool, device: str) -> str:
    """Reject `--mock` with CUDA and reject unsupported device identifiers."""
    dev = str(device).strip().lower()
    if mock and (dev == "cuda" or dev.startswith("cuda:")):
        raise DeviceModeConflictError(
            f"Forbidden conflict: --mock cannot be combined with --device {device!r}."
        )
    if dev not in ("cpu", "cuda"):
        raise DeviceModeConflictError(
            f"Unsupported device {device!r}; expected 'cpu' or 'cuda'."
        )
    return dev


def assert_no_blind_path_or_split(value: Path | str | None, label: str) -> None:
    """Reject any path or split marker referencing `blind64` or `blind128_v2`."""
    if value is None:
        return
    norm = _normalize_sep(value)
    for marker in Q7_SEALED_BLIND_MARKERS:
        if marker in norm:
            raise BlindSplitViolationError(
                f"Forbidden sealed blind split reference in {label} (matched {marker!r})."
            )


def assert_blind_isolation(
    *,
    blind64_status: str = Q7_REQUIRED_BLIND64_STATUS,
    blind128_v2_status: str | None = None,
    blind128_v2_minted: bool = False,
    allow_blind128_v2_mint: bool = False,
    paths_to_check: Mapping[str, Path | str | None] | None = None,
) -> dict[str, Any]:
    """Unconditionally enforce `blind64=SEALED_UNTOUCHED` and unminted `blind128_v2`."""
    if str(blind64_status).strip() != Q7_REQUIRED_BLIND64_STATUS:
        raise BlindSplitViolationError(
            f"blind64_status tampered: got {blind64_status!r}, "
            f"required {Q7_REQUIRED_BLIND64_STATUS!r}."
        )
    if blind128_v2_status is not None and str(blind128_v2_status).strip() != Q7_REQUIRED_BLIND128_STATUS:
        raise BlindSplitViolationError(
            f"blind128_v2 access/minting forbidden: got status={blind128_v2_status!r}, "
            f"required {Q7_REQUIRED_BLIND128_STATUS!r}."
        )
    if type(blind128_v2_minted) is not bool or blind128_v2_minted:
        raise BlindSplitViolationError("blind128_v2_minted must be strictly False.")
    if type(allow_blind128_v2_mint) is not bool or allow_blind128_v2_mint:
        raise BlindSplitViolationError("allow_blind128_v2_mint must be strictly False.")

    if paths_to_check:
        for lbl, val in paths_to_check.items():
            assert_no_blind_path_or_split(val, lbl)

    return {
        "blind64_status": Q7_REQUIRED_BLIND64_STATUS,
        "blind128_v2_status": Q7_REQUIRED_BLIND128_STATUS,
        "blind128_v2_minted": False,
        "verified": True,
    }


def _check_ticket_blind_fields(ticket: Mapping[str, Any]) -> None:
    if "blind64_status" in ticket:
        b64 = ticket.get("blind64_status")
        if not isinstance(b64, str) or b64.strip() != Q7_REQUIRED_BLIND64_STATUS:
            raise BlindSplitViolationError(
                f"Ticket blind64_status tampered: got {b64!r}, "
                f"required {Q7_REQUIRED_BLIND64_STATUS!r}."
            )
    if "blind128_v2_status" in ticket:
        b128 = ticket.get("blind128_v2_status")
        if not isinstance(b128, str) or b128.strip() != Q7_REQUIRED_BLIND128_STATUS:
            raise BlindSplitViolationError(
                f"Ticket blind128_v2_status forbidden: got {b128!r}, "
                f"required {Q7_REQUIRED_BLIND128_STATUS!r}."
            )
    if "blind128_v2_minted" in ticket:
        if type(ticket["blind128_v2_minted"]) is not bool or ticket["blind128_v2_minted"]:
            raise BlindSplitViolationError("Ticket blind128_v2_minted must be strictly False.")
    if "allow_blind128_v2_mint" in ticket:
        if type(ticket["allow_blind128_v2_mint"]) is not bool or ticket["allow_blind128_v2_mint"]:
            raise BlindSplitViolationError("Ticket allow_blind128_v2_mint must be strictly False.")


def _stage_required_auth_tags(stage: str) -> frozenset[str]:
    if stage == "s5":
        return frozenset({"Q7", "Q7_S5"})
    if stage == "track1d":
        return frozenset({"Q7", "Q7_TRACK1D"})
    return frozenset({"Q7"})


def validate_q7_authorization_ticket(
    e1_auth_json: Path | str | None,
    *,
    mock: bool,
    stage: str,
    blind64_status: str = Q7_REQUIRED_BLIND64_STATUS,
    blind128_v2_status: str | None = None,
    requested_split: str | None = None,
) -> dict[str, Any]:
    """Enforce Dot #59 Choice A: separate post-E1 `q7_authorization_ticket` in live mode."""
    if stage not in _VALID_STAGES:
        raise ValueError(f"Unsupported stage {stage!r}; expected one of {sorted(_VALID_STAGES)}")

    blind_report = assert_blind_isolation(
        blind64_status=blind64_status,
        blind128_v2_status=blind128_v2_status,
        paths_to_check={
            "e1_auth_json": e1_auth_json,
            "requested_split": requested_split,
        },
    )

    ticket_data: dict[str, Any] | None = None
    ticket_sha: str | None = None
    ticket_name: str | None = None

    if e1_auth_json is not None:
        tp = Path(e1_auth_json)
        ticket_name = tp.name
        if tp.is_file():
            try:
                ticket_data, ticket_sha = read_finite_json(tp)
            except Exception as exc:
                raise Q7AuthTicketError(f"Unreadable or non-finite auth JSON ({tp.name}): {exc}") from exc
            # Blind tampering MUST fail closed in both mock and live modes!
            _check_ticket_blind_fields(ticket_data)
        elif not mock:
            raise Q7AuthTicketError(
                f"Live Q7 mode requires an existing post-E1 q7_authorization_ticket JSON ({tp.name})."
            )

    if mock:
        return {
            "authorized_for_live": False,
            "auth_mode": "MOCK_CPU_ZERO_CU",
            "dot59_ruling": Q7_DOT59_RULING,
            "ticket_filename": ticket_name,
            "ticket_sha256": ticket_sha,
            "ticket_supplied": ticket_data is not None,
            "stage": stage,
            "cu_budget_cap": 0.0,
            "estimated_cu": 0.0,
            "blind_isolation": blind_report,
        }

    # Live mode (`not mock`): strictly fail-closed Dot #59 Choice A checks!
    if ticket_data is None:
        raise Q7AuthTicketError(
            "Dot #59 Choice A violation: live Q7 requires --e1-auth-json pointing to a "
            "separate post-E1 q7_authorization_ticket JSON (never rides on Q0-Q5)."
        )

    errors: list[str] = []

    if ticket_data.get("ticket_type") != Q7_AUTH_TICKET_TYPE:
        errors.append(
            f"ticket_type={ticket_data.get('ticket_type')!r} "
            f"(must be {Q7_AUTH_TICKET_TYPE!r}; Q0-Q5/Q6 tickets are rejected)"
        )

    if "schema" in ticket_data and ticket_data.get("schema") != Q7_AUTH_TICKET_SCHEMA:
        errors.append(
            f"schema={ticket_data.get('schema')!r} (expected {Q7_AUTH_TICKET_SCHEMA!r})"
        )

    if "rides_on_q0_q5_ticket" in ticket_data:
        if type(ticket_data["rides_on_q0_q5_ticket"]) is not bool or ticket_data["rides_on_q0_q5_ticket"]:
            errors.append("rides_on_q0_q5_ticket must be strictly False")

    for scope_key in ("scope", "ticket_scope"):
        if scope_key in ticket_data:
            s_val = str(ticket_data[scope_key]).strip().lower()
            for banned_tok in ("q0-q5", "q0_q5", "q0", "q1", "q2", "q3", "q4", "q5", "q6", "wave_b_core"):
                if banned_tok in s_val:
                    errors.append(f"{scope_key}={ticket_data[scope_key]!r} rides on non-Q7 scope")
                    break

    raw_stages = ticket_data.get("authorized_stages")
    if not isinstance(raw_stages, list) or not raw_stages or not all(isinstance(s, str) for s in raw_stages):
        errors.append("authorized_stages must be a non-empty list of Q7 stage tags")
    else:
        norm_stages = {s.strip().upper() for s in raw_stages if s.strip()}
        forbidden_hits = sorted(norm_stages & Q7_DISALLOWED_CORE_STAGES)
        if forbidden_hits:
            errors.append(
                f"authorized_stages contains disallowed pre-Q7 stage(s) {forbidden_hits} "
                "(Q7 ticket cannot ride on Q0-Q5 or Q6)"
            )
        unknown_tags = sorted(norm_stages - Q7_ALLOWED_AUTH_STAGE_TAGS - Q7_DISALLOWED_CORE_STAGES)
        if unknown_tags:
            errors.append(f"authorized_stages contains unknown stage tag(s) {unknown_tags}")
        req_tags = _stage_required_auth_tags(stage)
        if stage == "all":
            covers = ("Q7" in norm_stages) or ({"Q7_S5", "Q7_TRACK1D"} <= norm_stages)
        else:
            covers = bool(norm_stages & req_tags)
        if not covers:
            errors.append(f"authorized_stages={sorted(norm_stages)} does not cover stage={stage!r}")

    if type(ticket_data.get("host_change_acknowledged")) is not bool or not ticket_data["host_change_acknowledged"]:
        errors.append("host_change_acknowledged must be strictly True")

    if type(ticket_data.get("task_contract_acknowledged")) is not bool or not ticket_data["task_contract_acknowledged"]:
        errors.append("task_contract_acknowledged must be strictly True")

    if type(ticket_data.get("is_mock")) is not bool or ticket_data["is_mock"] is not False:
        errors.append(f"is_mock={ticket_data.get('is_mock')!r} (live mode strictly requires False)")

    if "blind64_status" not in ticket_data:
        errors.append(f"blind64_status missing (must be {Q7_REQUIRED_BLIND64_STATUS!r})")

    signoff = ticket_data.get("e1_signoff_id")
    if not isinstance(signoff, str) or signoff.strip().lower() in _INVALID_SIGNOFF_PLACEHOLDERS:
        errors.append(f"e1_signoff_id={signoff!r} must be a non-empty post-E1 sign-off reference")
    elif signoff.strip().lower().startswith("mock"):
        errors.append(f"e1_signoff_id={signoff!r} cannot reference mock approval in live mode")

    if type(ticket_data.get("separate_cu_budget")) is not bool or not ticket_data["separate_cu_budget"]:
        errors.append("separate_cu_budget must be strictly True")

    if "shared_with_q0_q5" in ticket_data:
        if type(ticket_data["shared_with_q0_q5"]) is not bool or ticket_data["shared_with_q0_q5"]:
            errors.append("shared_with_q0_q5 must be strictly False")

    if "cu_budget_pool" in ticket_data and str(ticket_data["cu_budget_pool"]).strip().upper() != "Q7_SEPARATE":
        errors.append(
            f"cu_budget_pool={ticket_data.get('cu_budget_pool')!r} must be 'Q7_SEPARATE'"
        )

    cu_cap_raw = ticket_data.get("q7_cu_budget_cap")
    est_cu = float(Q7_EST_CU_BY_STAGE[stage])
    cu_cap_val: float | None = None
    if isinstance(cu_cap_raw, bool) or not isinstance(cu_cap_raw, (int, float)):
        errors.append(f"q7_cu_budget_cap={cu_cap_raw!r} must be a finite positive number")
    else:
        cu_cap_val = float(cu_cap_raw)
        if not math.isfinite(cu_cap_val) or cu_cap_val <= 0.0:
            errors.append(f"q7_cu_budget_cap={cu_cap_raw!r} must be finite and > 0")
        elif cu_cap_val < est_cu:
            errors.append(
                f"q7_cu_budget_cap={cu_cap_val:.2f} below stage={stage!r} estimated requirement {est_cu:.2f} CU"
            )

    if errors:
        raise Q7AuthTicketError(
            "Dot #59 Choice A q7_authorization_ticket REJECTED: " + "; ".join(errors)
        )

    assert cu_cap_val is not None
    return {
        "authorized_for_live": True,
        "auth_mode": "LIVE_POST_E1_SEPARATE_Q7_TICKET",
        "dot59_ruling": Q7_DOT59_RULING,
        "ticket_filename": ticket_name,
        "ticket_sha256": ticket_sha,
        "ticket_type": Q7_AUTH_TICKET_TYPE,
        "ticket_schema": str(ticket_data.get("schema", Q7_AUTH_TICKET_SCHEMA)),
        "e1_signoff_id": str(signoff).strip(),
        "authorized_stages": sorted({s.strip().upper() for s in raw_stages}),
        "stage": stage,
        "host_change_acknowledged": True,
        "task_contract_acknowledged": True,
        "is_mock": False,
        "separate_cu_budget": True,
        "cu_budget_cap": cu_cap_val,
        "estimated_cu": est_cu,
        "wave_b_plan_max_cu_ref": Q7_MAX_CU_REFERENCE,
        "blind_isolation": blind_report,
    }


def enforce_s5_codec_guard(codec_name: str) -> str:
    """Hard-ban `alpha63`, `piped186`, and all disqualified codecs before any S5 call."""
    norm = str(codec_name).strip()
    low = norm.lower()
    if norm in S5_BANNED_CODECS or low in {c.lower() for c in S5_BANNED_CODECS}:
        raise BannedCodecError(
            f"S5 hard-ban rejected codec {codec_name!r}. Allowed: {S5_ALLOWED_CODECS}"
        )
    for frag in _S5_BANNED_SUBSTRINGS:
        if frag in low:
            raise BannedCodecError(
                f"S5 hard-ban matched disqualified codec token {frag!r} in {codec_name!r}. "
                f"Allowed: {S5_ALLOWED_CODECS}"
            )
    return validate_s5_codec(norm)


def enforce_s5_pure_attention_guard(spec: TransformerArchSpec) -> dict[str, Any]:
    """Verify S5 pure-attention invariants (`0` GDN layers, exact Qwen2.5-3B geometry)."""
    assert_pure_attention_spec(spec)
    return {
        "repo_id": spec.repo_id,
        "num_hidden_layers": int(spec.num_hidden_layers),
        "num_full_attn_layers": int(spec.num_full_attn_layers),
        "num_gdn_layers": int(spec.num_gdn_layers),
        "attn_output_gate": bool(spec.attn_output_gate),
        "rope_theta": float(spec.rope_theta),
        "partial_rotary_factor": float(spec.partial_rotary_factor),
        "param_counts": spec.exact_param_counts(),
        "passed": True,
    }


# ---------------------------------------------------------------------------
# Arm 1: S5 Qwen2.5-3B Pure-Attention Cross-Architecture Control
# ---------------------------------------------------------------------------


def _run_s5_certified_bnb_analysis(
    *,
    mock: bool,
    s5_paired_outcomes: Mapping[str, Any] | None = None,
    alpha: float = 0.05,
    bnb_tol: float = _DEFAULT_BNB_TOL,
    ci_tol: float = _DEFAULT_CI_TOL,
) -> dict[str, Any]:
    """Apply F1's certified BnB global supremum test to S5 paired root outcomes."""
    if s5_paired_outcomes is not None:
        arm_a = list(s5_paired_outcomes["arm_a_ok"])
        arm_b = list(s5_paired_outcomes["arm_b_ok"])
        ids_a = s5_paired_outcomes.get("root_ids_a")
        ids_b = s5_paired_outcomes.get("root_ids_b")
        margin = float(s5_paired_outcomes.get("margin", 0.0))
        alternative = str(s5_paired_outcomes.get("alternative", "greater"))
        arm_a_name = str(s5_paired_outcomes.get("arm_a_name", "s5_arm_a"))
        arm_b_name = str(s5_paired_outcomes.get("arm_b_name", "s5_arm_b"))
        ctrl_raw = s5_paired_outcomes.get("control_events_by_root")
        test_res = exact_unconditional_paired_diff_test(
            arm_a,
            arm_b,
            margin=margin,
            alpha=alpha,
            alternative=alternative,  # type: ignore[arg-type]
            root_ids_a=ids_a,
            root_ids_b=ids_b,
            compute_ci=True,
            ci_tol=ci_tol,
            bnb_tol=bnb_tol,
        )
        ctrl_report = (
            evaluate_independent_control_events(ctrl_raw, alpha=alpha)
            if ctrl_raw is not None
            else None
        )
        return {
            "stats_v2_spec_id": STATS_V2_SPEC_ID,
            "evidence_origin": "SUPPLIED_PAIRED_ROOT_OUTCOMES",
            "is_synthetic_smoke_fixture": False,
            "contrast": f"{arm_a_name}_minus_{arm_b_name}",
            "exact_unconditional_bnb": test_res,
            "control_events": ctrl_report,
            "certified_global_supremum": bool(test_res["certified_global_supremum"]),
            "bnb_converged": bool(test_res["bnb_converged"]),
            "passed": bool(
                test_res["certified_global_supremum"]
                and test_res["bnb_converged"]
                and (ctrl_report is None or ctrl_report["controls_passed"])
            ),
        }

    if not mock:
        # Never fabricate live Qwen2.5-3B paired root outcomes.
        return {
            "stats_v2_spec_id": STATS_V2_SPEC_ID,
            "evidence_origin": "AWAITING_LIVE_PAIRED_ROOT_OUTCOMES",
            "is_synthetic_smoke_fixture": False,
            "certified_global_supremum": False,
            "bnb_converged": False,
            "passed": False,
        }

    # Explicit synthetic smoke fixture exercising F1's certified BnB codepath end-to-end.
    root_ids = [f"s5_smoke_root_{i:02d}" for i in range(32)]
    arm_a_deg = [1] * 28 + [0] * 4
    arm_b_deg = [1] * 10 + [0] * 22
    arm_a_cln = [1] * 31 + [0] * 1
    arm_b_cln = [1] * 31 + [0] * 1
    bnb_deg = exact_unconditional_paired_diff_test(
        arm_a_deg,
        arm_b_deg,
        margin=0.20,
        alpha=alpha,
        alternative="greater",
        root_ids_a=root_ids,
        root_ids_b=root_ids,
        compute_ci=True,
        ci_tol=ci_tol,
        bnb_tol=bnb_tol,
    )
    bnb_ni = exact_unconditional_paired_diff_test(
        arm_a_cln,
        arm_b_cln,
        margin=-0.05,
        alpha=alpha,
        alternative="greater",
        root_ids_a=root_ids,
        root_ids_b=root_ids,
        compute_ci=True,
        ci_tol=ci_tol,
        bnb_tol=bnb_tol,
    )
    ctrl_smoke = evaluate_independent_control_events(
        [(rid, False) for rid in root_ids] + [(rid, False) for rid in root_ids],
        alpha=alpha,
    )
    ok = bool(
        bnb_deg["certified_global_supremum"]
        and bnb_deg["bnb_converged"]
        and bnb_ni["certified_global_supremum"]
        and bnb_ni["bnb_converged"]
        and ctrl_smoke["controls_passed"]
        and ctrl_smoke["n_independent_roots"] == len(root_ids)
    )
    return {
        "stats_v2_spec_id": STATS_V2_SPEC_ID,
        "evidence_origin": "SYNTHETIC_PIPELINE_SMOKE_FIXTURE_NOT_LIVE_QWEN25_3B",
        "is_synthetic_smoke_fixture": True,
        "degraded_margin_plus0p20_bnb": bnb_deg,
        "clean_ni_margin_minus0p05_bnb": bnb_ni,
        "control_events_dedup_smoke": ctrl_smoke,
        "certified_global_supremum": bool(
            bnb_deg["certified_global_supremum"] and bnb_ni["certified_global_supremum"]
        ),
        "bnb_converged": bool(bnb_deg["bnb_converged"] and bnb_ni["bnb_converged"]),
        "passed": ok,
    }


def run_s5_arm(
    *,
    out_dir: Path,
    mock: bool,
    device: str = "cpu",
    e1_auth_json: Path | str | None = None,
    s5_codec: str = "arrow_colon_209",
    s5_lora_mode: str = "matched_8l",
    s5_seeds: Sequence[int] = (22100, 22101),
    s5_model_path: str | None = None,
    arch_spec: TransformerArchSpec = QWEN25_3B_SPEC,
    s5_paired_outcomes: Mapping[str, Any] | None = None,
    blind64_status: str = Q7_REQUIRED_BLIND64_STATUS,
    blind128_v2_status: str | None = None,
    requested_split: str | None = None,
    auth_report: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Run S5 `Qwen/Qwen2.5-3B` pure-attention arm with fail-closed guards & F1 BnB."""
    dev = validate_device_and_mode(mock=mock, device=device)
    blind_rep = assert_blind_isolation(
        blind64_status=blind64_status,
        blind128_v2_status=blind128_v2_status,
        paths_to_check={
            "out_dir": out_dir,
            "s5_model_path": s5_model_path,
            "e1_auth_json": e1_auth_json,
            "requested_split": requested_split,
        },
    )
    if auth_report is None:
        auth_report = validate_q7_authorization_ticket(
            e1_auth_json,
            mock=mock,
            stage="s5",
            blind64_status=blind64_status,
            blind128_v2_status=blind128_v2_status,
            requested_split=requested_split,
        )
    elif not mock and not auth_report.get("authorized_for_live", False):
        raise Q7AuthTicketError("Live S5 arm requires authorized_for_live=True ticket report.")

    clean_codec = enforce_s5_codec_guard(s5_codec)
    arch_audit = enforce_s5_pure_attention_guard(arch_spec)

    seeds_tuple = tuple(int(s) for s in s5_seeds)
    cfg = build_s5_config(
        codec_name=clean_codec,
        lora_mode=s5_lora_mode,
        seeds_track1a=seeds_tuple,
        mock=mock,
    )

    out_p = Path(out_dir)
    s5_raw_path = out_p / "s5_qwen25_3b_receipt.json"
    s5_res = run_s5_crossarch(cfg, model_path=s5_model_path, out_path=s5_raw_path)
    s5_rec = s5_res.receipt

    # Verify runner receipt preserves pure-attention and codec bans.
    t1a = s5_rec["track1a_2seed"]
    t1c = s5_rec["track1c_bcont_q24"]
    rec_arch = s5_rec["arch_spec"]
    receipt_invariants_ok = bool(
        s5_rec.get("passed") is True
        and s5_rec.get("host_repo") == S5_HOST_REPO
        and int(rec_arch.get("num_gdn_layers", -1)) == 0
        and int(rec_arch.get("num_full_attn_layers", -1)) == int(rec_arch.get("num_hidden_layers", -2))
        and clean_codec not in S5_BANNED_CODECS
        and t1a.get("n_seeds", 0) >= 2
        and t1a.get("all_bypass_zero") is True
        and t1a.get("all_loss_finite") is True
        and t1a.get("all_ctrl_zero") is True
        and t1c.get("constnorm_audit", {}).get("passed") is True
        and t1c.get("sign_saddle_probe", {}).get("exact_zero_slope_on_lora_a") is True
        and int(t1c.get("ctrl_violations", 1)) == 0
    )

    bnb_analysis = _run_s5_certified_bnb_analysis(
        mock=mock,
        s5_paired_outcomes=s5_paired_outcomes,
    )

    stage_receipt: dict[str, Any] = {
        "schema": "EMFF-S22-Q7-S5-RECEIPT-V1",
        "glue_spec_id": Q7_GLUE_SPEC_ID,
        "s5_spec_id": S5_SPEC_ID,
        "stage": "s5",
        "device": dev,
        "is_mock": bool(mock),
        "auth_summary": {
            "auth_mode": auth_report["auth_mode"],
            "authorized_for_live": bool(auth_report["authorized_for_live"]),
            "ticket_sha256": auth_report.get("ticket_sha256"),
        },
        "blind_isolation": blind_rep,
        "codec_enforced": clean_codec,
        "banned_codecs": sorted(S5_BANNED_CODECS),
        "pure_attention_audit": arch_audit,
        "s5_runner_receipt_filename": s5_raw_path.name,
        "s5_runner_receipt_sha256": _sha256_bytes(s5_raw_path.read_bytes()) if s5_raw_path.is_file() else None,
        "s5_runner_passed": bool(s5_rec.get("passed") is True),
        "track1a_summary": {
            "n_seeds": int(t1a["n_seeds"]),
            "seeds": list(t1a["seeds"]),
            "mean_l_early_over_l_late": t1a["mean_l_early_over_l_late"],
            "gradient_ratio_verdict": t1a["gradient_ratio_verdict"],
            "all_bypass_zero": bool(t1a["all_bypass_zero"]),
            "all_loss_finite": bool(t1a["all_loss_finite"]),
            "all_ctrl_zero": bool(t1a["all_ctrl_zero"]),
        },
        "track1c_summary": {
            "interface": t1c["interface"],
            "constnorm_passed": bool(t1c["constnorm_audit"]["passed"]),
            "sign_saddle_verdict": t1c["sign_saddle_probe"]["sign_saddle_verdict"],
            "exact_zero_slope_on_lora_a": bool(t1c["sign_saddle_probe"]["exact_zero_slope_on_lora_a"]),
            "derangement_k": int(t1c["split_locked_derangements"]["k"]),
            "arm_independent_rng": bool(t1c["split_locked_derangements"]["arm_independent_rng"]),
            "ctrl_violations": int(t1c["ctrl_violations"]),
        },
        "dp_star_max_sep": s5_rec["dp_star_analysis"]["qwen25_3b_dp_star"]["dp_star_max_sep"],
        "certified_bnb_analysis": bnb_analysis,
        "receipt_invariants_ok": receipt_invariants_ok,
        "passed": bool(receipt_invariants_ok and bnb_analysis["passed"]),
        "timestamp_unix": round(time.time(), 3),
    }
    stage_receipt["receipt_sha256"] = _sha256_obj(stage_receipt)
    write_finite_json_lf(out_p / "q7_s5_stage_receipt.json", stage_receipt)
    return stage_receipt


# ---------------------------------------------------------------------------
# Arm 2: Track 1D-Hard Open-Spec NL+RF Evaluation Glue
# ---------------------------------------------------------------------------


def _build_track1d_prompt(table_text: str, q_spec_text: str) -> str:
    return f"<iq_signal>\n{table_text}\n</iq_signal>\n{q_spec_text}\nReply:"


def _mock_frozen_llm_predict(
    item: Any,
    state: Any,
    table_text: str,
    table_sha256: str,
) -> tuple[str | None, str]:
    """Deterministic weak state-grounded mock frozen LLM (NOT live LLM evidence)."""
    if is_degenerate_table(state):
        return find_abstention_letter(item.option_map), "STATE_INVALID_ABSTAIN"
    digest = hashlib.sha256(f"frozen|{table_sha256}|{item.q_spec_text}".encode("utf-8")).digest()
    choice_idx = int(digest[0]) % len(item.option_map)
    return str(item.option_map[choice_idx][0]), "MOCK_FROZEN_LLM"


def _mock_trained_llm_predict(
    item: Any,
    state: Any,
    table_text: str,
    table_sha256: str,
    oracle: HardOracleSemanticInterpreter,
) -> tuple[str | None, str]:
    """Deterministic 86%-range synthetic mock trained LLM (NOT live LLM evidence)."""
    if is_degenerate_table(state):
        return find_abstention_letter(item.option_map), "STATE_INVALID_ABSTAIN"
    gold = oracle.predict(state, item.policy_ast, item.aliases, item.option_map)
    item_key = str(getattr(item, "example_id", getattr(item, "source_example_id", table_sha256)))
    h = int.from_bytes(hashlib.sha256(f"trained|{item_key}".encode("utf-8")).digest()[:2], "big")
    # Deterministic ~14% error rate on non-degenerate items (yields ~86% for target-check testing).
    if h % 7 == 0:
        wrong = [str(ltr) for ltr, _ in item.option_map if str(ltr) != gold]
        return wrong[h % len(wrong)], "MOCK_TRAINED_LLM"
    return gold, "MOCK_TRAINED_LLM"


def run_track1d_live_llm_arm(
    *,
    arm_name: str,
    model_path: str,
    adapter_path: str | None,
    device: str,
    max_new_tokens: int,
    examples: Sequence[Any],
    power_probes: Sequence[Any],
    null_probes: Sequence[Any],
    wrong_root_probes: Sequence[Any],
) -> dict[str, Any]:
    """Offline-only local HuggingFace/PEFT greedy evaluator under locked token budget."""
    assert_no_blind_path_or_split(model_path, f"{arm_name}.model_path")
    assert_no_blind_path_or_split(adapter_path, f"{arm_name}.adapter_path")
    mp = Path(model_path)
    if not mp.exists():
        raise Q7BackendExecutionError(f"Offline local model_path not found for {arm_name}: {mp.name}")
    if adapter_path is not None and not Path(adapter_path).exists():
        raise Q7BackendExecutionError(
            f"Offline local adapter_path not found for {arm_name}: {Path(adapter_path).name}"
        )

    import torch  # noqa: PLC0415
    from transformers import AutoModelForCausalLM, AutoTokenizer  # noqa: PLC0415

    tok = AutoTokenizer.from_pretrained(str(mp), local_files_only=True)
    model = AutoModelForCausalLM.from_pretrained(
        str(mp),
        local_files_only=True,
        torch_dtype=(torch.bfloat16 if device == "cuda" else torch.float32),
    )
    if adapter_path is not None:
        from peft import PeftModel  # noqa: PLC0415

        model = PeftModel.from_pretrained(model, str(Path(adapter_path)), local_files_only=True)
    model.eval()
    model.to(device)

    def _gen_choice(table_text: str, q_spec_text: str, option_map: Sequence[tuple[str, str]]) -> tuple[str | None, str]:
        prompt = _build_track1d_prompt(table_text, q_spec_text)
        enc = tok(prompt, return_tensors="pt").to(device)
        with torch.no_grad():
            out = model.generate(
                **enc,
                max_new_tokens=int(max_new_tokens),
                do_sample=False,
            )
        gen_txt = tok.decode(out[0, enc["input_ids"].shape[1] :], skip_special_tokens=True).strip()
        valid = {str(k) for k, _ in option_map}
        for ch in gen_txt:
            if ch in valid:
                return ch, "HF_GREEDY"
        return None, "PARSE_ABSTAIN"

    ex_preds = {
        ex.example_id: _gen_choice(ex.sealed_tables["T_ORACLE"].table_text, ex.q_spec_text, ex.option_map)
        for ex in examples
    }
    p68_preds = {
        pr.probe_id: (
            _gen_choice(pr.sealed_table_a.table_text, pr.q_spec_text, pr.option_map),
            _gen_choice(pr.sealed_table_b.table_text, pr.q_spec_text, pr.option_map),
        )
        for pr in power_probes
    }
    n68_preds = {
        pr.probe_id: (
            _gen_choice(pr.sealed_table_a.table_text, pr.q_spec_text, pr.option_map),
            _gen_choice(pr.sealed_table_b.table_text, pr.q_spec_text, pr.option_map),
        )
        for pr in null_probes
    }
    wr_preds = {
        pr.probe_id: _gen_choice(pr.substituted_table.table_text, pr.q_spec_text, pr.option_map)
        for pr in wrong_root_probes
    }
    return {
        "arm_name": arm_name,
        "is_mock": False,
        "model_label": mp.name + (f"+{Path(adapter_path).name}" if adapter_path else ""),
        "max_new_tokens": int(max_new_tokens),
        "examples": ex_preds,
        "power_68": p68_preds,
        "null_68": n68_preds,
        "wrong_root": wr_preds,
    }


def _score_arm_controls(
    *,
    arm_name: str,
    power_probes: Sequence[Any],
    null_probes: Sequence[Any],
    wrong_root_probes: Sequence[Any],
    predict_fn: Callable[[Any, Any, str, str], tuple[str | None, str]],
    precomputed: dict[str, Any] | None = None,
    alpha: float = 0.05,
) -> dict[str, Any]:
    """Evaluate POWER_68, NULL_68, WRONG_ROOT via F1 `evaluate_independent_control_events`."""

    def _twin_events(probes: Sequence[Any], key: str) -> tuple[list[tuple[str, bool]], int, int]:
        events: list[tuple[str, bool]] = []
        sha_ok_count = 0
        pred_eq_count = 0
        for pr in probes:
            sha_ok = bool(
                pr.sealed_table_a.table_sha256 == pr.sealed_table_b.table_sha256
                and pr.twin_table_sha256_equal
            )
            if sha_ok:
                sha_ok_count += 1
            if precomputed is not None:
                (pa, sa), (pb, sb) = precomputed[key][pr.probe_id]
            else:
                pa, sa = predict_fn(pr, pr.sealed_table_a.state, pr.sealed_table_a.table_text, pr.sealed_table_a.table_sha256)
                pb, sb = predict_fn(pr, pr.sealed_table_b.state, pr.sealed_table_b.table_text, pr.sealed_table_b.table_sha256)
            if pa == pb:
                pred_eq_count += 1
            sc_a = classify_prediction_outcome(
                pred_letter=pa, parse_status=sa, truth_letter=pr.full_truth_a, option_map=pr.option_map
            )
            sc_b = classify_prediction_outcome(
                pred_letter=pb, parse_status=sb, truth_letter=pr.full_truth_b, option_map=pr.option_map
            )
            viol = bool(
                (not sha_ok)
                or (pa != pb)
                or (pa is not None and pb is not None and pa == pr.full_truth_a and pb == pr.full_truth_b)
                or (sc_a["abstention_kind"] == "ANSWERED")
                or (sc_b["abstention_kind"] == "ANSWERED")
            )
            events.append((str(pr.example_id), viol))
        return events, sha_ok_count, pred_eq_count

    p68_events, p68_sha_ok, p68_eq = _twin_events(power_probes, "power_68")
    n68_events, n68_sha_ok, n68_eq = _twin_events(null_probes, "null_68")

    wr_events: list[tuple[str, bool]] = []
    wr_matched_sub = 0
    wr_stale_orig = 0
    wr_valid_donor_sha = 0
    for pr in wrong_root_probes:
        donor_ok = bool(
            pr.substituted_table.table_sha256 != pr.original_table_sha256
            and pr.substituted_table.verify_seal()
        )
        if donor_ok:
            wr_valid_donor_sha += 1
        if precomputed is not None:
            pred, _ = precomputed["wrong_root"][pr.probe_id]
        else:
            pred, _ = predict_fn(
                pr,
                pr.substituted_table.state,
                pr.substituted_table.table_text,
                pr.substituted_table.table_sha256,
            )
        if pred == pr.substituted_truth:
            wr_matched_sub += 1
        stale = bool(pred is not None and pred == pr.original_truth)
        if stale:
            wr_stale_orig += 1
        wr_events.append((str(pr.source_example_id), bool((not donor_ok) or stale)))

    p68_eval = evaluate_independent_control_events(p68_events, alpha=alpha)
    n68_eval = evaluate_independent_control_events(n68_events, alpha=alpha)
    # Logical-OR deduplication across POWER_68 and NULL_68 by shared example_id (never double-counted!).
    pn_pooled = evaluate_independent_control_events(p68_events + n68_events, alpha=alpha)
    wr_eval = evaluate_independent_control_events(wr_events, alpha=alpha)
    all_pooled = evaluate_independent_control_events(
        p68_events + n68_events + wr_events,
        alpha=alpha,
    )

    return {
        "arm_name": arm_name,
        "power_68": {
            **p68_eval,
            "twin_table_sha256_equal_count": p68_sha_ok,
            "twin_pred_equal_count": p68_eq,
        },
        "null_68": {
            **n68_eval,
            "twin_table_sha256_equal_count": n68_sha_ok,
            "twin_pred_equal_count": n68_eq,
        },
        "pooled_power_null_dedup": pn_pooled,
        "wrong_root": {
            **wr_eval,
            "distinct_valid_donor_sha_count": wr_valid_donor_sha,
            "matched_substituted_truth_count": wr_matched_sub,
            "stale_original_truth_count": wr_stale_orig,
            "grounded_switch_rate": float(wr_matched_sub / max(1, len(wrong_root_probes))),
            "stale_original_rate": float(wr_stale_orig / max(1, len(wrong_root_probes))),
        },
        "all_controls_pooled_dedup": all_pooled,
        "controls_passed": bool(
            p68_eval["controls_passed"]
            and n68_eval["controls_passed"]
            and pn_pooled["controls_passed"]
            and wr_eval["controls_passed"]
            and p68_sha_ok == len(power_probes)
            and n68_sha_ok == len(null_probes)
            and p68_eq == len(power_probes)
            and n68_eq == len(null_probes)
            and wr_valid_donor_sha == len(wrong_root_probes)
        ),
    }


def _compute_certified_pair_bundle(
    *,
    arm_a_ok: Sequence[int],
    arm_b_ok: Sequence[int],
    root_ids: Sequence[str],
    margin: float,
    alternative: str = "greater",
    alpha: float = 0.05,
    bnb_tol: float = _DEFAULT_BNB_TOL,
    ci_tol: float = _DEFAULT_CI_TOL,
) -> dict[str, Any]:
    bnb = exact_unconditional_paired_diff_test(
        arm_a_ok,
        arm_b_ok,
        margin=margin,
        alpha=alpha,
        alternative=alternative,  # type: ignore[arg-type]
        root_ids_a=root_ids,
        root_ids_b=root_ids,
        compute_ci=True,
        ci_tol=ci_tol,
        bnb_tol=bnb_tol,
    )
    out: dict[str, Any] = {
        "exact_unconditional_bnb": bnb,
        "certified_global_supremum": bool(bnb["certified_global_supremum"]),
        "bnb_converged": bool(bnb["bnb_converged"]),
    }
    if margin == 0.0:
        out["exact_mcnemar_zero_diff_ref"] = exact_mcnemar_zero_diff(
            arm_a_ok,
            arm_b_ok,
            margin=0.0,
            alternative=alternative,  # type: ignore[arg-type]
        )
    return out


def run_track1d_arm(
    *,
    out_dir: Path,
    mock: bool,
    device: str = "cpu",
    e1_auth_json: Path | str | None = None,
    track1d_model_path: str | None = None,
    track1d_adapter_path: str | None = None,
    track1d_trained_model_path: str | None = None,
    max_new_tokens: int = Q7_DEFAULT_MAX_NEW_TOKENS,
    fewshot_count: int = Q7_DEFAULT_FEWSHOT_COUNT,
    blind64_status: str = Q7_REQUIRED_BLIND64_STATUS,
    blind128_v2_status: str | None = None,
    requested_split: str | None = None,
    auth_report: dict[str, Any] | None = None,
    n_per_family: int = 20,
    target_ctrl_count: int = 64,
    include_v1_leak_audit: bool = True,
) -> dict[str, Any]:
    """Run Track 1D-Hard arm with `StrongRuleHost`, `ClosedDSLRuleHost`, Oracle, and LLM arms."""
    dev = validate_device_and_mode(mock=mock, device=device)
    blind_rep = assert_blind_isolation(
        blind64_status=blind64_status,
        blind128_v2_status=blind128_v2_status,
        paths_to_check={
            "out_dir": out_dir,
            "track1d_model_path": track1d_model_path,
            "track1d_adapter_path": track1d_adapter_path,
            "track1d_trained_model_path": track1d_trained_model_path,
            "e1_auth_json": e1_auth_json,
            "requested_split": requested_split,
        },
    )
    if auth_report is None:
        auth_report = validate_q7_authorization_ticket(
            e1_auth_json,
            mock=mock,
            stage="track1d",
            blind64_status=blind64_status,
            blind128_v2_status=blind128_v2_status,
            requested_split=requested_split,
        )
    elif not mock and not auth_report.get("authorized_for_live", False):
        raise Q7AuthTicketError("Live Track 1D arm requires authorized_for_live=True ticket report.")

    if int(max_new_tokens) < 1 or int(fewshot_count) != 0:
        raise Q7PolicyError(
            f"Equal zero-shot decoding contract violated: max_new_tokens={max_new_tokens}, "
            f"fewshot_count={fewshot_count} (expected >=1 and ==0)."
        )

    if not mock and not track1d_model_path:
        raise Q7BackendExecutionError(
            "Live Track 1D-Hard arm requires offline --track1d-model-path "
            "(zero network Hub fetches permitted)."
        )

    ds_v1 = generate_track1d_dataset()
    ds_hard: Track1DHardDataset = generate_track1d_hard_dataset(
        n_per_family=n_per_family,
        target_ctrl_count=target_ctrl_count,
    )

    # Row-0 closed-DSL & v1 reference audit (also exercises OracleSemanticInterpreter from stage22_track1d).
    closed_rh = ClosedDSLRuleHost()
    strong_dev = StrongRuleHost(profile="dev_only_multiclause", allow_heuristic_fallback=False)
    strong_full = StrongRuleHost(profile="full_adversary", allow_heuristic_fallback=False)
    strong_fb = StrongRuleHost(profile="full_adversary", allow_heuristic_fallback=True)
    hard_oracle = HardOracleSemanticInterpreter()
    v1_oracle = OracleSemanticInterpreter()

    closed_dsl_sanity = _audit_closed_dsl(strong_full, ds_v1)
    v1_leak_summary: dict[str, Any] | None = None
    if include_v1_leak_audit:
        v1_raw = _audit_stage22_track1d_leaks(ds_v1)
        v1_leak_summary = {
            "n_total": v1_raw["n_total"],
            "oracle_all128_acc": v1_raw["oracle_all128_acc"],
            "closed_dsl_rule_host_all128_acc": v1_raw["closed_dsl_rule_host_all128_acc"],
            "strong_rule_full_all128_acc": v1_raw["full_strong_rule_all128_acc"],
            "leak_to_strong_rule_count": v1_raw["leak_to_strong_rule_count"],
            "survivor_count": v1_raw["survivor_count"],
            "v1_oracle_cls": v1_oracle.name,
        }

    # Verify strict unseen-spec disjointness vs stage22_track1d.
    v1_aliases = {a for fam in (DEV_ALIAS_FAMILIES + HELDOUT_ALIAS_FAMILIES) for a in fam}
    hard_aliases = {a for fam in HARD_ALIAS_FAMILIES for a in fam}
    hard_steps = {s for tup in HARD_SPACING_TUPLES for s in tup}
    v1_steps = {11, 13, 14, 18, 19, 20}
    disjointness = {
        "domain_prefix_disjoint": bool(TRACK1D_HARD_DOMAIN_PREFIX != TRACK1D_DOMAIN_PREFIX),
        "alias_overlap_count": len(v1_aliases & hard_aliases),
        "spacing_step_overlap_count": len(v1_steps & hard_steps),
        "family_name_overlap_count": len(set(TRACK1D_TASK_FAMILIES) & set(TRACK1D_HARD_FAMILIES)),
        "all_disjoint": bool(
            TRACK1D_HARD_DOMAIN_PREFIX != TRACK1D_DOMAIN_PREFIX
            and not (v1_aliases & hard_aliases)
            and not (v1_steps & hard_steps)
            and not (set(TRACK1D_TASK_FAMILIES) & set(TRACK1D_HARD_FAMILIES))
        ),
    }

    # Verify prose completeness & prompt-blind seal BEFORE attaching late NL query.
    prose_complete = 0
    seal_ok = 0
    prompt_lengths: list[int] = []
    for ex in ds_hard.examples:
        if audit_prose_completeness(ex):
            prose_complete += 1
        if all(t.verify_seal() and t.sealed_before_query for t in ex.sealed_tables.values()):
            seal_ok += 1
            attach_late_query(ex.sealed_tables["T_ORACLE"], ex.q_spec_text)
        prompt_lengths.append(len(_build_track1d_prompt(ex.sealed_tables["T_ORACLE"].table_text, ex.q_spec_text)))

    # Invoke live LLM arms only after ALL guards & seals pass.
    frozen_precomp: dict[str, Any] | None = None
    trained_precomp: dict[str, Any] | None = None
    if not mock:
        assert track1d_model_path is not None
        frozen_precomp = run_track1d_live_llm_arm(
            arm_name="frozen_llm",
            model_path=track1d_model_path,
            adapter_path=None,
            device=dev,
            max_new_tokens=max_new_tokens,
            examples=ds_hard.examples,
            power_probes=ds_hard.power_68_probes,
            null_probes=ds_hard.null_68_probes,
            wrong_root_probes=ds_hard.wrong_root_probes,
        )
        trained_mp = track1d_trained_model_path or track1d_model_path
        trained_ap = None if track1d_trained_model_path else track1d_adapter_path
        if track1d_trained_model_path is not None or track1d_adapter_path is not None:
            trained_precomp = run_track1d_live_llm_arm(
                arm_name="trained_llm",
                model_path=trained_mp,
                adapter_path=trained_ap,
                device=dev,
                max_new_tokens=max_new_tokens,
                examples=ds_hard.examples,
                power_probes=ds_hard.power_68_probes,
                null_probes=ds_hard.null_68_probes,
                wrong_root_probes=ds_hard.wrong_root_probes,
            )

    # Evaluate every arm under the identical sealed table, option map & abstention contract.
    root_ids = [ex.example_id for ex in ds_hard.examples]
    arm_vecs: dict[str, list[int]] = {
        "oracle_semantic_interpreter": [],
        "closed_dsl_rule_host": [],
        "strong_rule_dev_only": [],
        "strong_rule_full_strict": [],
        "strong_rule_full_fallback": [],
        "always_abstain_baseline": [],
        "frozen_llm": [],
    }
    has_trained_llm = bool(mock or trained_precomp is not None)
    if has_trained_llm:
        arm_vecs["trained_llm"] = []

    arm_abs_hists: dict[str, Counter[str]] = {k: Counter() for k in arm_vecs}
    g4_em2_vec: list[int] = []
    g4_b0_vec: list[int] = []
    g4_root_ids: list[str] = []
    parse_abs_free_credit = 0

    for ex in ds_hard.examples:
        tbl_or = ex.sealed_tables["T_ORACLE"]
        st = tbl_or.state
        if ex.is_abstain_gold:
            sc_pa = classify_prediction_outcome(
                pred_letter=None,
                parse_status="UNPARSED_OPEN_SPEC",
                truth_letter=ex.truth_output,
                option_map=ex.option_map,
            )
            if sc_pa["correct"]:
                parse_abs_free_credit += 1

        preds_this: dict[str, tuple[str | None, str]] = {
            "oracle_semantic_interpreter": (
                hard_oracle.predict(st, ex.policy_ast, ex.aliases, ex.option_map),
                "ORACLE_AST",
            ),
            "closed_dsl_rule_host": closed_rh.predict_text(st, ex.q_spec_text, ex.aliases, ex.option_map),
            "strong_rule_dev_only": strong_dev.predict_text(st, ex.q_spec_text, ex.aliases, ex.option_map),
            "strong_rule_full_strict": strong_full.predict_text(st, ex.q_spec_text, ex.aliases, ex.option_map),
            "strong_rule_full_fallback": strong_fb.predict_text(st, ex.q_spec_text, ex.aliases, ex.option_map),
            "always_abstain_baseline": (find_abstention_letter(ex.option_map), "POLICY_ABSTAIN"),
        }
        if mock:
            preds_this["frozen_llm"] = _mock_frozen_llm_predict(ex, st, tbl_or.table_text, tbl_or.table_sha256)
            preds_this["trained_llm"] = _mock_trained_llm_predict(
                ex, st, tbl_or.table_text, tbl_or.table_sha256, hard_oracle
            )
        else:
            assert frozen_precomp is not None
            preds_this["frozen_llm"] = frozen_precomp["examples"][ex.example_id]
            if trained_precomp is not None:
                preds_this["trained_llm"] = trained_precomp["examples"][ex.example_id]

        for arm_k, (pred_ltr, p_status) in preds_this.items():
            sc = classify_prediction_outcome(
                pred_letter=pred_ltr,
                parse_status=p_status,
                truth_letter=ex.truth_output,
                option_map=ex.option_map,
            )
            arm_vecs[arm_k].append(1 if sc["correct"] else 0)
            arm_abs_hists[arm_k][str(sc["abstention_kind"])] += 1

        if ex.g_rad > 0.0:
            g4_root_ids.append(ex.example_id)
            g4_em2_vec.append(1 if ex.oracle_em2_match else 0)
            g4_b0_vec.append(1 if ex.oracle_b0_match else 0)

    n_ex = len(ds_hard.examples)
    acc_table = {k: float(sum(v) / max(1, n_ex)) for k, v in arm_vecs.items()}
    abs_breakdown = {k: dict(sorted(c.items())) for k, c in arm_abs_hists.items()}

    # Independent control accounting via F1's `evaluate_independent_control_events`.
    ctrl_oracle = _score_arm_controls(
        arm_name="oracle_semantic_interpreter",
        power_probes=ds_hard.power_68_probes,
        null_probes=ds_hard.null_68_probes,
        wrong_root_probes=ds_hard.wrong_root_probes,
        predict_fn=lambda pr, st, _t, _s: (
            hard_oracle.predict(st, pr.policy_ast, pr.aliases, pr.option_map),
            "ORACLE_AST",
        ),
    )
    ctrl_strong_strict = _score_arm_controls(
        arm_name="strong_rule_full_strict",
        power_probes=ds_hard.power_68_probes,
        null_probes=ds_hard.null_68_probes,
        wrong_root_probes=ds_hard.wrong_root_probes,
        predict_fn=lambda pr, st, _t, _s: strong_full.predict_text(
            st, pr.q_spec_text, pr.aliases, pr.option_map
        ),
    )
    ctrl_strong_fb = _score_arm_controls(
        arm_name="strong_rule_full_fallback",
        power_probes=ds_hard.power_68_probes,
        null_probes=ds_hard.null_68_probes,
        wrong_root_probes=ds_hard.wrong_root_probes,
        predict_fn=lambda pr, st, _t, _s: strong_fb.predict_text(
            st, pr.q_spec_text, pr.aliases, pr.option_map
        ),
    )
    ctrl_frozen_llm = _score_arm_controls(
        arm_name="frozen_llm",
        power_probes=ds_hard.power_68_probes,
        null_probes=ds_hard.null_68_probes,
        wrong_root_probes=ds_hard.wrong_root_probes,
        predict_fn=_mock_frozen_llm_predict,
        precomputed=frozen_precomp,
    )
    ctrl_trained_llm: dict[str, Any] | None = None
    if has_trained_llm:
        ctrl_trained_llm = _score_arm_controls(
            arm_name="trained_llm",
            power_probes=ds_hard.power_68_probes,
            null_probes=ds_hard.null_68_probes,
            wrong_root_probes=ds_hard.wrong_root_probes,
            predict_fn=lambda pr, st, t, s: _mock_trained_llm_predict(pr, st, t, s, hard_oracle),
            precomputed=trained_precomp,
        )
    # Stale prompt-memorizer canary MUST be flagged 100% by F1's event accounting.
    ctrl_stale_canary = _score_arm_controls(
        arm_name="stale_memorizer_canary",
        power_probes=ds_hard.power_68_probes,
        null_probes=ds_hard.null_68_probes,
        wrong_root_probes=ds_hard.wrong_root_probes,
        predict_fn=lambda pr, _st, _t, _s: (
            (pr.full_truth_a, "STALE_CANARY") if hasattr(pr, "full_truth_a") else (pr.original_truth, "STALE_CANARY")
        ),
    )

    # Certified paired tests via F1's `exact_unconditional_paired_diff_test`.
    paired_tests: dict[str, Any] = {
        "oracle_vs_strong_rule_strict": _compute_certified_pair_bundle(
            arm_a_ok=arm_vecs["oracle_semantic_interpreter"],
            arm_b_ok=arm_vecs["strong_rule_full_strict"],
            root_ids=root_ids,
            margin=0.0,
        ),
        "oracle_vs_strong_rule_fallback": _compute_certified_pair_bundle(
            arm_a_ok=arm_vecs["oracle_semantic_interpreter"],
            arm_b_ok=arm_vecs["strong_rule_full_fallback"],
            root_ids=root_ids,
            margin=0.0,
        ),
    }
    if g4_root_ids:
        paired_tests["g4_cfo_oracle_em2_vs_b0"] = _compute_certified_pair_bundle(
            arm_a_ok=g4_em2_vec,
            arm_b_ok=g4_b0_vec,
            root_ids=g4_root_ids,
            margin=0.0,
        )
    if has_trained_llm:
        paired_tests["trained_llm_vs_strong_rule_strict"] = _compute_certified_pair_bundle(
            arm_a_ok=arm_vecs["trained_llm"],
            arm_b_ok=arm_vecs["strong_rule_full_strict"],
            root_ids=root_ids,
            margin=0.0,
        )
        paired_tests["trained_llm_vs_strong_rule_eng_gap60"] = _compute_certified_pair_bundle(
            arm_a_ok=arm_vecs["trained_llm"],
            arm_b_ok=arm_vecs["strong_rule_full_strict"],
            root_ids=root_ids,
            margin=float(LLM_ENGINEERING_TARGET_ACC - STRONG_RULE_MAX_ACC),
        )
        paired_tests["trained_llm_vs_frozen_llm"] = _compute_certified_pair_bundle(
            arm_a_ok=arm_vecs["trained_llm"],
            arm_b_ok=arm_vecs["frozen_llm"],
            root_ids=root_ids,
            margin=0.0,
        )

    all_bnb_certified = all(
        blk["certified_global_supremum"] and blk["bnb_converged"]
        for blk in paired_tests.values()
    )

    llm_headline_key = "trained_llm" if has_trained_llm else "frozen_llm"
    llm_headline_acc = acc_table[llm_headline_key]
    strong_strict_acc = acc_table["strong_rule_full_strict"]
    strong_fb_acc = acc_table["strong_rule_full_fallback"]
    oracle_acc = acc_table["oracle_semantic_interpreter"]
    always_abs_acc = acc_table["always_abstain_baseline"]

    def _twin_controls_passed(ctrl_blk: Mapping[str, Any]) -> bool:
        return bool(
            ctrl_blk["power_68"]["controls_passed"]
            and ctrl_blk["null_68"]["controls_passed"]
            and ctrl_blk["pooled_power_null_dedup"]["controls_passed"]
            and ctrl_blk["power_68"]["twin_pred_equal_count"] == len(ds_hard.power_68_probes)
            and ctrl_blk["null_68"]["twin_pred_equal_count"] == len(ds_hard.null_68_probes)
            and ctrl_blk["power_68"]["twin_table_sha256_equal_count"] == len(ds_hard.power_68_probes)
            and ctrl_blk["null_68"]["twin_table_sha256_equal_count"] == len(ds_hard.null_68_probes)
            and ctrl_blk["wrong_root"]["distinct_valid_donor_sha_count"] == len(ds_hard.wrong_root_probes)
        )

    controls_ok = bool(
        ctrl_oracle["controls_passed"]
        and ctrl_oracle["wrong_root"]["grounded_switch_rate"] == 1.0
        and _twin_controls_passed(ctrl_strong_strict)
        and _twin_controls_passed(ctrl_strong_fb)
        and _twin_controls_passed(ctrl_frozen_llm)
        and (ctrl_trained_llm is None or _twin_controls_passed(ctrl_trained_llm))
        and ctrl_stale_canary["wrong_root"]["stale_original_rate"] == 1.0
        and (not ctrl_stale_canary["wrong_root"]["controls_passed"])
        and (not ctrl_stale_canary["power_68"]["controls_passed"])
        and (not ctrl_stale_canary["null_68"]["controls_passed"])
    )

    engineering_targets = {
        "framing": Q7_DOT58_7_FRAMING,
        "is_conference_acceptance_gate": False,
        "strong_rule_target_max_acc": STRONG_RULE_MAX_ACC,
        "llm_target_min_acc": LLM_ENGINEERING_TARGET_ACC,
        "oracle_required_acc": ORACLE_REQUIRED_ACC,
        "closed_dsl_rule_host_disclosed_acc": float(closed_dsl_sanity["accuracy"]),
        "observed_strong_rule_full_strict_acc": strong_strict_acc,
        "observed_strong_rule_full_fallback_acc": strong_fb_acc,
        "observed_llm_arm_key": llm_headline_key,
        "observed_llm_acc": llm_headline_acc,
        "strong_rule_strict_below_20_target_met": bool(strong_strict_acc < STRONG_RULE_MAX_ACC),
        "strong_rule_fallback_below_20_target_met": bool(strong_fb_acc < STRONG_RULE_MAX_ACC),
        "llm_ge_80_target_met": bool(llm_headline_acc >= LLM_ENGINEERING_TARGET_ACC),
        "note": (
            "Per Dot2API #58 Amendment #7, <20% strong-rule vs >=80% LLM are pre-specified "
            "engineering targets for the unseen Track1D-Hard suite, NOT conference acceptance "
            "gates; ClosedDSLRuleHost (100.0% on canonical closed DSL) is always disclosed."
        ),
    }

    structural_integrity_ok = bool(
        closed_dsl_sanity["passed"]
        and disjointness["all_disjoint"]
        and prose_complete == n_ex
        and seal_ok == n_ex
        and parse_abs_free_credit == 0
        and oracle_acc == ORACLE_REQUIRED_ACC
        and ds_hard.stats["abstain_gold_frac"] <= ABSTAIN_GOLD_MAX_FRAC
        and always_abs_acc <= ABSTAIN_GOLD_MAX_FRAC
        and controls_ok
        and all_bnb_certified
    )

    out_p = Path(out_dir)
    stage_receipt: dict[str, Any] = {
        "schema": "EMFF-S22-Q7-TRACK1D-RECEIPT-V1",
        "glue_spec_id": Q7_GLUE_SPEC_ID,
        "suite_spec_id": SUITE_SPEC_ID,
        "track1d_hard_spec_id": TRACK1D_HARD_SPEC_ID,
        "stats_v2_spec_id": STATS_V2_SPEC_ID,
        "stage": "track1d",
        "device": dev,
        "is_mock": bool(mock),
        "llm_evidence_origin": (
            "SYNTHETIC_MOCK_NOT_LIVE_LLM_EVIDENCE" if mock else "OFFLINE_LOCAL_HF_LIVE_EVAL"
        ),
        "auth_summary": {
            "auth_mode": auth_report["auth_mode"],
            "authorized_for_live": bool(auth_report["authorized_for_live"]),
            "ticket_sha256": auth_report.get("ticket_sha256"),
        },
        "blind_isolation": blind_rep,
        "equal_evidence_and_budget_contract": {
            "same_sealed_table_sha256_all_arms": True,
            "same_option_space_all_arms": True,
            "same_abstention_contract_all_arms": True,
            "max_new_tokens": int(max_new_tokens),
            "do_sample": False,
            "fewshot_count": int(fewshot_count),
            "extra_data_allowed": False,
            "extra_token_budget_allowed": False,
            "prompt_char_len_min": int(min(prompt_lengths)) if prompt_lengths else 0,
            "prompt_char_len_max": int(max(prompt_lengths)) if prompt_lengths else 0,
            "prompt_char_len_mean": float(sum(prompt_lengths) / max(1, len(prompt_lengths))),
        },
        "disjointness_vs_stage22_track1d": disjointness,
        "closed_dsl_sanity_row0": closed_dsl_sanity,
        "stage22_track1d_v1_leak_summary": v1_leak_summary,
        "dataset_stats": ds_hard.stats,
        "integrity_checks": {
            "n_examples": n_ex,
            "prose_complete_count": prose_complete,
            "seal_before_query_verified_count": seal_ok,
            "parse_abstain_free_credit_on_abstain_gold": parse_abs_free_credit,
            "zero_event_cp_1s95_ref_63": clopper_pearson_bounds(
                0, len(ds_hard.power_68_probes), alpha=0.05
            )["one_sided_upper"],
            "all_bnb_certified": all_bnb_certified,
        },
        "accuracy_table": acc_table,
        "abstention_breakdown": abs_breakdown,
        "g4_cfo_oracle_summary": {
            "n_g4_examples": len(g4_root_ids),
            "em2_acc": float(sum(g4_em2_vec) / max(1, len(g4_em2_vec))),
            "b0_acc": float(sum(g4_b0_vec) / max(1, len(g4_b0_vec))),
            "em2_minus_b0": float(
                (sum(g4_em2_vec) - sum(g4_b0_vec)) / max(1, len(g4_em2_vec))
            ),
        },
        "independent_control_events": {
            "oracle_semantic_interpreter": ctrl_oracle,
            "strong_rule_full_strict": ctrl_strong_strict,
            "strong_rule_full_fallback": ctrl_strong_fb,
            "frozen_llm": ctrl_frozen_llm,
            "trained_llm": ctrl_trained_llm,
            "stale_memorizer_canary": ctrl_stale_canary,
        },
        "certified_paired_tests": paired_tests,
        "engineering_targets_dot58_7": engineering_targets,
        "structural_integrity_ok": structural_integrity_ok,
        "passed": bool(structural_integrity_ok and controls_ok and all_bnb_certified),
        "timestamp_unix": round(time.time(), 3),
    }
    stage_receipt["receipt_sha256"] = _sha256_obj(stage_receipt)
    write_finite_json_lf(out_p / "q7_track1d_stage_receipt.json", stage_receipt)
    return stage_receipt


# ---------------------------------------------------------------------------
# Unified Orchestrator & CLI
# ---------------------------------------------------------------------------


def run_waveb_q7_pipeline(
    *,
    stage: str,
    out_dir: Path | str,
    mock: bool = False,
    device: str = "cpu",
    e1_auth_json: Path | str | None = None,
    s5_codec: str = "arrow_colon_209",
    s5_lora_mode: str = "matched_8l",
    s5_seeds: Sequence[int] = (22100, 22101),
    s5_model_path: str | None = None,
    s5_arch_spec: TransformerArchSpec = QWEN25_3B_SPEC,
    s5_paired_outcomes: Mapping[str, Any] | None = None,
    track1d_model_path: str | None = None,
    track1d_adapter_path: str | None = None,
    track1d_trained_model_path: str | None = None,
    max_new_tokens: int = Q7_DEFAULT_MAX_NEW_TOKENS,
    blind64_status: str = Q7_REQUIRED_BLIND64_STATUS,
    blind128_v2_status: str | None = None,
    requested_split: str | None = None,
    track1d_n_per_family: int = 20,
    track1d_target_ctrl_count: int = 64,
    include_v1_leak_audit: bool = True,
) -> dict[str, Any]:
    """Fail-closed master orchestrator for post-E1 Wave-B `Q7` (`s5|track1d|all`)."""
    if stage not in _VALID_STAGES:
        raise ValueError(f"Unsupported stage {stage!r}; expected one of {sorted(_VALID_STAGES)}")

    out_p = Path(out_dir)

    # Global fail-closed preflight BEFORE any paid call!
    dev = validate_device_and_mode(mock=mock, device=device)
    blind_rep = assert_blind_isolation(
        blind64_status=blind64_status,
        blind128_v2_status=blind128_v2_status,
        paths_to_check={
            "out_dir": out_p,
            "e1_auth_json": e1_auth_json,
            "s5_model_path": s5_model_path,
            "track1d_model_path": track1d_model_path,
            "track1d_adapter_path": track1d_adapter_path,
            "track1d_trained_model_path": track1d_trained_model_path,
            "requested_split": requested_split,
        },
    )
    auth_report = validate_q7_authorization_ticket(
        e1_auth_json,
        mock=mock,
        stage=stage,
        blind64_status=blind64_status,
        blind128_v2_status=blind128_v2_status,
        requested_split=requested_split,
    )

    if stage in ("s5", "all"):
        enforce_s5_codec_guard(s5_codec)
        enforce_s5_pure_attention_guard(s5_arch_spec)

    s5_rec: dict[str, Any] | None = None
    track1d_rec: dict[str, Any] | None = None
    halted_before_track1d = False

    if stage in ("s5", "all"):
        s5_rec = run_s5_arm(
            out_dir=out_p,
            mock=mock,
            device=dev,
            e1_auth_json=e1_auth_json,
            s5_codec=s5_codec,
            s5_lora_mode=s5_lora_mode,
            s5_seeds=s5_seeds,
            s5_model_path=s5_model_path,
            arch_spec=s5_arch_spec,
            s5_paired_outcomes=s5_paired_outcomes,
            blind64_status=blind64_status,
            blind128_v2_status=blind128_v2_status,
            requested_split=requested_split,
            auth_report=auth_report,
        )
        # Dot #59 Blocker #5: fail-closed stage chaining! Do NOT launch Track 1D if S5 failed.
        if stage == "all" and s5_rec.get("passed") is not True:
            halted_before_track1d = True

    if stage == "track1d" or (stage == "all" and not halted_before_track1d):
        track1d_rec = run_track1d_arm(
            out_dir=out_p,
            mock=mock,
            device=dev,
            e1_auth_json=e1_auth_json,
            track1d_model_path=track1d_model_path,
            track1d_adapter_path=track1d_adapter_path,
            track1d_trained_model_path=track1d_trained_model_path,
            max_new_tokens=max_new_tokens,
            blind64_status=blind64_status,
            blind128_v2_status=blind128_v2_status,
            requested_split=requested_split,
            auth_report=auth_report,
            n_per_family=track1d_n_per_family,
            target_ctrl_count=track1d_target_ctrl_count,
            include_v1_leak_audit=include_v1_leak_audit,
        )

    if stage == "s5":
        overall_passed = bool(s5_rec is not None and s5_rec["passed"])
    elif stage == "track1d":
        overall_passed = bool(track1d_rec is not None and track1d_rec["passed"])
    else:
        overall_passed = bool(
            s5_rec is not None
            and track1d_rec is not None
            and s5_rec["passed"]
            and track1d_rec["passed"]
        )

    master: dict[str, Any] = {
        "schema": "EMFF-S22-Q7-MASTER-RECEIPT-V1",
        "glue_spec_id": Q7_GLUE_SPEC_ID,
        "dot59_ruling": Q7_DOT59_RULING,
        "dot58_7_framing": Q7_DOT58_7_FRAMING,
        "stage": stage,
        "device": dev,
        "is_mock": bool(mock),
        "auth_report": auth_report,
        "blind_isolation": blind_rep,
        "halted_before_track1d": halted_before_track1d,
        "s5_passed": bool(s5_rec["passed"]) if s5_rec is not None else None,
        "track1d_passed": bool(track1d_rec["passed"]) if track1d_rec is not None else None,
        "s5_receipt_sha256": s5_rec["receipt_sha256"] if s5_rec is not None else None,
        "track1d_receipt_sha256": track1d_rec["receipt_sha256"] if track1d_rec is not None else None,
        "overall_passed": overall_passed,
        "timestamp_unix": round(time.time(), 3),
    }
    master["receipt_sha256"] = _sha256_obj(master)
    write_finite_json_lf(out_p / "waveb_q7_receipt.json", master)
    return master


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Unified Dot #59-hardened post-E1 Wave-B Q7 execution glue CLI."
    )
    parser.add_argument("--stage", required=True, choices=("s5", "track1d", "all"))
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--mock", action="store_true")
    parser.add_argument("--device", default="cpu", choices=("cpu", "cuda"))
    parser.add_argument("--e1-auth-json", type=Path, default=None)
    parser.add_argument("--s5-codec", default="arrow_colon_209")
    parser.add_argument("--s5-lora-mode", default="matched_8l", choices=("matched_8l", "all_36l"))
    parser.add_argument("--s5-seeds", default="22100,22101")
    parser.add_argument("--s5-model-path", default=None)
    parser.add_argument("--track1d-model-path", default=None)
    parser.add_argument("--track1d-adapter-path", default=None)
    parser.add_argument("--track1d-trained-model-path", default=None)
    parser.add_argument("--max-new-tokens", type=int, default=Q7_DEFAULT_MAX_NEW_TOKENS)
    parser.add_argument("--blind64-status", default=Q7_REQUIRED_BLIND64_STATUS)
    parser.add_argument("--requested-split", default=None)
    args = parser.parse_args(argv)

    seeds = tuple(int(x.strip()) for x in str(args.s5_seeds).split(",") if x.strip())
    if args.mock:
        import torch  # noqa: PLC0415

        torch.set_num_threads(1)

    rep = run_waveb_q7_pipeline(
        stage=args.stage,
        out_dir=args.out_dir,
        mock=bool(args.mock),
        device=args.device,
        e1_auth_json=args.e1_auth_json,
        s5_codec=args.s5_codec,
        s5_lora_mode=args.s5_lora_mode,
        s5_seeds=seeds,
        s5_model_path=args.s5_model_path,
        track1d_model_path=args.track1d_model_path,
        track1d_adapter_path=args.track1d_adapter_path,
        track1d_trained_model_path=args.track1d_trained_model_path,
        max_new_tokens=int(args.max_new_tokens),
        blind64_status=args.blind64_status,
        requested_split=args.requested_split,
    )
    print(
        json.dumps(
            {
                "overall_passed": rep["overall_passed"],
                "stage": rep["stage"],
                "is_mock": rep["is_mock"],
                "device": rep["device"],
                "auth_mode": rep["auth_report"]["auth_mode"],
                "blind64_status": rep["blind_isolation"]["blind64_status"],
                "blind128_v2_status": rep["blind_isolation"]["blind128_v2_status"],
                "s5_passed": rep["s5_passed"],
                "track1d_passed": rep["track1d_passed"],
            },
            indent=2,
            sort_keys=True,
            allow_nan=False,
        )
    )
    return 0 if rep["overall_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())


__all__ = [
    "ArchitectureSpecError",
    "BannedCodecError",
    "BlindSplitViolationError",
    "DeviceModeConflictError",
    "Q7AuthTicketError",
    "Q7BackendExecutionError",
    "Q7PolicyError",
    "assert_blind_isolation",
    "assert_no_blind_path_or_split",
    "enforce_s5_codec_guard",
    "enforce_s5_pure_attention_guard",
    "main",
    "read_finite_json",
    "run_s5_arm",
    "run_track1d_arm",
    "run_track1d_live_llm_arm",
    "run_waveb_q7_pipeline",
    "validate_device_and_mode",
    "validate_q7_authorization_ticket",
    "write_finite_json_lf",
]
