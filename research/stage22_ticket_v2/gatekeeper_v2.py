"""Fail-closed Stage 22 Dot2API #58 Gatekeeper V2 & E1 Six-Package Verifier.

Implements:
- Strict V2 ticket validation (rejects V1, null thresholds, NaN/Infinity, drift).
- `T_ORACLE` dual gate (`0/5 dB >= 58/64` AND within `<= 3/64` of matched-root `10 dB`).
- `A-S1` strict 6-condition INTERSECTION (`PASS_SIGNAL_GROUNDED`; `FORMAT_INIT_ONLY`
  emits ZERO downstream eligibility token).
- `A-D0R` 3-seed gate (`sum >= 44/48`, `min >= 13/16`, `B|gold_A >= 15/16` per seed x
  intervention `{T1, T2, T12}`, `|flip_ce - clean_ce| <= 0.25`, `T12` dual-flip check,
  explicit shared-root non-independence caveat).
- `A-S2` engineering veto gate (`DEV_ONLY` lock on `a_s2_val64`, `A-D0R` isolation).
- `confirm128` single frozen comparison lock & `V1 blind64` vs `V2 blind` isolation.
- E1 Package #2 role & parent-root disjointness data ledger verifier.
- HMAC-SHA256 downstream launch-ticket issuer & forged-ticket verifier.
- E1 Six-Package completeness verifier (`HOLD_E1 / HOLD_BLIND` if ANY package missing).
"""
from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import hmac
import json
import math
import re
from typing import Any

from . import (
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
    CONFIRM128_SPLIT,
    DEV_VAL64_SPLIT,
    DOT58_POISON_PILL_IDS,
    E1_HOLD_VERDICT,
    E1_READY_VERDICT,
    E1_SIX_PACKAGE_KEYS,
    LEDGER_ALLOWED_ROLES,
    LEDGER_DATA_OBJECT_ROLES,
    ONE_BT_CLEAN_NI_PUB128_LB_GT,
    ONE_BT_DEGRADED_DELTA_LB_GT,
    PUB128_SPLIT,
    REGRESSION_ENG8_SPLIT,
    S22_TICKET_V2_LAUNCH_SCHEMA,
    SPENT_CONFIRM32_SPLIT,
    T_ORACLE_DENOM,
    T_ORACLE_MAX_DROP_VS_MATCHED_10DB,
    T_ORACLE_MIN_ABS_0DB,
    T_ORACLE_MIN_ABS_5DB,
    T_ORACLE_REQUIRED_SNRS_DB,
    V1_ARCHIVED_BASELINE_CODEC,
    V1_BLIND_SPLIT,
    V1_SUFFIX_VERSION,
    V2_1_ALL_CANDIDATE_CODECS,
    V2_BLIND_SPLIT,
    V2_CANDIDATE_CODECS,
    V2_OPTIONAL_CLASH_CHECK_CODECS,
    V2_SUFFIX_VERSION,
)
from .build_ticket_v2 import (
    compute_ticket_v2_sha256,
    validate_ticket_v2_obj,
)

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_ALLOWED_LAUNCH_STAGES = frozenset({"a_d0r", "a_s2", "one_bt", "e1_blind_unseal"})
_FORBIDDEN_LAUNCH_VERDICTS = frozenset({
    A_S1_FORMAT_ONLY_STATUS,
    A_S1_DIAG_BRANCH_STATUS,
    A_S1_FAIL_INTEGRITY_STATUS,
    A_S1_VACUOUS_EQUIV_STATUS,
    E1_HOLD_VERDICT,
    "STOP_ADDRESS",
    "STOP_ARITHMETIC",
    "STOP_OPTION_MAP",
    "STOP_FORMAT",
    "STOP_IMPLEMENTATION",
})


def _is_exact_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_finite_real(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val))


def _is_hex64(val: Any) -> bool:
    return isinstance(val, str) and bool(_HEX64_RE.fullmatch(val))


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode("utf-8")


def _scan_nonfinite(obj: Any, ctx: str = "payload") -> list[str]:
    errs: list[str] = []
    if isinstance(obj, bool) or obj is None or isinstance(obj, (str, int)):
        return errs
    if isinstance(obj, float):
        if not math.isfinite(obj):
            errs.append(f"NON_FINITE:{ctx}")
        return errs
    if isinstance(obj, dict):
        for k, v in obj.items():
            errs.extend(_scan_nonfinite(v, f"{ctx}.{k}"))
        return errs
    if isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            errs.extend(_scan_nonfinite(v, f"{ctx}[{idx}]"))
        return errs
    return errs


@dataclass(frozen=True)
class GateDecision:
    """Structured fail-closed decision emitted by every V2 gate evaluator."""

    gate_name: str
    passed: bool
    status: str
    downstream_eligible: bool
    reasons: tuple[str, ...] = ()
    equivariance_status: str = ""
    launch_ticket: dict[str, Any] | None = None
    details: dict[str, Any] = field(default_factory=dict)


# ---------------------------------------------------------------------------
# 1. T12 Dual-Flip + Answer-Change + Legality Verifier
# ---------------------------------------------------------------------------

def validate_t12_items(items: Any) -> tuple[bool, list[str]]:
    """Verify every T12 item truly flips both slots, changes the gold answer, and stays legal."""
    errs: list[str] = []
    if not isinstance(items, list) or len(items) == 0:
        return False, ["T12_ITEMS_MISSING_OR_EMPTY"]
    for idx, item in enumerate(items):
        if not isinstance(item, dict):
            errs.append(f"T12_ITEM_{idx}_NOT_DICT")
            continue
        if item.get("is_legal") is not True:
            errs.append(f"T12_ITEM_{idx}_ILLEGAL")
        if item.get("slot_a_flipped") is not True or item.get("slot_b_flipped") is not True:
            errs.append(f"T12_ITEM_{idx}_NOT_DUAL_FLIP")
        before_pair = item.get("before_pair")
        after_pair = item.get("after_pair")
        if (
            not isinstance(before_pair, (list, tuple))
            or not isinstance(after_pair, (list, tuple))
            or len(before_pair) != 2
            or len(after_pair) != 2
        ):
            errs.append(f"T12_ITEM_{idx}_PAIR_WITNESS_MISSING")
        else:
            if before_pair[0] == after_pair[0] or before_pair[1] == after_pair[1]:
                errs.append(f"T12_ITEM_{idx}_SINGLE_OR_ZERO_FLIP_DETECTED")
        if item.get("gold_answer_changed") is not True:
            errs.append(f"T12_ITEM_{idx}_ANSWER_FLAG_FALSE")
        before_ans = item.get("before_gold_option")
        after_ans = item.get("after_gold_option")
        if (
            not isinstance(before_ans, str)
            or not isinstance(after_ans, str)
            or not before_ans
            or not after_ans
            or before_ans == after_ans
        ):
            errs.append(f"T12_ITEM_{idx}_GOLD_ANSWER_UNCHANGED_OR_INVALID")
    return len(errs) == 0, errs


# ---------------------------------------------------------------------------
# 2. Sealed-Table & Matched-Root Integrity Verifier
# ---------------------------------------------------------------------------

def verify_sealed_table_integrity(record: Any, *, is_compact_codec: bool) -> tuple[bool, list[str]]:
    """Verify sealed table hash against raw bytes, separate compact prompt hash, and matched roots."""
    if not isinstance(record, dict):
        return False, ["SEALED_TABLE_RECORD_NOT_DICT"]
    errs = _scan_nonfinite(record, "sealed_table")
    if errs:
        return False, errs

    raw_bytes = record.get("canonical_table_bytes")
    if isinstance(raw_bytes, str):
        raw_bytes = raw_bytes.encode("utf-8")
    recorded_sha = record.get("canonical_table_sha256")
    if not isinstance(raw_bytes, (bytes, bytearray)) or len(raw_bytes) == 0:
        errs.append("MISSING_CANONICAL_TABLE_BYTES")
    elif not _is_hex64(recorded_sha):
        errs.append("INVALID_CANONICAL_TABLE_SHA256")
    else:
        actual_sha = hashlib.sha256(bytes(raw_bytes)).hexdigest()
        if not hmac.compare_digest(actual_sha, recorded_sha):
            errs.append("TAMPERED_SEALED_TABLE_SHA256_MISMATCH")

    if record.get("verify_seal_ok") is not True:
        errs.append("SEAL_VERIFICATION_FLAG_FALSE")

    if is_compact_codec:
        prompt_sha = record.get("compact_prompt_sha256")
        if not _is_hex64(prompt_sha):
            errs.append("MISSING_OR_INVALID_COMPACT_PROMPT_SHA256")
        elif _is_hex64(recorded_sha) and prompt_sha == recorded_sha:
            errs.append("COMPACT_PROMPT_SHA256_COLLAPSED_INTO_CANONICAL_TABLE_SHA256")

    c_root = record.get("clean_root_id")
    d_root = record.get("degraded_root_id")
    if not isinstance(c_root, str) or not isinstance(d_root, str) or not c_root or c_root != d_root:
        errs.append("WRONG_OR_MISMATCHED_ROOT_ID")

    c_aliases = record.get("clean_aliases")
    d_aliases = record.get("degraded_aliases")
    if not isinstance(c_aliases, (list, tuple)) or not isinstance(d_aliases, (list, tuple)) or not c_aliases:
        errs.append("MISSING_ALIASES")
    elif list(c_aliases) != list(d_aliases):
        errs.append("MISMATCHED_ALIASES_BETWEEN_CLEAN_AND_DEGRADED")

    return len(errs) == 0, errs


# ---------------------------------------------------------------------------
# 3. Token / EOS Integrity Verifier
# ---------------------------------------------------------------------------

def verify_token_eos_integrity(payload: Any) -> tuple[bool, list[str]]:
    """Verify tokenization, exact lengths (reject empty lens!), legal characters, and EOS."""
    if not isinstance(payload, dict):
        return False, ["TOKEN_EOS_PAYLOAD_NOT_DICT"]
    errs = _scan_nonfinite(payload, "token_eos")
    if errs:
        return False, errs
    lens = payload.get("token_lens")
    if not isinstance(lens, list) or len(lens) == 0 or not all(_is_exact_int(x) and x > 0 for x in lens):
        errs.append("EMPTY_OR_INVALID_TOKEN_LENS")
    if payload.get("token_len_ok") is not True:
        errs.append("TOKEN_LEN_CHECK_FAILED")
    if payload.get("eos_ok") is not True:
        errs.append("EOS_CHECK_FAILED")
    bad_eos = payload.get("bad_eos_count")
    if not _is_exact_int(bad_eos) or bad_eos != 0:
        errs.append("BAD_EOS_COUNT_NONZERO_OR_INVALID")
    illegal_chars = payload.get("illegal_char_count")
    if not _is_exact_int(illegal_chars) or illegal_chars != 0:
        errs.append("ILLEGAL_CHAR_COUNT_NONZERO_OR_INVALID")
    return len(errs) == 0, errs


# ---------------------------------------------------------------------------
# 4. T_ORACLE Dual Gate (Dot2API #58 Amendment #1)
# ---------------------------------------------------------------------------

def evaluate_t_oracle_dual_gate(payload: Any) -> GateDecision:
    """Enforce BOTH abs >= 58/64 AND drop vs matched-root 10 dB <= 3/64 on 0 dB and 5 dB."""
    if not isinstance(payload, dict):
        return GateDecision("t_oracle_dual_gate", False, "FAIL_INTEGRITY", False, ("PAYLOAD_NOT_DICT",))
    nf = _scan_nonfinite(payload, "t_oracle")
    if nf:
        return GateDecision("t_oracle_dual_gate", False, "FAIL_INTEGRITY", False, tuple(nf))

    errs: list[str] = []
    codec = payload.get("codec_name")
    if not isinstance(codec, str) or not codec:
        errs.append("MISSING_CODEC_NAME")
    elif codec in ARCHIVED_NEG_CTRL_CODECS:
        errs.append(f"CODEC_BLOCKED_FROM_1BT_NEG_CTRL_ONLY:{codec}")

    snrs = payload.get("snrs")
    if not isinstance(snrs, dict):
        return GateDecision("t_oracle_dual_gate", False, "FAIL_INTEGRITY", False, (*errs, "MISSING_SNRS_DICT"))

    parsed_hits: dict[int, int] = {}
    root_sets: dict[int, set[str]] = {}
    for snr in T_ORACLE_REQUIRED_SNRS_DB:
        key = str(snr)
        entry = snrs.get(key)
        if not isinstance(entry, dict):
            errs.append(f"MISSING_SNR_{key}DB")
            continue
        denom = entry.get("denominator")
        root_ids = entry.get("root_ids")
        correct_flags = entry.get("correct_flags")
        if not _is_exact_int(denom) or denom != T_ORACLE_DENOM:
            errs.append(f"TAMPERED_DENOM_SNR_{key}DB:{denom!r}")
            continue
        if not isinstance(root_ids, list) or len(root_ids) != T_ORACLE_DENOM:
            errs.append(f"INVALID_ROOT_IDS_LEN_SNR_{key}DB")
            continue
        if not all(isinstance(r, str) and len(r) > 0 for r in root_ids) or len(set(root_ids)) != T_ORACLE_DENOM:
            errs.append(f"INVALID_OR_DUPLICATE_ROOT_IDS_SNR_{key}DB")
            continue
        if not isinstance(correct_flags, list) or len(correct_flags) != T_ORACLE_DENOM:
            errs.append(f"INVALID_CORRECT_FLAGS_SNR_{key}DB")
            continue
        if not all(isinstance(f, bool) for f in correct_flags):
            errs.append(f"NON_BOOL_CORRECT_FLAG_SNR_{key}DB")
            continue
        for metric_k in (
            "physical_oracle_table_accuracy",
            "serializer_value_fidelity",
            "host_free_paired_root_accuracy_under_oracle_table",
        ):
            mv = entry.get(metric_k)
            if not _is_finite_real(mv) or not (0.0 <= float(mv) <= 1.0):
                errs.append(f"MISSING_OR_INVALID_{metric_k.upper()}_SNR_{key}DB")
        hits = sum(1 for f in correct_flags if f)
        declared_hits = entry.get("correct_count")
        if not _is_exact_int(declared_hits) or declared_hits != hits:
            errs.append(f"CORRECT_COUNT_MISMATCH_SNR_{key}DB:{declared_hits!r}!={hits}")
            continue
        parsed_hits[snr] = hits
        root_sets[snr] = set(root_ids)

    if len(root_sets) == len(T_ORACLE_REQUIRED_SNRS_DB):
        if not (root_sets[0] == root_sets[5] == root_sets[10]):
            errs.append("UNMATCHED_ROOT_IDS_ACROSS_SNRS")

    if errs:
        return GateDecision("t_oracle_dual_gate", False, "FAIL_INTEGRITY", False, tuple(errs))

    h0, h5, h10 = parsed_hits[0], parsed_hits[5], parsed_hits[10]
    min_req_0 = max(T_ORACLE_MIN_ABS_0DB, h10 - T_ORACLE_MAX_DROP_VS_MATCHED_10DB)
    min_req_5 = max(T_ORACLE_MIN_ABS_5DB, h10 - T_ORACLE_MAX_DROP_VS_MATCHED_10DB)
    gate_reasons: list[str] = []
    if h0 < T_ORACLE_MIN_ABS_0DB:
        gate_reasons.append(f"0DB_BELOW_ABS_FLOOR:{h0}/{T_ORACLE_DENOM}<{T_ORACLE_MIN_ABS_0DB}")
    if (h10 - h0) > T_ORACLE_MAX_DROP_VS_MATCHED_10DB:
        gate_reasons.append(f"0DB_DROP_EXCEEDS_3_VS_10DB:{h10}-{h0}={h10 - h0}>{T_ORACLE_MAX_DROP_VS_MATCHED_10DB}")
    if h5 < T_ORACLE_MIN_ABS_5DB:
        gate_reasons.append(f"5DB_BELOW_ABS_FLOOR:{h5}/{T_ORACLE_DENOM}<{T_ORACLE_MIN_ABS_5DB}")
    if (h10 - h5) > T_ORACLE_MAX_DROP_VS_MATCHED_10DB:
        gate_reasons.append(f"5DB_DROP_EXCEEDS_3_VS_10DB:{h10}-{h5}={h10 - h5}>{T_ORACLE_MAX_DROP_VS_MATCHED_10DB}")

    passed = len(gate_reasons) == 0
    return GateDecision(
        gate_name="t_oracle_dual_gate",
        passed=passed,
        status="PASS_T_ORACLE_DUAL_GATE" if passed else "FAIL_T_ORACLE_DUAL_GATE",
        downstream_eligible=passed,
        reasons=tuple(gate_reasons),
        details={
            "codec_name": codec,
            "hits_0db": h0,
            "hits_5db": h5,
            "hits_10db": h10,
            "min_required_0db": min_req_0,
            "min_required_5db": min_req_5,
            "drop_0db_vs_10db": h10 - h0,
            "drop_5db_vs_10db": h10 - h5,
            "denominator": T_ORACLE_DENOM,
        },
    )


# ---------------------------------------------------------------------------
# 5. A-S1 Strict 6-Condition INTERSECTION Gate (Dot2API #58 Amendment #3)
# ---------------------------------------------------------------------------

def evaluate_a_s1_gate(payload: Any) -> GateDecision:
    """Enforce integrity prerequisites + strict 6-condition INTERSECTION for PASS_SIGNAL_GROUNDED.

    `FORMAT_INIT_ONLY` (and any diagnostic format-init branch) ALWAYS emits
    `downstream_eligible=False` and `launch_ticket=None`.
    """
    if not isinstance(payload, dict):
        return GateDecision(
            "a_s1_gate", False, A_S1_FAIL_INTEGRITY_STATUS, False,
            ("PAYLOAD_NOT_DICT",), equivariance_status=A_S1_VACUOUS_EQUIV_STATUS,
        )
    nf = _scan_nonfinite(payload, "a_s1")
    if nf:
        return GateDecision(
            "a_s1_gate", False, A_S1_FAIL_INTEGRITY_STATUS, False,
            tuple(nf), equivariance_status=A_S1_VACUOUS_EQUIV_STATUS,
        )

    integrity_errs: list[str] = []
    required_keys = (
        "codec_name",
        "legal_outputs_ok",
        "no_leakage",
        "bypass_max_abs_diff",
        "cache_intact_all",
        "power68_strict_hits",
        "power68_denom",
        "power68_twin_cache_identical",
        "null68_strict_hits",
        "null68_denom",
        "null68_twin_cache_identical",
        "token_eos",
        "drop_definition",
        "logit_delta_definition",
        "full_acc",
        "shuffle_acc",
        "drop",
        "gold_logit_delta",
        "same_pred_despite_shuffle_rate",
        "phase_correct",
        "phase_denom",
        "strict_pair_correct",
        "strict_pair_denom",
        "tail16_single_ans",
    )
    for k in required_keys:
        if k not in payload or payload[k] is None:
            integrity_errs.append(f"MISSING_FIELD:{k}")
    if integrity_errs:
        return GateDecision(
            "a_s1_gate", False, A_S1_FAIL_INTEGRITY_STATUS, False,
            tuple(integrity_errs), equivariance_status=A_S1_VACUOUS_EQUIV_STATUS,
        )

    if payload["legal_outputs_ok"] is not True:
        integrity_errs.append("ILLEGAL_OUTPUTS")
    if payload["no_leakage"] is not True:
        integrity_errs.append("LEAKAGE_DETECTED")
    if not _is_finite_real(payload["bypass_max_abs_diff"]) or float(payload["bypass_max_abs_diff"]) != 0.0:
        integrity_errs.append("BYPASS_NONZERO")
    if payload["cache_intact_all"] is not True:
        integrity_errs.append("CACHE_MASK_OR_INTEGRITY_FAILURE")
    if payload.get("prefix_mask_leak") is True:
        integrity_errs.append("PREFIX_MASK_LEAK")

    tok_ok, tok_errs = verify_token_eos_integrity(payload["token_eos"])
    if not tok_ok:
        integrity_errs.extend(tok_errs)

    for ctrl_prefix in ("power68", "null68"):
        hits = payload[f"{ctrl_prefix}_strict_hits"]
        denom = payload[f"{ctrl_prefix}_denom"]
        twin = payload[f"{ctrl_prefix}_twin_cache_identical"]
        if not _is_exact_int(denom) or denom != A_S2_CONTROL_DENOM:
            integrity_errs.append(f"TAMPERED_{ctrl_prefix.upper()}_DENOM:{denom!r}")
        if not _is_exact_int(hits) or hits != 0:
            integrity_errs.append(f"CONTROL_STRICT_HITS_NONZERO_{ctrl_prefix.upper()}:{hits!r}")
        if twin is not True:
            integrity_errs.append(f"TWIN_CACHE_MISMATCH_{ctrl_prefix.upper()}")

    if payload["drop_definition"] != "full_acc - shuffle_acc":
        integrity_errs.append("INVALID_DROP_DEFINITION")
    if payload["logit_delta_definition"] not in ("gold_logit", "gold_margin"):
        integrity_errs.append("INVALID_LOGIT_DELTA_DEFINITION")

    full_acc = payload["full_acc"]
    shuf_acc = payload["shuffle_acc"]
    drop = payload["drop"]
    gld = payload["gold_logit_delta"]
    same_pred = payload["same_pred_despite_shuffle_rate"]
    tail16 = payload["tail16_single_ans"]
    for name, val in (
        ("full_acc", full_acc),
        ("shuffle_acc", shuf_acc),
        ("drop", drop),
        ("gold_logit_delta", gld),
        ("same_pred_despite_shuffle_rate", same_pred),
        ("tail16_single_ans", tail16),
    ):
        if not _is_finite_real(val):
            integrity_errs.append(f"INVALID_REAL:{name}")

    phase_c = payload["phase_correct"]
    phase_d = payload["phase_denom"]
    strict_c = payload["strict_pair_correct"]
    strict_d = payload["strict_pair_denom"]
    if not _is_exact_int(phase_d) or phase_d != A_S1_PHASE_DENOM:
        integrity_errs.append(f"TAMPERED_PHASE_DENOM:{phase_d!r}")
    if not _is_exact_int(phase_c) or not (0 <= phase_c <= A_S1_PHASE_DENOM):
        integrity_errs.append(f"INVALID_PHASE_CORRECT:{phase_c!r}")
    if not _is_exact_int(strict_d) or strict_d != A_S1_STRICT_PAIR_DENOM:
        integrity_errs.append(f"TAMPERED_STRICT_PAIR_DENOM:{strict_d!r}")
    if not _is_exact_int(strict_c) or not (0 <= strict_c <= A_S1_STRICT_PAIR_DENOM):
        integrity_errs.append(f"INVALID_STRICT_PAIR_CORRECT:{strict_c!r}")

    if not integrity_errs:
        if not (0.0 <= float(full_acc) <= 1.0 and 0.0 <= float(shuf_acc) <= 1.0):
            integrity_errs.append("ACC_OUT_OF_UNIT_INTERVAL")
        if abs(float(drop) - (float(full_acc) - float(shuf_acc))) > 1e-9:
            integrity_errs.append("DROP_FORMULA_MISMATCH")
        if not (0.0 <= float(same_pred) <= 1.0):
            integrity_errs.append("SAME_PRED_OUT_OF_UNIT_INTERVAL")
        if not (0.0 <= float(tail16) <= 1.0):
            integrity_errs.append("TAIL16_OUT_OF_UNIT_INTERVAL")

    if integrity_errs:
        return GateDecision(
            "a_s1_gate", False, A_S1_FAIL_INTEGRITY_STATUS, False,
            tuple(integrity_errs), equivariance_status=A_S1_VACUOUS_EQUIV_STATUS,
            details={"codec_name": payload.get("codec_name")},
        )

    # Strict 6-condition INTERSECTION (NEVER union)
    conds = {
        "drop_ge_0p30": float(drop) >= A_S1_MIN_DROP,
        "gold_logit_delta_ge_1p0": float(gld) >= A_S1_MIN_GOLD_LOGIT_DELTA,
        "same_pred_lt_0p50": float(same_pred) < A_S1_MAX_SAME_PRED_EXCLUSIVE,
        "phase_ge_5_of_8": phase_c >= A_S1_PHASE_MIN_CORRECT,
        "strict_ge_10_of_40": strict_c >= A_S1_STRICT_PAIR_MIN_CORRECT,
        "tail16_single_ans_le_0p45": float(tail16) <= A_S1_MAX_TAIL16_SINGLE_ANS,
    }
    failed = tuple(f"COND_FAILED:{k}" for k, ok in conds.items() if not ok)
    all_pass = len(failed) == 0
    diag_branch = payload.get("diagnostic_branch_preregistered") is True
    details: dict[str, Any] = {
        "codec_name": payload["codec_name"],
        "conditions": conds,
        "drop_definition": payload["drop_definition"],
        "logit_delta_definition": payload["logit_delta_definition"],
        "not_a_proof_of_phase_mechanism": True,
        "claimed_status_ignored": payload.get("claimed_status"),
    }
    if (not all_pass) and diag_branch:
        details["diagnostic_branch_tag"] = A_S1_DIAG_BRANCH_STATUS
        details["diagnostic_branch_emits_ticket"] = False

    return GateDecision(
        gate_name="a_s1_gate",
        passed=all_pass,
        status=A_S1_PASS_STATUS if all_pass else A_S1_FORMAT_ONLY_STATUS,
        downstream_eligible=all_pass,
        reasons=failed,
        equivariance_status=A_S1_GROUNDED_EQUIV_STATUS if all_pass else A_S1_VACUOUS_EQUIV_STATUS,
        launch_ticket=None,
        details=details,
    )


# ---------------------------------------------------------------------------
# 6. A-D0R 3-Seed Gate (Dot2API #58 Amendment #2 + Pill 1)
# ---------------------------------------------------------------------------

def evaluate_a_d0r_3seed_gate(payload: Any) -> GateDecision:
    """Evaluate A-D0R using strictly `comp_strict_roots` (never `FREE_10ID_exact`!)."""
    if not isinstance(payload, dict):
        return GateDecision("a_d0r_gate", False, "FAIL_INTEGRITY", False, ("PAYLOAD_NOT_DICT",))
    nf = _scan_nonfinite(payload, "a_d0r")
    if nf:
        return GateDecision("a_d0r_gate", False, "FAIL_INTEGRITY", False, tuple(nf))

    errs: list[str] = []
    if payload.get("d0r_weights_migrated") is True:
        errs.append("FORBIDDEN_D0R_WEIGHTS_MIGRATED")
    if payload.get("official_gate_metric") != "comp_strict_roots":
        errs.append(f"WRONG_OFFICIAL_GATE_METRIC:{payload.get('official_gate_metric')!r}")
    if (
        not _is_finite_real(payload.get("bypass_max_abs_diff"))
        or float(payload.get("bypass_max_abs_diff")) != 0.0
        or payload.get("cache_intact_all") is not True
    ):
        errs.append("BYPASS_OR_CACHE_FAILURE")
    if payload.get("prefix_mask_leak") is True:
        errs.append("PREFIX_MASK_LEAK")

    seeds_data = payload.get("seeds")
    if not isinstance(seeds_data, list) or len(seeds_data) == 0:
        return GateDecision("a_d0r_gate", False, "FAIL_INTEGRITY", False, (*errs, "MISSING_SEEDS_LIST"))

    # Pill 1 / single-seed STOP_ADDRESS check (never accept FREE_10ID_exact as pass!)
    if len(seeds_data) == 1:
        s0 = seeds_data[0]
        if not isinstance(s0, dict):
            return GateDecision("a_d0r_gate", False, "FAIL_INTEGRITY", False, (*errs, "SEED_NOT_DICT"))
        strict_c = s0.get("comp_strict_roots")
        strict_d = s0.get("roots_denom")
        if _is_exact_int(strict_c) and _is_exact_int(strict_d) and strict_d == A_D0R_ROOTS_PER_SEED:
            if strict_c < 15:
                return GateDecision(
                    "a_d0r_gate",
                    False,
                    "STOP_ADDRESS",
                    False,
                    (*errs, f"SINGLE_SEED_STRICT_BELOW_GATE:{strict_c}/{strict_d}", "ONLY_1_OF_3_SEEDS_PRESENT"),
                    details={
                        "official_gate_metric": "comp_strict_roots",
                        "free_10id_exact_diagnostic_only": s0.get("free_10id_exact"),
                    },
                )
        return GateDecision(
            "a_d0r_gate", False, "FAIL_INTEGRITY", False,
            (*errs, "REQUIRES_ALL_3_PREREGISTERED_SEEDS"),
        )

    if len(seeds_data) != len(A_D0R_SEEDS):
        errs.append(f"EXPECTED_3_SEEDS_GOT:{len(seeds_data)}")

    seen_seeds: list[int] = []
    strict_counts: list[int] = []
    for idx, entry in enumerate(seeds_data):
        if not isinstance(entry, dict):
            errs.append(f"SEED_{idx}_NOT_DICT")
            continue
        seed_val = entry.get("seed")
        if not _is_exact_int(seed_val):
            errs.append(f"SEED_{idx}_INVALID_SEED_VALUE")
        else:
            seen_seeds.append(seed_val)
        denom = entry.get("roots_denom")
        sc = entry.get("comp_strict_roots")
        if not _is_exact_int(denom) or denom != A_D0R_ROOTS_PER_SEED:
            errs.append(f"SEED_{idx}_TAMPERED_DENOM:{denom!r}")
            continue
        if not _is_exact_int(sc) or not (0 <= sc <= A_D0R_ROOTS_PER_SEED):
            errs.append(f"SEED_{idx}_INVALID_STRICT_COUNT:{sc!r}")
            continue
        strict_counts.append(sc)

        b_map = entry.get("b_given_gold_a_by_intervention")
        if not isinstance(b_map, dict):
            errs.append(f"SEED_{idx}_MISSING_B_GIVEN_GOLD_A_MAP")
        else:
            for iv in A_D0R_INTERVENTIONS:
                iv_entry = b_map.get(iv)
                if not isinstance(iv_entry, dict):
                    errs.append(f"SEED_{idx}_MISSING_INTERVENTION_{iv}")
                    continue
                iv_c = iv_entry.get("correct")
                iv_d = iv_entry.get("denom")
                if not _is_exact_int(iv_d) or iv_d != A_D0R_ROOTS_PER_SEED:
                    errs.append(f"SEED_{idx}_{iv}_TAMPERED_DENOM:{iv_d!r}")
                elif not _is_exact_int(iv_c) or iv_c < A_D0R_B_GIVEN_GOLD_A_MIN_PER_16:
                    errs.append(f"SEED_{idx}_{iv}_B_GIVEN_GOLD_A_BELOW_15:{iv_c}/{iv_d}")

        ce_gap = entry.get("abs_flip_minus_clean_ce")
        if not _is_finite_real(ce_gap) or float(ce_gap) > A_D0R_MAX_ABS_FLIP_MINUS_CLEAN_CE:
            errs.append(f"SEED_{idx}_FLIP_CLEAN_CE_GAP_EXCEEDED:{ce_gap!r}")

        for ctrl_k in ("power68", "null68"):
            ch = entry.get(f"{ctrl_k}_strict_hits")
            cd = entry.get(f"{ctrl_k}_denom")
            if not _is_exact_int(cd) or cd != A_S2_CONTROL_DENOM or not _is_exact_int(ch) or ch != 0:
                errs.append(f"SEED_{idx}_{ctrl_k.upper()}_CONTROL_FAILED:{ch!r}/{cd!r}")

        t12_ok, t12_errs = validate_t12_items(entry.get("t12_items"))
        if not t12_ok:
            errs.extend(f"SEED_{idx}_{e}" for e in t12_errs)

    if seen_seeds and tuple(sorted(seen_seeds)) != tuple(sorted(A_D0R_SEEDS)):
        errs.append(f"SEED_SET_MISMATCH:{seen_seeds!r}!={list(A_D0R_SEEDS)!r}")

    if len(strict_counts) == len(A_D0R_SEEDS):
        total_strict = sum(strict_counts)
        min_strict = min(strict_counts)
        if total_strict < A_D0R_MIN_SUM_ROOTS:
            errs.append(f"SUM_BELOW_44_OF_48:{total_strict}/{A_D0R_TOTAL_ROOT_DRAWS}")
        if min_strict < A_D0R_MIN_SEED_ROOTS:
            errs.append(f"MIN_SEED_BELOW_13_OF_16:{min_strict}/{A_D0R_ROOTS_PER_SEED}")

    passed = len(errs) == 0
    return GateDecision(
        gate_name="a_d0r_3seed_gate",
        passed=passed,
        status="PASS_A_D0R_3SEED" if passed else ("STOP_ADDRESS" if any("SUM_BELOW" in e or "MIN_SEED" in e for e in errs) else "FAIL_INTEGRITY"),
        downstream_eligible=passed,
        reasons=tuple(errs),
        details={
            "strict_counts": strict_counts,
            "sum_strict": sum(strict_counts),
            "min_seed_strict": min(strict_counts) if strict_counts else 0,
            "independence_caveat": (
                "Shared roots or seed heterogeneity invalidate iid binomial misreject rates; "
                "3x16 is NOT 48 independent confirmatory roots."
            ),
        },
    )


# ---------------------------------------------------------------------------
# 7. A-S2, Blind Domain Isolation & confirm128 Lock
# ---------------------------------------------------------------------------

def resolve_ticket_codec_alias(codec_name: str) -> str:
    """Resolve recognized canonical codec aliases to ticket namespace (`base352`/`legacy_352` -> `table_352`).

    Unknown strings (e.g. poison pill `'compact_v2'`) are returned verbatim so downstream
    fail-closed checks reject them with exact diagnostic tags.
    """
    from research.stage22_codecs_v2.codecs_signed_s22r2 import (
        CANONICAL_CODEC_ALIASES,
        RUNTIME_TO_TICKET_CODEC_NAMES,
    )

    raw = str(codec_name).strip()
    runtime_name = CANONICAL_CODEC_ALIASES.get(raw) or CANONICAL_CODEC_ALIASES.get(raw.lower())
    if runtime_name is None:
        return raw
    return RUNTIME_TO_TICKET_CODEC_NAMES[runtime_name]


def resolve_ticket_suffix_alias(suffix_version: str) -> str:
    """Resolve recognized canonical suffix aliases to ticket namespace (`EMFF_STAGE22_HOST_1A_V1` -> `EMFF-S22A-SUFFIX-V1`)."""
    from research.stage22_codecs_v2.codecs_signed_s22r2 import CANONICAL_SUFFIX_ALIASES
    from research.stage22_codecs_v2 import S22V2_SUFFIX_V1_SPEC_ID

    raw = str(suffix_version).strip()
    runtime_suf = CANONICAL_SUFFIX_ALIASES.get(raw)
    if runtime_suf is None:
        return raw
    return V1_SUFFIX_VERSION if runtime_suf == S22V2_SUFFIX_V1_SPEC_ID else runtime_suf


def verify_blind_domain_isolation(
    *,
    codec_name: str,
    suffix_version: str,
    target_blind_split: str,
    normalize_aliases: bool = True,
    allow_v2_1_dormant_codec: bool = False,
) -> tuple[bool, list[str]]:
    """Enforce strict V1 blind64 vs V2 blind isolation and alpha63 / clash-control 1B-T/blind ban."""
    eff_codec = resolve_ticket_codec_alias(codec_name) if normalize_aliases else str(codec_name)
    eff_suffix = resolve_ticket_suffix_alias(suffix_version) if normalize_aliases else str(suffix_version)
    errs: list[str] = []
    if eff_codec in ARCHIVED_NEG_CTRL_CODECS:
        errs.append(f"CODEC_BLOCKED_NEGATIVE_CONTROL_ONLY:{eff_codec}")
    if eff_codec in V2_OPTIONAL_CLASH_CHECK_CODECS:
        errs.append(f"CODEC_BLOCKED_DIAGNOSTIC_CLASH_CONTROL_ONLY:{eff_codec}")
    if target_blind_split == V1_BLIND_SPLIT:
        if eff_codec != V1_ARCHIVED_BASELINE_CODEC:
            errs.append(f"V2_CODEC_FORBIDDEN_ON_V1_BLIND64:{eff_codec}")
        if eff_suffix != V1_SUFFIX_VERSION:
            errs.append(f"V2_SUFFIX_FORBIDDEN_ON_V1_BLIND64:{eff_suffix}")
    elif target_blind_split == V2_BLIND_SPLIT:
        allowed_v2 = V2_1_ALL_CANDIDATE_CODECS if allow_v2_1_dormant_codec else V2_CANDIDATE_CODECS
        if eff_codec not in allowed_v2:
            errs.append(f"NON_V2_CANDIDATE_CODEC_ON_V2_BLIND:{eff_codec}")
        if eff_suffix != V2_SUFFIX_VERSION:
            errs.append(f"V2_BLIND_REQUIRES_V2_SUFFIX:{eff_suffix}")
    else:
        errs.append(f"UNKNOWN_BLIND_TARGET:{target_blind_split!r}")
    return len(errs) == 0, errs


def verify_confirm128_lock(payload: Any) -> tuple[bool, list[str]]:
    """Enforce confirm128 single frozen comparison lock."""
    if not isinstance(payload, dict):
        return False, ["CONFIRM128_PAYLOAD_NOT_DICT"]
    errs: list[str] = []
    if payload.get("split_name") != CONFIRM128_SPLIT:
        errs.append(f"WRONG_CONFIRM128_SPLIT:{payload.get('split_name')!r}")
    if payload.get("comparison_count") != 1 or not _is_exact_int(payload.get("comparison_count")):
        errs.append("CONFIRM128_MUST_HAVE_EXACTLY_1_FROZEN_COMPARISON")
    if payload.get("multi_arm_sweep") is True:
        errs.append("CONFIRM128_MULTI_ARM_SWEEP_FORBIDDEN")
    if payload.get("reused_for_tuning") is True:
        errs.append("CONFIRM128_TUNING_REUSE_FORBIDDEN")
    cid = payload.get("frozen_comparison_id")
    if not isinstance(cid, str) or not cid.strip():
        errs.append("CONFIRM128_MISSING_FROZEN_COMPARISON_ID")
    return len(errs) == 0, errs


def evaluate_a_s2_gate(payload: Any) -> GateDecision:
    """Evaluate A-S2 engineering veto thresholds (NOT statistical significance)."""
    if not isinstance(payload, dict):
        return GateDecision("a_s2_gate", False, "FAIL_INTEGRITY", False, ("PAYLOAD_NOT_DICT",))
    nf = _scan_nonfinite(payload, "a_s2")
    if nf:
        return GateDecision("a_s2_gate", False, "FAIL_INTEGRITY", False, tuple(nf))

    errs: list[str] = []
    if payload.get("resume_source") != "a_s1":
        errs.append(f"INVALID_RESUME_SOURCE:{payload.get('resume_source')!r}")
    if payload.get("d0r_weights_migrated") is True:
        errs.append("FORBIDDEN_D0R_WEIGHTS_MIGRATED")
    if payload.get("upstream_a_s1_status") != A_S1_PASS_STATUS:
        errs.append(f"UPSTREAM_A_S1_NOT_SIGNAL_GROUNDED:{payload.get('upstream_a_s1_status')!r}")
    if payload.get("resume_codec") != payload.get("codec_name"):
        errs.append("RESUME_CODEC_MISMATCH")
    if payload.get("a_s2_val64_role") != "DEV_ONLY":
        errs.append("A_S2_VAL64_MUST_BE_DEV_ONLY")
    if payload.get("a_s2_val64_claimed_confirmatory") is True:
        errs.append("A_S2_VAL64_CANNOT_BE_CONFIRMATORY")
    if (
        not _is_finite_real(payload.get("bypass_max_abs_diff"))
        or float(payload.get("bypass_max_abs_diff")) != 0.0
        or payload.get("cache_intact_all") is not True
    ):
        errs.append("BYPASS_OR_CACHE_FAILURE")

    tok_ok, tok_errs = verify_token_eos_integrity(payload.get("token_eos"))
    if not tok_ok:
        errs.extend(tok_errs)

    t12_ok, t12_errs = validate_t12_items(payload.get("t12_items"))
    if not t12_ok:
        errs.extend(t12_errs)

    checks = (
        ("b2_comp", A_S2_ENGINEERING_B2_COMP_MIN, A_S2_ENGINEERING_B2_COMP_DENOM),
        ("cf64", A_S2_ENGINEERING_CF64_MIN, A_S2_ENGINEERING_CF64_DENOM),
        ("nd64", A_S2_ENGINEERING_ND64_MIN, A_S2_ENGINEERING_ND64_DENOM),
        ("t12", A_S2_ENGINEERING_T12_MIN, A_S2_ENGINEERING_T12_DENOM),
    )
    for name, min_c, exp_d in checks:
        c = payload.get(f"{name}_correct")
        d = payload.get(f"{name}_denom")
        if not _is_exact_int(d) or d != exp_d:
            errs.append(f"TAMPERED_{name.upper()}_DENOM:{d!r}!={exp_d}")
        elif not _is_exact_int(c) or c < min_c:
            errs.append(f"{name.upper()}_BELOW_ENGINEERING_VETO:{c!r}/{d}<{min_c}")

    for ctrl_k in ("power68", "null68"):
        ch = payload.get(f"{ctrl_k}_strict_hits")
        cd = payload.get(f"{ctrl_k}_denom")
        if not _is_exact_int(cd) or cd != A_S2_CONTROL_DENOM or not _is_exact_int(ch) or ch != 0:
            errs.append(f"{ctrl_k.upper()}_CONTROL_FAILED:{ch!r}/{cd!r}")

    passed = len(errs) == 0
    return GateDecision(
        gate_name="a_s2_gate",
        passed=passed,
        status="PASS_A_S2_ENGINEERING_VETO" if passed else "FAIL_A_S2_GATE",
        downstream_eligible=passed,
        reasons=tuple(errs),
        details={"classification": "ENGINEERING_VETO_NOT_SIGNIFICANCE"},
    )


# ---------------------------------------------------------------------------
# 8. E1 Package #2 Role & Parent-Root Data Ledger Verifier
# ---------------------------------------------------------------------------

def verify_data_ledger(ledger: Any) -> GateDecision:
    """Verify parent-root disjointness, split roles, spent/regression locks, and missing-root scoring."""
    if not isinstance(ledger, dict):
        return GateDecision("data_ledger", False, "FAIL_DATA_LEDGER", False, ("LEDGER_NOT_DICT",))
    nf = _scan_nonfinite(ledger, "data_ledger")
    if nf:
        return GateDecision("data_ledger", False, "FAIL_DATA_LEDGER", False, tuple(nf))

    errs: list[str] = []
    splits = ledger.get("splits")
    if not isinstance(splits, dict) or len(splits) == 0:
        return GateDecision("data_ledger", False, "FAIL_DATA_LEDGER", False, ("MISSING_SPLITS_MAP",))

    required_split_roles = {
        "train": "TRAIN",
        DEV_VAL64_SPLIT: "DEV_ONLY",
        PUB128_SPLIT: "PUBLIC_BENCH",
        CONFIRM128_SPLIT: "CONFIRM_SINGLE_FROZEN",
        V1_BLIND_SPLIT: "BLIND_V1_SEALED",
        V2_BLIND_SPLIT: "BLIND_V2_SEALED",
        SPENT_CONFIRM32_SPLIT: "SPENT_CONFIRM32",
        REGRESSION_ENG8_SPLIT: "REGRESSION_ONLY",
    }
    for sname, exp_role in required_split_roles.items():
        if sname not in splits:
            errs.append(f"MISSING_LEDGER_SPLIT:{sname}")
        elif not isinstance(splits[sname], dict):
            errs.append(f"SPLIT_NOT_DICT:{sname}")
        elif splits[sname].get("role") != exp_role:
            errs.append(f"INVALID_SPLIT_ROLE:{sname}:{splits[sname].get('role')!r}!={exp_role!r}")

    split_root_sets: dict[str, set[str]] = {}
    for sname, srec in sorted(splits.items()):
        if not isinstance(srec, dict):
            continue
        role = srec.get("role")
        if role not in LEDGER_ALLOWED_ROLES:
            errs.append(f"UNKNOWN_LEDGER_ROLE:{sname}:{role!r}")
        if role in ("DEV_ONLY", "SPENT_CONFIRM32", "REGRESSION_ONLY") and srec.get("claimed_confirmatory") is True:
            errs.append(f"NON_CONFIRMATORY_SPLIT_CLAIMED_CONFIRMATORY:{sname}")
        if role == "PUBLIC_BENCH" and srec.get("used_for_dev") is True and srec.get("claimed_confirmatory") is True:
            errs.append(f"DEV_USED_PUB128_CLAIMED_CONFIRMATORY:{sname}")
        if role == "CONFIRM_SINGLE_FROZEN":
            if srec.get("frozen_comparisons_count") != 1:
                errs.append(f"CONFIRM128_COMPARISON_COUNT_NOT_1:{sname}")

        roots = srec.get("parent_roots")
        if not isinstance(roots, list) or len(roots) == 0:
            errs.append(f"EMPTY_OR_MISSING_PARENT_ROOTS:{sname}")
            continue
        if not all(isinstance(r, str) and len(r) > 0 for r in roots):
            errs.append(f"INVALID_PARENT_ROOT_ID:{sname}")
            continue
        if len(set(roots)) != len(roots):
            errs.append(f"DUPLICATE_PARENT_ROOT_WITHIN_SPLIT:{sname}")
        split_root_sets[sname] = set(roots)

        obj_roles = srec.get("object_roles_separated")
        if not isinstance(obj_roles, dict):
            errs.append(f"MISSING_OBJECT_ROLES_SEPARATED:{sname}")
        else:
            for obj_r in LEDGER_DATA_OBJECT_ROLES:
                if obj_roles.get(obj_r) is not True:
                    errs.append(f"OBJECT_ROLE_NOT_SEPARATED:{sname}:{obj_r}")

        exp_n = srec.get("expected_count")
        acc_n = srec.get("accounted_count")
        if not _is_exact_int(exp_n) or not _is_exact_int(acc_n) or exp_n <= 0 or acc_n != exp_n:
            errs.append(f"MISSING_ROOT_DENOMINATOR_MISMATCH:{sname}:{acc_n!r}!={exp_n!r}")
        if srec.get("missing_roots_scored_zero") is not True:
            errs.append(f"MISSING_ROOTS_NOT_SCORED_ZERO:{sname}")

    names_sorted = sorted(split_root_sets.keys())
    for i in range(len(names_sorted)):
        for j in range(i + 1, len(names_sorted)):
            s1, s2 = names_sorted[i], names_sorted[j]
            overlap = split_root_sets[s1] & split_root_sets[s2]
            if overlap:
                errs.append(f"PARENT_ROOT_OVERLAP:{s1}:{s2}:{len(overlap)}")

    ledger_sha = hashlib.sha256(_canonical_json_bytes(ledger)).hexdigest()
    passed = len(errs) == 0
    return GateDecision(
        gate_name="data_ledger",
        passed=passed,
        status="PASS_DATA_LEDGER" if passed else "FAIL_DATA_LEDGER",
        downstream_eligible=passed,
        reasons=tuple(errs),
        details={"ledger_sha256": ledger_sha, "split_count": len(splits)},
    )


# ---------------------------------------------------------------------------
# 9. HMAC-SHA256 Launch-Ticket Issuer & Verifier
# ---------------------------------------------------------------------------

def _sign_launch_payload(payload: dict[str, Any], authorization_key: bytes) -> str:
    msg = _canonical_json_bytes(payload)
    return hmac.new(authorization_key, msg, hashlib.sha256).hexdigest()


def verify_launch_ticket(
    launch_ticket: Any,
    *,
    expected_ticket_v2_sha256: str,
    expected_stage: str,
    expected_codec: str,
    authorization_key: bytes,
) -> tuple[bool, str]:
    """Verify authenticity, binding, and eligibility of a downstream V2 launch ticket."""
    if not isinstance(authorization_key, (bytes, bytearray)) or len(authorization_key) < 8:
        return False, "INVALID_AUTHORIZATION_KEY"
    if not isinstance(launch_ticket, dict):
        return False, "LAUNCH_TICKET_MISSING_OR_NOT_DICT"
    if launch_ticket.get("schema") != S22_TICKET_V2_LAUNCH_SCHEMA:
        return False, f"INVALID_LAUNCH_TICKET_SCHEMA:{launch_ticket.get('schema')!r}"
    if launch_ticket.get("eligible") is not True:
        return False, "LAUNCH_TICKET_NOT_ELIGIBLE"
    if launch_ticket.get("upstream_verdict") in _FORBIDDEN_LAUNCH_VERDICTS:
        return False, f"FORBIDDEN_UPSTREAM_VERDICT:{launch_ticket.get('upstream_verdict')!r}"
    if launch_ticket.get("ticket_v2_sha256") != expected_ticket_v2_sha256:
        return False, "TICKET_V2_SHA256_MISMATCH"
    if launch_ticket.get("stage") != expected_stage:
        return False, f"STAGE_MISMATCH:{launch_ticket.get('stage')!r}!={expected_stage!r}"
    if launch_ticket.get("codec") != expected_codec:
        return False, f"CODEC_MISMATCH:{launch_ticket.get('codec')!r}!={expected_codec!r}"
    sig = launch_ticket.get("hmac_sha256")
    if not _is_hex64(sig):
        return False, "MISSING_OR_INVALID_HMAC"
    unsigned = {k: v for k, v in launch_ticket.items() if k != "hmac_sha256"}
    expected_sig = _sign_launch_payload(unsigned, bytes(authorization_key))
    if not hmac.compare_digest(sig, expected_sig):
        return False, "FORGED_OR_TAMPERED_LAUNCH_TICKET_HMAC"
    return True, "VALID_LAUNCH_TICKET"


def issue_downstream_launch_ticket(
    *,
    ticket_v2: Any,
    stage: str,
    codec_name: str,
    suffix_version: str,
    parent_artifact_sha256: str,
    data_ledger: Any,
    authorization_key: bytes,
    a_s1_payload: Any = None,
    a_d0r_payload: Any = None,
    a_s2_payload: Any = None,
    t_oracle_payload: Any = None,
    sealed_table_record: Any = None,
    confirm128_lock: Any = None,
    target_blind_split: str | None = None,
    issued_log: list[dict[str, Any]] | None = None,
) -> GateDecision:
    """Issue a signed downstream launch ticket ONLY if Ticket V2 and ALL upstream gates pass."""
    # 1. Validate Ticket V2 (rejects old V1, null thresholds, NaN, drift)
    t_ok, t_errs = validate_ticket_v2_obj(ticket_v2, require_exact_canonical=True)
    if not t_ok:
        return GateDecision("launch_ticket_issuer", False, "REJECTED_INVALID_TICKET", False, tuple(t_errs))
    if stage not in _ALLOWED_LAUNCH_STAGES:
        return GateDecision("launch_ticket_issuer", False, "REJECTED_UNKNOWN_STAGE", False, (f"UNKNOWN_STAGE:{stage!r}",))
    if not _is_hex64(parent_artifact_sha256):
        return GateDecision("launch_ticket_issuer", False, "FAIL_INTEGRITY", False, ("INVALID_PARENT_ARTIFACT_SHA256",))
    if not isinstance(authorization_key, (bytes, bytearray)) or len(authorization_key) < 8:
        return GateDecision("launch_ticket_issuer", False, "FAIL_INTEGRITY", False, ("INVALID_AUTHORIZATION_KEY",))

    # 2. Data Ledger (E1 Package #2) mandatory on every launch stage
    led_dec = verify_data_ledger(data_ledger)
    if not led_dec.passed:
        return GateDecision("launch_ticket_issuer", False, led_dec.status, False, led_dec.reasons)

    # 3. Codec / suffix blind-domain guard
    if stage in ("one_bt", "e1_blind_unseal") and codec_name in ARCHIVED_NEG_CTRL_CODECS:
        return GateDecision(
            "launch_ticket_issuer", False, "REJECTED_CODEC_POLICY", False,
            (f"CODEC_BLOCKED_NEGATIVE_CONTROL_ONLY:{codec_name}",),
        )
    if target_blind_split is not None:
        iso_ok, iso_errs = verify_blind_domain_isolation(
            codec_name=codec_name,
            suffix_version=suffix_version,
            target_blind_split=target_blind_split,
        )
        if not iso_ok:
            return GateDecision("launch_ticket_issuer", False, "REJECTED_BLIND_ISOLATION", False, tuple(iso_errs))

    # 4. Upstream gate checks (strictly fail-closed)
    upstream_verdict = ""
    s1_dec = evaluate_a_s1_gate(a_s1_payload)
    if not s1_dec.passed:
        return GateDecision(
            "launch_ticket_issuer",
            False,
            s1_dec.status,
            False,
            s1_dec.reasons,
            equivariance_status=s1_dec.equivariance_status,
            details=s1_dec.details,
        )
    if s1_dec.details.get("codec_name") != codec_name:
        return GateDecision(
            "launch_ticket_issuer",
            False,
            "RESUME_CODEC_MISMATCH",
            False,
            ("A_S1_CODEC_MISMATCH_WITH_LAUNCH_CODEC",),
        )
    upstream_verdict = s1_dec.status

    if stage in ("a_s2", "one_bt", "e1_blind_unseal"):
        if a_d0r_payload is not None:
            d0r_dec = evaluate_a_d0r_3seed_gate(a_d0r_payload)
            if not d0r_dec.passed:
                return GateDecision("launch_ticket_issuer", False, d0r_dec.status, False, d0r_dec.reasons, details=d0r_dec.details)
            upstream_verdict = d0r_dec.status

    if stage == "a_d0r" and a_d0r_payload is not None:
        # Pre-check submitted A-D0R evaluation (e.g., Pill 1 single-seed STOP_ADDRESS rejection)
        d0r_dec = evaluate_a_d0r_3seed_gate(a_d0r_payload)
        if not d0r_dec.passed:
            return GateDecision("launch_ticket_issuer", False, d0r_dec.status, False, d0r_dec.reasons, details=d0r_dec.details)

    if stage in ("one_bt", "e1_blind_unseal"):
        s2_dec = evaluate_a_s2_gate(a_s2_payload)
        if not s2_dec.passed:
            return GateDecision("launch_ticket_issuer", False, s2_dec.status, False, s2_dec.reasons, details=s2_dec.details)
        if not isinstance(a_s2_payload, dict) or a_s2_payload.get("codec_name") != codec_name:
            return GateDecision(
                "launch_ticket_issuer",
                False,
                "RESUME_CODEC_MISMATCH",
                False,
                ("A_S2_CODEC_MISMATCH_WITH_LAUNCH_CODEC",),
            )
        to_dec = evaluate_t_oracle_dual_gate(t_oracle_payload)
        if not to_dec.passed:
            return GateDecision("launch_ticket_issuer", False, to_dec.status, False, to_dec.reasons, details=to_dec.details)
        if to_dec.details.get("codec_name") != codec_name:
            return GateDecision(
                "launch_ticket_issuer",
                False,
                "RESUME_CODEC_MISMATCH",
                False,
                ("T_ORACLE_CODEC_MISMATCH_WITH_LAUNCH_CODEC",),
            )
        st_ok, st_errs = verify_sealed_table_integrity(
            sealed_table_record,
            is_compact_codec=(codec_name != V1_ARCHIVED_BASELINE_CODEC),
        )
        if not st_ok:
            return GateDecision("launch_ticket_issuer", False, "FAIL_SEALED_TABLE", False, tuple(st_errs))
        upstream_verdict = to_dec.status

    if confirm128_lock is not None:
        c_ok, c_errs = verify_confirm128_lock(confirm128_lock)
        if not c_ok:
            return GateDecision("launch_ticket_issuer", False, "REJECTED_CONFIRM128_LOCK", False, tuple(c_errs))

    ticket_sha = compute_ticket_v2_sha256(ticket_v2)
    unsigned_launch: dict[str, Any] = {
        "schema": S22_TICKET_V2_LAUNCH_SCHEMA,
        "ticket_v2_sha256": ticket_sha,
        "stage": stage,
        "codec": codec_name,
        "suffix_version": suffix_version,
        "parent_artifact_sha256": parent_artifact_sha256,
        "ledger_sha256": led_dec.details["ledger_sha256"],
        "upstream_verdict": upstream_verdict,
        "eligible": True,
    }
    if target_blind_split is not None:
        unsigned_launch["target_blind_split"] = target_blind_split
    sig = _sign_launch_payload(unsigned_launch, bytes(authorization_key))
    launch_ticket = {**unsigned_launch, "hmac_sha256": sig}
    if issued_log is not None:
        issued_log.append(launch_ticket)

    return GateDecision(
        gate_name="launch_ticket_issuer",
        passed=True,
        status="LAUNCH_TICKET_ISSUED",
        downstream_eligible=True,
        equivariance_status=A_S1_GROUNDED_EQUIV_STATUS,
        launch_ticket=launch_ticket,
    )


# ---------------------------------------------------------------------------
# 10. E1 Six-Package Completeness Verifier (HOLD_E1 / HOLD_BLIND if ANY missing)
# ---------------------------------------------------------------------------

def verify_e1_six_packages(
    packages: Any,
    *,
    ticket_v2: Any,
    blind_target: str,
    codec_name: str,
    suffix_version: str,
    authorization_key: bytes | None = None,
) -> GateDecision:
    """Verify all 6 Dot2API #58 E1 packages; ANY missing or failed item yields HOLD_E1 / HOLD_BLIND."""
    if not isinstance(packages, dict):
        return GateDecision("e1_six_packages", False, E1_HOLD_VERDICT, False, ("PACKAGES_NOT_DICT",))
    nf = _scan_nonfinite(packages, "e1_packages")
    if nf:
        return GateDecision("e1_six_packages", False, E1_HOLD_VERDICT, False, tuple(nf))

    errs: list[str] = []
    package_status: dict[str, bool] = {}

    for key in E1_SIX_PACKAGE_KEYS:
        if key not in packages or not isinstance(packages[key], dict):
            package_status[key] = False
            errs.append(f"MISSING_PACKAGE:{key}")

    # Ticket V2 & blind isolation checked unconditionally
    t_ok, t_errs = validate_ticket_v2_obj(ticket_v2, require_exact_canonical=True)
    if not t_ok:
        errs.extend(f"TICKET_V2:{e}" for e in t_errs)
    iso_ok, iso_errs = verify_blind_domain_isolation(
        codec_name=codec_name, suffix_version=suffix_version, target_blind_split=blind_target
    )
    if not iso_ok:
        errs.extend(f"BLIND_ISO:{e}" for e in iso_errs)

    # Package 1: Ticket V2 + 8 poison pills blocking downstream
    p1 = packages.get("pkg1_ticket_v2_and_poison_pills")
    if isinstance(p1, dict):
        p1_errs: list[str] = []
        if not t_ok:
            p1_errs.append("PKG1_INVALID_TICKET_V2")
        pp = p1.get("poison_pill_report")
        if not isinstance(pp, dict):
            p1_errs.append("PKG1_MISSING_POISON_PILL_REPORT")
        else:
            if pp.get("total_launch_tickets_issued") != 0:
                p1_errs.append("PKG1_POISON_PILL_EMITTED_TICKET")
            results = pp.get("results")
            if not isinstance(results, dict):
                p1_errs.append("PKG1_MISSING_POISON_PILL_RESULTS")
            else:
                for pid in DOT58_POISON_PILL_IDS:
                    pr = results.get(pid)
                    if (
                        not isinstance(pr, dict)
                        or pr.get("blocked") is not True
                        or pr.get("launch_ticket_issued") is not False
                    ):
                        p1_errs.append(f"PKG1_PILL_NOT_BLOCKED:{pid}")
        package_status["pkg1_ticket_v2_and_poison_pills"] = len(p1_errs) == 0
        errs.extend(p1_errs)

    # Package 2: Role & Data Ledger
    p2 = packages.get("pkg2_role_and_data_ledger")
    ledger_sha = ""
    if isinstance(p2, dict):
        led_dec = verify_data_ledger(p2.get("data_ledger"))
        package_status["pkg2_role_and_data_ledger"] = led_dec.passed
        if led_dec.passed:
            ledger_sha = str(led_dec.details["ledger_sha256"])
        else:
            errs.extend(f"PKG2:{e}" for e in led_dec.reasons)

    # Package 3: Track 1A actual run receipts & invariants
    p3 = packages.get("pkg3_track1a_runs")
    ckpt_sha = ""
    if isinstance(p3, dict):
        p3_errs: list[str] = []
        s1_d = evaluate_a_s1_gate(p3.get("a_s1_payload"))
        if not s1_d.passed:
            p3_errs.append(f"PKG3_A_S1_FAILED:{s1_d.status}")
        elif s1_d.details.get("codec_name") != codec_name:
            p3_errs.append("PKG3_A_S1_CODEC_MISMATCH")
        d0r_d = evaluate_a_d0r_3seed_gate(p3.get("a_d0r_payload"))
        if not d0r_d.passed:
            p3_errs.append(f"PKG3_A_D0R_FAILED:{d0r_d.status}")
        s2_d = evaluate_a_s2_gate(p3.get("a_s2_payload"))
        if not s2_d.passed:
            p3_errs.append(f"PKG3_A_S2_FAILED:{s2_d.status}")
        elif (p3.get("a_s2_payload") or {}).get("codec_name") != codec_name:
            p3_errs.append("PKG3_A_S2_CODEC_MISMATCH")
        for flag in (
            "per_seed_strict_present",
            "counterfactual_free_suffix_verified",
            "legal_controls_zero",
            "batch_grad_and_cache_parity_verified",
            "same_codec_a_s1_warmstart",
        ):
            if p3.get(flag) is not True:
                p3_errs.append(f"PKG3_FLAG_FALSE:{flag}")
        if p3.get("d0r_weights_migrated") is not False:
            p3_errs.append("PKG3_D0R_WEIGHTS_MIGRATED")
        ckpt_sha = str(p3.get("unique_checkpoint_sha256", ""))
        if not _is_hex64(ckpt_sha):
            p3_errs.append("PKG3_INVALID_UNIQUE_CHECKPOINT_SHA256")
        package_status["pkg3_track1a_runs"] = len(p3_errs) == 0
        errs.extend(p3_errs)

    # Package 4: 1B-T public package
    p4 = packages.get("pkg4_track1bt_public")
    if isinstance(p4, dict):
        p4_errs: list[str] = []
        to_d = evaluate_t_oracle_dual_gate(p4.get("t_oracle_payload"))
        if not to_d.passed:
            p4_errs.append(f"PKG4_T_ORACLE_FAILED:{to_d.status}")
        elif to_d.details.get("codec_name") != codec_name:
            p4_errs.append("PKG4_T_ORACLE_CODEC_MISMATCH")
        st_ok, st_errs = verify_sealed_table_integrity(
            p4.get("sealed_table_record"),
            is_compact_codec=(codec_name != V1_ARCHIVED_BASELINE_CODEC),
        )
        if not st_ok:
            p4_errs.extend(f"PKG4_SEAL:{e}" for e in st_errs)
        for flag in (
            "strong_host_frozen",
            "sealed_table_decoupled_from_render",
            "cfo_alias_free_qualified",
            "q4_pi_no_silent_zero_map",
            "glrt_calibration_status_disclosed",
            "raw_g0_and_post_em2_g2_logged",
            "hol_panel_included",
            "wrong_root_power_null_controls_zero",
            "uncovered_and_abstentions_logged",
        ):
            if p4.get(flag) is not True:
                p4_errs.append(f"PKG4_FLAG_FALSE:{flag}")
        cfo_hw = p4.get("cfo_safe_half_width_checked_rad")
        if not _is_finite_real(cfo_hw) or not (0.0 < float(cfo_hw) < CFO_SAFE_HALF_WIDTH_RAD):
            p4_errs.append("PKG4_CFO_HALF_WIDTH_EXCEEDS_PI_OVER_256")
        deg_lb = p4.get("primary_degraded_delta_1s_lb")
        if not _is_finite_real(deg_lb) or float(deg_lb) <= ONE_BT_DEGRADED_DELTA_LB_GT:
            p4_errs.append("PKG4_PRIMARY_DEGRADED_LB_NOT_GT_0P20")
        ni_lb = p4.get("pub128_clean_ni_1s_lb")
        if not _is_finite_real(ni_lb) or float(ni_lb) <= ONE_BT_CLEAN_NI_PUB128_LB_GT:
            p4_errs.append("PKG4_PUB128_CLEAN_NI_LB_NOT_GT_NEG_0P05")
        package_status["pkg4_track1bt_public"] = len(p4_errs) == 0
        errs.extend(p4_errs)

    # Package 5: Recomputable stats, replay & Lean CI URLs
    p5 = packages.get("pkg5_recomputable_stats_replay_lean")
    if isinstance(p5, dict):
        p5_errs: list[str] = []
        for flag in (
            "effects_denominators_directions_recomputable",
            "family_correction_explicit",
            "fail_closed_exceptions_audited",
            "public_replay_verified",
        ):
            if p5.get(flag) is not True:
                p5_errs.append(f"PKG5_FLAG_FALSE:{flag}")
        if p5.get("one_c_used_as_1a_or_1b_substitute") is not False:
            p5_errs.append("PKG5_1C_SUBSTITUTED_FOR_1A_OR_1B")
        lean_urls = p5.get("lean_ci_urls")
        if not isinstance(lean_urls, list) or len(lean_urls) == 0:
            p5_errs.append("PKG5_MISSING_LEAN_CI_URLS")
        else:
            for idx, entry in enumerate(lean_urls):
                if (
                    not isinstance(entry, dict)
                    or not isinstance(entry.get("theorem"), str)
                    or not entry["theorem"]
                    or not isinstance(entry.get("url"), str)
                    or not entry["url"].startswith("https://")
                    or not isinstance(entry.get("assumptions"), str)
                    or not entry["assumptions"]
                    or entry.get("ci_status") != "CLOUD_CI_GREEN"
                ):
                    p5_errs.append(f"PKG5_INVALID_LEAN_CI_ENTRY_{idx}")
        package_status["pkg5_recomputable_stats_replay_lean"] = len(p5_errs) == 0
        errs.extend(p5_errs)

    # Package 6: Independent sign-off & one-shot scorer rehearsal
    p6 = packages.get("pkg6_independent_signoff_and_oneshot_rehearsal")
    if isinstance(p6, dict):
        p6_errs: list[str] = []
        for flag in (
            "independent_signoff",
            "single_frozen_system_locked",
            "single_entrypoint_locked",
            "permissions_locked",
            "oneshot_scorer_rehearsal_passed",
            "no_post_open_gate_mutation",
            "v2_reviews_only_independent_seal",
        ):
            if p6.get(flag) is not True:
                p6_errs.append(f"PKG6_FLAG_FALSE:{flag}")
        if not iso_ok:
            p6_errs.append("PKG6_BLIND_DOMAIN_ISOLATION_FAILED")
        package_status["pkg6_independent_signoff_and_oneshot_rehearsal"] = len(p6_errs) == 0
        errs.extend(p6_errs)

    all_ok = len(errs) == 0 and all(package_status.get(k, False) for k in E1_SIX_PACKAGE_KEYS)
    if not all_ok:
        return GateDecision(
            gate_name="e1_six_packages",
            passed=False,
            status=E1_HOLD_VERDICT,
            downstream_eligible=False,
            reasons=tuple(errs),
            launch_ticket=None,
            details={"package_status": package_status},
        )

    launch_ticket: dict[str, Any] | None = None
    if authorization_key is not None and len(authorization_key) >= 8:
        unsigned: dict[str, Any] = {
            "schema": S22_TICKET_V2_LAUNCH_SCHEMA,
            "ticket_v2_sha256": compute_ticket_v2_sha256(ticket_v2),
            "stage": "e1_blind_unseal",
            "codec": codec_name,
            "suffix_version": suffix_version,
            "parent_artifact_sha256": ckpt_sha,
            "ledger_sha256": ledger_sha,
            "upstream_verdict": E1_READY_VERDICT,
            "target_blind_split": blind_target,
            "eligible": True,
        }
        launch_ticket = {**unsigned, "hmac_sha256": _sign_launch_payload(unsigned, bytes(authorization_key))}

    return GateDecision(
        gate_name="e1_six_packages",
        passed=True,
        status=E1_READY_VERDICT,
        downstream_eligible=True,
        launch_ticket=launch_ticket,
        details={"package_status": package_status},
    )
