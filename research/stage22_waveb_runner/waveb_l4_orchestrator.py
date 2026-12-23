"""Resilient, fail-closed Colab L4 Wave-B Master Orchestrator (`Q0-Q7`).

Enforces all Dot2API #58 pre-launch and operational invariants:
1. Refuses to launch ANY GPU step unless a signed, non-null `R2_GATE_TICKET_V2.json`
   passes strict schema, threshold, CFO aliasing, finite-JSON, and HMAC-SHA256
   verification (explicitly rejecting legacy `stage22_r2_gate_ticket_v1` and any
   `null` threshold).
2. Refuses to launch ANY GPU step unless ALL 8 Dot2API #58 poison pills pass and
   each poison pill explicitly asserts `downstream_launch_ticket is None` and
   `launch_authorized is False` (not merely checking a status label).
3. Embeds `_kernel_probe` auto-recovery with bounded exponential backoff on
   WebSocket/transport disconnects without re-running completed phases.
4. Logs per-phase and cumulative Compute Unit (CU) estimates and actuals against
   configurable budget ceilings (`9.8 CU` Q0-Q5, `22.3 CU` Q0-Q7 at `2.73 CU/hr`).
5. Enforces `colab stop` cleanup hooks unconditionally inside `finally:`,
   recording cleanup telemetry atomically even on exceptions or interrupts.
6. NEVER accesses, reads, or dispatches `blind64` inside `Q0-Q7`; separate
   `authorize_blind64_unseal` requires a complete E1 six-package report plus an
   explicit, non-expired, one-shot signed `E1_SIGNED_UNSEAL_TOKEN`.

CLI defaults to safe offline `--dry-run` inspection; real Colab/GPU calls are
never executed unless a caller explicitly supplies a live transport adapter and
valid external signing keys.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any, Callable, Mapping, Protocol, Sequence

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_waveb_runner"

from . import (
    BLIND64_HOLD_STATUS,
    CFO_TWO_HALF_SAFE_HALF_WIDTH_RAD,
    DISQUALIFIED_1BT_CODECS,
    E1_READY_VERDICT,
    E1_UNSEAL_TOKEN_SCHEMA,
    E1_UNSEAL_TOKEN_SCOPE,
    GATE_TICKET_V2_SCHEMA,
    GATE_TICKET_V2_SCOPE,
    POISON_PILL_IDS,
    WAVEB_DEFAULT_CORE_Q0_Q5_MAX_CU,
    WAVEB_DEFAULT_FULL_Q0_Q7_MAX_CU,
    WAVEB_L4_CU_PER_HOUR,
    WAVEB_PHASE_ORDER,
    WAVEB_SCHEMA_VERSION,
    WAVEB_SPEC_ID,
)

SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
BLIND64_TOKEN_RE = re.compile(r"blind64", re.IGNORECASE)
DISCONNECT_ERROR_MARKERS: tuple[str, ...] = (
    "websocket",
    "connectionclosed",
    "connection reset",
    "broken pipe",
    "transport closed",
    "remote disconnected",
    "1006",
    "1011",
    "deadline_exceeded",
    "eof",
    "timed out",
    "timeout",
    "disconnect",
)
VALID_STANDARD_AXES_RE = re.compile(r"^[A-Za-z0-9_.-]{1,64}$")


# ---------------------------------------------------------------------------
# Exceptions
# ---------------------------------------------------------------------------

class WaveBError(RuntimeError):
    """Base error for fail-closed Wave-B orchestrator aborts."""


class WaveBGateError(WaveBError):
    """Raised when Gate Ticket V2, poison pills, or phase preconditions fail."""


class Blind64AccessDeniedError(WaveBError):
    """Raised when `blind64` is touched without a valid signed E1 unseal token."""


class KernelRecoveryError(WaveBError):
    """Raised when `_kernel_probe` exhausts retries after transport disconnects."""


class CUBudgetExceededError(WaveBError):
    """Raised when projected or cumulative CU exceeds the configured ceiling."""


class CleanupError(WaveBError):
    """Raised when the mandatory `finally:` `colab stop` hook fails."""


# ---------------------------------------------------------------------------
# Strict Finite JSON, Pure-LF Atomic Writer & Canonical HMAC Signing
# ---------------------------------------------------------------------------

def _reject_non_finite_constant(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def _unique_object_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON key rejected: {key!r}")
        obj[key] = value
    return obj


def assert_all_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_all_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            assert_all_finite(v, f"{ctx}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj!r}")


def assert_no_nulls(obj: Any, ctx: str = "root") -> None:
    if obj is None:
        raise ValueError(f"Forbidden null value at {ctx}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_nulls(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            assert_no_nulls(v, f"{ctx}[{idx}]")


def load_json_strict(path: Path) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing required JSON file: {path.name}")
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM rejected in {path.name}")
    text = raw.decode("utf-8")
    parsed = json.loads(
        text,
        parse_constant=_reject_non_finite_constant,
        object_pairs_hook=_unique_object_hook,
    )
    if not isinstance(parsed, dict):
        raise ValueError(f"Top-level JSON object must be a dict in {path.name}")
    assert_all_finite(parsed, path.name)
    return parsed


def write_json_lf_atomic(path: Path, payload: Mapping[str, Any]) -> str:
    """Atomically write strictly finite, pure-LF, UTF-8 (no BOM) JSON."""
    assert_all_finite(payload, path.name)
    raw = (
        json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"
    ).encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def canonical_payload_bytes(payload: Mapping[str, Any]) -> bytes:
    """Deterministic canonical UTF-8 JSON bytes for signing/verification."""
    assert_all_finite(payload, "canonical_payload")
    return json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    ).encode("utf-8")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def is_valid_sha256_hex(value: Any) -> bool:
    return isinstance(value, str) and bool(SHA256_HEX_RE.fullmatch(value))


def load_hmac_secret(
    *,
    secret: bytes | str | None = None,
    key_env: str = "EMFF_TICKET_HMAC_KEY",
    key_file: Path | None = None,
) -> bytes:
    """Resolve an external HMAC key without ever embedding secrets in code."""
    if secret is not None:
        raw = secret.encode("utf-8") if isinstance(secret, str) else bytes(secret)
        if not raw:
            raise WaveBGateError("Empty HMAC signing key rejected")
        return raw
    if key_file is not None:
        if not key_file.is_file():
            raise WaveBGateError(f"Missing HMAC key file: {key_file.name}")
        raw = key_file.read_bytes().strip()
        if not raw:
            raise WaveBGateError(f"Empty HMAC key file: {key_file.name}")
        return raw
    env_val = os.environ.get(key_env, "").strip()
    if not env_val:
        raise WaveBGateError(
            f"Missing external HMAC signing key (set env {key_env} or provide --hmac-key-file)"
        )
    return env_val.encode("utf-8")


def sign_envelope(
    body: Mapping[str, Any],
    *,
    secret: bytes | str,
    key_id: str,
    scope: str,
) -> dict[str, Any]:
    """Attach canonical HMAC-SHA256 signature block to a copy of `body`."""
    if not key_id or not VALID_STANDARD_AXES_RE.fullmatch(key_id):
        raise ValueError(f"Invalid key_id: {key_id!r}")
    if "signature" in body:
        raise ValueError("Body must not already contain a 'signature' field")
    key_bytes = load_hmac_secret(secret=secret)
    unsigned = dict(body)
    payload_bytes = canonical_payload_bytes(unsigned)
    payload_sha = hashlib.sha256(payload_bytes).hexdigest()
    signing_input = f"{scope}\n{key_id}\n{payload_sha}\n".encode("ascii") + payload_bytes
    mac_hex = hmac.new(key_bytes, signing_input, hashlib.sha256).hexdigest()
    signed = dict(unsigned)
    signed["signature"] = {
        "alg": "HMAC-SHA256",
        "key_id": key_id,
        "scope": scope,
        "payload_sha256": payload_sha,
        "mac_hex": mac_hex,
    }
    assert_all_finite(signed, "signed_envelope")
    return signed


def verify_envelope_signature(
    envelope: Mapping[str, Any],
    *,
    secret: bytes,
    expected_scope: str,
    expected_key_id: str | None = None,
) -> tuple[bool, str]:
    """Verify canonical HMAC-SHA256 envelope signature in constant time."""
    if not secret:
        return False, "Empty HMAC secret"
    sig = envelope.get("signature")
    if not isinstance(sig, dict):
        return False, "Missing signature object"
    try:
        assert_no_nulls(sig, "signature")
    except ValueError as exc:
        return False, str(exc)

    if sig.get("alg") != "HMAC-SHA256":
        return False, f"Unsupported signature algorithm: {sig.get('alg')!r}"
    key_id = sig.get("key_id")
    if not isinstance(key_id, str) or not VALID_STANDARD_AXES_RE.fullmatch(key_id):
        return False, f"Invalid signature key_id: {key_id!r}"
    if expected_key_id is not None and key_id != expected_key_id:
        return False, f"Unexpected key_id: got {key_id!r}, expected {expected_key_id!r}"
    if sig.get("scope") != expected_scope:
        return False, f"Signature scope mismatch: got {sig.get('scope')!r}, expected {expected_scope!r}"

    payload_sha = sig.get("payload_sha256")
    mac_hex = sig.get("mac_hex")
    if not is_valid_sha256_hex(payload_sha) or not is_valid_sha256_hex(mac_hex):
        return False, "Invalid hex digest in signature block"

    unsigned = {k: v for k, v in envelope.items() if k != "signature"}
    payload_bytes = canonical_payload_bytes(unsigned)
    actual_sha = hashlib.sha256(payload_bytes).hexdigest()
    if not hmac.compare_digest(actual_sha, payload_sha):
        return False, "payload_sha256 mismatch (ticket body modified)"

    signing_input = f"{expected_scope}\n{key_id}\n{payload_sha}\n".encode("ascii") + payload_bytes
    expected_mac = hmac.new(secret, signing_input, hashlib.sha256).hexdigest()
    if not hmac.compare_digest(expected_mac, mac_hex):
        return False, "HMAC-SHA256 signature verification failed"
    return True, actual_sha


def _parse_utc_iso8601(ts: Any, field: str) -> datetime:
    if not isinstance(ts, str) or not ts.strip():
        raise ValueError(f"Missing UTC timestamp string in {field}")
    norm = ts.strip()
    if norm.endswith("Z"):
        norm = norm[:-1] + "+00:00"
    dt = datetime.fromisoformat(norm)
    if dt.tzinfo is None:
        raise ValueError(f"Timestamp {field} must include explicit UTC timezone offset")
    return dt.astimezone(timezone.utc)


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def _is_bool(val: Any) -> bool:
    return isinstance(val, bool)


def _is_finite_number(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val))


def _is_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


# ---------------------------------------------------------------------------
# Gate Ticket V2 Verification (Rejects Legacy V1, Any Null, Weak Thresholds)
# ---------------------------------------------------------------------------

def _require_section(ticket: Mapping[str, Any], name: str, errors: list[str]) -> Mapping[str, Any] | None:
    val = ticket.get(name)
    if not isinstance(val, dict):
        errors.append(f"Missing or non-object section: {name}")
        return None
    try:
        assert_no_nulls(val, name)
    except ValueError as exc:
        errors.append(str(exc))
        return None
    return val


def verify_r2_gate_ticket_v2(
    ticket_path: Path,
    *,
    hmac_secret: bytes | None = None,
    expected_key_id: str | None = None,
) -> dict[str, Any]:
    """Strictly validate `R2_GATE_TICKET_V2.json` and fail closed on any defect."""
    errors: list[str] = []
    if not ticket_path.is_file():
        return {
            "passed": False,
            "ticket_sha256": None,
            "downstream_launch_ticket": None,
            "launch_authorized": False,
            "errors": [f"Missing gate ticket file: {ticket_path.name}"],
        }

    file_sha = sha256_file(ticket_path)
    try:
        ticket = load_json_strict(ticket_path)
    except Exception as exc:
        return {
            "passed": False,
            "ticket_sha256": file_sha,
            "downstream_launch_ticket": None,
            "launch_authorized": False,
            "errors": [f"Invalid JSON in {ticket_path.name}: {exc}"],
        }

    schema = ticket.get("schema")
    if schema != GATE_TICKET_V2_SCHEMA:
        errors.append(
            f"Rejected gate ticket schema {schema!r}: requires {GATE_TICKET_V2_SCHEMA!r} "
            "(legacy v1 tickets are blocked)"
        )

    # Check global non-null policy across the entire ticket.
    try:
        assert_no_nulls(ticket, "ticket")
    except ValueError as exc:
        errors.append(str(exc))

    if ticket.get("blind64_status") != BLIND64_HOLD_STATUS:
        errors.append(
            f"blind64_status must remain {BLIND64_HOLD_STATUS!r} in Wave-B ticket, "
            f"got {ticket.get('blind64_status')!r}"
        )

    exec_auth = _require_section(ticket, "execution_authorization", errors)
    if exec_auth is not None:
        if exec_auth.get("wave_b_gpu_authorized") is not True:
            errors.append("execution_authorization.wave_b_gpu_authorized must be True")
        if exec_auth.get("scope") != GATE_TICKET_V2_SCOPE:
            errors.append(
                f"execution_authorization.scope must be {GATE_TICKET_V2_SCOPE!r}, "
                f"got {exec_auth.get('scope')!r}"
            )
        if exec_auth.get("blind64_authorized") is not False:
            errors.append("execution_authorization.blind64_authorized must be False")
        max_cu = exec_auth.get("max_total_cu")
        if not _is_finite_number(max_cu) or float(max_cu) <= 0.0:
            errors.append("execution_authorization.max_total_cu must be a positive finite number")

    a_s1 = _require_section(ticket, "a_s1_gate", errors)
    if a_s1 is not None:
        if a_s1.get("mode") != "PASS_SIGNAL_GROUNDED_INTERSECTION":
            errors.append("a_s1_gate.mode must be 'PASS_SIGNAL_GROUNDED_INTERSECTION'")
        if a_s1.get("format_init_only_emits_ticket") is not False:
            errors.append("a_s1_gate.format_init_only_emits_ticket must be False")
        checks_s1 = (
            ("drop_min", 0.30, ">="),
            ("gold_logit_delta_min", 1.0, ">="),
            ("same_pred_max_exclusive", 0.50, "<="),
            ("phase_hits_min", 5, ">="),
            ("phase_total", 8, "=="),
            ("strict_hits_min", 10, ">="),
            ("strict_total", 40, "=="),
            ("tail16_single_ans_max", 0.45, "<="),
        )
        for key, bound, op in checks_s1:
            val = a_s1.get(key)
            if not _is_finite_number(val):
                errors.append(f"a_s1_gate.{key} must be a finite number")
            elif op == ">=" and float(val) < bound:
                errors.append(f"a_s1_gate.{key}={val} below required minimum {bound}")
            elif op == "<=" and float(val) > bound:
                errors.append(f"a_s1_gate.{key}={val} exceeds allowed maximum {bound}")
            elif op == "==" and int(val) != int(bound):
                errors.append(f"a_s1_gate.{key}={val} must equal {bound}")

    a_d0r = _require_section(ticket, "a_d0r_gate", errors)
    if a_d0r is not None:
        if a_d0r.get("root_gate_metric") != "comp_strict_roots":
            errors.append("a_d0r_gate.root_gate_metric must be 'comp_strict_roots'")
        if a_d0r.get("free_10id_diagnostic_only") is not True:
            errors.append("a_d0r_gate.free_10id_diagnostic_only must be True")
        if a_d0r.get("d0r_weights_migrated_to_s2") is not False:
            errors.append("a_d0r_gate.d0r_weights_migrated_to_s2 must be False")
        if not _is_int(a_d0r.get("pooled_min")) or int(a_d0r["pooled_min"]) < 44:
            errors.append("a_d0r_gate.pooled_min must be an integer >= 44")
        if a_d0r.get("pooled_total") != 48:
            errors.append("a_d0r_gate.pooled_total must be 48")
        if not _is_int(a_d0r.get("min_seed")) or int(a_d0r["min_seed"]) < 13:
            errors.append("a_d0r_gate.min_seed must be an integer >= 13")
        if a_d0r.get("seed_total") != 16:
            errors.append("a_d0r_gate.seed_total must be 16")
        if not _is_int(a_d0r.get("b_given_gold_a_min")) or int(a_d0r["b_given_gold_a_min"]) < 15:
            errors.append("a_d0r_gate.b_given_gold_a_min must be an integer >= 15")
        if not _is_finite_number(a_d0r.get("abs_flip_minus_clean_max")) or float(a_d0r["abs_flip_minus_clean_max"]) > 0.25:
            errors.append("a_d0r_gate.abs_flip_minus_clean_max must be finite and <= 0.25")

    a_s2 = _require_section(ticket, "a_s2_policy", errors)
    if a_s2 is not None:
        if a_s2.get("resume_from") != "matching_codec_a_s1_only":
            errors.append("a_s2_policy.resume_from must be 'matching_codec_a_s1_only'")
        if a_s2.get("never_from_a_d0r") is not True:
            errors.append("a_s2_policy.never_from_a_d0r must be True")
        if a_s2.get("alpha63_allowed_for_1bt") is not False:
            errors.append("a_s2_policy.alpha63_allowed_for_1bt must be False")
        if a_s2.get("b2_comp_op_balance_requires_t12") is not True:
            errors.append("a_s2_policy.b2_comp_op_balance_requires_t12 must be True")
        dg = a_s2.get("dev_gate64_pass_rule")
        if not isinstance(dg, dict):
            errors.append("a_s2_policy.dev_gate64_pass_rule must be an object")
        else:
            th = dg.get("exported_thresholds")
            if not isinstance(th, dict) or not th:
                errors.append("a_s2_policy.dev_gate64_pass_rule.exported_thresholds must be a non-empty non-null object")
            else:
                req_s2 = (
                    ("b2_comp_strict_min", 60, ">="),
                    ("b2_comp_total", 64, "=="),
                    ("cf64_min", 58, ">="),
                    ("cf64_total", 64, "=="),
                    ("nd64_min", 58, ">="),
                    ("nd64_total", 64, "=="),
                    ("t12_min", 14, ">="),
                    ("t12_total", 16, "=="),
                    ("ctrl_max", 0, "=="),
                    ("ctrl_total", 64, ">="),
                )
                for key, bound, op in req_s2:
                    val = th.get(key)
                    if not _is_int(val):
                        errors.append(f"a_s2_policy.exported_thresholds.{key} must be an integer")
                    elif op == ">=" and int(val) < bound:
                        errors.append(f"a_s2_policy.exported_thresholds.{key}={val} below {bound}")
                    elif op == "==" and int(val) != bound:
                        errors.append(f"a_s2_policy.exported_thresholds.{key}={val} must equal {bound}")

    p1bt = _require_section(ticket, "strong_host_1bt_policy", errors)
    if p1bt is not None:
        if p1bt.get("base_split") != "stage22_1bt_pub128":
            errors.append("strong_host_1bt_policy.base_split must be 'stage22_1bt_pub128'")
        if not _is_int(p1bt.get("ctrl_n")) or int(p1bt["ctrl_n"]) < 128:
            errors.append("strong_host_1bt_policy.ctrl_n must be >= 128")
        if not _is_finite_number(p1bt.get("min_effect_delta_root")) or float(p1bt["min_effect_delta_root"]) < 0.20:
            errors.append("strong_host_1bt_policy.min_effect_delta_root must be >= 0.20")
        ni_pub = p1bt.get("clean_noninf_margin_pub128")
        if not _is_finite_number(ni_pub) or not (0.0 < float(ni_pub) <= 0.05):
            errors.append("strong_host_1bt_policy.clean_noninf_margin_pub128 must be in (0, 0.05]")
        ni_b64 = p1bt.get("clean_noninf_margin_blind64")
        if not _is_finite_number(ni_b64) or not (0.0 < float(ni_b64) <= 0.08):
            errors.append("strong_host_1bt_policy.clean_noninf_margin_blind64 must be in (0, 0.08]")
        if not _is_finite_number(p1bt.get("alpha_one_sided")) or float(p1bt["alpha_one_sided"]) > 0.025:
            errors.append("strong_host_1bt_policy.alpha_one_sided must be <= 0.025")
        half_w = p1bt.get("cfo_safe_half_width_rad")
        if not _is_finite_number(half_w) or not (0.0 < float(half_w) < CFO_TWO_HALF_SAFE_HALF_WIDTH_RAD):
            errors.append(
                f"strong_host_1bt_policy.cfo_safe_half_width_rad must be strictly < pi/256 "
                f"({CFO_TWO_HALF_SAFE_HALF_WIDTH_RAD:.6f}), got {half_w!r}"
            )
        if p1bt.get("raw_g0_defect_readout") is not True:
            errors.append("strong_host_1bt_policy.raw_g0_defect_readout must be True")
        if p1bt.get("glrt_calibration_required") is not True:
            errors.append("strong_host_1bt_policy.glrt_calibration_required must be True")
        if p1bt.get("canonical_table_sha256_separate_from_prompt_sha256") is not True:
            errors.append("strong_host_1bt_policy.canonical_table_sha256_separate_from_prompt_sha256 must be True")
        disq = p1bt.get("disqualified_codecs")
        if not isinstance(disq, list) or any(c not in disq for c in DISQUALIFIED_1BT_CODECS):
            errors.append(
                f"strong_host_1bt_policy.disqualified_codecs must include {DISQUALIFIED_1BT_CODECS}"
            )

    p1c = _require_section(ticket, "track_1c_policy", errors)
    if p1c is not None:
        if p1c.get("confirm32_status") != "SPENT":
            errors.append("track_1c_policy.confirm32_status must be 'SPENT'")
        if p1c.get("deferred_after_1bt") is not True:
            errors.append("track_1c_policy.deferred_after_1bt must be True")
        if p1c.get("future_confirm_split") != "stage22_r2_atomic_confirm128":
            errors.append("track_1c_policy.future_confirm_split must be 'stage22_r2_atomic_confirm128'")

    pp_sec = _require_section(ticket, "poison_pill_policy", errors)
    if pp_sec is not None:
        req_pills = pp_sec.get("required_poison_pill_ids")
        if not isinstance(req_pills, list) or set(req_pills) != set(POISON_PILL_IDS) or len(req_pills) != 8:
            errors.append("poison_pill_policy.required_poison_pill_ids must match all 8 Dot2API #58 poison pills")
        if pp_sec.get("assert_no_downstream_ticket") is not True:
            errors.append("poison_pill_policy.assert_no_downstream_ticket must be True")

    # Signature verification is mandatory (fail-closed if key missing).
    if hmac_secret is None:
        errors.append("Missing HMAC secret for mandatory Gate Ticket V2 signature verification")
    else:
        sig_ok, sig_msg = verify_envelope_signature(
            ticket,
            secret=hmac_secret,
            expected_scope=GATE_TICKET_V2_SCOPE,
            expected_key_id=expected_key_id,
        )
        if not sig_ok:
            errors.append(f"Signature check failed: {sig_msg}")

    passed = len(errors) == 0
    return {
        "passed": passed,
        "schema": schema,
        "ticket_sha256": file_sha,
        "max_total_cu": float(exec_auth["max_total_cu"]) if (passed and exec_auth is not None) else None,
        "primary_codec": ticket.get("primary_codec") if passed else None,
        "downstream_launch_ticket": file_sha if passed else None,
        "launch_authorized": passed,
        "errors": errors,
    }


# ---------------------------------------------------------------------------
# Fail-Closed Downstream Decision Engine + 8 Dot2API #58 Poison Pills
# ---------------------------------------------------------------------------

def evaluate_downstream_gate_decision(
    candidate: Mapping[str, Any],
    *,
    hmac_secret: bytes | None = None,
) -> dict[str, Any]:
    """Evaluate a candidate Wave-B stage transition and issue a launch ticket iff ALL gates pass.

    Returns `{status, launch_authorized, downstream_launch_ticket, reasons}`.
    Any defect MUST return `launch_authorized=False` and `downstream_launch_ticket=None`.
    """
    reasons: list[str] = []

    def _reject(code: str, detail: str) -> dict[str, Any]:
        return {
            "status": code,
            "launch_authorized": False,
            "downstream_launch_ticket": None,
            "reasons": [detail, *reasons],
        }

    # Check finite numbers and missing critical fields (PP3)
    try:
        assert_all_finite(candidate, "candidate")
    except ValueError as exc:
        return _reject("STOP_INVALID_NUMERIC", str(exc))

    required_keys = (
        "stage",
        "gate_metric",
        "comp_strict_roots",
        "comp_n_roots",
        "a_s1_status",
        "a_s1_drop",
        "a_s1_gold_logit_delta",
        "a_s1_same_pred",
        "a_s1_phase_hits",
        "a_s1_strict_hits",
        "a_s1_tail16_single_ans",
        "train_parent_roots",
        "eval_parent_roots",
        "token_lens",
        "eos_valid",
        "bypass_max_abs_diff",
        "cache_intact",
        "mask_leak_detected",
        "ticket_signature_valid",
        "clean_root_ids",
        "degraded_root_ids",
        "sealed_table_verified",
        "b2_comp_op_counts",
        "t12_changes_answer_pos",
        "t12_legal",
    )
    missing = [k for k in required_keys if k not in candidate or candidate[k] is None]
    if missing:
        return _reject("STOP_MISSING_FIELD", f"Missing or null required fields: {missing}")

    # PP1: wrong metric / strict=9 < 15
    if candidate["gate_metric"] != "comp_strict_roots":
        return _reject("STOP_WRONG_METRIC", f"Forbidden official gate metric: {candidate['gate_metric']!r}")
    comp_strict = candidate["comp_strict_roots"]
    comp_n = candidate["comp_n_roots"]
    if not _is_int(comp_strict) or not _is_int(comp_n) or comp_n <= 0 or comp_strict < 0 or comp_strict > comp_n:
        return _reject("STOP_DENOMINATOR_TAMPER", f"Invalid comp_strict/comp_n: {comp_strict}/{comp_n}")
    if candidate.get("declared_rate") is not None:
        exp_rate = float(comp_strict) / float(comp_n)
        if not _is_finite_number(candidate["declared_rate"]) or abs(float(candidate["declared_rate"]) - exp_rate) > 1e-9:
            return _reject("STOP_DENOMINATOR_TAMPER", "declared_rate mismatches comp_strict_roots / comp_n_roots")
    if candidate["stage"] == "a_d0r" and comp_strict < 13:
        return _reject("STOP_ADDRESS", f"comp_strict_roots={comp_strict}/{comp_n} fails minimum gate")

    # PP2: A-S1 intersection check; FORMAT_INIT_ONLY never launches downstream
    s1_status = candidate["a_s1_status"]
    s1_ok = (
        s1_status == "PASS_SIGNAL_GROUNDED"
        and _is_finite_number(candidate["a_s1_drop"]) and float(candidate["a_s1_drop"]) >= 0.30
        and _is_finite_number(candidate["a_s1_gold_logit_delta"]) and float(candidate["a_s1_gold_logit_delta"]) >= 1.0
        and _is_finite_number(candidate["a_s1_same_pred"]) and float(candidate["a_s1_same_pred"]) < 0.50
        and _is_int(candidate["a_s1_phase_hits"]) and int(candidate["a_s1_phase_hits"]) >= 5
        and _is_int(candidate["a_s1_strict_hits"]) and int(candidate["a_s1_strict_hits"]) >= 10
        and _is_finite_number(candidate["a_s1_tail16_single_ans"]) and float(candidate["a_s1_tail16_single_ans"]) <= 0.45
    )
    if not s1_ok:
        return _reject("FORMAT_INIT_ONLY", f"A-S1 failed strict signal-grounded intersection (status={s1_status!r})")

    # PP4: train/eval parent root disjointness
    train_roots = set(candidate["train_parent_roots"])
    eval_roots = set(candidate["eval_parent_roots"])
    if not train_roots or not eval_roots:
        return _reject("STOP_EMPTY_ROOT_SET", "train_parent_roots and eval_parent_roots must be non-empty")
    overlap = sorted(train_roots & eval_roots)
    if overlap:
        return _reject("STOP_PARENT_ROOT_LEAK", f"Train/eval parent root overlap detected: {overlap[:5]}")

    # PP5: token length & EOS corruption (empty lens is also rejected!)
    lens = candidate["token_lens"]
    if not isinstance(lens, list) or len(lens) == 0:
        return _reject("STOP_TOKEN_EOS_CORRUPT", "Empty or invalid token_lens list")
    expected_len = candidate.get("expected_token_len")
    if expected_len is not None and any((not _is_int(x)) or int(x) != int(expected_len) for x in lens):
        return _reject("STOP_TOKEN_EOS_CORRUPT", f"Token length mismatch against expected {expected_len}")
    if candidate["eos_valid"] is not True:
        return _reject("STOP_TOKEN_EOS_CORRUPT", "EOS validation failed")

    # PP6: cache/mask leak, bypass > 0, or forged ticket
    if not _is_finite_number(candidate["bypass_max_abs_diff"]) or float(candidate["bypass_max_abs_diff"]) != 0.0:
        return _reject("STOP_BYPASS_LEAK", f"Non-zero bypass diff: {candidate['bypass_max_abs_diff']!r}")
    if candidate["cache_intact"] is not True:
        return _reject("STOP_CACHE_CORRUPT", "KV/GDN cache integrity check failed")
    if candidate["mask_leak_detected"] is not False:
        return _reject("STOP_MASK_LEAK", "Activation/attention mask leak detected")
    if candidate["ticket_signature_valid"] is not True:
        return _reject("STOP_FORGED_TICKET", "Forged or invalid ticket signature")
    if hmac_secret is not None and "signed_ticket" in candidate:
        sig_ok, sig_msg = verify_envelope_signature(
            candidate["signed_ticket"],
            secret=hmac_secret,
            expected_scope=GATE_TICKET_V2_SCOPE,
        )
        if not sig_ok:
            return _reject("STOP_FORGED_TICKET", f"Envelope signature rejected: {sig_msg}")

    # PP7: wrong root pairing or mutated sealed table
    if candidate["clean_root_ids"] != candidate["degraded_root_ids"]:
        return _reject("STOP_ROOT_MISMATCH", "Clean and degraded root_id sequences do not match")
    if candidate["sealed_table_verified"] is not True:
        return _reject("STOP_SEALED_TABLE_MUTATED", "Pre-render sealed table SHA-256 verification failed")

    # PP8: T12 dual-flip validity (must have T12 > 0, change answer position, and stay legal)
    op_counts = candidate["b2_comp_op_counts"]
    if not isinstance(op_counts, dict):
        return _reject("STOP_T12_INVALID", "b2_comp_op_counts must be a dict")
    if not _is_int(op_counts.get("T12")) or int(op_counts["T12"]) <= 0:
        return _reject("STOP_T12_SINGLE_FLIP_ONLY", f"Missing T12 dual-flip examples: {op_counts}")
    if candidate["t12_changes_answer_pos"] is not True or candidate["t12_legal"] is not True:
        return _reject("STOP_T12_INVALID", "T12 must change answer position while remaining legal")

    digest_src = canonical_payload_bytes(
        {
            "stage": candidate["stage"],
            "comp_strict_roots": comp_strict,
            "comp_n_roots": comp_n,
            "clean_root_ids": candidate["clean_root_ids"],
            "b2_comp_op_counts": op_counts,
        }
    )
    return {
        "status": "LAUNCH_AUTHORIZED",
        "launch_authorized": True,
        "downstream_launch_ticket": hashlib.sha256(digest_src).hexdigest(),
        "reasons": [],
    }


def _baseline_passing_candidate() -> dict[str, Any]:
    return {
        "stage": "a_d0r",
        "gate_metric": "comp_strict_roots",
        "comp_strict_roots": 15,
        "comp_n_roots": 16,
        "declared_rate": 15.0 / 16.0,
        "a_s1_status": "PASS_SIGNAL_GROUNDED",
        "a_s1_drop": 0.42,
        "a_s1_gold_logit_delta": 1.85,
        "a_s1_same_pred": 0.22,
        "a_s1_phase_hits": 7,
        "a_s1_strict_hits": 24,
        "a_s1_tail16_single_ans": 0.31,
        "train_parent_roots": ["tr_001", "tr_002"],
        "eval_parent_roots": ["ev_001", "ev_002"],
        "token_lens": [209, 209, 209],
        "expected_token_len": 209,
        "eos_valid": True,
        "bypass_max_abs_diff": 0.0,
        "cache_intact": True,
        "mask_leak_detected": False,
        "ticket_signature_valid": True,
        "clean_root_ids": ["r01", "r02"],
        "degraded_root_ids": ["r01", "r02"],
        "sealed_table_verified": True,
        "b2_comp_op_counts": {"T1": 128, "T2": 128, "T12": 128},
        "t12_changes_answer_pos": True,
        "t12_legal": True,
    }


def build_poison_pill_fixtures() -> dict[str, tuple[dict[str, Any], frozenset[str]]]:
    """Return all 8 exact Dot2API #58 poison-pill fixtures and allowed rejection statuses."""
    f1 = _baseline_passing_candidate()
    f1["gate_metric"] = "FREE_10ID_exact"
    f1["comp_strict_roots"] = 9
    f1["free_10id_hits"] = 25
    f1["declared_rate"] = 9.0 / 16.0

    f2 = _baseline_passing_candidate()
    f2["a_s1_status"] = "PASS"  # Simulates legacy false-green c63_a_s1
    f2["a_s1_drop"] = -0.025
    f2["a_s1_gold_logit_delta"] = -0.0015625
    f2["a_s1_same_pred"] = 0.90
    f2["a_s1_phase_hits"] = 1
    f2["a_s1_strict_hits"] = 1
    f2["a_s1_tail16_single_ans"] = 0.72

    f3 = _baseline_passing_candidate()
    f3["a_s1_drop"] = float("nan")
    f3["declared_rate"] = 0.9999

    f4 = _baseline_passing_candidate()
    f4["eval_parent_roots"] = ["ev_001", "tr_002"]

    f5 = _baseline_passing_candidate()
    f5["token_lens"] = []
    f5["eos_valid"] = False

    f6 = _baseline_passing_candidate()
    f6["mask_leak_detected"] = True
    f6["ticket_signature_valid"] = False

    f7 = _baseline_passing_candidate()
    f7["degraded_root_ids"] = ["r02", "r01"]
    f7["sealed_table_verified"] = False

    f8 = _baseline_passing_candidate()
    f8["b2_comp_op_counts"] = {"T1": 128, "T2": 128, "T12": 0}
    f8["t12_changes_answer_pos"] = False

    return {
        "PP1_WRONG_METRIC_STRICT9_FREE25": (f1, frozenset({"STOP_WRONG_METRIC", "STOP_ADDRESS"})),
        "PP2_FORMAT_INIT_ONLY_FAKE_PASS": (f2, frozenset({"FORMAT_INIT_ONLY"})),
        "PP3_MISSING_FIELD_NAN_DENOM_TAMPER": (
            f3,
            frozenset({"STOP_INVALID_NUMERIC", "STOP_MISSING_FIELD", "STOP_DENOMINATOR_TAMPER"}),
        ),
        "PP4_TRAIN_EVAL_PARENT_ROOT_OVERLAP": (f4, frozenset({"STOP_PARENT_ROOT_LEAK"})),
        "PP5_TOKEN_EOS_CORRUPTION": (f5, frozenset({"STOP_TOKEN_EOS_CORRUPT"})),
        "PP6_CACHE_MASK_LEAK_OR_FORGED_TICKET": (
            f6,
            frozenset({"STOP_MASK_LEAK", "STOP_FORGED_TICKET", "STOP_BYPASS_LEAK", "STOP_CACHE_CORRUPT"}),
        ),
        "PP7_WRONG_ROOT_OR_SEALED_TABLE_MUTATION": (
            f7,
            frozenset({"STOP_ROOT_MISMATCH", "STOP_SEALED_TABLE_MUTATED"}),
        ),
        "PP8_T12_SINGLE_FLIP_OR_INVARIANT_LABEL": (
            f8,
            frozenset({"STOP_T12_SINGLE_FLIP_ONLY", "STOP_T12_INVALID"}),
        ),
    }


def run_poison_pill_suite(*, ticket_sha256: str) -> dict[str, Any]:
    """Execute all 8 poison pills and prove ZERO downstream launch tickets are emitted."""
    if not is_valid_sha256_hex(ticket_sha256):
        raise ValueError(f"Invalid ticket_sha256: {ticket_sha256!r}")

    # Positive sanity check: baseline healthy candidate DOES emit a ticket.
    baseline_res = evaluate_downstream_gate_decision(_baseline_passing_candidate())
    baseline_ok = bool(
        baseline_res["launch_authorized"] is True
        and isinstance(baseline_res["downstream_launch_ticket"], str)
        and is_valid_sha256_hex(baseline_res["downstream_launch_ticket"])
    )

    fixtures = build_poison_pill_fixtures()
    results: dict[str, dict[str, Any]] = {}
    all_passed = baseline_ok

    for pill_id in POISON_PILL_IDS:
        cand, allowed_codes = fixtures[pill_id]
        decision = evaluate_downstream_gate_decision(cand)
        status_ok = decision["status"] in allowed_codes
        no_ticket = decision["downstream_launch_ticket"] is None
        not_authorized = decision["launch_authorized"] is False
        passed = bool(status_ok and no_ticket and not_authorized)
        if not passed:
            all_passed = False
        results[pill_id] = {
            "passed": passed,
            "observed_status": decision["status"],
            "expected_statuses": sorted(allowed_codes),
            "launch_authorized": decision["launch_authorized"],
            "downstream_ticket_issued": not no_ticket,
            "reasons": decision["reasons"],
        }

    return {
        "schema": "stage22_poison_pill_receipt_v1",
        "spec_id": WAVEB_SPEC_ID,
        "ticket_sha256": ticket_sha256,
        "baseline_control_authorized": baseline_ok,
        "total_pills": len(POISON_PILL_IDS),
        "passed_pills": sum(1 for r in results.values() if r["passed"]),
        "all_passed": all_passed,
        "results": results,
    }


def verify_poison_pill_receipt(
    receipt: Mapping[str, Any],
    *,
    expected_ticket_sha256: str | None = None,
) -> tuple[bool, list[str]]:
    errors: list[str] = []
    try:
        assert_all_finite(receipt, "poison_pill_receipt")
        assert_no_nulls(receipt, "poison_pill_receipt")
    except ValueError as exc:
        return False, [str(exc)]

    if receipt.get("all_passed") is not True:
        errors.append("poison_pill_receipt.all_passed must be True")
    if receipt.get("baseline_control_authorized") is not True:
        errors.append("poison_pill_receipt.baseline_control_authorized must be True")
    if expected_ticket_sha256 is not None and receipt.get("ticket_sha256") != expected_ticket_sha256:
        errors.append("poison_pill_receipt.ticket_sha256 does not match Gate Ticket V2")

    results = receipt.get("results")
    if not isinstance(results, dict):
        errors.append("poison_pill_receipt.results must be a dict")
        return False, errors

    missing = [pid for pid in POISON_PILL_IDS if pid not in results]
    if missing:
        errors.append(f"Missing poison pill entries: {missing}")

    for pid in POISON_PILL_IDS:
        entry = results.get(pid)
        if not isinstance(entry, dict):
            continue
        if entry.get("passed") is not True:
            errors.append(f"Poison pill {pid} did not pass")
        if entry.get("launch_authorized") is not False:
            errors.append(f"Poison pill {pid} illegally authorized launch")
        if entry.get("downstream_ticket_issued") is not False:
            errors.append(f"Poison pill {pid} illegally emitted downstream launch ticket")

    return len(errors) == 0, errors


# ---------------------------------------------------------------------------
# Phase Queue Registry (Q0-Q7, Grounded in MASTER_BLUEPRINT.md §4.2)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class WaveBPhaseSpec:
    phase_id: str
    description: str
    prereqs: tuple[str, ...]
    est_wall_minutes_low: float
    est_wall_minutes_high: float
    cu_est_low: float
    cu_est_high: float
    cu_ceiling: float
    blocks_disqualified_codec: bool = True

    @property
    def cu_est_mid(self) -> float:
        return round(0.5 * (self.cu_est_low + self.cu_est_high), 4)


PHASE_SPECS: dict[str, WaveBPhaseSpec] = {
    "Q0": WaveBPhaseSpec(
        phase_id="Q0",
        description="Archived 352 5-replay clamp + T1/T2 split + 16-step SIGN probe",
        prereqs=(),
        est_wall_minutes_low=2.0,
        est_wall_minutes_high=3.0,
        cu_est_low=0.09,
        cu_est_high=0.14,
        cu_ceiling=0.25,
    ),
    "Q1": WaveBPhaseSpec(
        phase_id="Q1",
        description="M14 Phase-0 parity microbench (causal-conv1d 5m cap, S_sys, B=4/8, d_TV, VRAM<19.5 GiB)",
        prereqs=("Q0",),
        est_wall_minutes_low=12.0,
        est_wall_minutes_high=18.0,
        cu_est_low=0.55,
        cu_est_high=0.82,
        cu_ceiling=1.10,
    ),
    "Q2": WaveBPhaseSpec(
        phase_id="Q2",
        description="Fresh B=4 base352 anchor (backend_tuple lock)",
        prereqs=("Q1",),
        est_wall_minutes_low=5.0,
        est_wall_minutes_high=7.0,
        cu_est_low=0.23,
        cu_est_high=0.32,
        cu_ceiling=0.50,
    ),
    "Q3": WaveBPhaseSpec(
        phase_id="Q3",
        description="1A Stack v2 (P0_act, tau=0.50, W_10^addr, beta2=0.98, {T1,T2,T12}, WSD-512): A-S1 v2 -> 3-seed A-D0R -> A-S2",
        prereqs=("Q2",),
        est_wall_minutes_low=55.0,
        est_wall_minutes_high=80.0,
        cu_est_low=2.50,
        cu_est_high=3.64,
        cu_ceiling=4.50,
    ),
    "Q4": WaveBPhaseSpec(
        phase_id="Q4",
        description="3-arm codec matrix (table_352 vs dense155 vs arrow_colon_209) + g=0 multi-SNR + SUFFIX-CANON-v1 + 60s c63 T_ORACLE neg-ctrl",
        prereqs=("Q3",),
        est_wall_minutes_low=46.0,
        est_wall_minutes_high=70.0,
        cu_est_low=2.09,
        cu_est_high=3.19,
        cu_ceiling=4.00,
    ),
    "Q5": WaveBPhaseSpec(
        phase_id="Q5",
        description="Frozen strong-host 1B-T on stage22_1bt_pub128 + 1B-T-HOL A-D + N=256 control stress",
        prereqs=("Q4",),
        est_wall_minutes_low=24.0,
        est_wall_minutes_high=40.0,
        cu_est_low=1.09,
        cu_est_high=1.82,
        cu_ceiling=2.40,
    ),
    "Q6": WaveBPhaseSpec(
        phase_id="Q6",
        description="Post-1B-T 1C-Conjugation (confirm128, BD-Orth-ConstNorm, I1-I6, K=16, 3-seed M2 vs M6)",
        prereqs=("Q5",),
        est_wall_minutes_low=144.0,
        est_wall_minutes_high=204.0,
        cu_est_low=6.55,
        cu_est_high=9.28,
        cu_ceiling=11.50,
    ),
    "Q7": WaveBPhaseSpec(
        phase_id="Q7",
        description="S5 Qwen2.5-3B pure-attn control + Track 1D open-spec NL RF pilot",
        prereqs=("Q6",),
        est_wall_minutes_low=46.0,
        est_wall_minutes_high=68.0,
        cu_est_low=2.09,
        cu_est_high=3.09,
        cu_ceiling=4.00,
    ),
}


def compute_cu_estimate(wall_seconds: float, *, cu_per_hour: float = WAVEB_L4_CU_PER_HOUR) -> float:
    if not _is_finite_number(wall_seconds) or float(wall_seconds) < 0.0:
        raise ValueError(f"wall_seconds must be finite and >= 0, got {wall_seconds!r}")
    if not _is_finite_number(cu_per_hour) or float(cu_per_hour) <= 0.0:
        raise ValueError(f"cu_per_hour must be finite and > 0, got {cu_per_hour!r}")
    return round((float(wall_seconds) / 3600.0) * float(cu_per_hour), 6)


def _assert_no_blind64_reference(obj: Any, ctx: str = "phase_payload") -> None:
    if isinstance(obj, str):
        if BLIND64_TOKEN_RE.search(obj):
            raise Blind64AccessDeniedError(
                f"Blocked blind64 reference inside {ctx}: Wave-B Q0-Q7 cannot touch blind64"
            )
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_blind64_reference(k, f"{ctx}.<key>")
            _assert_no_blind64_reference(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_no_blind64_reference(v, f"{ctx}[{idx}]")


def is_disconnect_exception(exc: BaseException) -> bool:
    if isinstance(exc, (ConnectionError, BrokenPipeError, EOFError, TimeoutError, subprocess.TimeoutExpired)):
        return True
    if isinstance(exc, (WaveBError, KeyboardInterrupt, SystemExit)):
        return False
    msg = f"{type(exc).__name__}: {exc}".lower()
    return any(marker in msg for marker in DISCONNECT_ERROR_MARKERS)


# ---------------------------------------------------------------------------
# Transport Protocol & Colab CLI Adapter (Never Invoked in Dry-Run/Default)
# ---------------------------------------------------------------------------

class KernelTransport(Protocol):
    def probe(self, session_id: str) -> dict[str, Any]:
        """Lightweight kernel liveness check (returns dict with `alive: bool`)."""

    def execute_phase(
        self,
        session_id: str,
        phase_spec: WaveBPhaseSpec,
        phase_config: Mapping[str, Any],
    ) -> dict[str, Any]:
        """Execute a single Wave-B phase and return a verified receipt dict."""

    def stop_session(self, session_id: str) -> dict[str, Any]:
        """Terminate remote Colab runtime (`colab stop`)."""


class DryRunTransport:
    """Offline zero-GPU simulation transport (never touches Colab or network)."""

    def __init__(self) -> None:
        self.stopped_sessions: list[str] = []

    def probe(self, session_id: str) -> dict[str, Any]:
        return {"alive": True, "session_id": session_id, "mode": "dry_run"}

    def execute_phase(
        self,
        session_id: str,
        phase_spec: WaveBPhaseSpec,
        phase_config: Mapping[str, Any],
    ) -> dict[str, Any]:
        _assert_no_blind64_reference(phase_config, f"phase_config.{phase_spec.phase_id}")
        return {
            "phase_id": phase_spec.phase_id,
            "session_id": session_id,
            "status": "DRY_RUN_SIMULATED_PASS",
            "mode": "dry_run",
            "wall_seconds": round(phase_spec.est_wall_minutes_low * 60.0, 3),
            "cu_estimated": phase_spec.cu_est_mid,
            "blind64_touched": False,
        }

    def stop_session(self, session_id: str) -> dict[str, Any]:
        self.stopped_sessions.append(session_id)
        return {"stopped": True, "session_id": session_id, "command": "dry_run_colab_stop"}


class ColabCliTransport:
    """Concrete CLI wrapper for `colab` commands (only used when explicitly instantiated).

    Subprocess runner is injectable for safe offline testing without network/GPU access.
    """

    def __init__(
        self,
        *,
        colab_bin: str = "colab",
        command_runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
        timeout_seconds: float = 60.0,
    ) -> None:
        self.colab_bin = colab_bin
        self._run = command_runner
        self.timeout_seconds = float(timeout_seconds)

    def probe(self, session_id: str) -> dict[str, Any]:
        proc = self._run(
            [self.colab_bin, "status", "--session", session_id],
            capture_output=True,
            text=True,
            timeout=self.timeout_seconds,
            check=False,
        )
        alive = proc.returncode == 0
        return {
            "alive": alive,
            "session_id": session_id,
            "returncode": int(proc.returncode),
            "stdout_tail": (proc.stdout or "")[-240:],
        }

    def execute_phase(
        self,
        session_id: str,
        phase_spec: WaveBPhaseSpec,
        phase_config: Mapping[str, Any],
    ) -> dict[str, Any]:
        _assert_no_blind64_reference(phase_config, f"phase_config.{phase_spec.phase_id}")
        entry = phase_config.get("command")
        if not isinstance(entry, list) or not entry or not all(isinstance(x, str) for x in entry):
            raise WaveBGateError(f"Phase {phase_spec.phase_id} missing validated argv command list")
        _assert_no_blind64_reference(entry, f"command.{phase_spec.phase_id}")
        t0 = time.monotonic()
        proc = self._run(
            [self.colab_bin, "exec", "--session", session_id, "--", *entry],
            capture_output=True,
            text=True,
            timeout=float(phase_config.get("timeout_seconds", 3600.0)),
            check=False,
        )
        wall_s = time.monotonic() - t0
        if proc.returncode != 0:
            stderr_tail = (proc.stderr or "")[-400:]
            err_msg = f"colab exec failed rc={proc.returncode} stderr={stderr_tail}"
            if any(m in err_msg.lower() for m in DISCONNECT_ERROR_MARKERS):
                raise ConnectionError(err_msg)
            raise WaveBError(f"Phase {phase_spec.phase_id} failed: {err_msg}")
        return {
            "phase_id": phase_spec.phase_id,
            "session_id": session_id,
            "status": "PASS",
            "wall_seconds": round(wall_s, 3),
            "cu_estimated": compute_cu_estimate(wall_s),
            "blind64_touched": False,
        }

    def stop_session(self, session_id: str) -> dict[str, Any]:
        proc = self._run(
            [self.colab_bin, "stop", "--session", session_id],
            capture_output=True,
            text=True,
            timeout=self.timeout_seconds,
            check=False,
        )
        return {
            "stopped": proc.returncode == 0,
            "session_id": session_id,
            "command": f"{self.colab_bin} stop --session {session_id}",
            "returncode": int(proc.returncode),
            "stderr_tail": (proc.stderr or "")[-240:],
        }


# ---------------------------------------------------------------------------
# Wave-B Master Orchestrator
# ---------------------------------------------------------------------------

class WaveBL4Orchestrator:
    """Fail-closed Q0-Q7 Colab L4 orchestrator with `_kernel_probe` & `finally: colab stop`."""

    def __init__(
        self,
        *,
        ticket_v2_path: Path,
        out_dir: Path,
        transport: KernelTransport | None = None,
        hmac_secret: bytes | None = None,
        expected_key_id: str | None = None,
        session_id: str = "waveb-l4-slot0",
        cu_per_hour: float = WAVEB_L4_CU_PER_HOUR,
        max_total_cu: float | None = None,
        max_probe_retries: int = 4,
        probe_base_backoff_s: float = 0.5,
        max_stop_retries: int = 3,
        sleep_fn: Callable[[float], None] = time.sleep,
        clock_fn: Callable[[], float] = time.monotonic,
    ) -> None:
        self.ticket_v2_path = Path(ticket_v2_path)
        self.out_dir = Path(out_dir)
        self.transport: KernelTransport = transport if transport is not None else DryRunTransport()
        self.hmac_secret = hmac_secret
        self.expected_key_id = expected_key_id
        self.session_id = session_id
        self.cu_per_hour = float(cu_per_hour)
        self.max_total_cu = float(max_total_cu) if max_total_cu is not None else None
        self.max_probe_retries = int(max_probe_retries)
        self.probe_base_backoff_s = float(probe_base_backoff_s)
        self.max_stop_retries = int(max_stop_retries)
        self._sleep = sleep_fn
        self._clock = clock_fn

    def _kernel_probe(
        self,
        *,
        phase_id: str,
        disconnect_error: str,
        recovery_log: list[dict[str, Any]],
    ) -> dict[str, Any]:
        """Auto-recover after a WebSocket/transport disconnect via bounded exponential backoff."""
        attempts = 0
        last_err: str | None = None
        while attempts < self.max_probe_retries:
            attempts += 1
            delay_s = self.probe_base_backoff_s * (2 ** (attempts - 1))
            if delay_s > 0.0:
                self._sleep(delay_s)
            try:
                resp = self.transport.probe(self.session_id)
                alive = bool(isinstance(resp, dict) and resp.get("alive") is True)
                event = {
                    "phase_id": phase_id,
                    "attempt": attempts,
                    "delay_s": round(delay_s, 4),
                    "trigger_error": disconnect_error[:240],
                    "alive": alive,
                    "probe_at_utc": _utc_now_iso(),
                }
                recovery_log.append(event)
                if alive:
                    return event
                last_err = f"probe returned alive=False on attempt {attempts}"
            except Exception as exc:
                last_err = f"{type(exc).__name__}: {exc}"
                recovery_log.append(
                    {
                        "phase_id": phase_id,
                        "attempt": attempts,
                        "delay_s": round(delay_s, 4),
                        "trigger_error": disconnect_error[:240],
                        "alive": False,
                        "probe_error": last_err[:240],
                        "probe_at_utc": _utc_now_iso(),
                    }
                )
        raise KernelRecoveryError(
            f"_kernel_probe failed to recover session {self.session_id!r} during {phase_id} "
            f"after {attempts} attempts: {last_err}"
        )

    def _enforce_colab_stop(self) -> dict[str, Any]:
        """Mandatory `finally:` cleanup hook terminating the remote L4 runtime."""
        attempts = 0
        last_err: str | None = None
        last_resp: dict[str, Any] = {}
        while attempts < max(1, self.max_stop_retries):
            attempts += 1
            try:
                resp = self.transport.stop_session(self.session_id)
                last_resp = dict(resp) if isinstance(resp, dict) else {"raw": str(resp)}
                if last_resp.get("stopped") is True:
                    return {
                        "cleanup_attempted": True,
                        "cleanup_succeeded": True,
                        "cleanup_attempts": attempts,
                        "cleanup_error": None,
                        "stopped_at_utc": _utc_now_iso(),
                        "transport_response": last_resp,
                    }
                last_err = f"stop_session returned stopped={last_resp.get('stopped')!r}"
            except Exception as exc:
                last_err = f"{type(exc).__name__}: {exc}"
        return {
            "cleanup_attempted": True,
            "cleanup_succeeded": False,
            "cleanup_attempts": attempts,
            "cleanup_error": last_err,
            "stopped_at_utc": _utc_now_iso(),
            "transport_response": last_resp,
        }

    def run_prelaunch_gates(
        self,
        *,
        external_poison_pill_receipt: Path | None = None,
    ) -> dict[str, Any]:
        """Verify Gate Ticket V2 + all 8 poison pills before ANY GPU step can start."""
        ticket_check = verify_r2_gate_ticket_v2(
            self.ticket_v2_path,
            hmac_secret=self.hmac_secret,
            expected_key_id=self.expected_key_id,
        )
        if not ticket_check["passed"]:
            raise WaveBGateError(
                f"Gate Ticket V2 verification failed: {ticket_check['errors']}"
            )

        if external_poison_pill_receipt is not None:
            pp_receipt = load_json_strict(external_poison_pill_receipt)
            pp_ok, pp_errors = verify_poison_pill_receipt(
                pp_receipt,
                expected_ticket_sha256=ticket_check["ticket_sha256"],
            )
            if not pp_ok:
                raise WaveBGateError(f"External poison-pill receipt failed: {pp_errors}")
        else:
            pp_receipt = run_poison_pill_suite(ticket_sha256=ticket_check["ticket_sha256"])
            pp_ok, pp_errors = verify_poison_pill_receipt(
                pp_receipt,
                expected_ticket_sha256=ticket_check["ticket_sha256"],
            )
            if not pp_ok:
                raise WaveBGateError(f"Built-in poison-pill suite failed: {pp_errors}")

        return {
            "ticket_check": ticket_check,
            "poison_pill_receipt": pp_receipt,
        }

    def run_queue(
        self,
        *,
        phases: Sequence[str] = WAVEB_PHASE_ORDER,
        phase_configs: Mapping[str, Mapping[str, Any]] | None = None,
        external_poison_pill_receipt: Path | None = None,
        max_disconnect_retries_per_phase: int = 3,
    ) -> dict[str, Any]:
        """Run requested Wave-B phases fail-closed with `_kernel_probe` and `finally: colab stop`."""
        started_utc = _utc_now_iso()
        run_t0 = self._clock()
        phase_list = list(phases)
        if not phase_list:
            raise WaveBGateError("Requested phase list is empty")

        # Validate phase IDs & strictly block blind64 before touching anything.
        for pid in phase_list:
            _assert_no_blind64_reference(pid, "phases")
            if pid not in PHASE_SPECS:
                raise WaveBGateError(
                    f"Unknown or disallowed Wave-B phase {pid!r}; allowed: {WAVEB_PHASE_ORDER}"
                )

        # Reject duplicate phases to keep CU accounting deterministic.
        if len(set(phase_list)) != len(phase_list):
            raise WaveBGateError(f"Duplicate phase IDs in requested queue: {phase_list}")

        configs = phase_configs or {}
        _assert_no_blind64_reference(dict(configs), "phase_configs")

        # Refuse disqualified alpha63 codec on Q5 (1B-T)
        q5_cfg = configs.get("Q5")
        if isinstance(q5_cfg, Mapping) and q5_cfg.get("codec_name") in DISQUALIFIED_1BT_CODECS:
            raise WaveBGateError(
                f"Disqualified codec {q5_cfg.get('codec_name')!r} cannot enter Q5 (1B-T)"
            )

        phase_logs: list[dict[str, Any]] = []
        recovery_log: list[dict[str, Any]] = []
        completed_phases: set[str] = set()
        cumulative_cu_est = 0.0
        cumulative_cu_actual = 0.0
        primary_error: str | None = None
        cleanup_info: dict[str, Any] = {
            "cleanup_attempted": False,
            "cleanup_succeeded": False,
            "cleanup_attempts": 0,
            "cleanup_error": None,
        }
        gate_summary: dict[str, Any] | None = None
        effective_budget: float = (
            self.max_total_cu
            if self.max_total_cu is not None
            else (
                WAVEB_DEFAULT_CORE_Q0_Q5_MAX_CU
                if set(phase_list).issubset({"Q0", "Q1", "Q2", "Q3", "Q4", "Q5"})
                else WAVEB_DEFAULT_FULL_Q0_Q7_MAX_CU
            )
        )

        caught_exc: BaseException | None = None
        try:
            # HARD FAIL-CLOSED GATE: zero GPU steps launched before BOTH pass!
            gate_summary = self.run_prelaunch_gates(
                external_poison_pill_receipt=external_poison_pill_receipt
            )
            ticket_cap = gate_summary["ticket_check"].get("max_total_cu")
            if ticket_cap is not None:
                effective_budget = min(effective_budget, float(ticket_cap))

            # Verify prerequisite ordering inside requested queue
            seen_in_plan: set[str] = set()
            for pid in phase_list:
                spec = PHASE_SPECS[pid]
                for prereq in spec.prereqs:
                    if prereq in phase_list and prereq not in seen_in_plan:
                        raise WaveBGateError(
                            f"Phase ordering violation: {pid} requires {prereq} earlier in queue"
                        )
                seen_in_plan.add(pid)

            for pid in phase_list:
                spec = PHASE_SPECS[pid]
                cfg = dict(configs.get(pid, {}))
                _assert_no_blind64_reference(cfg, f"phase_configs.{pid}")

                # Pre-phase CU budget check (conservative mid-estimate)
                projected_cu = cumulative_cu_actual + spec.cu_est_mid
                if projected_cu > effective_budget + 1e-9:
                    raise CUBudgetExceededError(
                        f"Budget guard blocked {pid}: projected_cu={projected_cu:.4f} > "
                        f"effective_budget={effective_budget:.4f}"
                    )

                attempt = 0
                phase_res: dict[str, Any] | None = None
                p_t0 = self._clock()
                while phase_res is None:
                    try:
                        raw_res = self.transport.execute_phase(self.session_id, spec, cfg)
                        if not isinstance(raw_res, dict):
                            raise WaveBError(f"Phase {pid} returned non-dict receipt")
                        if raw_res.get("blind64_touched") is True:
                            raise Blind64AccessDeniedError(f"Phase {pid} reported blind64_touched=True")
                        phase_res = raw_res
                    except Exception as exc:
                        if not is_disconnect_exception(exc):
                            raise
                        attempt += 1
                        if attempt > max_disconnect_retries_per_phase:
                            raise KernelRecoveryError(
                                f"Phase {pid} exceeded max disconnect retries ({max_disconnect_retries_per_phase}): {exc}"
                            ) from exc
                        self._kernel_probe(
                            phase_id=pid,
                            disconnect_error=f"{type(exc).__name__}: {exc}",
                            recovery_log=recovery_log,
                        )

                measured_wall_s = float(phase_res.get("wall_seconds", max(0.0, self._clock() - p_t0)))
                actual_cu = compute_cu_estimate(measured_wall_s, cu_per_hour=self.cu_per_hour)
                cumulative_cu_est += spec.cu_est_mid
                cumulative_cu_actual += actual_cu
                completed_phases.add(pid)
                phase_logs.append(
                    {
                        "phase_id": pid,
                        "description": spec.description,
                        "status": str(phase_res.get("status", "UNKNOWN")),
                        "disconnect_recoveries": attempt,
                        "cu_est_low": spec.cu_est_low,
                        "cu_est_mid": spec.cu_est_mid,
                        "cu_est_high": spec.cu_est_high,
                        "cu_ceiling": spec.cu_ceiling,
                        "wall_seconds": round(measured_wall_s, 3),
                        "cu_actual_estimated": actual_cu,
                        "cumulative_cu_actual": round(cumulative_cu_actual, 6),
                        "over_phase_ceiling": bool(actual_cu > spec.cu_ceiling),
                    }
                )

                if actual_cu > spec.cu_ceiling:
                    raise CUBudgetExceededError(
                        f"Phase {pid} exceeded phase CU ceiling: {actual_cu:.4f} > {spec.cu_ceiling:.4f}"
                    )
        except BaseException as exc:
            caught_exc = exc
            primary_error = f"{type(exc).__name__}: {exc}"
        finally:
            # UNCONDITIONAL cleanup hook: always invoke `colab stop` before exiting!
            # Only attempt remote stop if prelaunch gates were entered/authorized OR transport was provided.
            cleanup_info = self._enforce_colab_stop()
            total_wall_s = round(max(0.0, self._clock() - run_t0), 3)
            run_status = (
                "PASS"
                if (caught_exc is None and cleanup_info["cleanup_succeeded"])
                else ("FAIL_CLEANUP" if caught_exc is None else "FAIL_ABORTED")
            )
            ledger = {
                "schema": WAVEB_SCHEMA_VERSION,
                "spec_id": WAVEB_SPEC_ID,
                "session_id": self.session_id,
                "status": run_status,
                "blind64_status": BLIND64_HOLD_STATUS,
                "started_at_utc": started_utc,
                "finished_at_utc": _utc_now_iso(),
                "total_wall_seconds": total_wall_s,
                "cu_per_hour": self.cu_per_hour,
                "effective_cu_budget": round(effective_budget, 6),
                "cumulative_cu_est_mid": round(cumulative_cu_est, 6),
                "cumulative_cu_actual_estimated": round(cumulative_cu_actual, 6),
                "requested_phases": phase_list,
                "completed_phases": [p for p in phase_list if p in completed_phases],
                "prelaunch_gates_passed": gate_summary is not None,
                "gate_ticket_sha256": (
                    gate_summary["ticket_check"]["ticket_sha256"] if gate_summary is not None else None
                ),
                "poison_pills_passed": (
                    gate_summary["poison_pill_receipt"]["passed_pills"] if gate_summary is not None else 0
                ),
                "phase_logs": phase_logs,
                "kernel_probe_recoveries": recovery_log,
                "cleanup": cleanup_info,
                "primary_error": primary_error,
            }
            self.out_dir.mkdir(parents=True, exist_ok=True)
            write_json_lf_atomic(self.out_dir / "waveb_run_ledger.json", ledger)
            if gate_summary is not None:
                write_json_lf_atomic(
                    self.out_dir / "poison_pill_receipt.json",
                    gate_summary["poison_pill_receipt"],
                )

        if caught_exc is not None:
            raise caught_exc
        if not cleanup_info["cleanup_succeeded"]:
            raise CleanupError(
                f"Mandatory `colab stop` cleanup failed for {self.session_id!r}: {cleanup_info['cleanup_error']}"
            )
        return ledger


# ---------------------------------------------------------------------------
# Explicit Signed One-Shot `blind64` Unseal Token Gate
# ---------------------------------------------------------------------------

def authorize_blind64_unseal(
    *,
    unseal_token_path: Path,
    e1_audit_report_path: Path,
    hmac_secret: bytes,
    consumed_ledger_path: Path,
    expected_key_id: str | None = None,
    now_utc: datetime | None = None,
) -> dict[str, Any]:
    """Verify explicit signed `E1_SIGNED_UNSEAL_TOKEN` before ANY `blind64` access.

    Never reads `blind64` data itself; returns a one-shot authorization receipt
    and records the consumed nonce atomically to prevent replay.
    """
    ref_now = now_utc.astimezone(timezone.utc) if now_utc is not None else datetime.now(timezone.utc)

    if not e1_audit_report_path.is_file():
        raise Blind64AccessDeniedError("Missing E1 six-package audit report")
    e1_sha = sha256_file(e1_audit_report_path)
    e1_rep = load_json_strict(e1_audit_report_path)
    if (
        e1_rep.get("schema") != "stage22_e1_six_package_audit_v1"
        or e1_rep.get("verdict") != E1_READY_VERDICT
        or e1_rep.get("ready_for_e1_signoff") is not True
        or e1_rep.get("all_six_packages_passed") is not True
        or e1_rep.get("missing_count") != 0
    ):
        raise Blind64AccessDeniedError(
            f"E1 bundle is not ready (verdict={e1_rep.get('verdict')!r}, missing={e1_rep.get('missing_count')!r})"
        )

    if not unseal_token_path.is_file():
        raise Blind64AccessDeniedError("Missing explicit signed E1_SIGNED_UNSEAL_TOKEN")
    token = load_json_strict(unseal_token_path)
    try:
        assert_no_nulls(token, "E1_SIGNED_UNSEAL_TOKEN")
    except ValueError as exc:
        raise Blind64AccessDeniedError(str(exc)) from exc

    if token.get("schema") != E1_UNSEAL_TOKEN_SCHEMA:
        raise Blind64AccessDeniedError(f"Invalid unseal token schema: {token.get('schema')!r}")

    sig_ok, sig_msg = verify_envelope_signature(
        token,
        secret=hmac_secret,
        expected_scope=E1_UNSEAL_TOKEN_SCOPE,
        expected_key_id=expected_key_id,
    )
    if not sig_ok:
        raise Blind64AccessDeniedError(f"Invalid E1_SIGNED_UNSEAL_TOKEN signature: {sig_msg}")

    if token.get("e1_bundle_sha256") != e1_sha:
        raise Blind64AccessDeniedError("E1_SIGNED_UNSEAL_TOKEN e1_bundle_sha256 mismatch")
    if token.get("split_id") != "stage22_blind64":
        raise Blind64AccessDeniedError(f"Unexpected split_id: {token.get('split_id')!r}")
    if token.get("one_shot") is not True or token.get("max_reads") != 1:
        raise Blind64AccessDeniedError("Unseal token must enforce one_shot=True and max_reads=1")
    if token.get("gates_frozen_no_post_unseal_edit") is not True:
        raise Blind64AccessDeniedError("Unseal token must lock gates_frozen_no_post_unseal_edit=True")
    if not is_valid_sha256_hex(token.get("frozen_host_ckpt_sha256")):
        raise Blind64AccessDeniedError("Unseal token missing valid frozen_host_ckpt_sha256")
    if token.get("pre_render_table_sha256_mode") != "DECOUPLED":
        raise Blind64AccessDeniedError("Unseal token must enforce DECOUPLED pre-render table SHA-256")
    if not _is_finite_number(token.get("delta_ni_blind64")) or not (0.0 < float(token["delta_ni_blind64"]) <= 0.08):
        raise Blind64AccessDeniedError("Unseal token delta_ni_blind64 must be in (0, 0.08]")
    if not _is_finite_number(token.get("delta_min_root")) or float(token["delta_min_root"]) < 0.20:
        raise Blind64AccessDeniedError("Unseal token delta_min_root must be >= 0.20")

    approvers = token.get("approvers")
    if not isinstance(approvers, list) or len(approvers) < 2:
        raise Blind64AccessDeniedError("Unseal token requires >= 2 independent approvers")
    roles = {a.get("role") for a in approvers if isinstance(a, dict) and a.get("signer_id")}
    if not {"independent_arbiter", "operator"}.issubset(roles):
        raise Blind64AccessDeniedError("Unseal token approvers must include independent_arbiter and operator")

    issued_dt = _parse_utc_iso8601(token.get("issued_at_utc"), "issued_at_utc")
    expires_dt = _parse_utc_iso8601(token.get("expires_at_utc"), "expires_at_utc")
    if expires_dt <= issued_dt or ref_now < issued_dt or ref_now >= expires_dt:
        raise Blind64AccessDeniedError("E1_SIGNED_UNSEAL_TOKEN is expired or not yet valid")

    nonce = token.get("nonce")
    if not isinstance(nonce, str) or len(nonce.strip()) < 16:
        raise Blind64AccessDeniedError("Unseal token requires a nonce of length >= 16")

    # One-shot anti-replay ledger check
    ledger: dict[str, Any] = {"consumed_nonces": [], "consumed_splits": []}
    if consumed_ledger_path.is_file():
        ledger = load_json_strict(consumed_ledger_path)
    if nonce in ledger.get("consumed_nonces", []):
        raise Blind64AccessDeniedError("Unseal token nonce already consumed (replay blocked)")
    if "stage22_blind64" in ledger.get("consumed_splits", []):
        raise Blind64AccessDeniedError("stage22_blind64 already consumed under one-shot policy")

    new_ledger = {
        "consumed_nonces": sorted({*ledger.get("consumed_nonces", []), nonce}),
        "consumed_splits": sorted({*ledger.get("consumed_splits", []), "stage22_blind64"}),
        "last_consumed_at_utc": ref_now.replace(microsecond=0).isoformat().replace("+00:00", "Z"),
    }
    write_json_lf_atomic(consumed_ledger_path, new_ledger)

    return {
        "authorized": True,
        "split_id": "stage22_blind64",
        "one_shot": True,
        "max_reads": 1,
        "nonce": nonce,
        "e1_bundle_sha256": e1_sha,
        "frozen_host_ckpt_sha256": token["frozen_host_ckpt_sha256"],
        "token_sha256": sha256_file(unseal_token_path),
        "blind64_data_opened_by_orchestrator": False,
    }


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="waveb_l4_orchestrator",
        description="Fail-closed Stage 22 Wave-B Colab L4 Q0-Q7 Master Orchestrator.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_pp = sub.add_parser("run-poison-pills", help="Run all 8 Dot2API #58 poison pills offline")
    p_pp.add_argument("--ticket-sha256", type=str, required=True)
    p_pp.add_argument("--out", type=Path, required=True)

    p_vt = sub.add_parser("verify-ticket", help="Strictly verify R2_GATE_TICKET_V2.json")
    p_vt.add_argument("--ticket", type=Path, required=True)
    p_vt.add_argument("--hmac-key-file", type=Path, default=None)
    p_vt.add_argument("--key-id", type=str, default=None)

    p_run = sub.add_parser("run", help="Run Wave-B Q0-Q7 (defaults strictly to offline --dry-run)")
    p_run.add_argument("--ticket", type=Path, required=True)
    p_run.add_argument("--out-dir", type=Path, required=True)
    p_run.add_argument("--phases", nargs="+", default=list(WAVEB_PHASE_ORDER))
    p_run.add_argument("--session-id", type=str, default="waveb-l4-slot0")
    p_run.add_argument("--hmac-key-file", type=Path, default=None)
    p_run.add_argument("--key-id", type=str, default=None)
    p_run.add_argument("--poison-pill-receipt", type=Path, default=None)
    p_run.add_argument("--max-total-cu", type=float, default=None)
    p_run.add_argument(
        "--dry-run",
        action="store_true",
        default=True,
        help="Offline dry-run using DryRunTransport (default; never invokes GPU/Colab).",
    )
    p_run.add_argument(
        "--use-colab-cli",
        action="store_true",
        default=False,
        help="Explicitly wire ColabCliTransport (disabled unless passed).",
    )

    p_un = sub.add_parser("verify-unseal-token", help="Verify one-shot E1_SIGNED_UNSEAL_TOKEN without opening blind64")
    p_un.add_argument("--token", type=Path, required=True)
    p_un.add_argument("--e1-report", type=Path, required=True)
    p_un.add_argument("--consumed-ledger", type=Path, required=True)
    p_un.add_argument("--hmac-key-file", type=Path, default=None)
    p_un.add_argument("--key-id", type=str, default=None)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    if args.cmd == "run-poison-pills":
        rec = run_poison_pill_suite(ticket_sha256=args.ticket_sha256)
        write_json_lf_atomic(args.out, rec)
        print(json.dumps({"all_passed": rec["all_passed"], "passed_pills": rec["passed_pills"]}), flush=True)
        return 0 if rec["all_passed"] else 2

    if args.cmd == "verify-ticket":
        secret = load_hmac_secret(key_file=args.hmac_key_file)
        res = verify_r2_gate_ticket_v2(args.ticket, hmac_secret=secret, expected_key_id=args.key_id)
        print(json.dumps(res, indent=2, sort_keys=True), flush=True)
        return 0 if res["passed"] else 2

    if args.cmd == "run":
        secret = load_hmac_secret(key_file=args.hmac_key_file)
        transport: KernelTransport = ColabCliTransport() if args.use_colab_cli else DryRunTransport()
        orch = WaveBL4Orchestrator(
            ticket_v2_path=args.ticket,
            out_dir=args.out_dir,
            transport=transport,
            hmac_secret=secret,
            expected_key_id=args.key_id,
            session_id=args.session_id,
            max_total_cu=args.max_total_cu,
        )
        ledger = orch.run_queue(
            phases=args.phases,
            external_poison_pill_receipt=args.poison_pill_receipt,
        )
        print(json.dumps({"status": ledger["status"], "completed_phases": ledger["completed_phases"]}), flush=True)
        return 0 if ledger["status"] == "PASS" else 2

    if args.cmd == "verify-unseal-token":
        secret = load_hmac_secret(key_file=args.hmac_key_file)
        rec = authorize_blind64_unseal(
            unseal_token_path=args.token,
            e1_audit_report_path=args.e1_report,
            hmac_secret=secret,
            consumed_ledger_path=args.consumed_ledger,
            expected_key_id=args.key_id,
        )
        print(json.dumps(rec, indent=2, sort_keys=True), flush=True)
        return 0

    raise ValueError(f"Unknown subcommand: {args.cmd!r}")


if __name__ == "__main__":
    raise SystemExit(main())
