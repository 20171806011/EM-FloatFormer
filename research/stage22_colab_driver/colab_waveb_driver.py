"""Production-grade, disconnect-proof single-Colab-L4 Wave-B driver (Choice A).

Strictly implements Dot2API #59 Choice A:
- Executes ONLY `bootstrap -> q0 -> q1 -> q2 -> q3 -> q4 -> q5` serially on ONE
  Google Colab L4 (`--gpu L4`) runtime.
- NEVER bundles `q6` or `q7` into this session and NEVER opens `blind64`.
- `--dry-run` (default safe mode): validates all Choice-A constraints and emits
  every remote Python script plus `execution_plan.json` and `driver_summary.json`
  locally with ZERO `colab` subprocess calls.
- `--live` mode: provisions one L4 session, runs each stage serially with
  `_kernel_probe` WebSocket reconnect recovery (never double-launching an in-flight
  remote PID, and reusing already-completed `<stage>.rc == 0` stages), downloads
  and verifies compact receipt tarballs (strictly rejecting `.pt` checkpoints and
  requiring `passed is True` before advancing), polls `colab usage`, enforces an
  optional CU ceiling, and ALWAYS runs `colab stop` + verifies `0.00/hr` AND
  `Active assignments: 0` inside `try ... finally` even on failures/interrupts.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tarfile
import threading
import time
from typing import Any, Callable, Mapping, Sequence

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_colab_driver"

from . import (
    BANNED_CODEC_ALIASES,
    BLIND64_HOLD_STATUS,
    BUDGET_CONTROL_SEMANTICS,
    CHOICE_A_STAGE_ORDER,
    COLAB_DRIVER_SCHEMA_VERSION,
    COLAB_DRIVER_SPEC_ID,
    DEFAULT_CU_SAFETY_RESERVE,
    DEFAULT_HF_CACHE_DIR,
    DEFAULT_MAX_SESSION_CU,
    DEFAULT_REMOTE_OUT_ROOT,
    DEFAULT_REMOTE_REPO_DIR,
    DEFAULT_REPO_URL,
    FORBIDDEN_SESSION_TOKENS,
    L4_CU_PER_HOUR,
    LOCKED_GPU_VARIANT,
    MIN_L4_VRAM_GIB,
    PINNED_QWEN35_REPO_ID,
    PINNED_QWEN35_REVISION,
    PROBE_BEGIN_MARKER,
    PROBE_END_MARKER,
    Q0_DIAGNOSTIC_OPT_IN_MODE,
    VRAM_SOFT_LIMIT_GIB,
    WAVEB_COMPUTE_STAGES,
    assert_finite_json,
    read_json_strict,
    sha256_bytes,
    sha256_file,
    write_finite_json_lf_atomic,
    write_text_lf_atomic,
)
from .remote_stage_templates import (
    TemplateValidationError,
    render_bootstrap_script,
    render_kernel_probe_script,
    render_stage_script,
    validate_extra_args,
)

_SESSION_NAME_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._\-]{0,63}$")
_COMMIT_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
_ACTIVE_ASSIGN_RE = re.compile(r"(?i)\bActive assignments:\s*(\d+)\b")
_EXACT_ZERO_ACTIVE_RE = re.compile(r"\bActive assignments:\s*0(?:\s|$|[,.;])")
_BURN_RATE_RE = re.compile(r"(?<![0-9.])(\d+(?:\.\d+)?)\s*/\s*hr\b")
_EXACT_ZERO_RATE_RE = re.compile(r"(?:^|[\s:,])0\.00/hr(?:$|[\s,.;])")
_REMAINING_CU_RE = re.compile(
    r"(?i)(?:Current balance|Remaining(?: compute units)?|Balance)\s*:\s*([0-9][0-9,]*(?:\.[0-9]+)?)"
)

_DISCONNECT_MARKERS: tuple[str, ...] = (
    "websocket",
    "connection closed",
    "connectionclosed",
    "connection reset",
    "connection aborted",
    "conn_lost",
    "broken pipe",
    "transport closed",
    "remote disconnected",
    "deadline_exceeded",
    "timed out",
    "timeout",
    "disconnect",
    "eof",
    "1006",
    "1011",
    "502",
    "503",
    "504",
    "429",
    "handshake",
)
_EXCLUDED_CHECKPOINT_SUFFIXES: frozenset[str] = frozenset(
    {".pt", ".pth", ".safetensors", ".bin", ".ckpt", ".onnx", ".gguf"}
)
_VALID_Q1_EXEC_MODES: frozenset[str] = frozenset({"BATCHED_CACHED", "SERIAL_B1_UNCACHED"})
_Q0_DIAGNOSTIC_VERDICTS: frozenset[str] = frozenset(
    {
        "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT",
        "PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT",
    }
)
_Q0_DIAGNOSTIC_OPT_IN_MODE: str = Q0_DIAGNOSTIC_OPT_IN_MODE
_Q0_OPT_IN_FLAG_CANONICAL: str = "--allow-diagnostic-q0-no-ckpt"
_Q0_OPT_IN_FLAGS: frozenset[str] = frozenset(
    {
        "--allow-diagnostic-q0-no-ckpt",
        "--allow-q0-sign-probe-only",
    }
)


def _extract_q0_ckpt_path(q0_args: Sequence[str] | None) -> str | None:
    """Return the non-empty --q0-ckpt value if present in q0 stage extra args."""
    if not q0_args:
        return None
    items = list(q0_args)
    for idx, raw in enumerate(items):
        if raw == "--q0-ckpt":
            if idx + 1 < len(items):
                val = str(items[idx + 1]).strip()
                if val and not val.startswith("--"):
                    return val
            return None
        if raw.startswith("--q0-ckpt="):
            val = raw.split("=", 1)[1].strip()
            return val if val else None
    return None


# ---------------------------------------------------------------------------
# Exceptions
# ---------------------------------------------------------------------------

class ColabDriverError(RuntimeError):
    """Base error for fail-closed Choice-A Colab Wave-B driver aborts."""


class ChoiceAViolationError(ColabDriverError):
    """Raised when a stage, flag, or GPU violates Dot2API #59 Choice A."""


class ReceiptVerificationError(ColabDriverError):
    """Raised when a downloaded stage receipt or tarball fails verification."""


class KernelProbeRecoveryError(ColabDriverError):
    """Raised when `_kernel_probe` exhausts retries after transport drops."""


class CUBudgetExceededError(ColabDriverError):
    """Raised when measured or estimated CU burn exceeds the session ceiling."""


class GpuReleaseVerificationError(ColabDriverError):
    """Raised when `colab stop` + `colab usage` cannot certify `0.00/hr` and `0` active."""


class StageExecutionError(ColabDriverError):
    """Raised when a remote stage fails with a non-zero exit code."""


# ---------------------------------------------------------------------------
# Validation & Usage Parsing Helpers
# ---------------------------------------------------------------------------

def _utc_now_compact() -> str:
    return datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def validate_gpu_choice(gpu: str) -> str:
    """Lock runtime accelerator strictly to a single Colab L4."""
    norm = str(gpu).strip().upper()
    if norm != LOCKED_GPU_VARIANT:
        raise ChoiceAViolationError(
            f"Choice A locks Wave-B Q0-Q5 strictly to --gpu {LOCKED_GPU_VARIANT}, got {gpu!r}"
        )
    return norm


def validate_session_name(session_name: str) -> str:
    """Validate Colab session name for safe CLI argv usage."""
    name = str(session_name).strip()
    if not _SESSION_NAME_RE.fullmatch(name):
        raise ChoiceAViolationError(f"Invalid Colab session name: {session_name!r}")
    low = name.lower()
    for tok in ("blind64", "blind128", "confirm128", "q6", "q7"):
        if re.search(r"(?<![a-z0-9])" + re.escape(tok) + r"(?![a-z0-9])", low):
            raise ChoiceAViolationError(f"Forbidden token {tok!r} in session_name: {session_name!r}")
    return name


def validate_choice_a_stages(stages: Sequence[str] | None) -> tuple[str, ...]:
    """Validate serial Choice-A stage list (`bootstrap -> q0 -> q1 -> q2 -> q3 -> q4 -> q5`)."""
    if stages is None:
        return CHOICE_A_STAGE_ORDER
    cleaned: list[str] = []
    seen: set[str] = set()
    for raw in stages:
        st = str(raw).strip().lower()
        if st in FORBIDDEN_SESSION_TOKENS or st == "all":
            raise ChoiceAViolationError(
                f"Stage {raw!r} is strictly forbidden in Choice-A Q0-Q5 session (no q6/q7/blind64/all)"
            )
        if st not in CHOICE_A_STAGE_ORDER:
            raise ChoiceAViolationError(
                f"Unknown stage {raw!r}; Choice A permits only {CHOICE_A_STAGE_ORDER}"
            )
        if st in seen:
            raise ChoiceAViolationError(f"Duplicate stage {st!r} rejected")
        seen.add(st)
        cleaned.append(st)
    if not cleaned:
        raise ChoiceAViolationError("At least one Choice-A stage is required")
    order_idx = [CHOICE_A_STAGE_ORDER.index(st) for st in cleaned]
    if order_idx != sorted(order_idx):
        raise ChoiceAViolationError(
            f"Stages must follow strict serial order {CHOICE_A_STAGE_ORDER}, got {tuple(cleaned)}"
        )
    return tuple(cleaned)


def parse_colab_usage_output(raw_text: str) -> dict[str, Any]:
    """Strictly parse `colab usage` output matching `colab_cli/consumption.py` format."""
    if not isinstance(raw_text, str) or not raw_text.strip():
        return {
            "raw_text": "" if raw_text is None else str(raw_text),
            "remaining_cu": None,
            "burn_rate_cu_per_hr": None,
            "active_assignments": None,
            "zero_active_verified": False,
            "zero_rate_verified": False,
            "fully_released": False,
            "parse_errors": ["usage output is empty"],
        }

    errors: list[str] = []
    assign_hits = _ACTIVE_ASSIGN_RE.findall(raw_text)
    active_assignments: int | None = None
    if len(assign_hits) != 1:
        errors.append(f"Expected exactly 1 'Active assignments: N' line, found {len(assign_hits)}")
    else:
        active_assignments = int(assign_hits[0])

    rate_hits = _BURN_RATE_RE.findall(raw_text)
    burn_rate: float | None = None
    if len(rate_hits) != 1:
        errors.append(f"Expected exactly 1 '<rate>/hr' token, found {len(rate_hits)}")
    else:
        val = float(rate_hits[0])
        if math.isfinite(val) and val >= 0.0:
            burn_rate = val
        else:
            errors.append(f"Invalid burn rate: {rate_hits[0]!r}")

    remaining_cu: float | None = None
    rem_match = _REMAINING_CU_RE.search(raw_text)
    if rem_match is not None:
        val = float(rem_match.group(1).replace(",", ""))
        if math.isfinite(val) and val >= 0.0:
            remaining_cu = val
        else:
            errors.append(f"Invalid remaining CU balance: {rem_match.group(1)!r}")

    zero_active = bool(_EXACT_ZERO_ACTIVE_RE.search(raw_text)) and (active_assignments == 0)
    zero_rate = bool(_EXACT_ZERO_RATE_RE.search(raw_text)) and (
        burn_rate is not None and math.isclose(burn_rate, 0.0, abs_tol=1e-12)
    )
    fully_released = len(errors) == 0 and zero_active and zero_rate
    return {
        "raw_text": raw_text,
        "remaining_cu": remaining_cu,
        "burn_rate_cu_per_hr": burn_rate,
        "active_assignments": active_assignments,
        "zero_active_verified": zero_active,
        "zero_rate_verified": zero_rate,
        "fully_released": fully_released,
        "parse_errors": errors,
    }


def is_disconnect_error(exc_or_msg: BaseException | str) -> bool:
    """Return True iff the exception or CLI stderr represents a recoverable transport drop."""
    if isinstance(exc_or_msg, BaseException):
        if isinstance(
            exc_or_msg,
            (
                ChoiceAViolationError,
                ReceiptVerificationError,
                CUBudgetExceededError,
                GpuReleaseVerificationError,
                StageExecutionError,
                KeyboardInterrupt,
                SystemExit,
            ),
        ):
            return False
        if isinstance(
            exc_or_msg,
            (ConnectionError, BrokenPipeError, EOFError, TimeoutError, subprocess.TimeoutExpired),
        ):
            return True
        msg = f"{type(exc_or_msg).__name__}: {exc_or_msg}".lower()
    else:
        msg = str(exc_or_msg).lower()
    return any(marker in msg for marker in _DISCONNECT_MARKERS)


def parse_probe_output(raw_stdout: str) -> dict[str, Any]:
    """Extract sentinel-delimited probe JSON from `colab exec` stdout."""
    if not isinstance(raw_stdout, str):
        raise ValueError("Probe stdout must be a string")
    start_idx = raw_stdout.rfind(PROBE_BEGIN_MARKER)
    end_idx = raw_stdout.rfind(PROBE_END_MARKER)
    if start_idx == -1 or end_idx == -1 or end_idx <= start_idx:
        raise ValueError("Missing probe sentinel markers in remote output")
    body = raw_stdout[start_idx + len(PROBE_BEGIN_MARKER) : end_idx].strip()
    parsed = json.loads(body)
    if not isinstance(parsed, dict):
        raise ValueError("Probe JSON payload must be an object")
    assert_finite_json(parsed, "kernel_probe")
    return parsed


# ---------------------------------------------------------------------------
# Safe Receipt Tarball Extraction & Stage Verification
# ---------------------------------------------------------------------------

def safe_extract_receipt_tar(tar_path: Path, dest_dir: Path) -> list[str]:
    """Safely extract receipt tar.gz while blocking path traversal, links, and checkpoints."""
    if not tar_path.is_file():
        raise ReceiptVerificationError(f"Missing downloaded receipt archive: {tar_path.name}")
    dest_resolved = dest_dir.resolve()
    dest_resolved.mkdir(parents=True, exist_ok=True)
    extracted: list[str] = []
    with tarfile.open(tar_path, "r:gz") as tf:
        members = tf.getmembers()
        for member in members:
            name = member.name.replace(chr(92), "/")
            if not name or name.startswith("/") or ".." in name.split("/"):
                raise ReceiptVerificationError(f"Unsafe tar member path rejected: {member.name!r}")
            if member.issym() or member.islnk() or member.isdev():
                raise ReceiptVerificationError(f"Forbidden link/device tar member rejected: {member.name!r}")
            if not member.isfile():
                continue
            if Path(name).suffix.lower() in _EXCLUDED_CHECKPOINT_SUFFIXES:
                raise ReceiptVerificationError(
                    f"Checkpoint/weight artifact forbidden inside receipt archive: {name!r}"
                )
            target = (dest_resolved / name).resolve()
            try:
                target.relative_to(dest_resolved)
            except ValueError as exc:
                raise ReceiptVerificationError(f"Tar member escapes destination dir: {name!r}") from exc
            src = tf.extractfile(member)
            if src is None:
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(src.read())
            extracted.append(name)
    return sorted(extracted)


def verify_stage_receipt(
    stage: str,
    extracted_dir: Path,
    *,
    expected_commit_sha: str,
    expected_backend_tuple_sha256: str | None = None,
    expected_winning_codec: str | None = None,
    allow_q0_sign_probe_only: bool = False,
    q0_diagnostic_opt_in: bool = False,
) -> dict[str, Any]:
    """Strictly verify downloaded stage telemetry and receipt JSON before advancing."""
    st = str(stage).strip().lower()
    st_dir = extracted_dir / st
    errors: list[str] = []
    warnings: list[str] = []

    telemetry_path = st_dir / f"{st}_telemetry.json"
    if not telemetry_path.is_file():
        raise ReceiptVerificationError(f"Missing {st}_telemetry.json in downloaded receipts")
    telemetry = read_json_strict(telemetry_path)
    if telemetry.get("stage") != st:
        errors.append(f"telemetry.stage={telemetry.get('stage')!r} != {st!r}")
    if telemetry.get("exit_code") != 0:
        errors.append(f"telemetry.exit_code={telemetry.get('exit_code')!r} != 0")

    peak_alloc = float(telemetry.get("peak_cuda_allocated_gib", 0.0))
    peak_resv = float(telemetry.get("peak_cuda_reserved_gib", 0.0))
    if not math.isfinite(peak_alloc) or not math.isfinite(peak_resv) or peak_alloc < 0.0 or peak_resv < 0.0:
        errors.append(f"Invalid peak CUDA VRAM telemetry: alloc={peak_alloc!r} reserved={peak_resv!r}")
    elif peak_alloc > VRAM_SOFT_LIMIT_GIB:
        warnings.append(
            f"Peak allocated VRAM {peak_alloc:.3f} GiB exceeded soft limit {VRAM_SOFT_LIMIT_GIB:.3f} GiB"
        )

    # Verify per-file digests recorded inside telemetry before tar creation.
    digests = telemetry.get("receipt_files_sha256")
    if isinstance(digests, Mapping):
        for rel_name, exp_sha in digests.items():
            f_path = extracted_dir / str(rel_name)
            if not f_path.is_file():
                errors.append(f"Receipt file listed in telemetry missing from tarball: {rel_name}")
            else:
                got_sha = sha256_file(f_path)
                if got_sha != str(exp_sha):
                    errors.append(f"SHA-256 mismatch for {rel_name}: expected {exp_sha}, got {got_sha}")

    receipt_data: dict[str, Any]
    backend_sha: str | None = None
    exec_mode_locked: str | None = None
    winning_codec: str | None = None
    diagnostic_only = False
    diagnostic_ok = False
    authorized_to_advance = False
    q0_scientific_ticket_issued: bool | None = None
    q0_advancement_mode: str | None = None
    advancement_mode = "STANDARD"

    if st == "bootstrap":
        man_path = st_dir / "bootstrap_env_manifest.json"
        if not man_path.is_file():
            raise ReceiptVerificationError("Missing bootstrap_env_manifest.json in downloaded receipts")
        receipt_data = read_json_strict(man_path)
        if receipt_data.get("passed") is not True:
            errors.append(f"bootstrap passed must be True, got {receipt_data.get('passed')!r}")
        if receipt_data.get("cuda_available") is not True:
            errors.append("bootstrap cuda_available must be True")
        if receipt_data.get("bf16_supported") is not True:
            errors.append("bootstrap bf16_supported must be True")
        if receipt_data.get("allow_tf32_matmul") is not False or receipt_data.get("allow_tf32_cudnn") is not False:
            errors.append("bootstrap must lock allow_tf32_matmul=False and allow_tf32_cudnn=False")
        vram_tot = receipt_data.get("vram_total_gib")
        if not isinstance(vram_tot, (int, float)) or isinstance(vram_tot, bool) or float(vram_tot) < MIN_L4_VRAM_GIB:
            errors.append(f"bootstrap vram_total_gib={vram_tot!r} < {MIN_L4_VRAM_GIB}")
        if str(receipt_data.get("commit_sha", "")).lower() != expected_commit_sha.lower():
            errors.append(
                f"bootstrap commit_sha={receipt_data.get('commit_sha')!r} != expected {expected_commit_sha!r}"
            )
        if receipt_data.get("hf_revision") != PINNED_QWEN35_REVISION:
            errors.append(
                f"bootstrap hf_revision={receipt_data.get('hf_revision')!r} != {PINNED_QWEN35_REVISION!r}"
            )
        if receipt_data.get("qwen35_arch_available") is not True:
            errors.append("bootstrap qwen35_arch_available must be True")
        diagnostic_ok = len(errors) == 0
        authorized_to_advance = diagnostic_ok
        advancement_mode = "BOOTSTRAP_ENV_VERIFIED" if authorized_to_advance else "BLOCKED_VERIFICATION_FAILED"
    else:
        rec_path = st_dir / f"{st}_receipt.json"
        if not rec_path.is_file():
            raise ReceiptVerificationError(f"Missing {st}_receipt.json in downloaded receipts")
        receipt_data = read_json_strict(rec_path)
        if receipt_data.get("stage") != st:
            errors.append(f"receipt.stage={receipt_data.get('stage')!r} != {st!r}")
        if receipt_data.get("is_mock") is not False:
            errors.append(f"Live Wave-B rejects mock receipt (is_mock={receipt_data.get('is_mock')!r})")
        if receipt_data.get("passed") is not True:
            errors.append(f"{st} receipt passed must be True, got {receipt_data.get('passed')!r}")
        verdict = str(receipt_data.get("verdict", ""))
        if not verdict or verdict.startswith(("FAIL", "BLOCKED")) or verdict == "PASS_MOCK_DIAGNOSTIC":
            errors.append(f"{st} receipt verdict rejected for live advancement: {verdict!r}")

        bt_sha = receipt_data.get("backend_tuple_sha256")
        if isinstance(bt_sha, str) and bt_sha:
            backend_sha = bt_sha
            if expected_backend_tuple_sha256 is not None and bt_sha != expected_backend_tuple_sha256:
                errors.append(
                    f"{st} backend_tuple_sha256={bt_sha} mismatches Q1 lock {expected_backend_tuple_sha256}"
                )
        elif expected_backend_tuple_sha256 is not None:
            errors.append(f"{st} missing backend_tuple_sha256 required by Q1 lock")

        if st == "q0":
            sign_sanity = receipt_data.get("sign_probe_sanity")
            if sign_sanity is not None:
                if not isinstance(sign_sanity, Mapping):
                    errors.append(f"Q0 sign_probe_sanity must be an object, got {type(sign_sanity).__name__}")
                elif sign_sanity.get("passed") is not True:
                    errors.append(
                        f"Q0 sign_probe_sanity.passed must be True, got {sign_sanity.get('passed')!r}"
                    )
            if receipt_data.get("sign_probe_sanity_passed") is False:
                errors.append("Q0 sign_probe_sanity_passed is False")
            if receipt_data.get("diagnostic_ok") is False:
                errors.append("Q0 diagnostic_ok is False")
            checks_obj = receipt_data.get("checks")
            if isinstance(checks_obj, Mapping) and checks_obj.get("sign_probe_sanity_passed") is False:
                errors.append("Q0 checks.sign_probe_sanity_passed is False")

            diagnostic_ok = len(errors) == 0

            q0_non_advancing_reasons: list[str] = []
            if verdict in _Q0_DIAGNOSTIC_VERDICTS or verdict.startswith("DIAGNOSTIC_"):
                q0_non_advancing_reasons.append(f"verdict={verdict!r}")
            if receipt_data.get("is_diagnostic_only") is True:
                q0_non_advancing_reasons.append("is_diagnostic_only=True")
            if receipt_data.get("full_q0_qualification_proven") is not True:
                q0_non_advancing_reasons.append(
                    f"full_q0_qualification_proven={receipt_data.get('full_q0_qualification_proven')!r}"
                )
            if receipt_data.get("downstream_ticket_issued") is not True:
                q0_non_advancing_reasons.append(
                    f"downstream_ticket_issued={receipt_data.get('downstream_ticket_issued')!r}"
                )
            if receipt_data.get("authorized_to_advance") is False:
                q0_non_advancing_reasons.append("authorized_to_advance=False")

            if q0_non_advancing_reasons:
                diagnostic_only = True
                q0_scientific_ticket_issued = False
                reason_desc = ", ".join(q0_non_advancing_reasons)
                warnings.append(
                    f"Q0 receipt is diagnostic-only / not scientifically qualified ({reason_desc}); "
                    "no Q0 scientific ticket issued (Dot #60 item #1)"
                )
                if not allow_q0_sign_probe_only:
                    authorized_to_advance = False
                    advancement_mode = "BLOCKED_NOT_AUTHORIZED"
                    errors.append(
                        f"Q0 receipt NOT authorized for live scientific advancement ({reason_desc}); "
                        "fail-closed by default (pass --allow-q0-sign-probe-only only with explicit sign-off)"
                    )
                elif diagnostic_ok:
                    authorized_to_advance = True
                    advancement_mode = _Q0_DIAGNOSTIC_OPT_IN_MODE
                else:
                    authorized_to_advance = False
                    advancement_mode = "BLOCKED_DIAGNOSTIC_FAILED"
            else:
                diagnostic_only = False
                q0_scientific_ticket_issued = True
                authorized_to_advance = diagnostic_ok
                advancement_mode = "FULL_Q0_SCIENTIFIC_TICKET" if diagnostic_ok else "BLOCKED_DIAGNOSTIC_FAILED"
            q0_advancement_mode = advancement_mode
        else:
            if receipt_data.get("is_diagnostic_only") is True:
                errors.append(f"{st} diagnostic-only receipt rejected for live advancement")
            if receipt_data.get("authorized_to_advance") is False:
                errors.append(f"{st} receipt has authorized_to_advance=False; live advancement rejected")
            if st == "q1":
                mode = receipt_data.get("execution_mode_locked")
                if mode not in _VALID_Q1_EXEC_MODES:
                    errors.append(f"Q1 execution_mode_locked={mode!r} not in {sorted(_VALID_Q1_EXEC_MODES)}")
                else:
                    exec_mode_locked = str(mode)
                if not backend_sha:
                    errors.append("Q1 missing backend_tuple_sha256 lock digest")
                rec_q0_mode = receipt_data.get("q0_advancement_mode")
                rec_q0_ticket = receipt_data.get("q0_scientific_ticket_issued")
                if q0_diagnostic_opt_in or rec_q0_mode == _Q0_DIAGNOSTIC_OPT_IN_MODE:
                    if not (q0_diagnostic_opt_in or allow_q0_sign_probe_only):
                        errors.append(
                            f"Q1 receipt reports {rec_q0_mode!r} without authorized Q0 diagnostic opt-in"
                        )
                    if rec_q0_ticket is True:
                        errors.append(
                            "Q1 receipt falsely claims q0_scientific_ticket_issued=True under diagnostic Q0 opt-in"
                        )
                    q0_scientific_ticket_issued = False
                    q0_advancement_mode = _Q0_DIAGNOSTIC_OPT_IN_MODE
                else:
                    if isinstance(rec_q0_ticket, bool):
                        q0_scientific_ticket_issued = rec_q0_ticket
                    if isinstance(rec_q0_mode, str) and rec_q0_mode:
                        q0_advancement_mode = rec_q0_mode
            elif st == "q3":
                if receipt_data.get("downstream_ticket_issued") is not True:
                    errors.append(
                        f"Q3 downstream_ticket_issued must be True, got {receipt_data.get('downstream_ticket_issued')!r}"
                    )
            elif st == "q4":
                win = receipt_data.get("winning_codec")
                if not isinstance(win, str) or not win.strip():
                    errors.append("Q4 missing non-empty winning_codec")
                elif win.strip().lower() in BANNED_CODEC_ALIASES:
                    errors.append(f"Q4 winning_codec={win!r} is hard-banned (alpha63)")
                else:
                    winning_codec = win.strip()
                if receipt_data.get("banned_alpha63_verified_disqualified") is not True:
                    errors.append("Q4 must verify alpha63 remains disqualified")
            elif st == "q5":
                if verdict.startswith(("DIAGNOSTIC_ONLY", "EXPLORATORY_ONLY")):
                    errors.append(
                        f"Q5 verdict {verdict!r} is diagnostic/exploratory-only and rejected for Choice A live"
                    )
                if "formal_pub128_support_verified" in receipt_data and receipt_data.get("formal_pub128_support_verified") is not True:
                    errors.append(
                        "Q5 formal_pub128_support_verified must be True when present, got "
                        f"{receipt_data.get('formal_pub128_support_verified')!r}"
                    )
                if receipt_data.get("blind64_status") != BLIND64_HOLD_STATUS:
                    errors.append(
                        f"Q5 blind64_status={receipt_data.get('blind64_status')!r} != {BLIND64_HOLD_STATUS!r}"
                    )
                if receipt_data.get("blind64_auto_unseal_allowed") is not False:
                    errors.append("Q5 blind64_auto_unseal_allowed must be False")
                q5_codec = receipt_data.get("codec_name")
                if isinstance(q5_codec, str) and q5_codec.strip().lower() in BANNED_CODEC_ALIASES:
                    errors.append(f"Q5 codec_name={q5_codec!r} is hard-banned (alpha63)")
                if expected_winning_codec is not None and q5_codec != expected_winning_codec:
                    errors.append(
                        f"Q5 codec_name={q5_codec!r} mismatches Q4 winning_codec={expected_winning_codec!r}"
                    )
            diagnostic_ok = len(errors) == 0
            authorized_to_advance = diagnostic_ok
            advancement_mode = "STANDARD_STAGE_VERIFIED" if authorized_to_advance else "BLOCKED_VERIFICATION_FAILED"

    if errors:
        raise ReceiptVerificationError(
            f"Stage {st} receipt verification failed "
            f"(diagnostic_ok={diagnostic_ok}, authorized_to_advance=False): {errors}"
        )

    return {
        "stage": st,
        "passed": True,
        "verdict": str(receipt_data.get("verdict", "PASS")),
        "diagnostic_ok": diagnostic_ok,
        "diagnostic_only": diagnostic_only,
        "authorized_to_advance": authorized_to_advance,
        "q0_scientific_ticket_issued": q0_scientific_ticket_issued,
        "q0_advancement_mode": q0_advancement_mode,
        "advancement_mode": advancement_mode,
        "warnings": warnings,
        "wall_seconds": float(telemetry.get("wall_seconds", 0.0)),
        "peak_cuda_allocated_gib": peak_alloc,
        "peak_cuda_reserved_gib": peak_resv,
        "backend_tuple_sha256": backend_sha,
        "execution_mode_locked": exec_mode_locked,
        "winning_codec": winning_codec,
    }


# ---------------------------------------------------------------------------
# Driver Configuration & Main Orchestrator
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DriverConfig:
    """Validated configuration for `ColabWaveBDriver` (Choice A: Q0 -> Q5)."""

    local_out_dir: Path
    commit_sha: str
    repo_url: str = DEFAULT_REPO_URL
    branch: str = "main"
    remote_repo_dir: str = DEFAULT_REMOTE_REPO_DIR
    remote_out_root: str = DEFAULT_REMOTE_OUT_ROOT
    hf_cache_dir: str = DEFAULT_HF_CACHE_DIR
    session_name: str = ""
    gpu: str = LOCKED_GPU_VARIANT
    stages: tuple[str, ...] = CHOICE_A_STAGE_ORDER
    stage_extra_args: dict[str, tuple[str, ...]] = field(default_factory=dict)
    colab_bin: str = "colab"
    auth_mode: str = "adc"
    colab_config_path: str | None = None
    exec_timeout_s: float = 900.0
    cli_timeout_s: float = 120.0
    stage_process_timeout_s: float | None = 14400.0
    max_cu_budget: float = DEFAULT_MAX_SESSION_CU
    cu_safety_reserve: float = DEFAULT_CU_SAFETY_RESERVE
    cu_per_hour: float = L4_CU_PER_HOUR
    in_stage_cu_poll_interval_s: float = 300.0
    deadline_poll_tick_s: float = 0.2
    usage_poll_timeout_s: float = 15.0
    hard_cu_enforcement: bool = True
    max_probe_retries: int = 5
    probe_base_backoff_s: float = 2.0
    probe_cap_backoff_s: float = 30.0
    max_stage_retries: int = 2
    max_inflight_polls: int = 120
    inflight_poll_sleep_s: float = 15.0
    max_download_retries: int = 3
    terminal_download_timeout_s: float = 90.0
    max_stop_retries: int = 3
    stop_retry_sleep_s: float = 3.0
    allow_q0_sign_probe_only: bool = False
    dry_run: bool = True

    def __post_init__(self) -> None:
        validate_gpu_choice(self.gpu)
        validate_choice_a_stages(self.stages)
        sha = str(self.commit_sha).strip().lower()
        if not _COMMIT_SHA_RE.fullmatch(sha):
            raise ChoiceAViolationError(
                f"commit_sha must be an exact 40-char lowercase hex SHA-1, got {self.commit_sha!r}"
            )
        object.__setattr__(self, "commit_sha", sha)
        if self.session_name:
            validate_session_name(self.session_name)
        if self.auth_mode not in ("adc", "oauth2"):
            raise ChoiceAViolationError(f"auth_mode must be 'adc' or 'oauth2', got {self.auth_mode!r}")
        if not math.isfinite(self.max_cu_budget) or self.max_cu_budget <= 0.0:
            raise ChoiceAViolationError(f"max_cu_budget must be finite and > 0, got {self.max_cu_budget!r}")
        if (
            not math.isfinite(self.cu_safety_reserve)
            or self.cu_safety_reserve < 0.0
            or self.cu_safety_reserve >= self.max_cu_budget
        ):
            raise ChoiceAViolationError(
                "cu_safety_reserve must be finite and satisfy 0.0 <= cu_safety_reserve < max_cu_budget, "
                f"got cu_safety_reserve={self.cu_safety_reserve!r}, max_cu_budget={self.max_cu_budget!r}"
            )
        if not math.isfinite(self.cu_per_hour) or self.cu_per_hour <= 0.0:
            raise ChoiceAViolationError(f"cu_per_hour must be finite and > 0, got {self.cu_per_hour!r}")
        if not math.isfinite(self.in_stage_cu_poll_interval_s) or self.in_stage_cu_poll_interval_s <= 0.0:
            raise ChoiceAViolationError(
                f"in_stage_cu_poll_interval_s must be finite and > 0, got {self.in_stage_cu_poll_interval_s!r}"
            )
        if not math.isfinite(self.deadline_poll_tick_s) or self.deadline_poll_tick_s <= 0.0:
            raise ChoiceAViolationError(
                f"deadline_poll_tick_s must be finite and > 0, got {self.deadline_poll_tick_s!r}"
            )
        if not math.isfinite(self.usage_poll_timeout_s) or self.usage_poll_timeout_s <= 0.0:
            raise ChoiceAViolationError(
                f"usage_poll_timeout_s must be finite and > 0, got {self.usage_poll_timeout_s!r}"
            )
        if self.max_probe_retries < 1 or self.max_stop_retries < 1 or self.max_download_retries < 1:
            raise ChoiceAViolationError("Retry counts must be >= 1")
        if not math.isfinite(self.terminal_download_timeout_s) or self.terminal_download_timeout_s <= 0.0:
            raise ChoiceAViolationError(
                f"terminal_download_timeout_s must be finite and > 0, got {self.terminal_download_timeout_s!r}"
            )
        if self.max_stage_retries < 0 or self.max_inflight_polls < 1:
            raise ChoiceAViolationError("Invalid stage retry or inflight poll bound")
        for st_key, s_args in self.stage_extra_args.items():
            if st_key not in WAVEB_COMPUTE_STAGES:
                raise ChoiceAViolationError(f"stage_extra_args key {st_key!r} not in {WAVEB_COMPUTE_STAGES}")
            validated = validate_extra_args(s_args, stage=st_key)
            if not self.allow_q0_sign_probe_only and any(
                arg.split("=", 1)[0] in _Q0_OPT_IN_FLAGS for arg in validated
            ):
                raise ChoiceAViolationError(
                    f"Passing Q0 diagnostic opt-in flag in stage_extra_args[{st_key!r}] requires "
                    "DriverConfig.allow_q0_sign_probe_only=True (single end-to-end gate)"
                )


CommandRunner = Callable[..., subprocess.CompletedProcess[str]]


class ColabWaveBDriver:
    """Disconnect-proof single-L4 Choice-A (`bootstrap -> q0 -> q5`) launcher & driver."""

    def __init__(
        self,
        config: DriverConfig,
        *,
        command_runner: CommandRunner = subprocess.run,
        sleep_fn: Callable[[float], None] = time.sleep,
        clock_fn: Callable[[], float] = time.monotonic,
        wall_clock_fn: Callable[[], float] = time.time,
        check_in_stage_budget: Callable[[str], None] | None = None,
    ) -> None:
        self.config = config
        self._run_proc = command_runner
        self._sleep = sleep_fn
        self._clock = clock_fn
        self._wall_clock = wall_clock_fn
        self._custom_check_in_stage_budget = check_in_stage_budget
        self.session_name = config.session_name or f"emff-waveb-l4-{_utc_now_compact().lower()}"
        validate_session_name(self.session_name)

        self.scripts_dir = config.local_out_dir / "scripts"
        self.receipts_dir = config.local_out_dir / "receipts"
        self.downloads_dir = config.local_out_dir / "downloads"
        self.allocation_ledger_path = config.local_out_dir / "allocation_attempt_ledger.json"
        self.cleanup_alert_path = config.local_out_dir / "CLEANUP_FAILURE_ALERT.json"
        self._state_lock = threading.Lock()
        self._session_start_monotonic: float | None = None
        self._session_pre_balance: float | None = None
        self._latest_usage: dict[str, Any] = {}
        self._allocation_attempt_started_utc: str | None = None
        self.colab_call_count: int = 0
        self.events: list[dict[str, Any]] = []
        self.recovery_log: list[dict[str, Any]] = []
        self.usage_polls: list[dict[str, Any]] = []

    def _colab_prefix(self) -> list[str]:
        cmd = [self.config.colab_bin, "--auth", self.config.auth_mode]
        if self.config.colab_config_path:
            cmd.extend(["--config", self.config.colab_config_path])
        return cmd

    def _record_event(self, event_type: str, **details: Any) -> None:
        entry = {
            "ts_utc": _utc_now_iso(),
            "event": event_type,
            "session_name": self.session_name,
            "details": details,
        }
        assert_finite_json(entry, event_type)
        with self._state_lock:
            self.events.append(entry)

    def _write_allocation_ledger(self, status: str, **details: Any) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "schema_version": COLAB_DRIVER_SCHEMA_VERSION,
            "spec_id": COLAB_DRIVER_SPEC_ID,
            "session_name": self.session_name,
            "gpu_variant": LOCKED_GPU_VARIANT,
            "commit_sha": self.config.commit_sha,
            "allocation_attempted": True,
            "attempt_started_utc": self._allocation_attempt_started_utc or _utc_now_iso(),
            "updated_at_utc": _utc_now_iso(),
            "status": status,
        }
        if details:
            payload.update(details)
        write_finite_json_lf_atomic(self.allocation_ledger_path, payload)
        return payload

    def _exec_colab(
        self,
        sub_argv: Sequence[str],
        *,
        timeout_s: float,
    ) -> subprocess.CompletedProcess[str]:
        if self.config.dry_run:
            raise ChoiceAViolationError("Internal guard: colab subprocess forbidden in --dry-run mode")
        argv = [*self._colab_prefix(), *sub_argv]
        with self._state_lock:
            self.colab_call_count += 1
        return self._run_proc(
            argv,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )

    @staticmethod
    def _terminate_popen(proc: subprocess.Popen[str]) -> None:
        if proc.poll() is not None:
            return
        try:
            proc.terminate()
            proc.wait(timeout=5.0)
        except Exception:
            try:
                proc.kill()
                proc.wait(timeout=5.0)
            except Exception:
                pass

    def _effective_trigger_cu(self) -> float:
        return max(0.0, float(self.config.max_cu_budget) - float(self.config.cu_safety_reserve))

    def _budget_deadline_monotonic(self, start_monotonic: float) -> float:
        return float(start_monotonic) + (self._effective_trigger_cu() / float(self.config.cu_per_hour)) * 3600.0

    def _budget_semantics_metadata(self) -> dict[str, Any]:
        return {
            "budget_control_semantics": BUDGET_CONTROL_SEMANTICS,
            "cu_safety_reserve": float(self.config.cu_safety_reserve),
            "effective_trigger_cu": float(self._effective_trigger_cu()),
            "local_exit_equals_released_capacity": False,
            "durable_stop_receipt_required": True,
        }

    def _q0_provenance_flags(self) -> dict[str, Any]:
        q0_has_archived_ckpt = bool(_extract_q0_ckpt_path(self.config.stage_extra_args.get("q0", ())))
        q0_opt_in_diagnostic_only = bool(self.config.allow_q0_sign_probe_only)
        q0_scientific_ticket_expected = bool(q0_has_archived_ckpt and not q0_opt_in_diagnostic_only)
        if q0_opt_in_diagnostic_only:
            q0_advancement_mode = _Q0_DIAGNOSTIC_OPT_IN_MODE
            q0_scientific_ticket_issued: bool | None = False
        elif q0_has_archived_ckpt:
            q0_advancement_mode = "FULL_Q0_SCIENTIFIC_TICKET"
            q0_scientific_ticket_issued = None
        else:
            q0_advancement_mode = "BLOCKED_NO_ARCHIVED_CKPT_DEFAULT"
            q0_scientific_ticket_issued = False
        return {
            "q0_has_archived_ckpt": q0_has_archived_ckpt,
            "q0_opt_in_diagnostic_only": q0_opt_in_diagnostic_only,
            "q0_scientific_ticket_expected": q0_scientific_ticket_expected,
            "q0_scientific_ticket_issued": q0_scientific_ticket_issued,
            "q0_advancement_mode": q0_advancement_mode,
        }

    def _exec_colab_monitored(
        self,
        sub_argv: Sequence[str],
        *,
        stage: str,
        base_timeout_s: float,
    ) -> subprocess.CompletedProcess[str]:
        if self.config.dry_run:
            raise ChoiceAViolationError("Internal guard: colab subprocess forbidden in --dry-run mode")

        bstate = self._check_in_stage_budget(stage, poll_usage=False)
        timeout_s = float(base_timeout_s)
        capped_by_cu = False
        budget_deadline_monotonic: float | None = None
        if self.config.hard_cu_enforcement and self._session_start_monotonic is not None:
            budget_deadline_monotonic = self._budget_deadline_monotonic(self._session_start_monotonic)
            rem_s = budget_deadline_monotonic - float(self._clock())
            if "remaining_seconds" in bstate:
                rem_s = min(rem_s, float(bstate["remaining_seconds"]))
            if rem_s <= 0.0:
                self._record_event(
                    "IN_STAGE_CU_BUDGET_EXCEEDED",
                    stage=stage,
                    trigger="deadline_independent_monitor_precheck",
                    remaining_seconds=round(rem_s, 3),
                )
                raise CUBudgetExceededError(
                    f"Stage {stage!r} aborted before launch: CU safety-reserve deadline already reached ({rem_s:.3f}s)"
                )
            if rem_s < timeout_s:
                timeout_s = rem_s
                capped_by_cu = True

        monitoring_active = bool(self.config.hard_cu_enforcement and self._session_start_monotonic is not None)
        if not monitoring_active:
            proc_res = self._exec_colab(sub_argv, timeout_s=timeout_s)
            self._check_in_stage_budget(stage, poll_usage=False)
            return proc_res

        use_real_popen = self._run_proc is subprocess.run
        argv = [*self._colab_prefix(), *sub_argv]
        now_start = float(self._clock())
        deadline_monotonic = now_start + timeout_s
        if budget_deadline_monotonic is not None and budget_deadline_monotonic < deadline_monotonic:
            deadline_monotonic = budget_deadline_monotonic
            capped_by_cu = True

        stage_done_ev = threading.Event()
        wake_ev = threading.Event()
        budget_err_box: list[BaseException] = []
        tightened_deadline_box: list[float | None] = [None]
        poll_timeout_s = min(float(self.config.cli_timeout_s), float(self.config.usage_poll_timeout_s))
        tick_s = float(self.config.deadline_poll_tick_s)

        def _usage_daemon() -> None:
            # Daemon thread: NEVER blocks the deadline-independent wall-clock monitor or process termination.
            while not stage_done_ev.wait(float(self.config.in_stage_cu_poll_interval_s)):
                if stage_done_ev.is_set():
                    break
                try:
                    poll_state = self._check_in_stage_budget(
                        stage,
                        poll_usage=True,
                        usage_timeout_s=poll_timeout_s,
                        max_usage_attempts=1,
                        ignore_if_set=stage_done_ev,
                    )
                except BaseException as exc:
                    if not stage_done_ev.is_set():
                        with self._state_lock:
                            budget_err_box.append(exc)
                        wake_ev.set()
                    break
                if stage_done_ev.is_set():
                    break
                if "remaining_seconds" in poll_state:
                    tightened = float(self._clock()) + float(poll_state["remaining_seconds"])
                    with self._state_lock:
                        cur = tightened_deadline_box[0]
                        if cur is None or tightened < cur:
                            tightened_deadline_box[0] = tightened
                    wake_ev.set()

        usage_thread = threading.Thread(target=_usage_daemon, daemon=True)
        usage_thread.start()

        proc: subprocess.Popen[str] | None = None
        reader: threading.Thread | None = None
        exec_thread: threading.Thread | None = None
        comm_result: dict[str, Any] = {"stdout": "", "stderr": "", "error": None, "proc_res": None}

        if use_real_popen:
            with self._state_lock:
                self.colab_call_count += 1
            proc = subprocess.Popen(
                argv,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )

            def _reader() -> None:
                try:
                    assert proc is not None
                    out, err = proc.communicate()
                    comm_result["stdout"] = out or ""
                    comm_result["stderr"] = err or ""
                except BaseException as exc:  # pragma: no cover - defensive pipe guard
                    comm_result["error"] = exc
                finally:
                    stage_done_ev.set()
                    wake_ev.set()

            reader = threading.Thread(target=_reader, daemon=True)
            reader.start()
        else:
            def _exec_worker() -> None:
                try:
                    comm_result["proc_res"] = self._exec_colab(sub_argv, timeout_s=timeout_s)
                except BaseException as exc:
                    comm_result["error"] = exc
                finally:
                    stage_done_ev.set()
                    wake_ev.set()

            exec_thread = threading.Thread(target=_exec_worker, daemon=True)
            exec_thread.start()

        try:
            while True:
                wake_ev.clear()
                with self._state_lock:
                    cur_budget_err = budget_err_box[0] if budget_err_box else None
                    tight_dl = tightened_deadline_box[0]
                if cur_budget_err is not None:
                    stage_done_ev.set()
                    if proc is not None:
                        self._terminate_popen(proc)
                    if reader is not None:
                        reader.join(timeout=5.0)
                    raise cur_budget_err
                if stage_done_ev.is_set():
                    break
                eff_deadline = deadline_monotonic if tight_dl is None else min(deadline_monotonic, tight_dl)
                eff_capped_by_cu = capped_by_cu or (tight_dl is not None and tight_dl < deadline_monotonic)
                remaining = eff_deadline - float(self._clock())
                if remaining <= 0.0:
                    stage_done_ev.set()
                    if proc is not None:
                        self._terminate_popen(proc)
                    if reader is not None:
                        reader.join(timeout=5.0)
                    if eff_capped_by_cu:
                        self._record_event(
                            "IN_STAGE_CU_BUDGET_EXCEEDED",
                            stage=stage,
                            trigger="deadline_independent_monitor",
                            timeout_s=round(timeout_s, 3),
                            effective_trigger_cu=round(self._effective_trigger_cu(), 4),
                            cu_safety_reserve=round(float(self.config.cu_safety_reserve), 4),
                        )
                        raise CUBudgetExceededError(
                            f"Stage {stage!r} aborted by deadline-independent monitor "
                            f"(effective_trigger_cu={self._effective_trigger_cu():.4f}, "
                            f"cu_safety_reserve={self.config.cu_safety_reserve:.4f})"
                        )
                    raise subprocess.TimeoutExpired(
                        argv,
                        timeout_s,
                        output=comm_result["stdout"],
                        stderr=comm_result["stderr"],
                    )
                wake_ev.wait(timeout=min(tick_s, max(0.001, remaining)))
        except BaseException:
            stage_done_ev.set()
            wake_ev.set()
            if proc is not None:
                self._terminate_popen(proc)
            if reader is not None:
                reader.join(timeout=5.0)
            raise
        finally:
            stage_done_ev.set()
            wake_ev.set()

        if reader is not None:
            reader.join(timeout=5.0)
        if exec_thread is not None:
            exec_thread.join(timeout=1.0)

        with self._state_lock:
            final_budget_err = budget_err_box[0] if budget_err_box else None
        if final_budget_err is not None:
            raise final_budget_err

        if comm_result["error"] is not None:
            err_exc = comm_result["error"]
            if isinstance(err_exc, subprocess.TimeoutExpired) and capped_by_cu:
                self._record_event(
                    "IN_STAGE_CU_BUDGET_EXCEEDED",
                    stage=stage,
                    trigger="exec_timeout_capped_by_cu",
                    timeout_s=round(timeout_s, 3),
                )
                raise CUBudgetExceededError(
                    f"Stage {stage!r} aborted: hit CU safety-reserve timeout cap ({timeout_s:.3f}s)"
                ) from err_exc
            raise err_exc

        self._check_in_stage_budget(stage, poll_usage=False)
        if use_real_popen:
            assert proc is not None
            return subprocess.CompletedProcess(
                args=argv,
                returncode=int(proc.returncode if proc.returncode is not None else -1),
                stdout=str(comm_result["stdout"]),
                stderr=str(comm_result["stderr"]),
            )
        assert comm_result["proc_res"] is not None
        return comm_result["proc_res"]

    def render_all_scripts(self) -> dict[str, dict[str, Any]]:
        """Render and compile-check every Choice-A remote script and the probe script."""
        self.scripts_dir.mkdir(parents=True, exist_ok=True)
        rendered: dict[str, dict[str, Any]] = {}

        probe_text = render_kernel_probe_script()
        compile(probe_text, "probe_kernel.py", "exec")
        probe_path = self.scripts_dir / "probe_kernel.py"
        probe_sha = write_text_lf_atomic(probe_path, probe_text)
        rendered["probe_kernel"] = {
            "path": probe_path.relative_to(self.config.local_out_dir).as_posix(),
            "sha256": probe_sha,
            "bytes": len(probe_text.encode("utf-8")),
        }

        for st in self.config.stages:
            extra_args: tuple[str, ...] = ()
            if st == "bootstrap":
                text = render_bootstrap_script(
                    self.config.repo_url,
                    self.config.branch,
                    self.config.commit_sha,
                    self.config.remote_out_root,
                    repo_dir=self.config.remote_repo_dir,
                    hf_cache_dir=self.config.hf_cache_dir,
                )
                fname = "bootstrap.py"
            else:
                effective_stage_timeout_s = self.config.stage_process_timeout_s
                if self.config.hard_cu_enforcement:
                    budget_cap_s = (self._effective_trigger_cu() / float(self.config.cu_per_hour)) * 3600.0
                    effective_stage_timeout_s = (
                        budget_cap_s
                        if effective_stage_timeout_s is None
                        else min(float(effective_stage_timeout_s), budget_cap_s)
                    )
                extra_args = tuple(self.config.stage_extra_args.get(st, ()))
                if st == "q1" and self.config.allow_q0_sign_probe_only:
                    if _Q0_OPT_IN_FLAG_CANONICAL not in extra_args:
                        extra_args = (*extra_args, _Q0_OPT_IN_FLAG_CANONICAL)
                text = render_stage_script(
                    st,
                    self.config.remote_out_root,
                    extra_args=extra_args,
                    repo_dir=self.config.remote_repo_dir,
                    hf_cache_dir=self.config.hf_cache_dir,
                    expected_commit_sha=self.config.commit_sha,
                    stage_timeout_s=effective_stage_timeout_s,
                )
                fname = f"stage_{st}.py"
            compile(text, fname, "exec")
            script_path = self.scripts_dir / fname
            digest = write_text_lf_atomic(script_path, text)
            rendered[st] = {
                "path": script_path.relative_to(self.config.local_out_dir).as_posix(),
                "sha256": digest,
                "bytes": len(text.encode("utf-8")),
                "remote_tar_path": f"{self.config.remote_out_root}/{st}/{st}_receipts.tar.gz",
                "extra_args": list(extra_args),
            }
        return rendered

    def _build_execution_plan(self, scripts_meta: Mapping[str, Mapping[str, Any]]) -> dict[str, Any]:
        prefix_display = " ".join(self._colab_prefix())
        q0_prov = self._q0_provenance_flags()
        stage_steps = []
        for st in self.config.stages:
            meta = scripts_meta[st]
            stage_steps.append(
                {
                    "stage": st,
                    "script_relpath": meta["path"],
                    "script_sha256": meta["sha256"],
                    "extra_args": list(meta.get("extra_args", ())),
                    "exec_cmd": f"{prefix_display} exec -s {self.session_name} -f {meta['path']} --timeout {self.config.exec_timeout_s}",
                    "download_cmd": (
                        f"{prefix_display} download -s {self.session_name} "
                        f"{meta['remote_tar_path']} downloads/{st}_receipts.tar.gz"
                    ),
                    "remote_tar_path": meta["remote_tar_path"],
                }
            )
        return {
            "schema_version": COLAB_DRIVER_SCHEMA_VERSION,
            "spec_id": COLAB_DRIVER_SPEC_ID,
            "choice_a_enforced": True,
            "q6_q7_excluded": True,
            "blind64_status": BLIND64_HOLD_STATUS,
            "mode": "dry_run" if self.config.dry_run else "live",
            "gpu_variant": LOCKED_GPU_VARIANT,
            "session_name": self.session_name,
            "repo_url": self.config.repo_url,
            "branch": self.config.branch,
            "commit_sha": self.config.commit_sha,
            "remote_repo_dir": self.config.remote_repo_dir,
            "remote_out_root": self.config.remote_out_root,
            "hf_cache_dir": self.config.hf_cache_dir,
            "hf_repo_id": PINNED_QWEN35_REPO_ID,
            "hf_revision": PINNED_QWEN35_REVISION,
            "max_cu_budget": float(self.config.max_cu_budget),
            "cu_per_hour_anchor": float(self.config.cu_per_hour),
            "in_stage_cu_poll_interval_s": float(self.config.in_stage_cu_poll_interval_s),
            "deadline_poll_tick_s": float(self.config.deadline_poll_tick_s),
            "usage_poll_timeout_s": float(self.config.usage_poll_timeout_s),
            "hard_cu_enforcement": bool(self.config.hard_cu_enforcement),
            **self._budget_semantics_metadata(),
            **q0_prov,
            "stage_order": list(self.config.stages),
            "provision_cmd": f"{prefix_display} new -s {self.session_name} --gpu {LOCKED_GPU_VARIANT}",
            "usage_cmd": f"{prefix_display} usage",
            "stop_cmd": f"{prefix_display} stop -s {self.session_name}",
            "terminal_stop_before_offline_verify": True,
            "terminal_download_timeout_s": float(self.config.terminal_download_timeout_s),
            "probe_script_relpath": scripts_meta["probe_kernel"]["path"],
            "probe_script_sha256": scripts_meta["probe_kernel"]["sha256"],
            "steps": stage_steps,
            "created_at_utc": _utc_now_iso(),
        }

    def _poll_usage(
        self,
        label: str,
        *,
        timeout_s: float | None = None,
        max_attempts: int | None = None,
        ignore_if_set: threading.Event | None = None,
    ) -> dict[str, Any]:
        last_err: str | None = None
        eff_timeout_s = float(self.config.cli_timeout_s if timeout_s is None else timeout_s)
        eff_attempts = int(self.config.max_download_retries if max_attempts is None else max_attempts)
        for attempt in range(1, max(1, eff_attempts) + 1):
            if ignore_if_set is not None and ignore_if_set.is_set():
                return parse_colab_usage_output("")
            try:
                proc = self._exec_colab(["usage"], timeout_s=eff_timeout_s)
                if ignore_if_set is not None and ignore_if_set.is_set():
                    return parse_colab_usage_output("")
                if proc.returncode == 0:
                    parsed = parse_colab_usage_output(proc.stdout or "")
                    entry = {"label": label, "attempt": attempt, "rc": 0, **parsed}
                    with self._state_lock:
                        self.usage_polls.append(entry)
                        self._latest_usage = dict(parsed)
                    return entry
                last_err = f"rc={proc.returncode} stderr={(proc.stderr or '').strip()[-240:]}"
                if not is_disconnect_error(last_err):
                    break
            except Exception as exc:
                if ignore_if_set is not None and ignore_if_set.is_set():
                    return parse_colab_usage_output("")
                last_err = f"{type(exc).__name__}: {exc}"
                if not is_disconnect_error(exc):
                    break
            if attempt < eff_attempts:
                self._sleep(min(self.config.probe_cap_backoff_s, self.config.probe_base_backoff_s * attempt))
        fallback = parse_colab_usage_output("")
        entry = {"label": label, "rc": -1, "error": last_err, **fallback}
        if ignore_if_set is None or not ignore_if_set.is_set():
            with self._state_lock:
                self.usage_polls.append(entry)
        return entry

    def _kernel_probe(self, *, stage: str | None = None) -> dict[str, Any]:
        """Execute lightweight heartbeat probe with bounded exponential backoff."""
        probe_path = self.scripts_dir / f"probe_{stage or 'generic'}.py"
        probe_src = render_kernel_probe_script(
            stage=stage,
            out_root=self.config.remote_out_root if stage else None,
        )
        write_text_lf_atomic(probe_path, probe_src)

        last_err = "probe not executed"
        for attempt in range(1, self.config.max_probe_retries + 1):
            delay_s = min(
                self.config.probe_cap_backoff_s,
                self.config.probe_base_backoff_s * (2.0 ** float(attempt - 1)),
            )
            if attempt > 1 and delay_s > 0.0:
                self._sleep(delay_s)
            try:
                proc = self._exec_colab(
                    ["exec", "-s", self.session_name, "-f", str(probe_path), "--timeout", str(self.config.cli_timeout_s)],
                    timeout_s=self.config.cli_timeout_s + 30.0,
                )
                if proc.returncode == 0:
                    payload = parse_probe_output(proc.stdout or "")
                    if payload.get("ok") is True:
                        ev = {
                            "stage": stage,
                            "attempt": attempt,
                            "ok": True,
                            "rc_exists": payload.get("rc_exists"),
                            "rc_value": payload.get("rc_value"),
                            "pid_alive": payload.get("pid_alive"),
                            "tar_exists": payload.get("tar_exists"),
                        }
                        self.recovery_log.append(ev)
                        return payload
                    last_err = f"probe reported ok={payload.get('ok')!r}"
                else:
                    last_err = f"rc={proc.returncode} stderr={(proc.stderr or '').strip()[-240:]}"
            except Exception as exc:
                last_err = f"{type(exc).__name__}: {exc}"
            self.recovery_log.append(
                {
                    "stage": stage,
                    "attempt": attempt,
                    "ok": False,
                    "delay_s": round(delay_s, 3),
                    "error": last_err,
                }
            )
        raise KernelProbeRecoveryError(
            f"_kernel_probe exhausted {self.config.max_probe_retries} attempts for stage={stage!r}: {last_err}"
        )

    def _download_receipt_tar(self, stage: str, remote_tar: str, *, is_terminal: bool = False) -> Path:
        self.downloads_dir.mkdir(parents=True, exist_ok=True)
        local_tar = self.downloads_dir / f"{stage}_receipts.tar.gz"
        last_err = "download not attempted"
        t_dl_start = float(self._clock())
        max_attempts = min(2, int(self.config.max_download_retries)) if is_terminal else int(self.config.max_download_retries)
        for attempt in range(1, max_attempts + 1):
            if is_terminal:
                elapsed_dl = max(0.0, float(self._clock()) - t_dl_start)
                rem_dl = float(self.config.terminal_download_timeout_s) - elapsed_dl
                if rem_dl <= 0.0:
                    last_err = f"terminal download budget ({self.config.terminal_download_timeout_s}s) exhausted"
                    break
                dl_timeout = min(float(self.config.cli_timeout_s), rem_dl)
            else:
                dl_timeout = float(self.config.cli_timeout_s)
            try:
                proc = self._exec_colab(
                    ["download", "-s", self.session_name, remote_tar, str(local_tar)],
                    timeout_s=dl_timeout,
                )
                if proc.returncode == 0 and local_tar.is_file() and local_tar.stat().st_size > 0:
                    return local_tar
                last_err = f"rc={proc.returncode} stderr={(proc.stderr or '').strip()[-240:]}"
                if proc.returncode != 0 and not is_disconnect_error(last_err):
                    break
            except Exception as exc:
                last_err = f"{type(exc).__name__}: {exc}"
                if is_terminal or not is_disconnect_error(exc):
                    break
            if attempt < max_attempts:
                sleep_s = min(self.config.probe_cap_backoff_s, self.config.probe_base_backoff_s * attempt)
                if is_terminal:
                    rem_after = float(self.config.terminal_download_timeout_s) - max(0.0, float(self._clock()) - t_dl_start)
                    if rem_after <= sleep_s:
                        break
                self._sleep(sleep_s)
        raise ReceiptVerificationError(f"Failed to download {remote_tar}: {last_err}")

    def _wait_for_inflight_stage(self, stage: str) -> dict[str, Any]:
        for poll_idx in range(1, self.config.max_inflight_polls + 1):
            bstate = self._check_in_stage_budget(stage, poll_usage=False)
            sleep_s = float(self.config.inflight_poll_sleep_s)
            if self.config.hard_cu_enforcement and "remaining_seconds" in bstate:
                sleep_s = min(sleep_s, max(0.0, float(bstate["remaining_seconds"])))
            if sleep_s > 0.0:
                self._sleep(sleep_s)
            self._check_in_stage_budget(stage, poll_usage=True)
            probe = self._kernel_probe(stage=stage)
            self._record_event(
                "INFLIGHT_POLL",
                stage=stage,
                poll=poll_idx,
                rc_exists=probe.get("rc_exists"),
                rc_value=probe.get("rc_value"),
                pid_alive=probe.get("pid_alive"),
            )
            if probe.get("rc_exists"):
                return probe
            if not probe.get("pid_alive"):
                return probe
        raise KernelProbeRecoveryError(
            f"In-flight remote stage {stage!r} did not finish within {self.config.max_inflight_polls} probes"
        )

    def _run_stage_with_recovery(
        self, stage: str, script_path: Path, remote_tar: str, *, is_terminal: bool = False
    ) -> Path:
        """Execute one stage with disconnect detection, `_kernel_probe`, and no double-launch."""
        attempt = 0
        base_timeout_s = float(self.config.stage_process_timeout_s or 14400.0) + 180.0
        while True:
            attempt += 1
            self._record_event("STAGE_EXEC_ATTEMPT", stage=stage, attempt=attempt)
            try:
                proc = self._exec_colab_monitored(
                    [
                        "exec",
                        "-s",
                        self.session_name,
                        "-f",
                        str(script_path),
                        "--timeout",
                        str(self.config.exec_timeout_s),
                    ],
                    stage=stage,
                    base_timeout_s=base_timeout_s,
                )
            except Exception as exc:
                if not is_disconnect_error(exc):
                    raise
                self._record_event("STAGE_DISCONNECT_EXCEPTION", stage=stage, attempt=attempt, error=str(exc)[:300])
                probe = self._kernel_probe(stage=stage)
                if probe.get("pid_alive") and not probe.get("rc_exists"):
                    probe = self._wait_for_inflight_stage(stage)
                if probe.get("rc_exists"):
                    rc_val = probe.get("rc_value")
                    if rc_val == 0 and probe.get("tar_exists"):
                        self._record_event("STAGE_RECOVERED_ALREADY_COMPLETE", stage=stage, attempt=attempt)
                        return self._download_receipt_tar(stage, remote_tar, is_terminal=is_terminal)
                    raise StageExecutionError(
                        f"Remote stage {stage!r} exited rc={rc_val} after reconnect recovery"
                    )
                if attempt > self.config.max_stage_retries:
                    raise KernelProbeRecoveryError(
                        f"Stage {stage!r} failed with disconnects after {attempt} attempts"
                    ) from exc
                continue

            if proc.returncode == 0:
                return self._download_receipt_tar(stage, remote_tar, is_terminal=is_terminal)

            err_blob = f"{proc.stdout or ''}\n{proc.stderr or ''}"
            if is_disconnect_error(err_blob):
                self._record_event(
                    "STAGE_DISCONNECT_RC",
                    stage=stage,
                    attempt=attempt,
                    rc=int(proc.returncode),
                    stderr_tail=(proc.stderr or "")[-240:],
                )
                probe = self._kernel_probe(stage=stage)
                if probe.get("pid_alive") and not probe.get("rc_exists"):
                    probe = self._wait_for_inflight_stage(stage)
                if probe.get("rc_exists"):
                    rc_val = probe.get("rc_value")
                    if rc_val == 0 and probe.get("tar_exists"):
                        self._record_event("STAGE_RECOVERED_ALREADY_COMPLETE", stage=stage, attempt=attempt)
                        return self._download_receipt_tar(stage, remote_tar, is_terminal=is_terminal)
                    raise StageExecutionError(
                        f"Remote stage {stage!r} exited rc={rc_val} after disconnect"
                    )
                if attempt > self.config.max_stage_retries:
                    raise KernelProbeRecoveryError(
                        f"Stage {stage!r} hit repeated WebSocket/transport failures ({attempt} attempts)"
                    )
                continue

            raise StageExecutionError(
                f"Stage {stage!r} failed with rc={proc.returncode}: {(proc.stderr or proc.stdout or '')[-400:]}"
            )

    def _stop_and_verify_release(self, *, reason: str, start_monotonic: float) -> dict[str, Any]:
        """Unconditionally invoke `colab stop` and confirm `0.00/hr` & `Active assignments: 0`."""
        stop_attempts = 0
        stop_ok = False
        last_stop_rc: int | None = None
        last_stop_err = ""
        usage_check: dict[str, Any] = parse_colab_usage_output("")

        for attempt in range(1, self.config.max_stop_retries + 1):
            stop_attempts = attempt
            try:
                proc = self._exec_colab(["stop", "-s", self.session_name], timeout_s=self.config.cli_timeout_s)
                last_stop_rc = int(proc.returncode)
                stop_ok = proc.returncode == 0
                last_stop_err = (proc.stderr or "")[-240:]
            except Exception as exc:
                stop_ok = False
                last_stop_rc = -1
                last_stop_err = f"{type(exc).__name__}: {exc}"

            usage_check = self._poll_usage(f"post_stop_attempt_{attempt}")
            if stop_ok and usage_check.get("fully_released"):
                break
            if attempt < self.config.max_stop_retries and self.config.stop_retry_sleep_s > 0.0:
                self._sleep(self.config.stop_retry_sleep_s)

        elapsed_s = max(0.0, float(self._clock()) - start_monotonic)
        usage_released = bool(usage_check.get("fully_released"))
        cleanup_failure_alert = (not stop_ok) or (not usage_released)
        verified_released = stop_ok and usage_released
        if cleanup_failure_alert:
            alert_payload: dict[str, Any] = {
                "schema_version": COLAB_DRIVER_SCHEMA_VERSION,
                "spec_id": COLAB_DRIVER_SPEC_ID,
                "severity": "CRITICAL",
                "alert_type": "CLEANUP_FAILURE_ALERT",
                "cleanup_failure_alert": True,
                "session_name": self.session_name,
                "gpu_variant": LOCKED_GPU_VARIANT,
                "commit_sha": self.config.commit_sha,
                "reason": reason,
                "detected_at_utc": _utc_now_iso(),
                "stop_attempts": stop_attempts,
                "stop_succeeded": stop_ok,
                "last_stop_rc": last_stop_rc,
                "last_stop_error": last_stop_err,
                "parsed_active_assignments": usage_check.get("active_assignments"),
                "parsed_burn_rate_cu_per_hr": usage_check.get("burn_rate_cu_per_hr"),
                "usage_raw_text": usage_check.get("raw_text", ""),
                "usage_parse_errors": usage_check.get("parse_errors", []),
                "verified_released": False,
                "action_required": (
                    f"Manually terminate Colab runtime {self.session_name!r} via `colab stop -s {self.session_name}` "
                    "and verify `Active assignments: 0` and `0.00/hr` via `colab usage`."
                ),
            }
            write_finite_json_lf_atomic(self.cleanup_alert_path, alert_payload)
            self._record_event(
                "CLEANUP_FAILURE_ALERT",
                severity="CRITICAL",
                stop_succeeded=stop_ok,
                last_stop_rc=last_stop_rc,
                active_assignments=usage_check.get("active_assignments"),
                burn_rate_cu_per_hr=usage_check.get("burn_rate_cu_per_hr"),
            )
            sys.stderr.write(
                f"[CRITICAL][CLEANUP_FAILURE_ALERT] Failed to verify GPU release for {self.session_name!r}: "
                f"stop_ok={stop_ok} last_stop_rc={last_stop_rc} "
                f"active_assignments={usage_check.get('active_assignments')!r} "
                f"burn_rate={usage_check.get('burn_rate_cu_per_hr')!r}\n"
            )
            sys.stderr.flush()

        body: dict[str, Any] = {
            "schema_version": COLAB_DRIVER_SCHEMA_VERSION,
            "spec_id": COLAB_DRIVER_SPEC_ID,
            "session_name": self.session_name,
            "reason": reason,
            "released_at_utc": _utc_now_iso(),
            "elapsed_seconds": round(elapsed_s, 3),
            "estimated_cu_burn": round((elapsed_s / 3600.0) * float(self.config.cu_per_hour), 4),
            "stop_invoked": stop_attempts > 0,
            "stop_attempts": stop_attempts,
            "stop_succeeded": stop_ok,
            "last_stop_rc": last_stop_rc,
            "last_stop_error": last_stop_err,
            "usage_raw_text": usage_check.get("raw_text", ""),
            "parsed_active_assignments": usage_check.get("active_assignments"),
            "parsed_burn_rate_cu_per_hr": usage_check.get("burn_rate_cu_per_hr"),
            "parsed_remaining_cu": usage_check.get("remaining_cu"),
            "active_assignments_zero_verified": bool(usage_check.get("zero_active_verified")),
            "zero_burn_rate_verified": bool(usage_check.get("zero_rate_verified")),
            "cleanup_failure_alert": cleanup_failure_alert,
            "verified_released": verified_released,
            **self._budget_semantics_metadata(),
        }
        canonical = json.dumps(body, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
        body["receipt_sha256"] = sha256_bytes(canonical)
        write_finite_json_lf_atomic(self.config.local_out_dir / "gpu_release_receipt.json", body)
        return body

    def _remaining_budget_state(
        self,
        *,
        start_monotonic: float,
        pre_balance: float | None,
        latest_usage: Mapping[str, Any],
    ) -> dict[str, float]:
        elapsed_s = max(0.0, float(self._clock()) - start_monotonic)
        est_cu = (elapsed_s / 3600.0) * float(self.config.cu_per_hour)
        latest_bal = latest_usage.get("remaining_cu")
        observed_delta = 0.0
        if (
            pre_balance is not None
            and isinstance(latest_bal, (int, float))
            and not isinstance(latest_bal, bool)
            and math.isfinite(float(latest_bal))
        ):
            observed_delta = max(0.0, float(pre_balance) - float(latest_bal))
        eff_cu = max(est_cu, observed_delta)
        eff_trigger_cu = self._effective_trigger_cu()
        remaining_cu = eff_trigger_cu - eff_cu
        remaining_seconds = (remaining_cu / float(self.config.cu_per_hour)) * 3600.0
        return {
            "elapsed_s": elapsed_s,
            "est_cu": est_cu,
            "observed_delta": observed_delta,
            "eff_cu": eff_cu,
            "effective_trigger_cu": eff_trigger_cu,
            "remaining_cu": remaining_cu,
            "remaining_seconds": remaining_seconds,
        }

    def _check_in_stage_budget(
        self,
        stage: str,
        *,
        poll_usage: bool = True,
        usage_timeout_s: float | None = None,
        max_usage_attempts: int | None = None,
        ignore_if_set: threading.Event | None = None,
    ) -> dict[str, float]:
        if self._custom_check_in_stage_budget is not None:
            self._custom_check_in_stage_budget(stage)
        if not self.config.hard_cu_enforcement or self._session_start_monotonic is None:
            return {}
        if poll_usage:
            usage_obj = self._poll_usage(
                f"in_stage_{stage}",
                timeout_s=usage_timeout_s,
                max_attempts=max_usage_attempts,
                ignore_if_set=ignore_if_set,
            )
            if ignore_if_set is not None and ignore_if_set.is_set():
                return {}
        else:
            with self._state_lock:
                usage_obj = dict(self._latest_usage)
        bstate = self._remaining_budget_state(
            start_monotonic=self._session_start_monotonic,
            pre_balance=self._session_pre_balance,
            latest_usage=usage_obj,
        )
        if bstate["remaining_seconds"] <= 0.0 or bstate["eff_cu"] >= bstate["effective_trigger_cu"]:
            self._record_event(
                "IN_STAGE_CU_BUDGET_EXCEEDED",
                stage=stage,
                est_cu=round(bstate["est_cu"], 4),
                observed_delta=round(bstate["observed_delta"], 4),
                eff_cu=round(bstate["eff_cu"], 4),
                effective_trigger_cu=round(bstate["effective_trigger_cu"], 4),
                cu_safety_reserve=round(float(self.config.cu_safety_reserve), 4),
                remaining_cu=round(bstate["remaining_cu"], 4),
                remaining_seconds=round(bstate["remaining_seconds"], 3),
            )
            raise CUBudgetExceededError(
                f"In-stage CU burn {bstate['eff_cu']:.4f} "
                f"(est={bstate['est_cu']:.4f}, delta={bstate['observed_delta']:.4f}) "
                f"exhausted effective_trigger_cu={bstate['effective_trigger_cu']:.4f} "
                f"(max_cu_budget={self.config.max_cu_budget:.4f}, reserve={self.config.cu_safety_reserve:.4f}) "
                f"during stage {stage!r}"
            )
        return bstate

    def _check_cu_budget(
        self,
        *,
        start_monotonic: float,
        pre_balance: float | None,
        latest_usage: Mapping[str, Any],
    ) -> float:
        bstate = self._remaining_budget_state(
            start_monotonic=start_monotonic,
            pre_balance=pre_balance,
            latest_usage=latest_usage,
        )
        eff_cu = bstate["eff_cu"]
        eff_trigger_cu = bstate["effective_trigger_cu"]
        if eff_cu > eff_trigger_cu:
            raise CUBudgetExceededError(
                f"CU burn {eff_cu:.4f} (est={bstate['est_cu']:.4f}, delta={bstate['observed_delta']:.4f}) "
                f"exceeded effective_trigger_cu={eff_trigger_cu:.4f} "
                f"(max_cu_budget={self.config.max_cu_budget:.4f}, reserve={self.config.cu_safety_reserve:.4f})"
            )
        return eff_cu

    def run(self) -> dict[str, Any]:
        """Run Choice-A dry-run plan generation or live single-L4 Wave-B orchestration."""
        q0_prov = self._q0_provenance_flags()
        if (
            not self.config.dry_run
            and "q0" in self.config.stages
            and not q0_prov["q0_has_archived_ckpt"]
            and not self.config.allow_q0_sign_probe_only
        ):
            raise ChoiceAViolationError(
                "Live Wave-B run includes 'q0' without --q0-ckpt and without explicit "
                "--allow-q0-sign-probe-only opt-in; rejecting BEFORE provisioning L4 "
                "(zero GPU allocated, zero CU burned)."
            )

        self.config.local_out_dir.mkdir(parents=True, exist_ok=True)
        scripts_meta = self.render_all_scripts()
        plan = self._build_execution_plan(scripts_meta)
        plan_sha = write_finite_json_lf_atomic(self.config.local_out_dir / "execution_plan.json", plan)

        if self.config.dry_run:
            summary = {
                "schema_version": COLAB_DRIVER_SCHEMA_VERSION,
                "spec_id": COLAB_DRIVER_SPEC_ID,
                "mode": "dry_run",
                "choice_a_enforced": True,
                "q6_q7_excluded": True,
                "blind64_status": BLIND64_HOLD_STATUS,
                "gpu_variant": LOCKED_GPU_VARIANT,
                "session_name": self.session_name,
                "stage_order": list(self.config.stages),
                "execution_plan_sha256": plan_sha,
                **self._budget_semantics_metadata(),
                **q0_prov,
                "scripts_generated": scripts_meta,
                "all_scripts_generated": True,
                "colab_subprocess_calls": 0,
                "passed": True,
                "created_at_utc": _utc_now_iso(),
            }
            write_finite_json_lf_atomic(self.config.local_out_dir / "driver_summary.json", summary)
            return summary

        t_start = float(self._clock())
        stage_reports: dict[str, dict[str, Any]] = {}
        allocation_attempted = False
        released_at_terminal = False
        release_receipt: dict[str, Any] | None = None
        stop_reason = "CHOICE_A_Q5_COMPLETE"
        fatal_error: str | None = None
        pre_balance: float | None = None
        backend_tuple_lock_sha: str | None = None
        q4_winning_codec: str | None = None
        q0_ran_in_diagnostic_opt_in = False
        prev_sigterm = None
        sigterm_supported = False
        self._session_start_monotonic = t_start
        self._session_pre_balance = None
        self._latest_usage = {}
        self._allocation_attempt_started_utc = None

        def _handle_sigterm(signum: int, _frame: Any) -> None:
            raise KeyboardInterrupt(f"Received signal {signum}")

        if hasattr(signal, "SIGTERM"):
            try:
                prev_sigterm = signal.signal(signal.SIGTERM, _handle_sigterm)
                sigterm_supported = True
            except ValueError:
                sigterm_supported = False

        try:
            usage_pre = self._poll_usage("pre_provision")
            if isinstance(usage_pre.get("remaining_cu"), (int, float)):
                pre_balance = float(usage_pre["remaining_cu"])
            self._session_pre_balance = pre_balance

            self._record_event("PROVISION_L4_BEGIN", gpu=LOCKED_GPU_VARIANT)
            self._allocation_attempt_started_utc = _utc_now_iso()
            self._write_allocation_ledger("ALLOCATION_IN_FLIGHT")
            # Mark attempted BEFORE calling `colab new` so local timeout/interrupt still triggers stop!
            allocation_attempted = True
            prov = self._exec_colab(
                ["new", "-s", self.session_name, "--gpu", LOCKED_GPU_VARIANT],
                timeout_s=max(self.config.cli_timeout_s, 300.0),
            )
            if prov.returncode != 0:
                self._write_allocation_ledger("PROVISION_FAILED", provision_rc=int(prov.returncode))
                raise ColabDriverError(
                    f"colab new --gpu L4 failed rc={prov.returncode}: {(prov.stderr or prov.stdout or '')[-400:]}"
                )
            self._write_allocation_ledger("PROVISIONED", provision_rc=0)
            self._record_event("PROVISION_L4_OK", gpu=LOCKED_GPU_VARIANT)

            terminal_stage = self.config.stages[-1]
            for st in self.config.stages:
                is_terminal = (st == terminal_stage)
                meta = scripts_meta[st]
                script_path = self.config.local_out_dir / str(meta["path"])
                tar_path = self._run_stage_with_recovery(
                    st, script_path, str(meta["remote_tar_path"]), is_terminal=is_terminal
                )
                if is_terminal:
                    # Terminal boundary (Q5): release L4 IMMEDIATELY after bounded tar copy,
                    # BEFORE offline tar extraction, receipt parsing, or optional account telemetry!
                    self._record_event("TERMINAL_STOP_BEFORE_OFFLINE_VERIFY", stage=st)
                    release_receipt = self._stop_and_verify_release(reason=stop_reason, start_monotonic=t_start)
                    released_at_terminal = True
                    ledger_status = (
                        "RELEASED_VERIFIED" if release_receipt.get("verified_released") else "RELEASE_FAILED_ALERT"
                    )
                    self._write_allocation_ledger(
                        ledger_status,
                        release_reason=stop_reason,
                        verified_released=bool(release_receipt.get("verified_released")),
                        cleanup_failure_alert=bool(release_receipt.get("cleanup_failure_alert")),
                        stop_attempts=release_receipt.get("stop_attempts"),
                        last_stop_rc=release_receipt.get("last_stop_rc"),
                        parsed_active_assignments=release_receipt.get("parsed_active_assignments"),
                        parsed_burn_rate_cu_per_hr=release_receipt.get("parsed_burn_rate_cu_per_hr"),
                    )
                extracted_files = safe_extract_receipt_tar(tar_path, self.receipts_dir)
                ver = verify_stage_receipt(
                    st,
                    self.receipts_dir,
                    expected_commit_sha=self.config.commit_sha,
                    expected_backend_tuple_sha256=backend_tuple_lock_sha,
                    expected_winning_codec=q4_winning_codec if st == "q5" else None,
                    allow_q0_sign_probe_only=self.config.allow_q0_sign_probe_only,
                    q0_diagnostic_opt_in=(
                        st == "q1"
                        and (
                            q0_ran_in_diagnostic_opt_in
                            or (self.config.allow_q0_sign_probe_only and not q0_prov["q0_has_archived_ckpt"])
                        )
                    ),
                )
                if ver.get("authorized_to_advance") is not True:
                    raise ReceiptVerificationError(
                        f"Stage {st} returned authorized_to_advance={ver.get('authorized_to_advance')!r}; "
                        "refusing to advance"
                    )
                if st == "q0":
                    if ver.get("advancement_mode") == _Q0_DIAGNOSTIC_OPT_IN_MODE or ver.get("diagnostic_only") is True:
                        q0_ran_in_diagnostic_opt_in = True
                elif st == "q1":
                    backend_tuple_lock_sha = ver["backend_tuple_sha256"]
                    if ver.get("q0_advancement_mode") == _Q0_DIAGNOSTIC_OPT_IN_MODE:
                        q0_ran_in_diagnostic_opt_in = True
                elif st == "q4":
                    q4_winning_codec = ver["winning_codec"]
                if is_terminal:
                    assert release_receipt is not None
                    rem_after = release_receipt.get("parsed_remaining_cu")
                    est_cu = float(release_receipt.get("estimated_cu_burn", 0.0))
                    obs_delta = (
                        max(0.0, float(pre_balance) - float(rem_after))
                        if (pre_balance is not None and isinstance(rem_after, (int, float)) and not isinstance(rem_after, bool))
                        else 0.0
                    )
                    eff_cu = max(est_cu, obs_delta)
                else:
                    usage_after = self._poll_usage(f"after_{st}")
                    eff_cu = self._check_cu_budget(
                        start_monotonic=t_start,
                        pre_balance=pre_balance,
                        latest_usage=usage_after,
                    )
                    rem_after = usage_after.get("remaining_cu")
                stage_reports[st] = {
                    **ver,
                    "tar_sha256": sha256_file(tar_path),
                    "tar_bytes": int(tar_path.stat().st_size),
                    "extracted_file_count": len(extracted_files),
                    "effective_cu_so_far": round(eff_cu, 4),
                    "remaining_cu_after": rem_after,
                }
                self._record_event(
                    "STAGE_VERIFIED",
                    stage=st,
                    verdict=ver["verdict"],
                    advancement_mode=ver["advancement_mode"],
                    cu_so_far=round(eff_cu, 4),
                )
        except BaseException as exc:
            stop_reason = f"ABORT:{type(exc).__name__}"
            fatal_error = f"{type(exc).__name__}: {exc}"
            self._record_event("DRIVER_ABORT", error=fatal_error)
            raise
        finally:
            if sigterm_supported:
                try:
                    signal.signal(signal.SIGTERM, prev_sigterm)
                except ValueError:
                    pass
            if allocation_attempted and not released_at_terminal:
                release_receipt = self._stop_and_verify_release(reason=stop_reason, start_monotonic=t_start)
                ledger_status = (
                    "RELEASED_VERIFIED" if release_receipt.get("verified_released") else "RELEASE_FAILED_ALERT"
                )
                self._write_allocation_ledger(
                    ledger_status,
                    release_reason=stop_reason,
                    verified_released=bool(release_receipt.get("verified_released")),
                    cleanup_failure_alert=bool(release_receipt.get("cleanup_failure_alert")),
                    stop_attempts=release_receipt.get("stop_attempts"),
                    last_stop_rc=release_receipt.get("last_stop_rc"),
                    parsed_active_assignments=release_receipt.get("parsed_active_assignments"),
                    parsed_burn_rate_cu_per_hr=release_receipt.get("parsed_burn_rate_cu_per_hr"),
                )
            self._session_start_monotonic = None
            self._session_pre_balance = None
            if q0_ran_in_diagnostic_opt_in:
                summary_q0_ticket_issued: bool | None = False
                summary_q0_adv_mode = _Q0_DIAGNOSTIC_OPT_IN_MODE
            elif "q0" in stage_reports:
                summary_q0_ticket_issued = stage_reports["q0"]["q0_scientific_ticket_issued"]
                summary_q0_adv_mode = str(stage_reports["q0"]["advancement_mode"])
            elif "q1" in stage_reports and stage_reports["q1"].get("q0_advancement_mode"):
                summary_q0_ticket_issued = stage_reports["q1"]["q0_scientific_ticket_issued"]
                summary_q0_adv_mode = str(stage_reports["q1"]["q0_advancement_mode"])
            else:
                summary_q0_ticket_issued = q0_prov["q0_scientific_ticket_issued"]
                summary_q0_adv_mode = str(q0_prov["q0_advancement_mode"])

            summary = {
                "schema_version": COLAB_DRIVER_SCHEMA_VERSION,
                "spec_id": COLAB_DRIVER_SPEC_ID,
                "mode": "live",
                "choice_a_enforced": True,
                "q6_q7_excluded": True,
                "blind64_status": BLIND64_HOLD_STATUS,
                "gpu_variant": LOCKED_GPU_VARIANT,
                "session_name": self.session_name,
                "commit_sha": self.config.commit_sha,
                "stage_order": list(self.config.stages),
                "execution_plan_sha256": plan_sha,
                "backend_tuple_lock_sha256": backend_tuple_lock_sha,
                "q4_winning_codec": q4_winning_codec,
                **self._budget_semantics_metadata(),
                "q0_has_archived_ckpt": q0_prov["q0_has_archived_ckpt"],
                "q0_opt_in_diagnostic_only": q0_prov["q0_opt_in_diagnostic_only"],
                "q0_scientific_ticket_expected": q0_prov["q0_scientific_ticket_expected"],
                "q0_scientific_ticket_issued": summary_q0_ticket_issued,
                "q0_advancement_mode": summary_q0_adv_mode,
                "allocation_attempted": allocation_attempted,
                "allocation_ledger_file": self.allocation_ledger_path.name if allocation_attempted else None,
                "terminal_stop_before_offline_verify": True,
                "terminal_download_timeout_s": float(self.config.terminal_download_timeout_s),
                "cleanup_failure_alert": bool(release_receipt.get("cleanup_failure_alert")) if release_receipt else False,
                "stages_completed": list(stage_reports.keys()),
                "stage_reports": stage_reports,
                "usage_polls": self.usage_polls,
                "recovery_log": self.recovery_log,
                "events": self.events,
                "release_receipt": release_receipt,
                "colab_subprocess_calls": self.colab_call_count,
                "fatal_error": fatal_error,
                "passed": (
                    fatal_error is None
                    and len(stage_reports) == len(self.config.stages)
                    and release_receipt is not None
                    and bool(release_receipt.get("verified_released"))
                ),
                "completed_at_utc": _utc_now_iso(),
            }
            write_finite_json_lf_atomic(self.config.local_out_dir / "driver_summary.json", summary)
            if allocation_attempted and (release_receipt is None or not release_receipt.get("verified_released")):
                if fatal_error is None:
                    raise GpuReleaseVerificationError(
                        f"Failed to verify GPU release (0.00/hr & Active assignments: 0) for {self.session_name!r}"
                    )

        return summary


def _resolve_local_head_sha() -> str | None:
    repo_root = Path(__file__).resolve().parents[2]
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        timeout=15,
        check=False,
    )
    if proc.returncode != 0:
        return None
    sha = proc.stdout.strip().lower()
    return sha if _COMMIT_SHA_RE.fullmatch(sha) else None


def _parse_stage_extra_args(items: Sequence[str]) -> dict[str, tuple[str, ...]]:
    grouped: dict[str, list[str]] = {}
    for entry in items:
        if "=" not in entry:
            raise ChoiceAViolationError(f"--stage-arg must use STAGE=FLAG format, got {entry!r}")
        st_raw, val = entry.split("=", 1)
        st = st_raw.strip().lower()
        if st not in WAVEB_COMPUTE_STAGES:
            raise ChoiceAViolationError(f"--stage-arg stage {st_raw!r} not in {WAVEB_COMPUTE_STAGES}")
        grouped.setdefault(st, []).append(val.strip())
    return {k: validate_extra_args(v, stage=k) for k, v in grouped.items()}


def _build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Stage 22 Choice-A Single-Colab-L4 Wave-B (Q0 -> Q5) Driver"
    )
    mode_group = parser.add_mutually_exclusive_group()
    mode_group.add_argument(
        "--dry-run",
        action="store_true",
        help="Generate all remote scripts and execution_plan.json locally with zero colab calls (default)",
    )
    mode_group.add_argument(
        "--live",
        action="store_true",
        help="Allocate one Colab L4, run Choice-A stages serially, verify receipts, and release in finally",
    )
    parser.add_argument("--out-dir", type=Path, required=True, help="Local output directory for scripts and receipts")
    parser.add_argument("--repo-url", type=str, default=DEFAULT_REPO_URL, help="HTTPS git repository URL")
    parser.add_argument("--branch", type=str, default="main", help="Git branch to clone")
    parser.add_argument(
        "--commit-sha",
        type=str,
        default=None,
        help="Exact 40-hex commit SHA to lock on Colab (required for --live; defaults to HEAD in --dry-run)",
    )
    parser.add_argument("--remote-repo-dir", type=str, default=DEFAULT_REMOTE_REPO_DIR)
    parser.add_argument("--remote-out-root", type=str, default=DEFAULT_REMOTE_OUT_ROOT)
    parser.add_argument("--hf-cache-dir", type=str, default=DEFAULT_HF_CACHE_DIR)
    parser.add_argument("--session-name", type=str, default="")
    parser.add_argument("--gpu", type=str, default=LOCKED_GPU_VARIANT, help="Locked to L4 under Choice A")
    parser.add_argument(
        "--stages",
        type=str,
        default=",".join(CHOICE_A_STAGE_ORDER),
        help="Comma-separated subset of Choice-A stages (bootstrap,q0,q1,q2,q3,q4,q5)",
    )
    parser.add_argument(
        "--stage-arg",
        action="append",
        default=[],
        help="Repeatable STAGE=ARG forwarded to waveb_q0_q5_pipeline (e.g. q1=--attempt-build-causal-conv1d)",
    )
    parser.add_argument("--colab-bin", type=str, default="colab")
    parser.add_argument("--auth", type=str, choices=("adc", "oauth2"), default="adc")
    parser.add_argument("--colab-config", type=str, default=None)
    parser.add_argument("--exec-timeout", type=float, default=900.0)
    parser.add_argument("--max-cu-budget", type=float, default=DEFAULT_MAX_SESSION_CU)
    parser.add_argument(
        "--cu-safety-reserve",
        type=float,
        default=DEFAULT_CU_SAFETY_RESERVE,
        help="CU reserve subtracted from max_cu_budget to compute best-effort local stop trigger",
    )
    parser.add_argument(
        "--in-stage-cu-poll-interval",
        type=float,
        default=300.0,
        help="Seconds between in-stage CU usage checks during live stage execution",
    )
    parser.add_argument("--allow-q0-sign-probe-only", action="store_true")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_arg_parser()
    args = parser.parse_args(argv)
    is_live = bool(args.live)
    commit_sha = args.commit_sha
    if not commit_sha:
        if is_live:
            raise ChoiceAViolationError("--commit-sha (exact 40-hex SHA) is mandatory in --live mode")
        commit_sha = _resolve_local_head_sha()
        if not commit_sha:
            raise ChoiceAViolationError("Unable to resolve local HEAD SHA; pass --commit-sha explicitly")

    stages = tuple(s.strip() for s in str(args.stages).split(",") if s.strip())
    stage_extra = _parse_stage_extra_args(args.stage_arg)
    cfg = DriverConfig(
        local_out_dir=Path(args.out_dir),
        commit_sha=commit_sha,
        repo_url=args.repo_url,
        branch=args.branch,
        remote_repo_dir=args.remote_repo_dir,
        remote_out_root=args.remote_out_root,
        hf_cache_dir=args.hf_cache_dir,
        session_name=args.session_name,
        gpu=args.gpu,
        stages=stages,
        stage_extra_args=stage_extra,
        colab_bin=args.colab_bin,
        auth_mode=args.auth,
        colab_config_path=args.colab_config,
        exec_timeout_s=float(args.exec_timeout),
        max_cu_budget=float(args.max_cu_budget),
        cu_safety_reserve=float(args.cu_safety_reserve),
        in_stage_cu_poll_interval_s=float(args.in_stage_cu_poll_interval),
        allow_q0_sign_probe_only=bool(args.allow_q0_sign_probe_only),
        dry_run=(not is_live),
    )
    driver = ColabWaveBDriver(cfg)
    summary = driver.run()
    print(json.dumps(summary, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False), flush=True)
    return 0 if summary.get("passed") else 1


__all__ = [
    "ChoiceAViolationError",
    "ColabDriverError",
    "ColabWaveBDriver",
    "CUBudgetExceededError",
    "DriverConfig",
    "GpuReleaseVerificationError",
    "KernelProbeRecoveryError",
    "ReceiptVerificationError",
    "StageExecutionError",
    "is_disconnect_error",
    "main",
    "parse_colab_usage_output",
    "parse_probe_output",
    "safe_extract_receipt_tar",
    "validate_choice_a_stages",
    "validate_gpu_choice",
    "validate_session_name",
    "verify_stage_receipt",
]

if __name__ == "__main__":
    raise SystemExit(main())
