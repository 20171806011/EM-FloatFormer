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
    CHAMPION_LORA_ONLY_FILENAME,
    CHAMPION_LORA_VAULT_TAR_NAME,
    CHOICE_A_STAGE_ORDER,
    COLAB_DRIVER_SCHEMA_VERSION,
    COLAB_DRIVER_SPEC_ID,
    CONFIRMATORY_EXACT_TUPLE_STAGES,
    DEFAULT_CU_SAFETY_RESERVE,
    DEFAULT_HF_CACHE_DIR,
    DEFAULT_MAX_SESSION_CU,
    DEFAULT_OOB_POLL_INTERVAL_S,
    DEFAULT_RELEASE_SETTLE_INTERVAL_S,
    DEFAULT_RELEASE_SETTLE_TIMEOUT_S,
    DEFAULT_REMOTE_OUT_ROOT,
    DEFAULT_REMOTE_REPO_DIR,
    DEFAULT_REPO_URL,
    DEFAULT_VAULT_DOWNLOAD_TIMEOUT_S,
    DETACHED_LAUNCH_BEGIN_MARKER,
    DETACHED_LAUNCH_END_MARKER,
    FORBIDDEN_SESSION_TOKENS,
    L4_CU_PER_HOUR,
    LOCKED_GPU_VARIANT,
    MIN_L4_VRAM_GIB,
    PINNED_QWEN35_REPO_ID,
    PINNED_QWEN35_REVISION,
    PROBE_BEGIN_MARKER,
    PROBE_END_MARKER,
    Q0_DIAGNOSTIC_OPT_IN_MODE,
    STAGE_STATUS_SCHEMA_VERSION,
    TRAINING_ABI_RESUME_STAGES,
    VALID_Q1_EXEC_MODES,
    VRAM_SOFT_LIMIT_GIB,
    WAVEB_COMPUTE_STAGES,
    assert_finite_json,
    read_json_strict,
    sha256_bytes,
    sha256_file,
    write_finite_json_lf_atomic,
    write_text_lf_atomic,
)
from .checkpoint_vault import (
    DEFAULT_VAULT_CHUNK_BYTES,
    MAX_VAULT_CHUNK_BYTES,
    MIB_BYTES,
    VaultPathViolationError,
    assert_outside_git_repo,
    ingest_vault_tar_to_vault,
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
    "connection was lost",
    "connection lost",
    "kernel dead",
    "kernel restarting",
    "appears to be lost",
    "http 401",
    "http 404",
    "status 401",
    "status 404",
    "401 unauthorized",
    "404 not found",
    "404/401",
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
    {".pt", ".pth", ".safetensors", ".bin", ".ckpt", ".onnx", ".gguf", ".whl", ".npz"}
)
_VALID_Q1_EXEC_MODES: frozenset[str] = VALID_Q1_EXEC_MODES
_VALID_STATUS_STATES: frozenset[str] = frozenset({"STARTING", "RUNNING", "COMPLETED", "FAILED"})
_CUDA_OOM_MARKERS: tuple[str, ...] = (
    "torch.outofmemoryerror",
    "outofmemoryerror",
    "cuda out of memory",
    "cublas_status_alloc_failed",
    "cuda error: out of memory",
)
_COMPUTE_ABI_CORE_KEYS: tuple[str, ...] = (
    "causal_conv1d",
    "cuda",
    "fla",
    "gpu_name",
    "sm_arch",
    "tf32_enabled",
    "torch",
    "triton",
)
_COMPUTE_ABI_OPTIONAL_KEYS: tuple[str, ...] = (
    "cudnn",
    "dtype",
    "gpu_arch",
    "transformers",
)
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

    def __init__(
        self,
        message: str,
        *,
        abort_classification: dict[str, Any] | None = None,
    ) -> None:
        super().__init__(message)
        self.abort_classification = abort_classification


class StageChildOOMError(StageExecutionError):
    """Raised when a remote stage aborts due to CUDA Out-Of-Memory (CUDA_OOM_ABORT)."""


class Q1SerialFallbackHaltError(ColabDriverError):
    """Raised when Q1 locks SERIAL_B1_UNCACHED / PASS_FALLBACK_SERIAL and halt guard is enabled."""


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
                VaultPathViolationError,
                ReceiptVerificationError,
                CUBudgetExceededError,
                GpuReleaseVerificationError,
                Q1SerialFallbackHaltError,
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


def parse_detached_launch_output(raw_stdout: str) -> dict[str, Any]:
    """Extract sentinel-delimited detached launch JSON from `colab exec` stdout."""
    if not isinstance(raw_stdout, str):
        raise ValueError("Detached launch stdout must be a string")
    start_idx = raw_stdout.rfind(DETACHED_LAUNCH_BEGIN_MARKER)
    end_idx = raw_stdout.rfind(DETACHED_LAUNCH_END_MARKER)
    if start_idx == -1 or end_idx == -1 or end_idx <= start_idx:
        raise ValueError("Missing detached launch sentinel markers in remote output")
    body = raw_stdout[start_idx + len(DETACHED_LAUNCH_BEGIN_MARKER) : end_idx].strip()
    parsed = json.loads(body)
    if not isinstance(parsed, dict):
        raise ValueError("Detached launch payload must be an object")
    assert_finite_json(parsed, "detached_launch")
    return parsed


def parse_status_file(
    source: Path | str | Mapping[str, Any],
    *,
    expected_stage: str | None = None,
    expected_run_nonce: str | None = None,
) -> dict[str, Any]:
    """Strictly parse and validate an OOB `<stage>_status.json` (`emff_stage_status_v1`) payload."""
    if isinstance(source, Path):
        data = read_json_strict(source)
    elif isinstance(source, str):
        parsed = json.loads(source)
        if not isinstance(parsed, dict):
            raise ValueError(f"Status payload must be a JSON object, got {type(parsed).__name__}")
        assert_finite_json(parsed, "stage_status")
        data = parsed
    elif isinstance(source, Mapping):
        data = dict(source)
        assert_finite_json(data, "stage_status")
    else:
        raise TypeError(f"Unsupported status source type: {type(source).__name__}")

    if data.get("schema_version") != STAGE_STATUS_SCHEMA_VERSION:
        raise ValueError(
            f"Unsupported stage status schema_version={data.get('schema_version')!r}, "
            f"expected {STAGE_STATUS_SCHEMA_VERSION!r}"
        )
    st = str(data.get("stage", "")).strip().lower()
    if st not in CHOICE_A_STAGE_ORDER:
        raise ValueError(f"Invalid stage in status payload: {data.get('stage')!r}")
    if expected_stage is not None and st != str(expected_stage).strip().lower():
        raise ValueError(f"Stage status mismatch: got {st!r}, expected {expected_stage!r}")
    nonce = data.get("run_nonce")
    if not isinstance(nonce, str) or not nonce.strip():
        raise ValueError("Stage status missing non-empty run_nonce")
    if expected_run_nonce is not None and nonce.strip() != expected_run_nonce.strip():
        raise ValueError(f"Stage status run_nonce mismatch: got {nonce!r}, expected {expected_run_nonce!r}")
    state = data.get("state")
    if not isinstance(state, str) or state not in _VALID_STATUS_STATES:
        raise ValueError(f"Invalid stage status state={state!r}; expected one of {sorted(_VALID_STATUS_STATES)}")
    if not isinstance(data.get("pid_alive"), bool):
        raise ValueError(f"Stage status pid_alive must be bool, got {data.get('pid_alive')!r}")
    rc_val = data.get("rc")
    if rc_val is not None and (not isinstance(rc_val, int) or isinstance(rc_val, bool)):
        raise ValueError(f"Stage status rc must be int or None, got {rc_val!r}")
    if not isinstance(data.get("tar_ready"), bool):
        raise ValueError(f"Stage status tar_ready must be bool, got {data.get('tar_ready')!r}")
    upd = data.get("updated_unix")
    if not isinstance(upd, (int, float)) or isinstance(upd, bool) or not math.isfinite(float(upd)):
        raise ValueError(f"Stage status updated_unix must be finite number, got {upd!r}")
    return data


def compute_abi_sha256(backend_tuple: Mapping[str, Any]) -> str:
    """Compute canonical compute-ABI SHA-256 excluding volatile host NVIDIA driver patch metadata.

    Per Ruling M-10: training stages (`q3`, `q4`) may validate `compute_abi_sha256` on
    cross-VM resume when only host driver patch version drifts, while confirmatory `q5`
    strictly enforces exact bit-for-bit `backend_tuple_sha256`.
    """
    if not isinstance(backend_tuple, Mapping):
        raise TypeError(f"backend_tuple must be a mapping, got {type(backend_tuple).__name__}")
    abi_obj: dict[str, Any] = {}
    for key in _COMPUTE_ABI_CORE_KEYS:
        if key == "tf32_enabled":
            abi_obj[key] = bool(backend_tuple.get("tf32_enabled", False))
        else:
            abi_obj[key] = backend_tuple.get(key)
    for key in _COMPUTE_ABI_OPTIONAL_KEYS:
        if key in backend_tuple and backend_tuple[key] is not None:
            abi_obj[key] = backend_tuple[key]
    assert_finite_json(abi_obj, "compute_abi")
    canonical = json.dumps(abi_obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    return sha256_bytes(canonical)


def _text_indicates_cuda_oom(text: str | None) -> bool:
    if not isinstance(text, str) or not text:
        return False
    low = text.lower()
    if any(marker in low for marker in _CUDA_OOM_MARKERS):
        return True
    if "tried to allocate" in low and ("gib" in low or "mib" in low or "gpu" in low):
        return True
    return False


def _safe_read_json_optional(path: Path) -> dict[str, Any] | None:
    if not path.is_file():
        return None
    try:
        return read_json_strict(path)
    except Exception:
        try:
            parsed = json.loads(path.read_text(encoding="utf-8", errors="replace"))
            return parsed if isinstance(parsed, dict) else None
        except Exception:
            return None


def classify_stage_abort(stage_dir: Path, *, stage: str | None = None) -> dict[str, Any]:
    """Inspect `<stage>_vram_child.json`, `<stage>_telemetry.json`, and `<stage>.log` BEFORE receipt check.

    Explicitly classifies Run #3-style OOM failures as `CUDA_OOM_ABORT` and other non-zero
    failures as `STAGE_NONZERO_EXIT` instead of masking them as `Missing <stage>_receipt.json`.
    """
    st_dir = Path(stage_dir)
    st = str(stage or st_dir.name).strip().lower()

    vram_path = st_dir / f"{st}_vram_child.json"
    telemetry_path = st_dir / f"{st}_telemetry.json"
    status_path = st_dir / f"{st}_status.json"
    rc_path = st_dir / f"{st}.rc"
    log_path = st_dir / f"{st}.log"
    safety_path = st_dir.parent / "gpu_stop_safety_receipt.json"

    vram_obj = _safe_read_json_optional(vram_path)
    tele_obj = _safe_read_json_optional(telemetry_path)
    status_obj = _safe_read_json_optional(status_path)
    safety_obj = _safe_read_json_optional(safety_path)

    rc_candidates: list[int] = []
    for obj, key in ((tele_obj, "exit_code"), (vram_obj, "child_exit_code"), (status_obj, "rc")):
        if isinstance(obj, Mapping):
            val = obj.get(key)
            if isinstance(val, int) and not isinstance(val, bool):
                rc_candidates.append(val)
    if rc_path.is_file():
        try:
            rc_candidates.append(int(rc_path.read_text(encoding="utf-8", errors="replace").strip()))
        except ValueError:
            pass

    exit_code: int | None = None
    nonzero_rcs = [c for c in rc_candidates if c != 0]
    if nonzero_rcs:
        exit_code = nonzero_rcs[0]
    elif rc_candidates:
        exit_code = 0

    timed_out = bool(isinstance(tele_obj, Mapping) and tele_obj.get("timed_out") is True) or (exit_code == 124)

    log_text = ""
    log_tail: list[str] = []
    if log_path.is_file():
        try:
            raw_log = log_path.read_text(encoding="utf-8", errors="replace")
            log_text = raw_log[-65536:]
            log_tail = [ln for ln in raw_log.splitlines() if ln.strip()][-20:]
        except OSError:
            pass

    error_candidates: list[tuple[str, str]] = []
    if isinstance(vram_obj, Mapping) and isinstance(vram_obj.get("error"), str) and vram_obj["error"].strip():
        error_candidates.append((vram_path.name, vram_obj["error"].strip()))
    if isinstance(tele_obj, Mapping):
        for k in ("error", "vram_child_error"):
            val = tele_obj.get(k)
            if isinstance(val, str) and val.strip():
                error_candidates.append((telemetry_path.name, val.strip()))
    if isinstance(status_obj, Mapping) and isinstance(status_obj.get("error"), str) and status_obj["error"].strip():
        error_candidates.append((status_path.name, status_obj["error"].strip()))
    if isinstance(safety_obj, Mapping):
        for k in ("error", "reason", "trigger_reason", "message"):
            val = safety_obj.get(k)
            if isinstance(val, str) and val.strip():
                error_candidates.append((safety_path.name, val.strip()))

    oom_source: str | None = None
    oom_message: str | None = None
    for src_name, msg in error_candidates:
        if _text_indicates_cuda_oom(msg):
            oom_source = src_name
            oom_message = msg
            break
    if oom_source is None and _text_indicates_cuda_oom(log_text):
        oom_source = log_path.name
        oom_lines = [ln.strip() for ln in log_text.splitlines() if _text_indicates_cuda_oom(ln)]
        oom_message = " | ".join(oom_lines[-3:])[-600:] if oom_lines else "CUDA out of memory in stage log"

    is_oom = oom_source is not None
    nonzero_exit = exit_code is not None and exit_code != 0

    peak_alloc: float | None = None
    peak_resv: float | None = None
    for obj in (vram_obj, tele_obj):
        if isinstance(obj, Mapping):
            if peak_alloc is None:
                va = obj.get("peak_cuda_allocated_gib")
                if isinstance(va, (int, float)) and not isinstance(va, bool) and math.isfinite(float(va)):
                    peak_alloc = float(va)
            if peak_resv is None:
                vr = obj.get("peak_cuda_reserved_gib")
                if isinstance(vr, (int, float)) and not isinstance(vr, bool) and math.isfinite(float(vr)):
                    peak_resv = float(vr)

    if is_oom:
        abort_class = "CUDA_OOM_ABORT"
        aborted = True
        err_src = oom_source
        err_msg = oom_message
    elif nonzero_exit or timed_out or (exit_code is None and bool(error_candidates)):
        abort_class = "STAGE_NONZERO_EXIT"
        aborted = True
        if error_candidates:
            err_src, err_msg = error_candidates[0]
        elif log_tail:
            err_src = log_path.name
            err_msg = " | ".join(log_tail[-5:])[-600:]
        else:
            err_src = telemetry_path.name if tele_obj is not None else rc_path.name
            err_msg = f"Stage {st} exited with non-zero rc={exit_code}"
    else:
        abort_class = "NONE"
        aborted = False
        err_src = None
        err_msg = None

    return {
        "stage": st,
        "aborted": aborted,
        "abort_class": abort_class,
        "exit_code": exit_code,
        "is_oom": is_oom,
        "timed_out": timed_out,
        "error_source": err_src,
        "error_message": err_msg,
        "peak_cuda_allocated_gib": peak_alloc,
        "peak_cuda_reserved_gib": peak_resv,
        "log_tail": log_tail,
    }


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
    expected_compute_abi_sha256: str | None = None,
    allow_cross_vm_compute_abi_resume: bool = False,
    expected_winning_codec: str | None = None,
    allow_q0_sign_probe_only: bool = False,
    q0_diagnostic_opt_in: bool = False,
) -> dict[str, Any]:
    """Strictly verify downloaded stage telemetry and receipt JSON before advancing.

    Inspects `<stage>_vram_child.json`, `<stage>_telemetry.json`, and `<stage>.log` via
    `classify_stage_abort()` BEFORE checking for `<stage>_receipt.json`, so CUDA OOM
    or non-zero child exits surface explicitly as `CUDA_OOM_ABORT` / `STAGE_NONZERO_EXIT`
    rather than `ReceiptVerificationError: Missing <stage>_receipt.json`.
    """
    st = str(stage).strip().lower()
    st_dir = extracted_dir / st
    errors: list[str] = []
    warnings: list[str] = []

    abort_info = classify_stage_abort(st_dir, stage=st)
    if abort_info["aborted"]:
        if abort_info["abort_class"] == "CUDA_OOM_ABORT":
            raise StageChildOOMError(
                f"CUDA_OOM_ABORT in stage {st!r} "
                f"(exit_code={abort_info['exit_code']!r}, source={abort_info['error_source']!r}): "
                f"{abort_info['error_message']}",
                abort_classification=abort_info,
            )
        raise StageExecutionError(
            f"STAGE_NONZERO_EXIT in stage {st!r} "
            f"(exit_code={abort_info['exit_code']!r}, source={abort_info['error_source']!r}): "
            f"{abort_info['error_message']}",
            abort_classification=abort_info,
        )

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
    abi_sha: str | None = None
    backend_match_mode = "NOT_APPLICABLE"
    exec_mode_locked: str | None = None
    winning_codec: str | None = None
    winning_ckpt_relpath: str | None = None
    q5_codec_name: str | None = None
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
        raw_abi = receipt_data.get("compute_abi_sha256")
        if isinstance(raw_abi, str) and raw_abi.strip():
            abi_sha = raw_abi.strip().lower()
        elif isinstance(receipt_data.get("backend_tuple"), Mapping):
            abi_sha = compute_abi_sha256(receipt_data["backend_tuple"])

        if isinstance(bt_sha, str) and bt_sha:
            backend_sha = bt_sha
            if expected_backend_tuple_sha256 is not None:
                if bt_sha == expected_backend_tuple_sha256:
                    backend_match_mode = "EXACT_BACKEND_TUPLE"
                elif (
                    st in TRAINING_ABI_RESUME_STAGES
                    and allow_cross_vm_compute_abi_resume
                    and expected_compute_abi_sha256 is not None
                    and abi_sha is not None
                    and abi_sha == expected_compute_abi_sha256
                ):
                    backend_match_mode = "COMPUTE_ABI_CROSS_VM_RESUME"
                    warnings.append(
                        f"Ruling M-10 cross-VM training resume on {st}: backend_tuple_sha256 "
                        f"changed ({expected_backend_tuple_sha256[:12]} -> {bt_sha[:12]}), "
                        f"accepted via exact compute_abi_sha256={abi_sha[:12]}"
                    )
                else:
                    if st in CONFIRMATORY_EXACT_TUPLE_STAGES:
                        errors.append(
                            f"Ruling M-10 confirmatory {st} requires exact backend_tuple_sha256: "
                            f"got {bt_sha} != Q1 lock {expected_backend_tuple_sha256}"
                        )
                    else:
                        errors.append(
                            f"{st} backend_tuple_sha256={bt_sha} mismatches Q1 lock {expected_backend_tuple_sha256}"
                        )
            else:
                backend_match_mode = "UNCONSTRAINED"
        elif expected_backend_tuple_sha256 is not None:
            errors.append(f"{st} missing backend_tuple_sha256 required by Q1 lock")

        if (
            expected_compute_abi_sha256 is not None
            and abi_sha is not None
            and abi_sha != expected_compute_abi_sha256
        ):
            errors.append(
                f"{st} compute_abi_sha256={abi_sha} mismatches Q1 compute ABI lock {expected_compute_abi_sha256}"
            )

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
                raw_win_ckpt = receipt_data.get("winning_ckpt_relpath")
                if not raw_win_ckpt and isinstance(receipt_data.get("champion_selection_ticket"), Mapping):
                    raw_win_ckpt = receipt_data["champion_selection_ticket"].get("winning_ckpt_relpath")
                if isinstance(raw_win_ckpt, str) and raw_win_ckpt.strip():
                    winning_ckpt_relpath = raw_win_ckpt.strip()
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
                if isinstance(q5_codec, str) and q5_codec.strip():
                    q5_codec_name = q5_codec.strip()
                    if q5_codec_name.lower() in BANNED_CODEC_ALIASES:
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
        "compute_abi_sha256": abi_sha,
        "backend_match_mode": backend_match_mode,
        "execution_mode_locked": exec_mode_locked,
        "winning_codec": winning_codec,
        "winning_ckpt_relpath": winning_ckpt_relpath,
        "codec_name": q5_codec_name or winning_codec,
        "abort_classification": abort_info,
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
    release_settle_timeout_s: float = DEFAULT_RELEASE_SETTLE_TIMEOUT_S
    release_settle_interval_s: float = DEFAULT_RELEASE_SETTLE_INTERVAL_S
    oob_status_polling: bool = False
    detached_stage_exec: bool = False
    oob_poll_interval_s: float = DEFAULT_OOB_POLL_INTERVAL_S
    max_oob_polls: int = 720
    halt_on_serial_fallback: bool = True
    allow_cross_vm_compute_abi_resume: bool = False
    vault_dir: Path | None = None
    vault_download_timeout_s: float = DEFAULT_VAULT_DOWNLOAD_TIMEOUT_S
    vault_chunk_size_bytes: int = DEFAULT_VAULT_CHUNK_BYTES
    allow_q0_sign_probe_only: bool = False
    preflight_smoke: bool = False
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
        if (
            not math.isfinite(self.release_settle_timeout_s)
            or self.release_settle_timeout_s < 0.0
            or self.release_settle_timeout_s > 60.0
        ):
            raise ChoiceAViolationError(
                f"release_settle_timeout_s must be within [0.0, 60.0], got {self.release_settle_timeout_s!r}"
            )
        if not math.isfinite(self.release_settle_interval_s) or self.release_settle_interval_s <= 0.0:
            raise ChoiceAViolationError(
                f"release_settle_interval_s must be finite and > 0, got {self.release_settle_interval_s!r}"
            )
        if not math.isfinite(self.oob_poll_interval_s) or self.oob_poll_interval_s < 0.0:
            raise ChoiceAViolationError(
                f"oob_poll_interval_s must be finite and >= 0, got {self.oob_poll_interval_s!r}"
            )
        if self.max_oob_polls < 1:
            raise ChoiceAViolationError(f"max_oob_polls must be >= 1, got {self.max_oob_polls!r}")
        if (
            not math.isfinite(self.vault_download_timeout_s)
            or self.vault_download_timeout_s <= 0.0
            or self.vault_download_timeout_s > 45.0
        ):
            raise ChoiceAViolationError(
                f"vault_download_timeout_s must be within (0.0, 45.0], got {self.vault_download_timeout_s!r}"
            )
        if self.vault_chunk_size_bytes <= 0 or self.vault_chunk_size_bytes > MAX_VAULT_CHUNK_BYTES:
            raise ChoiceAViolationError(
                f"vault_chunk_size_bytes must satisfy 1 <= bytes <= {MAX_VAULT_CHUNK_BYTES} (16 MiB), "
                f"got {self.vault_chunk_size_bytes!r}"
            )
        if self.vault_dir is not None:
            resolved_vault = assert_outside_git_repo(self.vault_dir)
            object.__setattr__(self, "vault_dir", resolved_vault)
        if self.preflight_smoke:
            allowed_pf = ("bootstrap", "q0", "q1", "q2")
            for st in self.stages:
                if st not in allowed_pf:
                    raise ChoiceAViolationError(
                        f"--preflight-smoke permits only diagnostic call-chain stages {allowed_pf}, got {st!r}"
                    )
            if self.max_cu_budget > 3.0:
                raise ChoiceAViolationError(
                    f"--preflight-smoke requires max_cu_budget <= 3.0 CU, got {self.max_cu_budget!r}"
                )
            if self.session_name and ("preflight" not in self.session_name.lower() and "smoke" not in self.session_name.lower()):
                raise ChoiceAViolationError(
                    f"--preflight-smoke requires isolated session_name containing 'preflight' or 'smoke', got {self.session_name!r}"
                )
        for st_key, s_args in self.stage_extra_args.items():
            if st_key not in WAVEB_COMPUTE_STAGES:
                raise ChoiceAViolationError(f"stage_extra_args key {st_key!r} not in {WAVEB_COMPUTE_STAGES}")
            validated = validate_extra_args(
                s_args,
                stage=st_key,
                allow_preflight_step_override=bool(self.preflight_smoke),
            )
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
        default_prefix = "emff-l4-preflight" if config.preflight_smoke else "emff-waveb-l4"
        self.session_name = config.session_name or f"{default_prefix}-{_utc_now_compact().lower()}"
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
                pkg_vault = bool(self.config.vault_dir is not None and st in ("q4", "q5"))
                text = render_stage_script(
                    st,
                    self.config.remote_out_root,
                    extra_args=extra_args,
                    repo_dir=self.config.remote_repo_dir,
                    hf_cache_dir=self.config.hf_cache_dir,
                    expected_commit_sha=self.config.commit_sha,
                    stage_timeout_s=effective_stage_timeout_s,
                    detached=bool(self.config.detached_stage_exec),
                    package_champion_vault=pkg_vault,
                    allow_preflight_step_override=bool(self.config.preflight_smoke),
                )
                fname = f"stage_{st}.py"
            compile(text, fname, "exec")
            script_path = self.scripts_dir / fname
            digest = write_text_lf_atomic(script_path, text)
            meta_entry: dict[str, Any] = {
                "path": script_path.relative_to(self.config.local_out_dir).as_posix(),
                "sha256": digest,
                "bytes": len(text.encode("utf-8")),
                "remote_tar_path": f"{self.config.remote_out_root}/{st}/{st}_receipts.tar.gz",
                "remote_status_path": f"{self.config.remote_out_root}/{st}/{st}_status.json",
                "extra_args": list(extra_args),
            }
            if self.config.vault_dir is not None and st in ("q4", "q5"):
                meta_entry["remote_vault_tar_path"] = (
                    f"{self.config.remote_out_root}/{st}/{CHAMPION_LORA_VAULT_TAR_NAME}"
                )
            rendered[st] = meta_entry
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
            "halt_on_serial_fallback": bool(self.config.halt_on_serial_fallback),
            "allow_cross_vm_compute_abi_resume": bool(self.config.allow_cross_vm_compute_abi_resume),
            "oob_status_polling": bool(self.config.oob_status_polling),
            "detached_stage_exec": bool(self.config.detached_stage_exec),
            "release_settle_timeout_s": float(self.config.release_settle_timeout_s),
            "release_settle_interval_s": float(self.config.release_settle_interval_s),
            "vault_enabled": self.config.vault_dir is not None,
            "vault_outside_git_repo_verified": self.config.vault_dir is not None,
            "vault_download_timeout_s": float(self.config.vault_download_timeout_s),
            "vault_chunk_size_bytes": int(self.config.vault_chunk_size_bytes),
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

    def _download_vault_tar(self, stage: str, remote_vault_tar: str) -> Path | None:
        """Download `champion_lora_vault.tar.gz` into external vault within bounded <=45s timeout."""
        if self.config.vault_dir is None:
            return None
        dl_dir = self.config.vault_dir / ".downloads"
        dl_dir.mkdir(parents=True, exist_ok=True)
        local_tar = dl_dir / f"{self.session_name}_{stage}_{CHAMPION_LORA_VAULT_TAR_NAME}"
        if local_tar.is_file():
            local_tar.unlink()
        timeout_budget = min(float(self.config.cli_timeout_s), float(self.config.vault_download_timeout_s), 45.0)
        t_dl_start = float(self._clock())
        try:
            proc = self._exec_colab(
                ["download", "-s", self.session_name, remote_vault_tar, str(local_tar)],
                timeout_s=timeout_budget,
            )
            elapsed_s = round(max(0.0, float(self._clock()) - t_dl_start), 3)
            if proc.returncode == 0 and local_tar.is_file() and local_tar.stat().st_size > 0:
                self._record_event(
                    "VAULT_TAR_DOWNLOADED",
                    stage=stage,
                    elapsed_seconds=elapsed_s,
                    byte_size=int(local_tar.stat().st_size),
                )
                return local_tar
            self._record_event(
                "VAULT_TAR_DOWNLOAD_FAILED",
                stage=stage,
                rc=int(proc.returncode),
                elapsed_seconds=elapsed_s,
                stderr_tail=(proc.stderr or "")[-240:],
            )
            return None
        except Exception as exc:
            elapsed_s = round(max(0.0, float(self._clock()) - t_dl_start), 3)
            self._record_event(
                "VAULT_TAR_DOWNLOAD_EXCEPTION",
                stage=stage,
                elapsed_seconds=elapsed_s,
                error=f"{type(exc).__name__}: {exc}"[:300],
            )
            return None

    def fetch_oob_stage_status(
        self,
        stage: str,
        *,
        expected_run_nonce: str | None = None,
        timeout_s: float | None = None,
    ) -> dict[str, Any] | None:
        """Fetch and validate `<stage>_status.json` via OOB HTTP `colab download` (no kernel FIFO)."""
        self.downloads_dir.mkdir(parents=True, exist_ok=True)
        remote_status = f"{self.config.remote_out_root}/{stage}/{stage}_status.json"
        local_status = self.downloads_dir / f"{stage}_status.json"
        eff_timeout = min(
            float(self.config.cli_timeout_s),
            float(self.config.usage_poll_timeout_s if timeout_s is None else timeout_s),
        )
        try:
            proc = self._exec_colab(
                ["download", "-s", self.session_name, remote_status, str(local_status)],
                timeout_s=eff_timeout,
            )
            if proc.returncode != 0 or not local_status.is_file() or local_status.stat().st_size == 0:
                return None
            return parse_status_file(
                local_status,
                expected_stage=stage,
                expected_run_nonce=expected_run_nonce,
            )
        except Exception:
            return None

    def check_oob_stage_recovery(
        self,
        stage: str,
        *,
        expected_run_nonce: str | None = None,
        timeout_s: float | None = None,
    ) -> dict[str, Any]:
        """Single non-blocking OOB recovery decision using `<stage>_status.json` (zero FIFO deadlock)."""
        st_obj = self.fetch_oob_stage_status(
            stage,
            expected_run_nonce=expected_run_nonce,
            timeout_s=timeout_s,
        )
        if st_obj is None:
            return {"action": "UNAVAILABLE", "stage_status": None}
        rc_val = st_obj.get("rc")
        tar_ready = bool(st_obj.get("tar_ready"))
        pid_alive = bool(st_obj.get("pid_alive"))
        if rc_val is not None:
            if int(rc_val) == 0 and tar_ready:
                return {"action": "COMPLETE_OK", "stage_status": st_obj}
            if int(rc_val) == 0 and not tar_ready and pid_alive:
                return {"action": "INFLIGHT", "stage_status": st_obj}
            return {"action": "COMPLETE_FAILED", "stage_status": st_obj}
        if pid_alive:
            return {"action": "INFLIGHT", "stage_status": st_obj}
        return {"action": "DEAD_NO_RC", "stage_status": st_obj}

    def _poll_stage_oob(
        self,
        stage: str,
        *,
        expected_run_nonce: str | None = None,
    ) -> dict[str, Any]:
        """Poll `<stage>_status.json` via OOB HTTP bounded by CU deadline without touching kernel FIFO."""
        unavailable_streak = 0
        for poll_idx in range(1, int(self.config.max_oob_polls) + 1):
            bstate = self._check_in_stage_budget(stage, poll_usage=False)
            rec = self.check_oob_stage_recovery(stage, expected_run_nonce=expected_run_nonce)
            action = str(rec["action"])
            st_obj = rec.get("stage_status")
            self.recovery_log.append(
                {
                    "stage": stage,
                    "mode": "oob_http_status",
                    "poll": poll_idx,
                    "action": action,
                    "rc": st_obj.get("rc") if isinstance(st_obj, Mapping) else None,
                    "pid_alive": st_obj.get("pid_alive") if isinstance(st_obj, Mapping) else None,
                    "tar_ready": st_obj.get("tar_ready") if isinstance(st_obj, Mapping) else None,
                }
            )
            self._record_event(
                "OOB_STATUS_POLL",
                stage=stage,
                poll=poll_idx,
                action=action,
                rc=st_obj.get("rc") if isinstance(st_obj, Mapping) else None,
                pid_alive=st_obj.get("pid_alive") if isinstance(st_obj, Mapping) else None,
                tar_ready=st_obj.get("tar_ready") if isinstance(st_obj, Mapping) else None,
            )
            if action in ("COMPLETE_OK", "COMPLETE_FAILED", "DEAD_NO_RC"):
                return rec
            if action == "UNAVAILABLE":
                unavailable_streak += 1
                if unavailable_streak >= 3:
                    return rec
            else:
                unavailable_streak = 0
            sleep_s = float(self.config.oob_poll_interval_s)
            if self.config.hard_cu_enforcement and "remaining_seconds" in bstate:
                sleep_s = min(sleep_s, max(0.0, float(bstate["remaining_seconds"])))
            if sleep_s > 0.0:
                self._sleep(sleep_s)
            self._check_in_stage_budget(stage, poll_usage=False)
        raise KernelProbeRecoveryError(
            f"OOB status polling for stage {stage!r} did not finish within {self.config.max_oob_polls} polls"
        )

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

    def _recover_via_oob_or_probe(
        self,
        stage: str,
        remote_tar: str,
        *,
        attempt: int,
        is_terminal: bool,
        expected_run_nonce: str | None = None,
    ) -> Path | None:
        """Recover after transport drop using OOB HTTP status first (when enabled), else `_kernel_probe`."""
        if self.config.oob_status_polling or self.config.detached_stage_exec:
            oob = self._poll_stage_oob(stage, expected_run_nonce=expected_run_nonce)
            action = str(oob["action"])
            st_obj = oob.get("stage_status")
            if action == "COMPLETE_OK":
                self._record_event("STAGE_RECOVERED_OOB_COMPLETE", stage=stage, attempt=attempt)
                return self._download_receipt_tar(stage, remote_tar, is_terminal=is_terminal)
            if action == "COMPLETE_FAILED":
                rc_val = st_obj.get("rc") if isinstance(st_obj, Mapping) else None
                tar_ready = bool(st_obj.get("tar_ready")) if isinstance(st_obj, Mapping) else False
                if tar_ready:
                    # Download receipt tarball so verify_stage_receipt -> classify_stage_abort surfaces OOM!
                    return self._download_receipt_tar(stage, remote_tar, is_terminal=is_terminal)
                err_msg = st_obj.get("error") if isinstance(st_obj, Mapping) else None
                raise StageExecutionError(
                    f"Remote stage {stage!r} exited rc={rc_val} after OOB recovery: {err_msg}"
                )
            if action == "DEAD_NO_RC":
                return None

        probe = self._kernel_probe(stage=stage)
        if probe.get("pid_alive") and not probe.get("rc_exists"):
            probe = self._wait_for_inflight_stage(stage)
        if probe.get("rc_exists"):
            rc_val = probe.get("rc_value")
            if rc_val == 0 and probe.get("tar_exists"):
                self._record_event("STAGE_RECOVERED_ALREADY_COMPLETE", stage=stage, attempt=attempt)
                return self._download_receipt_tar(stage, remote_tar, is_terminal=is_terminal)
            if probe.get("tar_exists"):
                return self._download_receipt_tar(stage, remote_tar, is_terminal=is_terminal)
            raise StageExecutionError(
                f"Remote stage {stage!r} exited rc={rc_val} after reconnect recovery"
            )
        return None

    def _salvage_failed_stage_receipts(self, stage: str, remote_tar: str) -> dict[str, Any] | None:
        """Best-effort bounded download & extraction of `<stage>_receipts.tar.gz` on non-zero exec rc.

        Under `google-colab-cli >= 0.8.1`, remote stage exceptions return `rc=1` even after the
        remote stage runner has already packaged `<stage>_receipts.tar.gz` (including nested
        sub-stage receipts such as `q3/a_s1/a_s1_v2_receipt.json`, `q3/q3_receipt.json`,
        `<stage>_vram_child.json`, `<stage>_telemetry.json`, and `<stage>.log`). Salvaging the
        tarball BEFORE `finally: colab stop` preserves full diagnostic evidence without delaying
        GPU release or masking the stage failure.
        """
        try:
            tar_path = self._download_receipt_tar(stage, remote_tar, is_terminal=True)
            extracted = safe_extract_receipt_tar(tar_path, self.receipts_dir)
            abort_info = classify_stage_abort(self.receipts_dir / stage, stage=stage)
            self._record_event(
                "STAGE_FAILURE_RECEIPTS_SALVAGED",
                stage=stage,
                tar_sha256=sha256_file(tar_path),
                tar_bytes=int(tar_path.stat().st_size),
                extracted_file_count=len(extracted),
                abort_class=abort_info.get("abort_class"),
                aborted=bool(abort_info.get("aborted")),
            )
            return abort_info if abort_info.get("aborted") else None
        except Exception as exc:
            self._record_event(
                "STAGE_FAILURE_RECEIPT_SALVAGE_FAILED",
                stage=stage,
                error=f"{type(exc).__name__}: {exc}"[:300],
            )
            return None

    def _run_stage_with_recovery(
        self, stage: str, script_path: Path, remote_tar: str, *, is_terminal: bool = False
    ) -> Path:
        """Execute one stage with disconnect detection, OOB/`_kernel_probe`, and no double-launch."""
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
                recovered = self._recover_via_oob_or_probe(
                    stage, remote_tar, attempt=attempt, is_terminal=is_terminal
                )
                if recovered is not None:
                    return recovered
                if attempt > self.config.max_stage_retries:
                    raise KernelProbeRecoveryError(
                        f"Stage {stage!r} failed with disconnects after {attempt} attempts"
                    ) from exc
                continue

            if proc.returncode == 0:
                if self.config.detached_stage_exec and stage != "bootstrap":
                    run_nonce: str | None = None
                    try:
                        launch_info = parse_detached_launch_output(proc.stdout or "")
                        if isinstance(launch_info.get("run_nonce"), str):
                            run_nonce = str(launch_info["run_nonce"])
                    except ValueError:
                        run_nonce = None
                    recovered = self._recover_via_oob_or_probe(
                        stage,
                        remote_tar,
                        attempt=attempt,
                        is_terminal=is_terminal,
                        expected_run_nonce=run_nonce,
                    )
                    if recovered is not None:
                        return recovered
                    if attempt > self.config.max_stage_retries:
                        raise KernelProbeRecoveryError(
                            f"Detached stage {stage!r} did not produce receipts after {attempt} attempts"
                        )
                    continue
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
                recovered = self._recover_via_oob_or_probe(
                    stage, remote_tar, attempt=attempt, is_terminal=is_terminal
                )
                if recovered is not None:
                    return recovered
                if attempt > self.config.max_stage_retries:
                    raise KernelProbeRecoveryError(
                        f"Stage {stage!r} hit repeated WebSocket/transport failures ({attempt} attempts)"
                    )
                continue

            abort_info = self._salvage_failed_stage_receipts(stage, remote_tar)
            if abort_info is not None and abort_info.get("abort_class") == "CUDA_OOM_ABORT":
                raise StageChildOOMError(
                    f"CUDA_OOM_ABORT in stage {stage!r} "
                    f"(exit_code={abort_info.get('exit_code')!r}, source={abort_info.get('error_source')!r}): "
                    f"{abort_info.get('error_message')}",
                    abort_classification=abort_info,
                )
            raise StageExecutionError(
                f"Stage {stage!r} failed with rc={proc.returncode}: {(proc.stderr or proc.stdout or '')[-400:]}",
                abort_classification=abort_info,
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

        # Phase-2 bounded release-settle window (<= 60s) when stop succeeded (rc==0)
        # but provider `/tun/m/ccu-info` lags propagating Active: 0 / 0.00/hr.
        settle_polls = 0
        settle_history: list[dict[str, Any]] = []
        settle_elapsed_s = 0.0
        settled_during_window = False
        settle_window_s = float(self.config.release_settle_timeout_s)
        settle_interval_s = float(self.config.release_settle_interval_s)
        if stop_ok and not bool(usage_check.get("fully_released")) and settle_window_s > 0.0:
            t_settle_start = float(self._clock())
            max_settle_iters = max(1, int(math.ceil(settle_window_s / max(0.01, settle_interval_s))))
            for idx in range(1, max_settle_iters + 1):
                elapsed_now = max(0.0, float(self._clock()) - t_settle_start)
                remaining_win = settle_window_s - elapsed_now
                if remaining_win <= 0.0:
                    break
                sleep_step = min(settle_interval_s, remaining_win)
                if sleep_step > 0.0:
                    self._sleep(sleep_step)
                settle_polls = idx
                usage_check = self._poll_usage(f"post_stop_settle_{idx}")
                settle_elapsed_s = max(0.0, float(self._clock()) - t_settle_start)
                settle_history.append(
                    {
                        "poll": idx,
                        "elapsed_settle_seconds": round(settle_elapsed_s, 3),
                        "active_assignments": usage_check.get("active_assignments"),
                        "burn_rate_cu_per_hr": usage_check.get("burn_rate_cu_per_hr"),
                        "fully_released": bool(usage_check.get("fully_released")),
                    }
                )
                if usage_check.get("fully_released"):
                    settled_during_window = True
                    break

        elapsed_s = max(0.0, float(self._clock()) - start_monotonic)
        est_cu_burn = (elapsed_s / 3600.0) * float(self.config.cu_per_hour)
        rem_cu_val = usage_check.get("remaining_cu")
        observed_delta_cu = (
            max(0.0, float(self._session_pre_balance) - float(rem_cu_val))
            if (
                self._session_pre_balance is not None
                and isinstance(rem_cu_val, (int, float))
                and not isinstance(rem_cu_val, bool)
                and math.isfinite(float(rem_cu_val))
            )
            else 0.0
        )
        billing_lag_cu = max(0.0, est_cu_burn - observed_delta_cu)
        billing_lag_ratio = ((observed_delta_cu - est_cu_burn) / est_cu_burn) if est_cu_burn > 1e-9 else 0.0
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
            "estimated_cu_burn": round(est_cu_burn, 4),
            "provider_observed_cu_delta": round(observed_delta_cu, 4),
            "billing_lag_cu": round(billing_lag_cu, 4),
            "billing_lag_ratio": round(billing_lag_ratio, 4),
            "wallclock_est_cu_primary_guard": True,
            "stop_invoked": stop_attempts > 0,
            "stop_attempts": stop_attempts,
            "stop_succeeded": stop_ok,
            "last_stop_rc": last_stop_rc,
            "last_stop_error": last_stop_err,
            "release_settle_timeout_s": settle_window_s,
            "release_settle_interval_s": settle_interval_s,
            "release_settle_polls": settle_polls,
            "release_settle_elapsed_seconds": round(settle_elapsed_s, 3),
            "release_settled_during_window": settled_during_window,
            "release_settle_history": settle_history,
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
        active_assign = latest_usage.get("active_assignments")
        external_concurrent = (
            isinstance(active_assign, int)
            and not isinstance(active_assign, bool)
            and active_assign > 1
            and observed_delta > (est_cu + 0.5)
        )
        # Wall-clock est_cu is the authoritative primary guard against -48.6% provider billing lag
        # AND shields against external concurrent session charges when active_assignments > 1.
        eff_cu = est_cu if external_concurrent else max(est_cu, observed_delta)
        billing_lag_cu = max(0.0, est_cu - observed_delta)
        eff_trigger_cu = self._effective_trigger_cu()
        remaining_cu = eff_trigger_cu - eff_cu
        remaining_seconds = (remaining_cu / float(self.config.cu_per_hour)) * 3600.0
        return {
            "elapsed_s": elapsed_s,
            "est_cu": est_cu,
            "observed_delta": observed_delta,
            "billing_lag_cu": billing_lag_cu,
            "external_concurrent": 1.0 if external_concurrent else 0.0,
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
                "preflight_smoke_only": bool(self.config.preflight_smoke),
                "scientific_ticket_issued": False,
                "run4_authorized": False,
                "verdict_scope": (
                    "DIAGNOSTIC_L4_CALLCHAIN_PREFLIGHT_ONLY"
                    if self.config.preflight_smoke
                    else "CHOICE_A_DRY_RUN"
                ),
                "choice_a_enforced": True,
                "q6_q7_excluded": True,
                "blind64_status": BLIND64_HOLD_STATUS,
                "gpu_variant": LOCKED_GPU_VARIANT,
                "session_name": self.session_name,
                "stage_order": list(self.config.stages),
                "execution_plan_sha256": plan_sha,
                "halt_on_serial_fallback": bool(self.config.halt_on_serial_fallback),
                "oob_status_polling": bool(self.config.oob_status_polling),
                "detached_stage_exec": bool(self.config.detached_stage_exec),
                "vault_enabled": self.config.vault_dir is not None,
                "vault_outside_git_repo_verified": self.config.vault_dir is not None,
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
        abort_classification: dict[str, Any] | None = None
        pre_balance: float | None = None
        backend_tuple_lock_sha: str | None = None
        compute_abi_lock_sha: str | None = None
        q1_execution_mode_locked: str | None = None
        q4_winning_codec: str | None = None
        champion_vault_manifest: dict[str, Any] | None = None
        vault_wheel_artifacts: list[dict[str, Any]] = []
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
                downloaded_vault_tar: Path | None = None
                remote_vault_tar = meta.get("remote_vault_tar_path")
                if self.config.vault_dir is not None and isinstance(remote_vault_tar, str) and st in ("q4", "q5"):
                    # Strictly bounded <=45s download BEFORE `colab stop` so Choice-A stop never wipes champion LoRA!
                    downloaded_vault_tar = self._download_vault_tar(st, remote_vault_tar)
                if is_terminal:
                    # Terminal boundary (Q5): release L4 IMMEDIATELY after bounded receipt + vault tar copy,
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
                    expected_compute_abi_sha256=compute_abi_lock_sha,
                    allow_cross_vm_compute_abi_resume=bool(self.config.allow_cross_vm_compute_abi_resume),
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
                    compute_abi_lock_sha = ver.get("compute_abi_sha256")
                    q1_execution_mode_locked = ver.get("execution_mode_locked")
                    if ver.get("q0_advancement_mode") == _Q0_DIAGNOSTIC_OPT_IN_MODE:
                        q0_ran_in_diagnostic_opt_in = True
                elif st == "q4":
                    q4_winning_codec = ver["winning_codec"]
                if downloaded_vault_tar is not None and self.config.vault_dir is not None:
                    vault_codec = str(ver.get("codec_name") or q4_winning_codec or "base352")
                    ingested = ingest_vault_tar_to_vault(
                        downloaded_vault_tar,
                        self.config.vault_dir,
                        stage=st,
                        codec_name=vault_codec,
                        commit_sha=self.config.commit_sha,
                        session_name=self.session_name,
                        chunk_size_bytes=int(self.config.vault_chunk_size_bytes),
                        manifest_out_path=self.config.local_out_dir / "champion_vault_manifest.json",
                    )
                    champion_vault_manifest = ingested["champion_manifest"]
                    if ingested.get("wheels"):
                        vault_wheel_artifacts = list(ingested["wheels"])
                    self._record_event(
                        "CHAMPION_VAULT_INGESTED",
                        stage=st,
                        vault_rel_id=champion_vault_manifest["vault_rel_id"],
                        file_sha256=champion_vault_manifest["file_sha256"],
                        byte_size=champion_vault_manifest["byte_size"],
                        chunk_count=len(champion_vault_manifest["chunk_sha256s"]),
                    )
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
                if (
                    st == "q1"
                    and self.config.halt_on_serial_fallback
                    and (
                        ver.get("execution_mode_locked") == "SERIAL_B1_UNCACHED"
                        or ver.get("verdict") == "PASS_FALLBACK_SERIAL"
                    )
                ):
                    self._record_event(
                        "Q1_SERIAL_FALLBACK_HALT",
                        stage="q1",
                        verdict=ver.get("verdict"),
                        execution_mode_locked=ver.get("execution_mode_locked"),
                    )
                    raise Q1SerialFallbackHaltError(
                        "Halting cleanly after Q1 PASS_FALLBACK_SERIAL (execution_mode_locked='SERIAL_B1_UNCACHED') "
                        "before burning Q2-Q4 CU (--halt-on-serial-fallback enabled)."
                    )
        except BaseException as exc:
            if isinstance(exc, StageExecutionError) and isinstance(exc.abort_classification, dict):
                abort_classification = exc.abort_classification
                stop_reason = f"ABORT:{abort_classification.get('abort_class', type(exc).__name__)}"
            else:
                stop_reason = f"ABORT:{type(exc).__name__}"
            fatal_error = f"{type(exc).__name__}: {exc}"
            self._record_event(
                "DRIVER_ABORT",
                error=fatal_error,
                abort_class=(abort_classification.get("abort_class") if abort_classification else None),
            )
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
                "preflight_smoke_only": bool(self.config.preflight_smoke),
                "scientific_ticket_issued": False if self.config.preflight_smoke else summary_q0_ticket_issued,
                "run4_authorized": False,
                "verdict_scope": (
                    "DIAGNOSTIC_L4_CALLCHAIN_PREFLIGHT_ONLY"
                    if self.config.preflight_smoke
                    else "CHOICE_A_WAVEB_Q0_Q5"
                ),
                "choice_a_enforced": True,
                "q6_q7_excluded": True,
                "blind64_status": BLIND64_HOLD_STATUS,
                "gpu_variant": LOCKED_GPU_VARIANT,
                "session_name": self.session_name,
                "commit_sha": self.config.commit_sha,
                "stage_order": list(self.config.stages),
                "execution_plan_sha256": plan_sha,
                "backend_tuple_lock_sha256": backend_tuple_lock_sha,
                "compute_abi_lock_sha256": compute_abi_lock_sha,
                "q1_execution_mode_locked": q1_execution_mode_locked,
                "q4_winning_codec": q4_winning_codec,
                "halt_on_serial_fallback": bool(self.config.halt_on_serial_fallback),
                "vault_enabled": self.config.vault_dir is not None,
                "champion_vault_manifest": champion_vault_manifest,
                "vault_wheel_artifacts": vault_wheel_artifacts,
                "abort_classification": abort_classification,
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


def _parse_stage_extra_args(
    items: Sequence[str],
    *,
    allow_preflight_step_override: bool = False,
) -> dict[str, tuple[str, ...]]:
    grouped: dict[str, list[str]] = {}
    for entry in items:
        if "=" not in entry:
            raise ChoiceAViolationError(f"--stage-arg must use STAGE=FLAG format, got {entry!r}")
        st_raw, val = entry.split("=", 1)
        st = st_raw.strip().lower()
        if st not in WAVEB_COMPUTE_STAGES:
            raise ChoiceAViolationError(f"--stage-arg stage {st_raw!r} not in {WAVEB_COMPUTE_STAGES}")
        grouped.setdefault(st, []).append(val.strip())
    return {
        k: validate_extra_args(v, stage=k, allow_preflight_step_override=allow_preflight_step_override)
        for k, v in grouped.items()
    }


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
    parser.add_argument(
        "--vault-dir",
        "--ckpt-vault-dir",
        dest="vault_dir",
        type=Path,
        default=None,
        help="Git-isolated external checkpoint vault root (MUST be outside any git repo)",
    )
    parser.add_argument(
        "--vault-download-timeout-s",
        type=float,
        default=DEFAULT_VAULT_DOWNLOAD_TIMEOUT_S,
        help="Bounded timeout (<= 45s) for champion LoRA vault download before colab stop",
    )
    parser.add_argument(
        "--vault-chunk-mib",
        type=int,
        default=DEFAULT_VAULT_CHUNK_BYTES // MIB_BYTES,
        help="Vault chunk size in MiB (1..16, default 8 MiB)",
    )
    parser.add_argument(
        "--halt-on-serial-fallback",
        "--stop-on-q1-serial-fallback",
        dest="halt_on_serial_fallback",
        action="store_true",
        default=True,
        help="Abort cleanly right after Q1 PASS_FALLBACK_SERIAL before burning Q2-Q4 CU (default)",
    )
    parser.add_argument(
        "--no-halt-on-serial-fallback",
        dest="halt_on_serial_fallback",
        action="store_false",
        help="Allow proceeding past Q1 PASS_FALLBACK_SERIAL (Route c base352 emergency only)",
    )
    parser.add_argument(
        "--allow-cross-vm-compute-abi-resume",
        action="store_true",
        default=False,
        help="Allow Q3/Q4 cross-VM resume on matching compute_abi_sha256 (Q5 still enforces exact backend_tuple_sha256)",
    )
    parser.add_argument(
        "--oob-status-polling",
        action="store_true",
        default=False,
        help="Poll <stage>_status.json via OOB HTTP colab download on WebSocket drops (no FIFO deadlock)",
    )
    parser.add_argument(
        "--detached-exec",
        action="store_true",
        default=False,
        help="Launch stages detached so Jupyter kernel stays IDLE and poll <stage>_status.json OOB",
    )
    parser.add_argument(
        "--release-settle-timeout-s",
        type=float,
        default=DEFAULT_RELEASE_SETTLE_TIMEOUT_S,
        help="Bounded post-stop release-settle window in seconds (<= 60s, default 60.0)",
    )
    parser.add_argument(
        "--release-settle-interval-s",
        type=float,
        default=DEFAULT_RELEASE_SETTLE_INTERVAL_S,
        help="Seconds between post-stop release-settle usage polls (default 10.0)",
    )
    parser.add_argument("--allow-q0-sign-probe-only", action="store_true")
    parser.add_argument(
        "--preflight-smoke",
        action="store_true",
        default=False,
        help=(
            "Diagnostic-only L4 call-chain preflight (bootstrap,q0,q1,q2 with --q2-steps=2, "
            "max_cu_budget<=3.0, isolated session, zero scientific tickets issued, does not authorize Run #4)"
        ),
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_arg_parser()
    args = parser.parse_args(argv)
    is_live = bool(args.live)
    is_preflight = bool(args.preflight_smoke)
    commit_sha = args.commit_sha
    if not commit_sha:
        if is_live:
            raise ChoiceAViolationError("--commit-sha (exact 40-hex SHA) is mandatory in --live mode")
        commit_sha = _resolve_local_head_sha()
        if not commit_sha:
            raise ChoiceAViolationError("Unable to resolve local HEAD SHA; pass --commit-sha explicitly")

    raw_stages = tuple(s.strip() for s in str(args.stages).split(",") if s.strip())
    stages = ("bootstrap", "q0", "q1", "q2") if (is_preflight and raw_stages == CHOICE_A_STAGE_ORDER) else raw_stages
    stage_extra = _parse_stage_extra_args(args.stage_arg, allow_preflight_step_override=is_preflight)
    if is_preflight and "q2" in stages and not any(a.startswith("--q2-steps") for a in stage_extra.get("q2", ())):
        stage_extra["q2"] = (*stage_extra.get("q2", ()), "--q2-steps=2")
    eff_max_cu = min(float(args.max_cu_budget), 2.0) if (is_preflight and float(args.max_cu_budget) == DEFAULT_MAX_SESSION_CU) else float(args.max_cu_budget)
    eff_cu_reserve = min(float(args.cu_safety_reserve), max(0.1, eff_max_cu * 0.25)) if is_preflight else float(args.cu_safety_reserve)
    eff_allow_q0_diag = bool(args.allow_q0_sign_probe_only or is_preflight)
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
        exec_timeout_s=min(float(args.exec_timeout), 600.0) if is_preflight else float(args.exec_timeout),
        max_cu_budget=eff_max_cu,
        cu_safety_reserve=eff_cu_reserve,
        in_stage_cu_poll_interval_s=float(args.in_stage_cu_poll_interval),
        vault_dir=Path(args.vault_dir) if args.vault_dir is not None else None,
        vault_download_timeout_s=float(args.vault_download_timeout_s),
        vault_chunk_size_bytes=int(args.vault_chunk_mib) * MIB_BYTES,
        halt_on_serial_fallback=bool(args.halt_on_serial_fallback),
        allow_cross_vm_compute_abi_resume=bool(args.allow_cross_vm_compute_abi_resume),
        oob_status_polling=bool(args.oob_status_polling),
        detached_stage_exec=bool(args.detached_exec),
        release_settle_timeout_s=float(args.release_settle_timeout_s),
        release_settle_interval_s=float(args.release_settle_interval_s),
        allow_q0_sign_probe_only=eff_allow_q0_diag,
        preflight_smoke=is_preflight,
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
    "Q1SerialFallbackHaltError",
    "ReceiptVerificationError",
    "StageChildOOMError",
    "StageExecutionError",
    "classify_stage_abort",
    "compute_abi_sha256",
    "is_disconnect_error",
    "main",
    "parse_colab_usage_output",
    "parse_detached_launch_output",
    "parse_probe_output",
    "parse_status_file",
    "safe_extract_receipt_tar",
    "validate_choice_a_stages",
    "validate_gpu_choice",
    "validate_session_name",
    "verify_stage_receipt",
]

if __name__ == "__main__":
    raise SystemExit(main())
