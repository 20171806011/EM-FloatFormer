"""Reusable, Fail-Closed Colab Session Watchdog Library (`colab_session_watchdog.py`).

Pure-stdlib, dependency-injected watchdog designed to be plugged into the Wave-B L4 runner
(ZERO `subprocess`, ZERO network/Colab/GPU imports or side effects):
1. `_kernel_probe`: health-check wrapper normalizing `bool` / `dict` / `KernelProbeResult`,
   catching timeouts and disconnect exceptions, rejecting non-finite telemetry, and tracking
   consecutive failure counts.
2. `conn_lost` auto-restart: exponential backoff restart loop up to `max_restarts`, resetting
   failure counters on recovery and auto-stopping if restart budget is exhausted.
3. Idle-GPU auto-stop guard: tracks explicit progress activity (`record_activity`) and/or
   observed GPU utilization above threshold; triggers stop + release receipt when idle time
   exceeds `idle_timeout_s` or session CU burn exceeds `max_session_cu`.
4. `gpu_release_receipt.json` verifier (`verify_gpu_release_receipt` /
   `assert_gpu_release_receipt`): strict fail-closed verification of finite JSON, optional
   canonical SHA-256 digest, word-boundary exact `"Active assignments: 0"` AND exact
   `"0.00/hr"` in `usage_raw_text`, cross-checking parsed fields against raw text so spoofed
   substrings (`"Active assignments: 10"`, `"10.00/hr"`) and contradictory flags fail cleanly.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
import hashlib
import json
import math
from pathlib import Path
import re
import threading
import time
from typing import Any, Callable, Mapping

from .l4_vram_and_cu_model import assert_finite_json, dumps_finite_json, write_finite_json_lf

WATCHDOG_SCHEMA_VERSION: str = "EMFF-COLAB-WATCHDOG-V1"
RELEASE_RECEIPT_FILENAME: str = "gpu_release_receipt.json"

_CONN_LOST_MARKERS: tuple[str, ...] = (
    "conn_lost",
    "connection lost",
    "connection reset",
    "connection aborted",
    "connection closed",
    "disconnected",
    "transport closed",
    "websocket closed",
    "ws closed",
    "broken pipe",
    "kernel dead",
    "no kernel",
    "not connected",
)

_ACTIVE_ASSIGN_RE = re.compile(r"(?i)\bActive assignments:\s*(\d+)\b")
_EXACT_ZERO_ACTIVE_RE = re.compile(r"\bActive assignments:\s*0(?:\s|$|[,.;])")
_BURN_RATE_RE = re.compile(r"(?<![0-9.])(\d+(?:\.\d+)?)\s*/\s*hr\b")
_EXACT_ZERO_RATE_RE = re.compile(r"(?:^|[\s:,])0\.00/hr(?:$|[\s,.;])")
_REMAINING_CU_RE = re.compile(
    r"(?i)(?:Current balance|Remaining(?: compute units)?|Balance)\s*:\s*([0-9][0-9,]*(?:\.[0-9]+)?)"
)


def _reject_json_constant(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant forbidden: {token!r}")


def _sha256_canonical(payload: Mapping[str, Any]) -> str:
    body = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    return hashlib.sha256(body).hexdigest()


# ---------------------------------------------------------------------------
# Configuration, Probe & Usage Models
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class WatchdogConfig:
    """Validated runtime configuration for `ColabSessionWatchdog`."""

    session_name: str
    probe_interval_s: float = 30.0
    probe_timeout_s: float = 20.0
    max_consecutive_probe_failures: int = 3
    max_restarts: int = 3
    restart_backoff_base_s: float = 5.0
    restart_backoff_cap_s: float = 60.0
    idle_timeout_s: float = 300.0
    idle_gpu_util_pct_threshold: float = 2.0
    treat_gpu_util_as_activity: bool = True
    cu_per_hour: float = 2.73
    max_session_cu: float = 25.0
    remaining_cu_balance: float = 2428.76
    min_remaining_cu_floor: float = 50.0
    strict_verify_release: bool = True
    stop_retries_on_release: int = 2
    stop_retry_sleep_s: float = 2.0

    def __post_init__(self) -> None:
        if not self.session_name or not str(self.session_name).strip():
            raise ValueError("session_name must be non-empty")
        for field_name in (
            "probe_interval_s",
            "probe_timeout_s",
            "restart_backoff_base_s",
            "restart_backoff_cap_s",
            "idle_timeout_s",
            "idle_gpu_util_pct_threshold",
            "cu_per_hour",
            "max_session_cu",
            "remaining_cu_balance",
            "min_remaining_cu_floor",
            "stop_retry_sleep_s",
        ):
            val = float(getattr(self, field_name))
            if not math.isfinite(val) or val < 0.0:
                raise ValueError(f"{field_name} must be finite and non-negative, got {val!r}")
        if self.probe_timeout_s <= 0.0:
            raise ValueError("probe_timeout_s must be > 0")
        if self.idle_timeout_s <= 0.0:
            raise ValueError("idle_timeout_s must be > 0")
        if self.cu_per_hour <= 0.0 or self.max_session_cu <= 0.0:
            raise ValueError("cu_per_hour and max_session_cu must be > 0")
        if self.max_consecutive_probe_failures < 1:
            raise ValueError("max_consecutive_probe_failures must be >= 1")
        if self.max_restarts < 0:
            raise ValueError("max_restarts must be >= 0")
        if self.stop_retries_on_release < 1:
            raise ValueError("stop_retries_on_release must be >= 1")


@dataclass(frozen=True)
class KernelProbeResult:
    """Normalized result from one `_kernel_probe` health check."""

    healthy: bool
    status: str
    latency_s: float
    gpu_util_pct: float | None = None
    gpu_mem_used_gib: float | None = None
    detail: str = ""

    @property
    def is_conn_lost(self) -> bool:
        if self.status.upper() == "CONN_LOST":
            return True
        low = f"{self.status} {self.detail}".lower()
        return any(marker in low for marker in _CONN_LOST_MARKERS)

    def to_dict(self) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "healthy": bool(self.healthy),
            "status": str(self.status),
            "latency_s": round(float(self.latency_s), 6),
            "gpu_util_pct": None if self.gpu_util_pct is None else round(float(self.gpu_util_pct), 3),
            "gpu_mem_used_gib": None if self.gpu_mem_used_gib is None else round(float(self.gpu_mem_used_gib), 4),
            "detail": str(self.detail),
            "is_conn_lost": bool(self.is_conn_lost),
        }
        assert_finite_json(payload)
        return payload


@dataclass(frozen=True)
class UsageSnapshot:
    """Fail-closed parsed snapshot of Colab CLI `usage` text."""

    raw_text: str
    active_assignments: int | None
    burn_rate_cu_per_hr: float | None
    remaining_cu: float | None
    has_zero_active_line: bool
    has_zero_rate_line: bool
    parse_errors: tuple[str, ...] = ()

    @property
    def is_fully_released(self) -> bool:
        return (
            len(self.parse_errors) == 0
            and self.has_zero_active_line
            and self.has_zero_rate_line
            and self.active_assignments == 0
            and self.burn_rate_cu_per_hr is not None
            and math.isclose(self.burn_rate_cu_per_hr, 0.0, abs_tol=1e-12)
        )


def parse_colab_usage_text(raw_text: str) -> UsageSnapshot:
    """Parse Colab `usage` stdout strictly (word-boundary zero checks, fail-closed)."""
    if not isinstance(raw_text, str) or not raw_text.strip():
        return UsageSnapshot(
            raw_text="" if raw_text is None else str(raw_text),
            active_assignments=None,
            burn_rate_cu_per_hr=None,
            remaining_cu=None,
            has_zero_active_line=False,
            has_zero_rate_line=False,
            parse_errors=("usage_raw_text is empty",),
        )

    errors: list[str] = []
    assign_matches = _ACTIVE_ASSIGN_RE.findall(raw_text)
    if len(assign_matches) != 1:
        active_assignments: int | None = None
        errors.append(f"Expected exactly 1 'Active assignments: N' line, found {len(assign_matches)}")
    else:
        active_assignments = int(assign_matches[0])
        if active_assignments < 0:
            errors.append(f"Negative active_assignments: {active_assignments}")

    rate_matches = _BURN_RATE_RE.findall(raw_text)
    if len(rate_matches) != 1:
        burn_rate: float | None = None
        errors.append(f"Expected exactly 1 '<rate>/hr' token, found {len(rate_matches)}")
    else:
        parsed_rate = float(rate_matches[0])
        if not math.isfinite(parsed_rate) or parsed_rate < 0.0:
            burn_rate = None
            errors.append(f"Invalid burn rate: {rate_matches[0]!r}")
        else:
            burn_rate = parsed_rate

    rem_match = _REMAINING_CU_RE.search(raw_text)
    remaining_cu: float | None = None
    if rem_match is not None:
        val = float(rem_match.group(1).replace(",", ""))
        if not math.isfinite(val) or val < 0.0:
            errors.append(f"Invalid remaining CU balance: {rem_match.group(1)!r}")
        else:
            remaining_cu = val

    has_zero_active = bool(_EXACT_ZERO_ACTIVE_RE.search(raw_text)) and (active_assignments == 0)
    has_zero_rate = bool(_EXACT_ZERO_RATE_RE.search(raw_text)) and (
        burn_rate is not None and math.isclose(burn_rate, 0.0, abs_tol=1e-12)
    )
    return UsageSnapshot(
        raw_text=raw_text,
        active_assignments=active_assignments,
        burn_rate_cu_per_hr=burn_rate,
        remaining_cu=remaining_cu,
        has_zero_active_line=has_zero_active,
        has_zero_rate_line=has_zero_rate,
        parse_errors=tuple(errors),
    )


# ---------------------------------------------------------------------------
# Release Receipt Verification (Strict Fail-Closed)
# ---------------------------------------------------------------------------

def verify_gpu_release_receipt(
    receipt_or_path: Mapping[str, Any] | Path | str,
    *,
    require_schema_version: bool = False,
    require_sha256: bool = False,
    expected_session_name: str | None = None,
) -> dict[str, Any]:
    """Verify `gpu_release_receipt.json` asserting exact `Active assignments: 0` & `0.00/hr`."""
    errors: list[str] = []
    sha_valid: bool | None = None
    data: dict[str, Any]

    if isinstance(receipt_or_path, (Path, str)):
        p = Path(receipt_or_path)
        if not p.is_file():
            return {
                "passed": False,
                "errors": [f"Receipt file does not exist: {p.name}"],
                "active_assignments": None,
                "burn_rate_cu_per_hr": None,
                "remaining_cu": None,
                "receipt_sha256_valid": None,
            }
        try:
            raw_bytes = p.read_bytes()
            if b"\r\n" in raw_bytes:
                errors.append("Receipt file contains CRLF line endings (pure LF required)")
            if raw_bytes.startswith(b"\xef\xbb\xbf"):
                errors.append("Receipt file contains UTF-8 BOM")
            loaded = json.loads(raw_bytes.decode("utf-8"), parse_constant=_reject_json_constant)
        except Exception as exc:
            return {
                "passed": False,
                "errors": [f"Failed to parse receipt JSON: {type(exc).__name__}: {exc}"],
                "active_assignments": None,
                "burn_rate_cu_per_hr": None,
                "remaining_cu": None,
                "receipt_sha256_valid": None,
            }
        if not isinstance(loaded, dict):
            return {
                "passed": False,
                "errors": ["Receipt JSON root must be an object"],
                "active_assignments": None,
                "burn_rate_cu_per_hr": None,
                "remaining_cu": None,
                "receipt_sha256_valid": None,
            }
        data = loaded
    elif isinstance(receipt_or_path, Mapping):
        data = dict(receipt_or_path)
        try:
            assert_finite_json(data)
        except ValueError as exc:
            errors.append(str(exc))
    else:
        return {
            "passed": False,
            "errors": [f"Unsupported receipt input type: {type(receipt_or_path).__name__}"],
            "active_assignments": None,
            "burn_rate_cu_per_hr": None,
            "remaining_cu": None,
            "receipt_sha256_valid": None,
        }

    # Optional schema check
    sv = data.get("schema_version")
    if require_schema_version or sv is not None:
        if sv != WATCHDOG_SCHEMA_VERSION:
            errors.append(f"Invalid schema_version: {sv!r} != {WATCHDOG_SCHEMA_VERSION!r}")

    # Optional session match
    if expected_session_name is not None and data.get("session_name") != expected_session_name:
        errors.append(
            f"session_name mismatch: got {data.get('session_name')!r}, expected {expected_session_name!r}"
        )

    # Integrity SHA-256 verification
    recorded_sha = data.get("receipt_sha256")
    if recorded_sha is not None:
        body = {k: v for k, v in data.items() if k != "receipt_sha256"}
        try:
            computed_sha = _sha256_canonical(body)
        except ValueError as exc:
            sha_valid = False
            errors.append(f"Cannot canonicalize receipt for SHA-256: {exc}")
        else:
            sha_valid = (str(recorded_sha) == computed_sha)
            if not sha_valid:
                errors.append(f"receipt_sha256 mismatch: recorded={recorded_sha} computed={computed_sha}")
    elif require_sha256:
        sha_valid = False
        errors.append("Missing required receipt_sha256")

    # Parse authoritative raw usage output
    raw_usage = data.get("usage_raw_text")
    if raw_usage is None:
        raw_usage = data.get("raw_usage_output")
    if not isinstance(raw_usage, str) or not raw_usage.strip():
        errors.append("Missing or empty usage_raw_text asserting 'Active assignments: 0' and '0.00/hr'")
        return {
            "passed": False,
            "errors": errors,
            "active_assignments": None,
            "burn_rate_cu_per_hr": None,
            "remaining_cu": None,
            "receipt_sha256_valid": sha_valid,
        }

    snap = parse_colab_usage_text(raw_usage)
    errors.extend(snap.parse_errors)
    if not snap.has_zero_active_line:
        errors.append(f"Raw usage text does not certify exact 'Active assignments: 0' (parsed={snap.active_assignments!r})")
    if not snap.has_zero_rate_line:
        errors.append(f"Raw usage text does not certify exact '0.00/hr' (parsed={snap.burn_rate_cu_per_hr!r})")

    # Cross-check declared fields against raw usage text (catches forged receipts)
    if "parsed_active_assignments" in data and data["parsed_active_assignments"] != snap.active_assignments:
        errors.append(
            f"parsed_active_assignments={data['parsed_active_assignments']!r} contradicts raw={snap.active_assignments!r}"
        )
    if "parsed_burn_rate_cu_per_hr" in data:
        declared_rate = data["parsed_burn_rate_cu_per_hr"]
        if declared_rate is None or snap.burn_rate_cu_per_hr is None:
            if declared_rate != snap.burn_rate_cu_per_hr:
                errors.append(
                    f"parsed_burn_rate_cu_per_hr={declared_rate!r} contradicts raw={snap.burn_rate_cu_per_hr!r}"
                )
        elif not math.isclose(float(declared_rate), float(snap.burn_rate_cu_per_hr), abs_tol=1e-9):
            errors.append(
                f"parsed_burn_rate_cu_per_hr={declared_rate!r} contradicts raw={snap.burn_rate_cu_per_hr!r}"
            )
    if "active_assignments_zero_verified" in data and bool(data["active_assignments_zero_verified"]) != snap.has_zero_active_line:
        errors.append("active_assignments_zero_verified flag contradicts raw usage text")
    if "zero_burn_rate_verified" in data and bool(data["zero_burn_rate_verified"]) != snap.has_zero_rate_line:
        errors.append("zero_burn_rate_verified flag contradicts raw usage text")
    if "verified_released" in data and bool(data["verified_released"]) and not snap.is_fully_released:
        errors.append("verified_released=True contradicts raw usage text")

    return {
        "passed": len(errors) == 0,
        "errors": errors,
        "active_assignments": snap.active_assignments,
        "burn_rate_cu_per_hr": snap.burn_rate_cu_per_hr,
        "remaining_cu": snap.remaining_cu,
        "active_assignments_zero_verified": snap.has_zero_active_line,
        "zero_burn_rate_verified": snap.has_zero_rate_line,
        "receipt_sha256_valid": sha_valid,
    }


def assert_gpu_release_receipt(
    receipt_or_path: Mapping[str, Any] | Path | str,
    **kwargs: Any,
) -> dict[str, Any]:
    """Verify `gpu_release_receipt.json` and raise `RuntimeError` on any violation."""
    report = verify_gpu_release_receipt(receipt_or_path, **kwargs)
    if not report["passed"]:
        raise RuntimeError(f"GPU release receipt verification FAILED: {report['errors']}")
    return report


# ---------------------------------------------------------------------------
# Stateful Watchdog Engine (Dependency-Injected, Reusable by Wave-B Runner)
# ---------------------------------------------------------------------------

ProbeCallback = Callable[[float], Any]
RestartCallback = Callable[[str, int], bool]
StopCallback = Callable[[str, str], bool]
UsageCallback = Callable[[], str]


@dataclass
class _MutableWatchdogStats:
    total_probes: int = 0
    healthy_probes: int = 0
    failed_probes: int = 0
    conn_lost_events: int = 0
    consecutive_failures: int = 0
    restart_attempts: int = 0
    restart_successes: int = 0
    idle_stop_triggered: bool = False
    budget_stop_triggered: bool = False
    probe_stop_triggered: bool = False
    stop_calls: int = 0


class ColabSessionWatchdog:
    """Reusable session health watchdog with `_kernel_probe`, auto-restart & idle auto-stop.

    All side-effectful operations (`probe_fn`, `restart_fn`, `stop_fn`, `usage_fn`,
    `clock_fn`, `wall_clock_fn`, `sleep_fn`) are injected so tests run 100% offline with
    deterministic mocks while the Wave-B runner supplies real session callbacks.
    """

    def __init__(
        self,
        config: WatchdogConfig,
        *,
        probe_fn: ProbeCallback | None = None,
        restart_fn: RestartCallback | None = None,
        stop_fn: StopCallback | None = None,
        usage_fn: UsageCallback | None = None,
        clock_fn: Callable[[], float] = time.monotonic,
        wall_clock_fn: Callable[[], float] = time.time,
        sleep_fn: Callable[[float], None] = time.sleep,
        receipt_path: Path | str | None = None,
    ) -> None:
        self.config = config
        self._probe_fn = probe_fn
        self._restart_fn = restart_fn
        self._stop_fn = stop_fn
        self._usage_fn = usage_fn
        self._clock_fn = clock_fn
        self._wall_clock_fn = wall_clock_fn
        self._sleep_fn = sleep_fn
        self.receipt_path = Path(receipt_path) if receipt_path is not None else None

        now = float(self._clock_fn())
        self._start_ts: float = now
        self._last_activity_ts: float = now
        self._status: str = "RUNNING"
        self._stopped: bool = False
        self._released: bool = False
        self._stop_reason: str | None = None
        self._last_probe: KernelProbeResult | None = None
        self._last_receipt: dict[str, Any] | None = None
        self.stats = _MutableWatchdogStats()
        self.events: list[dict[str, Any]] = []

    @property
    def status(self) -> str:
        return self._status

    @property
    def stopped(self) -> bool:
        return self._stopped

    @property
    def released(self) -> bool:
        return self._released

    @property
    def stop_reason(self) -> str | None:
        return self._stop_reason

    @property
    def last_receipt(self) -> dict[str, Any] | None:
        return self._last_receipt

    def _emit_event(self, event_type: str, details: Mapping[str, Any] | None = None) -> dict[str, Any]:
        evt: dict[str, Any] = {
            "timestamp_unix": round(float(self._wall_clock_fn()), 3),
            "elapsed_s": round(max(0.0, float(self._clock_fn()) - self._start_ts), 3),
            "event_type": str(event_type),
            "session_name": self.config.session_name,
            "details": dict(details or {}),
        }
        assert_finite_json(evt)
        self.events.append(evt)
        return evt

    def elapsed_seconds(self) -> float:
        return max(0.0, float(self._clock_fn()) - self._start_ts)

    def estimated_cu_burn(self) -> float:
        return (self.elapsed_seconds() / 3600.0) * float(self.config.cu_per_hour)

    def idle_seconds(self) -> float:
        return max(0.0, float(self._clock_fn()) - self._last_activity_ts)

    def record_activity(self, label: str = "progress") -> None:
        self._last_activity_ts = float(self._clock_fn())
        self._emit_event("ACTIVITY", {"label": str(label)})

    def _normalize_probe_output(self, raw: Any, latency_s: float) -> KernelProbeResult:
        if not math.isfinite(latency_s) or latency_s < 0.0:
            return KernelProbeResult(
                healthy=False,
                status="ERROR",
                latency_s=0.0,
                detail=f"Non-finite probe latency: {latency_s!r}",
            )
        if isinstance(raw, KernelProbeResult):
            gpu_util = raw.gpu_util_pct
            gpu_mem = raw.gpu_mem_used_gib
            if (gpu_util is not None and not math.isfinite(float(gpu_util))) or (
                gpu_mem is not None and not math.isfinite(float(gpu_mem))
            ):
                return KernelProbeResult(
                    healthy=False,
                    status="ERROR",
                    latency_s=latency_s,
                    detail="Non-finite GPU telemetry returned by probe",
                )
            return raw
        if isinstance(raw, bool):
            return KernelProbeResult(
                healthy=raw,
                status="OK" if raw else "CONN_LOST",
                latency_s=latency_s,
                detail="" if raw else "probe returned False",
            )
        if isinstance(raw, Mapping):
            healthy = bool(raw.get("healthy", raw.get("ok", False)))
            status = str(raw.get("status", "OK" if healthy else "ERROR"))
            gpu_util_raw = raw.get("gpu_util_pct")
            gpu_mem_raw = raw.get("gpu_mem_used_gib")
            gpu_util = None if gpu_util_raw is None else float(gpu_util_raw)
            gpu_mem = None if gpu_mem_raw is None else float(gpu_mem_raw)
            detail = str(raw.get("detail", raw.get("error", "")))
            if (gpu_util is not None and not math.isfinite(gpu_util)) or (
                gpu_mem is not None and not math.isfinite(gpu_mem)
            ):
                return KernelProbeResult(
                    healthy=False,
                    status="ERROR",
                    latency_s=latency_s,
                    detail="Non-finite GPU telemetry in probe dict",
                )
            return KernelProbeResult(
                healthy=healthy,
                status=status,
                latency_s=latency_s,
                gpu_util_pct=gpu_util,
                gpu_mem_used_gib=gpu_mem,
                detail=detail,
            )
        return KernelProbeResult(
            healthy=False,
            status="ERROR",
            latency_s=latency_s,
            detail=f"Unsupported probe return type: {type(raw).__name__}",
        )

    def _kernel_probe(self, timeout_s: float | None = None) -> KernelProbeResult:
        """Execute a single fail-closed kernel health probe and update counters."""
        eff_timeout = float(self.config.probe_timeout_s if timeout_s is None else timeout_s)
        t0 = float(self._clock_fn())
        self.stats.total_probes += 1

        if self._probe_fn is None:
            res = KernelProbeResult(
                healthy=False,
                status="ERROR",
                latency_s=0.0,
                detail="No probe_fn configured",
            )
        else:
            try:
                raw = self._probe_fn(eff_timeout)
                latency = max(0.0, float(self._clock_fn()) - t0)
                res = self._normalize_probe_output(raw, latency)
            except TimeoutError as exc:
                latency = max(0.0, float(self._clock_fn()) - t0)
                res = KernelProbeResult(
                    healthy=False,
                    status="TIMEOUT",
                    latency_s=latency,
                    detail=f"TimeoutError: {exc}",
                )
            except (ConnectionError, BrokenPipeError) as exc:
                latency = max(0.0, float(self._clock_fn()) - t0)
                res = KernelProbeResult(
                    healthy=False,
                    status="CONN_LOST",
                    latency_s=latency,
                    detail=f"{type(exc).__name__}: {exc}",
                )
            except Exception as exc:
                latency = max(0.0, float(self._clock_fn()) - t0)
                msg = f"{type(exc).__name__}: {exc}"
                is_conn = any(marker in msg.lower() for marker in _CONN_LOST_MARKERS)
                res = KernelProbeResult(
                    healthy=False,
                    status="CONN_LOST" if is_conn else "ERROR",
                    latency_s=latency,
                    detail=msg,
                )

        if res.latency_s > eff_timeout and res.healthy:
            res = KernelProbeResult(
                healthy=False,
                status="TIMEOUT",
                latency_s=res.latency_s,
                gpu_util_pct=res.gpu_util_pct,
                gpu_mem_used_gib=res.gpu_mem_used_gib,
                detail=f"Probe latency {res.latency_s:.3f}s exceeded timeout {eff_timeout:.3f}s",
            )

        self._last_probe = res
        if res.healthy:
            self.stats.healthy_probes += 1
            self.stats.consecutive_failures = 0
            if self._status == "DEGRADED":
                self._status = "RUNNING"
        else:
            self.stats.failed_probes += 1
            self.stats.consecutive_failures += 1
            if res.is_conn_lost:
                self.stats.conn_lost_events += 1
            self._status = "DEGRADED"
            self._emit_event("PROBE_UNHEALTHY", res.to_dict())
        return res

    def _attempt_auto_restart(self, reason: str) -> bool:
        if self.stats.restart_attempts >= self.config.max_restarts:
            self._emit_event(
                "RESTART_BUDGET_EXHAUSTED",
                {"reason": reason, "attempts": self.stats.restart_attempts, "max_restarts": self.config.max_restarts},
            )
            return False

        attempt = self.stats.restart_attempts + 1
        self.stats.restart_attempts = attempt
        self._status = "RESTARTING"
        backoff_s = min(
            float(self.config.restart_backoff_cap_s),
            float(self.config.restart_backoff_base_s) * (2.0 ** float(attempt - 1)),
        )
        self._emit_event("CONN_LOST_RESTART_BEGIN", {"reason": reason, "attempt": attempt, "backoff_s": round(backoff_s, 3)})
        if backoff_s > 0.0:
            self._sleep_fn(backoff_s)

        if self._restart_fn is None:
            self._emit_event("CONN_LOST_RESTART_FAILED", {"attempt": attempt, "detail": "No restart_fn configured"})
            return False

        try:
            ok = bool(self._restart_fn(self.config.session_name, attempt))
        except Exception as exc:
            self._emit_event(
                "CONN_LOST_RESTART_FAILED",
                {"attempt": attempt, "detail": f"{type(exc).__name__}: {exc}"},
            )
            return False

        if ok:
            self.stats.restart_successes += 1
            self.stats.consecutive_failures = 0
            self._last_activity_ts = float(self._clock_fn())
            self._status = "RUNNING"
            self._emit_event("CONN_LOST_RESTART_SUCCEEDED", {"attempt": attempt})
            return True

        self._emit_event("CONN_LOST_RESTART_FAILED", {"attempt": attempt, "detail": "restart_fn returned False"})
        return False

    def poll_once(self) -> dict[str, Any]:
        """Run one deterministic watchdog tick (safe for live loops and mock unit tests)."""
        if self._stopped:
            return {"action": "ALREADY_STOPPED", "status": self._status, "stop_reason": self._stop_reason}

        # 1. Hard elapsed session CU ceiling guard
        cu_burn = self.estimated_cu_burn()
        if cu_burn >= self.config.max_session_cu:
            self.stats.budget_stop_triggered = True
            self._status = "BUDGET_STOPPED"
            receipt = self.stop_and_release(f"SESSION_CU_BUDGET_EXCEEDED:{cu_burn:.4f}>={self.config.max_session_cu:.4f}")
            return {"action": "STOP_BUDGET", "status": self._status, "cu_burn": round(cu_burn, 4), "receipt": receipt}

        # 2. Kernel health probe
        probe = self._kernel_probe()
        if not probe.healthy:
            should_restart = probe.is_conn_lost or (
                self.stats.consecutive_failures >= self.config.max_consecutive_probe_failures
            )
            if should_restart:
                restarted = self._attempt_auto_restart(probe.status)
                if restarted:
                    return {
                        "action": "RESTARTED",
                        "status": self._status,
                        "attempt": self.stats.restart_attempts,
                        "probe": probe.to_dict(),
                    }
                if self.stats.restart_attempts >= self.config.max_restarts:
                    self.stats.probe_stop_triggered = True
                    self._status = "PROBE_FAILED_STOPPED"
                    receipt = self.stop_and_release(f"PROBE_RESTART_EXHAUSTED:{probe.status}")
                    return {
                        "action": "STOP_PROBE_FAILED",
                        "status": self._status,
                        "probe": probe.to_dict(),
                        "receipt": receipt,
                    }
                return {
                    "action": "RESTART_FAILED",
                    "status": self._status,
                    "attempt": self.stats.restart_attempts,
                    "probe": probe.to_dict(),
                }
            return {
                "action": "DEGRADED",
                "status": self._status,
                "consecutive_failures": self.stats.consecutive_failures,
                "probe": probe.to_dict(),
            }

        # 3. Healthy probe -> idle-GPU auto-stop guard
        if (
            self.config.treat_gpu_util_as_activity
            and probe.gpu_util_pct is not None
            and probe.gpu_util_pct > self.config.idle_gpu_util_pct_threshold
        ):
            self._last_activity_ts = float(self._clock_fn())

        idle_s = self.idle_seconds()
        if idle_s >= self.config.idle_timeout_s:
            self.stats.idle_stop_triggered = True
            self._status = "IDLE_STOPPED"
            receipt = self.stop_and_release(f"IDLE_GPU_AUTO_STOP:{idle_s:.1f}s>={self.config.idle_timeout_s:.1f}s")
            return {"action": "STOP_IDLE", "status": self._status, "idle_s": round(idle_s, 3), "receipt": receipt}

        return {
            "action": "OK",
            "status": self._status,
            "idle_s": round(idle_s, 3),
            "cu_burn": round(cu_burn, 4),
            "probe": probe.to_dict(),
        }

    def stop_and_release(self, reason: str = "RUN_COMPLETE") -> dict[str, Any]:
        """Stop session, query usage, build & verify `gpu_release_receipt.json` (fail-closed)."""
        if self._released and self._last_receipt is not None:
            return self._last_receipt

        self._stopped = True
        self._stop_reason = str(reason)
        stop_ok = False
        usage_text = ""
        snap = parse_colab_usage_text("")

        for attempt in range(1, self.config.stop_retries_on_release + 1):
            self.stats.stop_calls += 1
            if self._stop_fn is not None:
                try:
                    stop_ok = bool(self._stop_fn(self.config.session_name, self._stop_reason))
                except Exception as exc:
                    stop_ok = False
                    self._emit_event(
                        "STOP_CALLBACK_ERROR",
                        {"attempt": attempt, "detail": f"{type(exc).__name__}: {exc}"},
                    )
            else:
                self._emit_event("STOP_CALLBACK_MISSING", {"attempt": attempt})

            if self._usage_fn is not None:
                try:
                    usage_text = str(self._usage_fn())
                except Exception as exc:
                    usage_text = ""
                    self._emit_event(
                        "USAGE_CALLBACK_ERROR",
                        {"attempt": attempt, "detail": f"{type(exc).__name__}: {exc}"},
                    )
            snap = parse_colab_usage_text(usage_text)
            if snap.is_fully_released:
                break
            if attempt < self.config.stop_retries_on_release and self.config.stop_retry_sleep_s > 0.0:
                self._sleep_fn(self.config.stop_retry_sleep_s)

        self._emit_event(
            "RELEASE_CHECK",
            {
                "reason": self._stop_reason,
                "stop_succeeded": stop_ok,
                "active_assignments": snap.active_assignments,
                "burn_rate_cu_per_hr": snap.burn_rate_cu_per_hr,
                "verified_released": snap.is_fully_released,
            },
        )

        receipt: dict[str, Any] = {
            "schema_version": WATCHDOG_SCHEMA_VERSION,
            "session_name": self.config.session_name,
            "reason": self._stop_reason,
            "released_at_unix": round(float(self._wall_clock_fn()), 3),
            "elapsed_seconds": round(self.elapsed_seconds(), 3),
            "estimated_cu_burn": round(self.estimated_cu_burn(), 4),
            "stop_invoked": self.stats.stop_calls > 0,
            "stop_attempts": int(self.stats.stop_calls),
            "stop_succeeded": bool(stop_ok),
            "usage_raw_text": usage_text,
            "parsed_active_assignments": snap.active_assignments,
            "parsed_burn_rate_cu_per_hr": snap.burn_rate_cu_per_hr,
            "parsed_remaining_cu": snap.remaining_cu,
            "active_assignments_zero_verified": bool(snap.has_zero_active_line),
            "zero_burn_rate_verified": bool(snap.has_zero_rate_line),
            "verified_released": bool(snap.is_fully_released),
            "stats": asdict(self.stats),
            "events": list(self.events),
        }
        assert_finite_json(receipt)
        receipt["receipt_sha256"] = _sha256_canonical(receipt)
        self._last_receipt = receipt

        if self.receipt_path is not None:
            write_finite_json_lf(self.receipt_path, receipt)

        ver = verify_gpu_release_receipt(
            receipt,
            require_schema_version=True,
            require_sha256=True,
            expected_session_name=self.config.session_name,
        )
        if ver["passed"]:
            self._released = True
            if self._status not in ("IDLE_STOPPED", "BUDGET_STOPPED", "PROBE_FAILED_STOPPED"):
                self._status = "RELEASED"
            return receipt

        self._status = "RELEASE_FAILED"
        if self.config.strict_verify_release:
            raise RuntimeError(
                f"GPU release verification failed for session {self.config.session_name!r}: {ver['errors']}"
            )
        return receipt

    def run_until_stopped(
        self,
        *,
        stop_event: threading.Event | None = None,
        max_polls: int | None = None,
        release_on_exit: bool = True,
    ) -> dict[str, Any]:
        """Execute polling loop for Wave-B runner with guaranteed `try/finally` release."""
        ticks: list[dict[str, Any]] = []
        try:
            while not self._stopped:
                if stop_event is not None and stop_event.is_set():
                    break
                if max_polls is not None and len(ticks) >= int(max_polls):
                    break
                tick = self.poll_once()
                ticks.append(tick)
                if self._stopped:
                    break
                if max_polls is not None and len(ticks) >= int(max_polls):
                    break
                if stop_event is not None:
                    if stop_event.wait(self.config.probe_interval_s):
                        break
                elif self.config.probe_interval_s > 0.0:
                    self._sleep_fn(self.config.probe_interval_s)
        finally:
            if release_on_exit and not self._released:
                self.stop_and_release(self._stop_reason or "LOOP_EXIT")
        return {
            "status": self._status,
            "polls": len(ticks),
            "stop_reason": self._stop_reason,
            "receipt": self._last_receipt,
            "ticks": ticks,
        }

    def __enter__(self) -> ColabSessionWatchdog:
        return self

    def __exit__(self, exc_type: Any, exc_val: Any, _tb: Any) -> bool:
        if not self._released:
            reason = f"UNHANDLED_EXCEPTION:{exc_type.__name__}" if exc_type is not None else "CONTEXT_EXIT"
            self.stop_and_release(reason)
        return False


def format_release_receipt_check_cli(receipt_path: Path) -> str:
    """Offline helper returning pure-LF JSON verification output for a receipt file."""
    return dumps_finite_json(verify_gpu_release_receipt(receipt_path))


__all__ = [
    "ColabSessionWatchdog",
    "KernelProbeResult",
    "RELEASE_RECEIPT_FILENAME",
    "UsageSnapshot",
    "WATCHDOG_SCHEMA_VERSION",
    "WatchdogConfig",
    "assert_gpu_release_receipt",
    "format_release_receipt_check_cli",
    "parse_colab_usage_text",
    "verify_gpu_release_receipt",
]
