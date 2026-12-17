"""SDR hardware driver protocol, simulated coax driver, and Pluto/USRP hardware stubs."""
from __future__ import annotations

from dataclasses import asdict, dataclass
import importlib.util
import math
from typing import Any, Protocol, runtime_checkable

import numpy as np

from .ipc_contracts import AuditViolationError, AUDIT_FAIL_OUT_OF_ORDER_ACK, compute_buffer_digest

STATUS_NO_HARDWARE_SDR_ATTACHED = "NO_HARDWARE_SDR_ATTACHED"
STATUS_SIMULATED_COAX_READY = "SIMULATED_COAX_READY"
STATUS_HARDWARE_READY = "HARDWARE_SDR_READY"

FORBIDDEN_PUBLIC_REPLAY_TAGS: tuple[str, ...] = (
    "pluto_public",
    "cttc",
    "public_recording",
    "public_rf",
    "historical_tape",
    "offline_dataset",
)


def _sigma_for_bpsk_ber(ber: float) -> float:
    if ber <= 0.0:
        return 0.0
    if ber >= 0.5:
        return 1e9
    lo, hi = 0.0, 12.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if 0.5 * math.erfc(mid / math.sqrt(2.0)) > ber:
            lo = mid
        else:
            hi = mid
    return 1.0 / (0.5 * (lo + hi))


def assert_controlled_capture_provenance(source_tag: str) -> None:
    """Reject public Pluto/CTTC recordings as substitutes for controlled fresh captures."""
    lower = source_tag.strip().lower()
    for bad in FORBIDDEN_PUBLIC_REPLAY_TAGS:
        if bad in lower:
            raise ValueError(
                f"Forbidden public/historical recording source {source_tag!r}; "
                "public Pluto/CTTC recordings must NEVER substitute for controlled Phase-2 captures."
            )


@dataclass(frozen=True)
class HardwareStatus:
    driver_name: str
    status: str
    attached: bool
    is_hardware_rf: bool
    device_uri: str | None
    rf_energy_joules: float | None
    detail: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class BasebandCapture:
    phase: int
    iq_samples: tuple[float, ...]
    buffer_digest: str
    is_hardware_rf: bool
    rf_energy_joules: float | None
    source_tag: str


@runtime_checkable
class SDRHardwareDriver(Protocol):
    def probe(self) -> HardwareStatus: ...

    def configure(self, sample_rate_hz: float, center_freq_hz: float, gain_db: float) -> None: ...

    def capture_phase1(self, tx_bits: tuple[int, int, int], *, root_id: int = 0) -> BasebandCapture: ...

    def trigger_and_capture_phase2(
        self,
        ack_token: str,
        tx_bits: tuple[int, int, int],
        *,
        root_id: int = 0,
    ) -> BasebandCapture: ...

    def close(self) -> None: ...


class SimulatedCoaxSDRDriver:
    """Controlled baseband BPSK simulation driver for offline 4-process verification.

    Strictly marks ``is_hardware_rf=False`` and ``rf_energy_joules=None`` so simulation
    compute time or energy is never misreported as hardware RF energy.
    """

    def __init__(
        self,
        *,
        p_old: float = 0.10,
        q_late: float = 0.10,
        cross_carrier_corr: float = 0.0,
        temporal_corr: float = 0.0,
        session_drift_sigma_scale: float = 0.0,
        seed: int = 16301,
        source_tag: str = "controlled_baseband_coax_sim",
    ) -> None:
        assert_controlled_capture_provenance(source_tag)
        self.p_old = float(p_old)
        self.q_late = float(q_late)
        self.cross_carrier_corr = float(cross_carrier_corr)
        self.temporal_corr = float(temporal_corr)
        self.session_drift_sigma_scale = float(session_drift_sigma_scale)
        self.source_tag = source_tag
        self._rng = np.random.default_rng(int(seed))
        self._configured = False
        self._closed = False
        self._sample_rate_hz = 1_000_000.0
        self._center_freq_hz = 915_000_000.0
        self._gain_db = 20.0
        self._last_n_old: dict[int, np.ndarray] = {}

    def probe(self) -> HardwareStatus:
        return HardwareStatus(
            driver_name="SimulatedCoaxSDRDriver",
            status=STATUS_SIMULATED_COAX_READY,
            attached=False,
            is_hardware_rf=False,
            device_uri=None,
            rf_energy_joules=None,
            detail="Controlled offline baseband BPSK simulation (NOT physical RF hardware).",
        )

    def configure(self, sample_rate_hz: float, center_freq_hz: float, gain_db: float) -> None:
        if self._closed:
            raise RuntimeError("Driver already closed")
        if sample_rate_hz <= 0 or center_freq_hz <= 0:
            raise ValueError("sample_rate_hz and center_freq_hz must be positive")
        self._sample_rate_hz = float(sample_rate_hz)
        self._center_freq_hz = float(center_freq_hz)
        self._gain_db = float(gain_db)
        self._configured = True

    def capture_phase1(self, tx_bits: tuple[int, int, int], *, root_id: int = 0) -> BasebandCapture:
        if self._closed:
            raise RuntimeError("Driver already closed")
        sigma_old = _sigma_for_bpsk_ber(self.p_old)
        tx = 2.0 * np.asarray(tx_bits, dtype=np.float64) - 1.0
        raw_old = self._rng.standard_normal(3)
        if self.cross_carrier_corr > 0.0:
            common = float(self._rng.standard_normal())
            n_old = math.sqrt(self.cross_carrier_corr) * common + math.sqrt(1.0 - self.cross_carrier_corr) * raw_old
        else:
            n_old = raw_old
        self._last_n_old[int(root_id)] = n_old
        y_rf = tx + sigma_old * n_old
        samples = (float(y_rf[0]), float(y_rf[1]), float(y_rf[2]))
        return BasebandCapture(
            phase=1,
            iq_samples=samples,
            buffer_digest=compute_buffer_digest("cap1", root_id, samples),
            is_hardware_rf=False,
            rf_energy_joules=None,
            source_tag=self.source_tag,
        )

    def trigger_and_capture_phase2(
        self,
        ack_token: str,
        tx_bits: tuple[int, int, int],
        *,
        root_id: int = 0,
    ) -> BasebandCapture:
        if self._closed:
            raise RuntimeError("Driver already closed")
        if not ack_token or len(ack_token) != 64:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                "Phase-2 TX/capture requires a valid 64-hex seal_ack token.",
            )
        sigma_late = _sigma_for_bpsk_ber(self.q_late)
        tx = 2.0 * np.asarray(tx_bits, dtype=np.float64) - 1.0
        raw_late = self._rng.standard_normal(3)
        if self.temporal_corr != 0.0 and int(root_id) in self._last_n_old:
            n_old = self._last_n_old[int(root_id)]
            n_late = self.temporal_corr * n_old + math.sqrt(max(0.0, 1.0 - self.temporal_corr**2)) * raw_late
        else:
            n_late = raw_late
        x_rf = tx + sigma_late * n_late
        samples = (float(x_rf[0]), float(x_rf[1]), float(x_rf[2]))
        return BasebandCapture(
            phase=2,
            iq_samples=samples,
            buffer_digest=compute_buffer_digest("cap2", root_id, samples),
            is_hardware_rf=False,
            rf_energy_joules=None,
            source_tag=self.source_tag,
        )

    def capture_batch(
        self,
        *,
        n_roots: int,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Vectorized batch capture for high-power N=4,000 offline protocol runs."""
        if self._closed:
            raise RuntimeError("Driver already closed")
        h = self._rng.integers(0, 2, size=(n_roots, 3))
        tx = 2.0 * h - 1.0
        sigma_old = _sigma_for_bpsk_ber(self.p_old)
        sigma_late = _sigma_for_bpsk_ber(self.q_late)

        if self.session_drift_sigma_scale > 0.0:
            idx = np.linspace(-1.0, 1.0, n_roots, dtype=np.float64)[:, None]
            drift = 1.0 + self.session_drift_sigma_scale * idx
        else:
            drift = np.ones((n_roots, 1), dtype=np.float64)

        raw_old = self._rng.standard_normal((n_roots, 3))
        if self.cross_carrier_corr > 0.0:
            common_old = self._rng.standard_normal((n_roots, 1))
            n_old = math.sqrt(self.cross_carrier_corr) * common_old + math.sqrt(1.0 - self.cross_carrier_corr) * raw_old
        else:
            n_old = raw_old
        y_rf = tx + (sigma_old * drift) * n_old

        raw_late = self._rng.standard_normal((n_roots, 3))
        if self.temporal_corr != 0.0:
            n_late = self.temporal_corr * n_old + math.sqrt(max(0.0, 1.0 - self.temporal_corr**2)) * raw_late
        else:
            n_late = raw_late
        x_rf = tx + (sigma_late * drift) * n_late
        return h, y_rf, x_rf

    def close(self) -> None:
        self._closed = True
        self._last_n_old.clear()


class _BaseHardwareStubSDRDriver:
    """Shared safe probe stub for physical SDR backends (Pluto / USRP)."""

    driver_name: str = "HardwareStubSDRDriver"
    python_module: str = ""

    def __init__(self, uri: str | None = None) -> None:
        self.uri = uri
        self._closed = False

    def _check_attached(self) -> HardwareStatus:
        spec = importlib.util.find_spec(self.python_module) if self.python_module else None
        if spec is None:
            return HardwareStatus(
                driver_name=self.driver_name,
                status=STATUS_NO_HARDWARE_SDR_ATTACHED,
                attached=False,
                is_hardware_rf=True,
                device_uri=self.uri,
                rf_energy_joules=None,
                detail=f"Backend module {self.python_module!r} not installed; no physical SDR attached.",
            )
        # Even if library is installed, verify actual USB/network device attachment cleanly.
        try:
            mod = importlib.import_module(self.python_module)
            if self.python_module == "adi":
                _ = mod.Pluto(uri=self.uri) if self.uri else mod.Pluto()
            elif self.python_module == "uhd":
                devs = mod.find("")
                if not devs:
                    raise RuntimeError("No USRP devices enumerated")
            return HardwareStatus(
                driver_name=self.driver_name,
                status=STATUS_HARDWARE_READY,
                attached=True,
                is_hardware_rf=True,
                device_uri=self.uri,
                rf_energy_joules=None,
                detail="Physical SDR device detected.",
            )
        except Exception as exc:
            return HardwareStatus(
                driver_name=self.driver_name,
                status=STATUS_NO_HARDWARE_SDR_ATTACHED,
                attached=False,
                is_hardware_rf=True,
                device_uri=self.uri,
                rf_energy_joules=None,
                detail=f"No physical {self.driver_name} attached ({type(exc).__name__}).",
            )

    def probe(self) -> HardwareStatus:
        return self._check_attached()

    def configure(self, sample_rate_hz: float, center_freq_hz: float, gain_db: float) -> None:
        st = self.probe()
        if not st.attached:
            raise RuntimeError(f"{STATUS_NO_HARDWARE_SDR_ATTACHED}: {st.detail}")

    def capture_phase1(self, tx_bits: tuple[int, int, int], *, root_id: int = 0) -> BasebandCapture:
        st = self.probe()
        raise RuntimeError(f"{st.status}: {st.detail}")

    def trigger_and_capture_phase2(
        self,
        ack_token: str,
        tx_bits: tuple[int, int, int],
        *,
        root_id: int = 0,
    ) -> BasebandCapture:
        st = self.probe()
        raise RuntimeError(f"{st.status}: {st.detail}")

    def close(self) -> None:
        self._closed = True


class PlutoSDRDriver(_BaseHardwareStubSDRDriver):
    driver_name = "PlutoSDRDriver"
    python_module = "adi"


class USRPSDRDriver(_BaseHardwareStubSDRDriver):
    driver_name = "USRPSDRDriver"
    python_module = "uhd"


def probe_all_hardware_sdrs() -> dict[str, dict[str, Any]]:
    """Probe physical SDR backends cleanly without faking hardware or using public recordings."""
    pluto = PlutoSDRDriver()
    usrp = USRPSDRDriver()
    try:
        return {
            "pluto": pluto.probe().to_dict(),
            "usrp": usrp.probe().to_dict(),
        }
    finally:
        pluto.close()
        usrp.close()
