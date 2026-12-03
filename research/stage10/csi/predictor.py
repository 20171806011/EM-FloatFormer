"""Single shared causal complex CSI predictor for Stage 10 Step 1A.

Consumed identically by BOTH Endpoint 1 (complex relative L2) and Endpoint 2
(frozen 85K pretrained sorting GPT) so that no endpoint-specific discrepancy or
hidden tuning can occur.

Strict causal isolation
-----------------------
Every packet-level prediction routine receives ONLY:
- ``W``: stored 30-bin complex CSI from the transmit mode's write packet (72, 82, 91),
- ``visible_anchors``: zero-based anchor indices ``A_K = (15, 4, 25, 9)[:K]``,
- ``visible_values``: disclosed anchor CSI ``y = C[A_K]`` (length ``K``),
- ``eval_domain``: disjoint blind subcarrier indices ``E``.

The unseen target vector ``C[E]`` is NEVER passed to any function in this module.

Pre-registered external physical parameters (zero tuning on test packets)
-------------------------------------------------------------------------
- Identity whitening ``S_{A_K} = I_{A_K}`` in Intel 5300 internal signed 8-bit I/Q
  complex units (the public capture provides no per-subcarrier noise covariance).
- Hardware quantization floor: signed 8-bit rounding error ``<= 0.5`` per real/imag
  axis gives ``sigma_q^2 = 0.5`` squared error per complex subcarrier bin.
- Safe cone: ``s = ||W_{A_K}||_2 > s_min(K) = B_mis / R`` with ``B_mis = sqrt(K)``
  (1 LSB complex radius per anchor bin) and ``R = 0.25`` (12 dB minimum anchor SNR),
  yielding ``s_min(K) = 4 * sqrt(K)``.
- Ridge prior: neutral zero-gain prior ``mu = 0`` with Bayesian noise-to-prior ratio
  ``lambda = B_A^2 / K`` (scale-equivariant under unit-order prior gain ``tau_c = 1``).
- Primary pre-registered fractional coherence prior: ``delta_primary = 0.25`` (~12 dB
  coherence SNR, matching ``R = 0.25``), giving causal budgets:
      ``B_A(delta) = sqrt(delta^2 * ||y||_2^2 + 0.5 * K)``,
      ``B_E(delta) = sqrt(|E| * (delta^2 * ||y||_2^2 / K + 0.5))``.
- Declared pre-registered prior sensitivity grid: ``delta in (0.10, 0.25, 0.50, 0.75)``.
- Strict no-external-``B_E`` primary conservative arm: because the Intel 5300 file
  supplies no external ``B_E`` certificate, setting ``B_E = +inf`` yields immediate
  fallback ``alpha_safe = 0`` (``safe_no_external_BE_flat`` and
  ``safe_no_external_BE_anchor_interp``).
- Observational uncertified empirical-residual arm (``OBSERVATIONAL_UNCERTIFIED``):
  zero-hyperparameter causal shrinkage using ``sigma_perp^2 = max(Q / (K - 1), 0.5)``
  for ``K >= 2`` and forced fallback at ``K == 1`` (``UNIDENTIFIABLE``).
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
import hashlib
import math
from pathlib import Path
import tempfile
from typing import Any, Mapping, Sequence
from urllib.request import urlopen

import numpy as np

# ---------------------------------------------------------------------------
# Frozen capture & protocol constants (pinned to 330c452 / replay_csi.py)
# ---------------------------------------------------------------------------

SOURCE_COMMIT = "08ea7cc082c2eb903c0a6fecb0af92d545734673"
SOURCE_URL = (
    "https://raw.githubusercontent.com/dhalperi/linux-80211n-csitool-supplementary/"
    + SOURCE_COMMIT
    + "/matlab/sample_data/log.all_csi.6.7.6"
)
SOURCE_SHA256 = "a0f9b73e7532d10a87113f2d276572925ef6070da200742d2a9c61355ccd0e88"
EXPECTED_BYTES = 11455
BINS = 30
WRITE_PACKETS = (72, 82, 91)
MODE_TO_WRITE_PACKET = {1: 72, 2: 82, 3: 91}

# Frozen zero-based anchor order for K in {1, 2, 3, 4}
ANCHORS: tuple[int, int, int, int] = (15, 4, 25, 9)
PRIMARY_FALLBACK_ANCHOR = 15

# Cross-K common blind domain: 26 bins excluded from A_4
E_COMMON: tuple[int, ...] = tuple(sorted(set(range(BINS)) - set(ANCHORS)))

# Pre-registered sensitivity grid of fractional distortion priors (dimensionless)
PRIOR_DELTA_PRIMARY = 0.25
PRIOR_DELTA_GRID: tuple[float, ...] = (0.10, 0.25, 0.50, 0.75)

# Hardware quantization variance per complex bin (signed 8-bit I/Q, +/-0.5 per axis)
QUANT_VAR_PER_BIN = 0.5
SAFE_CONE_R = 0.25  # 12 dB minimum anchor SNR (s > sqrt(K) / R = 4 * sqrt(K))

# Arm catalog order & epistemological classification
ARM_METADATA: dict[str, dict[str, str]] = {
    # Baselines
    "old_weights": {
        "certification_class": "BASELINE",
        "fallback_name": "none",
        "description": "Unchanged first-packet complex CSI W_E.",
    },
    "unregularized_ls_AK": {
        "certification_class": "BASELINE",
        "fallback_name": "flat_from_late",
        "description": "Unregularized complex LS scalar update c_0 * W_E (equals late_one_bin at K=1).",
    },
    "flat_from_late": {
        "certification_class": "BASELINE_FALLBACK",
        "fallback_name": "flat_from_late",
        "description": "Primary zero-old-weight fallback: constant C[15] broadcast on E.",
    },
    "anchor_interp_from_late": {
        "certification_class": "BASELINE_FALLBACK",
        "fallback_name": "anchor_interp_from_late",
        "description": "Secondary pre-registered zero-old-weight fallback: piecewise-linear complex interpolation over disclosed A_K (clamped outside).",
    },
    "anchor_mean_AK": {
        "certification_class": "BASELINE",
        "fallback_name": "flat_from_late",
        "description": "Zero-old-weight uniform complex mean over disclosed A_K broadcast on E.",
    },
    "zero": {
        "certification_class": "BASELINE",
        "fallback_name": "none",
        "description": "Erased zero complex prediction (relative L2 = 1.0 by construction).",
    },
    "halfband_rotated_plus_late": {
        "certification_class": "BASELINE_CONTROL",
        "fallback_name": "flat_from_late",
        "description": "Misaligned spectral shape control: roll(W, 15) scaled by LS over A_K.",
    },
    # Strict no-external-B_E certified fallback arms
    "safe_no_external_BE_flat": {
        "certification_class": "CERTIFIED_STRICT_NO_BE",
        "fallback_name": "flat_from_late",
        "description": "Strict Theorem 3 conservative arm with missing external B_E (+inf => alpha_safe = 0 => flat_from_late).",
    },
    "safe_no_external_BE_anchor_interp": {
        "certification_class": "CERTIFIED_STRICT_NO_BE",
        "fallback_name": "anchor_interp_from_late",
        "description": "Strict Theorem 3 conservative arm with missing external B_E (+inf => alpha_safe = 0 => anchor_interp_from_late).",
    },
    # Locked primary pre-registered physics-budgeted certified arms (delta = 0.25)
    "u5_safe_flat": {
        "certification_class": "CERTIFIED_PHYSICS_BUDGET_PRIMARY",
        "fallback_name": "flat_from_late",
        "description": "Primary locked U5 Theorem 3 safe shrinkage vs flat_from_late (delta=0.25, R=0.25, mu=0, lambda=B_A^2/K).",
    },
    "u5_safe_anchor_interp": {
        "certification_class": "CERTIFIED_PHYSICS_BUDGET_PRIMARY",
        "fallback_name": "anchor_interp_from_late",
        "description": "Secondary-fallback locked U5 Theorem 3 safe shrinkage vs anchor_interp_from_late (delta=0.25, R=0.25, mu=0, lambda=B_A^2/K).",
    },
    "u5_safe_flat_ls": {
        "certification_class": "CERTIFIED_PHYSICS_BUDGET_ABLATION",
        "fallback_name": "flat_from_late",
        "description": "Locked U5 Theorem 3 ablation with exact LS gain (lambda=0, |c_lambda - c_0|=0) at delta=0.25 vs flat_from_late.",
    },
    # Pre-registered prior-budget sensitivity grid (complementing primary delta = 0.25)
    "u5_safe_flat_delta_010": {
        "certification_class": "CERTIFIED_SENSITIVITY_GRID",
        "fallback_name": "flat_from_late",
        "description": "Pre-registered sensitivity arm: U5 Theorem 3 vs flat_from_late at optimistic prior delta=0.10 (20 dB).",
    },
    "u5_safe_flat_delta_050": {
        "certification_class": "CERTIFIED_SENSITIVITY_GRID",
        "fallback_name": "flat_from_late",
        "description": "Pre-registered sensitivity arm: U5 Theorem 3 vs flat_from_late at moderate prior delta=0.50 (6 dB).",
    },
    "u5_safe_flat_delta_075": {
        "certification_class": "CERTIFIED_SENSITIVITY_GRID",
        "fallback_name": "flat_from_late",
        "description": "Pre-registered sensitivity arm: U5 Theorem 3 vs flat_from_late at conservative prior delta=0.75 (2.5 dB).",
    },
    # Observational uncertified adaptive shrinkage arms (zero free hyperparameters)
    "obs_empirical_shrink_flat": {
        "certification_class": "OBSERVATIONAL_UNCERTIFIED",
        "fallback_name": "flat_from_late",
        "description": "Uncertified observational empirical-residual shrinkage vs flat_from_late (sigma_perp^2=max(Q/(K-1),0.5); forced fallback at K=1).",
    },
    "obs_empirical_shrink_anchor_interp": {
        "certification_class": "OBSERVATIONAL_UNCERTIFIED",
        "fallback_name": "anchor_interp_from_late",
        "description": "Uncertified observational empirical-residual shrinkage vs anchor_interp_from_late (sigma_perp^2=max(Q/(K-1),0.5); forced fallback at K=1).",
    },
}

ARM_NAMES: tuple[str, ...] = tuple(ARM_METADATA.keys())


@dataclass(frozen=True)
class PreRegisteredConfig:
    """Frozen pre-registered physical/prior parameters (zero test-set tuning)."""

    whitening: str = "identity_intel_int8_units"
    quant_var_per_bin: float = QUANT_VAR_PER_BIN
    safe_cone_b_mis_per_root_k: float = 1.0
    safe_cone_r: float = SAFE_CONE_R
    ridge_mu_real: float = 0.0
    ridge_mu_imag: float = 0.0
    ridge_prior_gain_var: float = 1.0
    delta_primary: float = PRIOR_DELTA_PRIMARY
    delta_grid: tuple[float, ...] = PRIOR_DELTA_GRID

    def s_min(self, k: int) -> float:
        """Safe-cone threshold s_min = B_mis / R = (b_mis_per_root_k * sqrt(K)) / R."""
        if k < 1:
            raise ValueError(f"K must be >= 1, got {k}")
        return float((self.safe_cone_b_mis_per_root_k * math.sqrt(k)) / self.safe_cone_r)

    def mu_prior(self) -> complex:
        return complex(self.ridge_mu_real, self.ridge_mu_imag)

    def to_dict(self) -> dict[str, Any]:
        out = asdict(self)
        out["delta_grid"] = list(self.delta_grid)
        out["s_min_by_K"] = {str(k): self.s_min(k) for k in (1, 2, 3, 4)}
        return out


# ---------------------------------------------------------------------------
# Domain helpers & Intel 5300 binary capture parser
# ---------------------------------------------------------------------------


def anchor_set(k: int) -> tuple[int, ...]:
    """Return the frozen zero-based anchor tuple A_K for K in {1, 2, 3, 4}."""
    if k not in (1, 2, 3, 4):
        raise ValueError(f"K must be in {{1, 2, 3, 4}}, got {k!r}")
    return ANCHORS[:k]


def unseen_domain(k: int) -> tuple[int, ...]:
    """Return the full unseen zero-based subcarrier set U_K = {0..29} \\ A_K."""
    ak = set(anchor_set(k))
    return tuple(b for b in range(BINS) if b not in ak)


def _default_cache_dir() -> Path:
    return Path(tempfile.gettempdir()) / "em_floatformer_stage10_cache"


def load_csi_data(data_path: Path | str | None = None) -> bytes:
    """Load and SHA-256 verify the pinned 11,455-byte Intel 5300 CSI capture."""
    if data_path is not None:
        raw = Path(data_path).read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != SOURCE_SHA256:
            raise ValueError(f"CSI capture SHA-256 mismatch: got {digest}, expected {SOURCE_SHA256}")
        return raw

    cache_file = _default_cache_dir() / "log.all_csi.6.7.6"
    if cache_file.is_file():
        raw = cache_file.read_bytes()
        if hashlib.sha256(raw).hexdigest() == SOURCE_SHA256:
            return raw

    with urlopen(SOURCE_URL, timeout=30) as response:
        raw = response.read()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != SOURCE_SHA256:
        raise ValueError(f"Downloaded CSI capture SHA-256 mismatch: got {digest}, expected {SOURCE_SHA256}")
    cache_file.parent.mkdir(parents=True, exist_ok=True)
    cache_file.write_bytes(raw)
    return raw


def parse_intel5300_frames(data: bytes) -> list[tuple[int, int, np.ndarray]]:
    """Decode RX antenna A, TX stream 0 complex CSI (30 bins) from Intel 5300 log.

    Bit-identical to ``research/observation_to_operator/real_replay/replay_csi.py``.
    """
    if hashlib.sha256(data).hexdigest() != SOURCE_SHA256:
        raise ValueError("Refusing to parse unverified CSI bytes (SHA-256 mismatch)")
    if len(data) != EXPECTED_BYTES:
        raise ValueError(f"Unexpected CSI capture byte count: {len(data)} != {EXPECTED_BYTES}")

    frames: list[tuple[int, int, np.ndarray]] = []
    pos = 0
    while pos < len(data):
        size = int.from_bytes(data[pos : pos + 2], "big")
        if not (size >= 1 and pos + 2 + size <= len(data)):
            raise ValueError(f"Malformed frame record at offset {pos}")
        body = data[pos + 2 : pos + 2 + size]
        pos += size + 2
        if body[0] != 0xBB:
            continue
        header, payload = body[1:21], body[21:]
        nr, nt = header[8:10]
        physical = [(header[15] >> (2 * i)) & 3 for i in range(nr)]
        if sorted(physical) != list(range(nr)):
            raise ValueError(f"Invalid RX antenna permutation: {physical}")
        antenna_a = physical.index(0)
        if len(payload) != int.from_bytes(header[16:18], "little"):
            raise ValueError("Payload length header mismatch")
        if len(payload) != (BINS * (3 + 16 * nr * nt) + 7) // 8:
            raise ValueError("Payload packed bit width mismatch")
        words = int.from_bytes(payload, "little")
        csi = []
        for b in range(BINS):
            shift = b * (3 + 16 * nr * nt) + 3 + 16 * antenna_a * nt
            iq = (words >> shift) & 0xFFFF
            real, imag = iq & 255, iq >> 8
            csi.append(complex((real ^ 128) - 128, (imag ^ 128) - 128))
        sequence = int.from_bytes(header[4:6], "little")
        frames.append((sequence, int(nt), np.array(csi, dtype=np.complex128)))

    if [row[0] for row in frames] != list(range(72, 101)):
        raise ValueError("Unexpected packet sequence numbers in Intel 5300 capture")
    if [row[1] for row in frames] != [1] * 10 + [2] * 9 + [3] * 10:
        raise ValueError("Unexpected transmit-stream grouping in Intel 5300 capture")
    return frames


def extract_mode_splits(
    frames: Sequence[tuple[int, int, np.ndarray]],
) -> tuple[dict[int, tuple[int, np.ndarray]], list[dict[str, Any]]]:
    """Split 29 frames into 3 write packets (72, 82, 91) and 26 test packets."""
    write_by_mode: dict[int, tuple[int, np.ndarray]] = {}
    test_records: list[dict[str, Any]] = []
    for mode in (1, 2, 3):
        rows = [r for r in frames if r[1] == mode]
        w_id, _, w_csi = rows[0]
        if w_id != MODE_TO_WRITE_PACKET[mode]:
            raise ValueError(f"Unexpected write packet {w_id} for mode {mode}")
        if w_csi[PRIMARY_FALLBACK_ANCHOR] == 0:
            raise ValueError(f"Zero primary anchor in write packet {w_id}")
        write_by_mode[mode] = (w_id, w_csi.copy())
        for seq, _, target in rows[1:]:
            test_records.append(
                {
                    "mode_ntx": mode,
                    "write_packet": w_id,
                    "packet_id": seq,
                    "W": w_csi.copy(),
                    "C": target.copy(),
                }
            )
    if len(test_records) != 26:
        raise ValueError(f"Expected 26 test packets, got {len(test_records)}")
    return write_by_mode, test_records


# ---------------------------------------------------------------------------
# Strictly causal fallback & U5 Theorem 3 safe shrinkage mathematics
# ---------------------------------------------------------------------------


def _anchor_interp_fallback(
    visible_anchors: Sequence[int],
    visible_values: np.ndarray,
    eval_domain: Sequence[int],
) -> np.ndarray:
    """Piecewise-linear complex interpolation over disclosed anchors (clamped outside)."""
    pairs = sorted(zip(visible_anchors, visible_values), key=lambda kv: kv[0])
    xs = np.array([float(p[0]) for p in pairs], dtype=np.float64)
    re = np.array([float(np.real(p[1])) for p in pairs], dtype=np.float64)
    im = np.array([float(np.imag(p[1])) for p in pairs], dtype=np.float64)
    grid = np.array([float(b) for b in eval_domain], dtype=np.float64)
    return np.interp(grid, xs, re) + 1j * np.interp(grid, xs, im)


def u5_safe_shrinkage_core(
    *,
    x: np.ndarray,
    y: np.ndarray,
    W_E: np.ndarray,
    b_E: np.ndarray,
    s_min: float,
    B_A: float | None,
    B_E: float | None,
    lambda_reg: float,
    mu_prior: complex,
    force_fallback: bool = False,
) -> dict[str, Any]:
    """Exact Astra Section 1.2 / U5 Theorem 3 relative-to-fallback safe shrinkage.

    Strictly causal: depends ONLY on ``(x, y, W_E, b_E)`` and pre-registered bounds.
    Returns the shrunk prediction ``C_hat`` plus all finite JSON-safe certificate terms
    and causal per-bin error radii for Theorem 4 margin certification.
    """
    k = int(len(x))
    m_e = int(len(W_E))
    s = float(np.linalg.norm(x))
    w_e_norm = float(np.linalg.norm(W_E))
    w_e_abs = np.abs(W_E).astype(np.float64)

    if s > 0.0:
        inner = complex(np.vdot(x, y))
        c0 = complex(inner / (s * s))
        q_val = float(np.sum(np.abs(y - c0 * x) ** 2))
        if (s * s + lambda_reg) > 0.0:
            c_lam = complex((inner + lambda_reg * mu_prior) / (s * s + lambda_reg))
        else:
            c_lam = complex(mu_prior)
    else:
        c0 = 0.0 + 0.0j
        q_val = float(np.sum(np.abs(y) ** 2))
        c_lam = complex(mu_prior)

    p = c_lam * W_E
    diff_pb = p - b_E
    d = float(np.linalg.norm(diff_pb))

    cone_pass = bool(s > s_min and s > 0.0)
    b_e_available = bool(B_E is not None and math.isfinite(B_E) and B_E >= 0.0)
    b_a_available = bool(B_A is not None and math.isfinite(B_A) and B_A >= 0.0)
    residual_pass = bool(b_a_available and (q_val <= (B_A * B_A) + 1e-12))  # type: ignore[operator]

    D_val: float | None = None
    alpha_safe = 0.0
    eps_worst: list[float] | None = None
    eps_bin: list[float] | None = None

    if (not force_fallback) and cone_pass and b_a_available and b_e_available and residual_pass:
        assert B_A is not None and B_E is not None
        rad_a = math.sqrt(max(0.0, B_A * B_A - q_val)) / s
        gain_radius = abs(c_lam - c0) + rad_a
        D_val = float(B_E + w_e_norm * gain_radius)
        if d > 0.0:
            alpha_safe = float(max(0.0, 1.0 - D_val / d))
        else:
            alpha_safe = 0.0
        # Causal per-bin error radii when model assumptions hold & update is active:
        # |C_hat_j - C_j| <= |e_{E,j}| + |W_j| * gain_radius + (1 - alpha_safe) * |p_j - b_j|
        # Report both strict l2->linf (|e_{E,j}| <= B_E) and per-bin budget (B_E / sqrt(|E|)).
        if alpha_safe > 0.0:
            pb_abs = np.abs(diff_pb).astype(np.float64)
            shift_term = (1.0 - alpha_safe) * pb_abs
            e_worst_arr = B_E + w_e_abs * gain_radius + shift_term
            e_bin_arr = (B_E / math.sqrt(m_e)) + w_e_abs * gain_radius + shift_term
            eps_worst = [float(v) for v in e_worst_arr]
            eps_bin = [float(v) for v in e_bin_arr]

    c_hat = b_E + alpha_safe * diff_pb
    fallback_used = bool(alpha_safe == 0.0)
    cert_ub = float(-((alpha_safe * d) ** 2))
    if cert_ub == -0.0:
        cert_ub = 0.0

    return {
        "prediction": c_hat,
        "certificate": {
            "s": s,
            "s_min": float(s_min),
            "c0_real": float(c0.real),
            "c0_imag": float(c0.imag),
            "c0_abs": float(abs(c0)),
            "c_lambda_real": float(c_lam.real),
            "c_lambda_imag": float(c_lam.imag),
            "c_lambda_abs": float(abs(c_lam)),
            "lambda_reg": float(lambda_reg),
            "mu_prior_real": float(mu_prior.real),
            "mu_prior_imag": float(mu_prior.imag),
            "Q": q_val,
            "B_A": float(B_A) if b_a_available else None,
            "B_E": float(B_E) if b_e_available else None,
            "B_E_available": b_e_available,
            "cone_pass": cone_pass,
            "residual_pass": residual_pass,
            "d": d,
            "D": D_val,
            "alpha_safe": alpha_safe,
            "fallback_used": fallback_used,
            "certified_upper_bound_loss_diff": cert_ub,
            "causal_per_bin_eps_worst": eps_worst,
            "causal_per_bin_eps_bin": eps_bin,
        },
    }


def _physics_budgets(
    y: np.ndarray,
    eval_len: int,
    delta: float,
    quant_var_per_bin: float,
) -> tuple[float, float, float]:
    """Compute strictly causal (B_A, B_E, lambda) from disclosed anchor energy ||y||^2."""
    k = len(y)
    y_norm2 = float(np.sum(np.abs(y) ** 2))
    bin_var = (delta * delta) * (y_norm2 / float(k)) + quant_var_per_bin
    b_a = math.sqrt(float(k) * bin_var)
    b_e = math.sqrt(float(eval_len) * bin_var)
    lam = bin_var  # B_A^2 / K with unit prior gain variance tau_c^2 = 1
    return b_a, b_e, lam


def predict_packet_all_arms(
    *,
    W: np.ndarray,
    visible_anchors: Sequence[int],
    visible_values: np.ndarray,
    eval_domain: Sequence[int],
    packet_id: int,
    write_packet: int,
    mode_ntx: int,
    config: PreRegisteredConfig | None = None,
) -> tuple[dict[str, np.ndarray], dict[str, dict[str, Any]]]:
    """Run the single shared causal predictor for one packet across all arms.

    Enforces strict causal isolation: ``visible_anchors`` and ``eval_domain`` must be
    disjoint, and ONLY ``visible_values = C[visible_anchors]`` is accepted as input.
    """
    cfg = config or PreRegisteredConfig()
    anchors_tuple = tuple(int(a) for a in visible_anchors)
    eval_tuple = tuple(int(b) for b in eval_domain)
    if PRIMARY_FALLBACK_ANCHOR not in anchors_tuple:
        raise ValueError(f"Primary anchor {PRIMARY_FALLBACK_ANCHOR} must be in visible_anchors")
    if not set(anchors_tuple).isdisjoint(eval_tuple):
        raise ValueError("Causal isolation violation: visible_anchors overlaps eval_domain")

    k = len(anchors_tuple)
    m_e = len(eval_tuple)
    w_arr = np.asarray(W, dtype=np.complex128)
    y = np.asarray(visible_values, dtype=np.complex128)
    if w_arr.shape != (BINS,):
        raise ValueError(f"Expected W shape ({BINS},), got {w_arr.shape}")
    if y.shape != (k,):
        raise ValueError(f"Expected visible_values shape ({k},), got {y.shape}")

    x = w_arr[list(anchors_tuple)]
    w_e = w_arr[list(eval_tuple)]
    s = float(np.linalg.norm(x))
    s_min = cfg.s_min(k)
    mu = cfg.mu_prior()

    anchor15_pos = anchors_tuple.index(PRIMARY_FALLBACK_ANCHOR)
    c15 = complex(y[anchor15_pos])
    b_flat = np.full(m_e, c15, dtype=np.complex128)
    b_interp = _anchor_interp_fallback(anchors_tuple, y, eval_tuple)
    b_mean = np.full(m_e, complex(np.mean(y)), dtype=np.complex128)

    # Ordinary LS scalar estimate c_0 and orthogonal residual Q
    c0 = complex(np.vdot(x, y) / (s * s)) if s > 0.0 else 0.0 + 0.0j
    q_val = float(np.sum(np.abs(y - c0 * x) ** 2))

    # Halfband-rotated shape control (matches replay_csi.py exactly at K=1)
    rolled = np.roll(w_arr, BINS // 2)
    x_roll = rolled[list(anchors_tuple)]
    s_roll = float(np.linalg.norm(x_roll))
    c0_roll = complex(np.vdot(x_roll, y) / (s_roll * s_roll)) if s_roll > 0.0 else 0.0 + 0.0j
    pred_rolled = c0_roll * rolled[list(eval_tuple)]

    identifiability = "UNIDENTIFIABLE" if k == 1 else "IDENTIFIABLE_PARTIAL"
    base_header: dict[str, Any] = {
        "packet_id": int(packet_id),
        "write_packet": int(write_packet),
        "mode_ntx": int(mode_ntx),
        "K": k,
        "anchors_zero_based": list(anchors_tuple),
        "eval_domain_size": m_e,
        "shape_identifiability": identifiability,
        "visible_orthogonal_complex_dims": k - 1,
        "unseen_complex_dims": BINS - k,
        "whitening": cfg.whitening,
    }

    predictions: dict[str, np.ndarray] = {}
    certificates: dict[str, dict[str, Any]] = {}

    def _register_baseline(name: str, pred_vec: np.ndarray, fb_vec: np.ndarray | None) -> None:
        meta = ARM_METADATA[name]
        predictions[name] = pred_vec.astype(np.complex128, copy=True)
        d_val = float(np.linalg.norm(pred_vec - fb_vec)) if fb_vec is not None else 0.0
        certificates[name] = {
            **base_header,
            "arm": name,
            "certification_class": meta["certification_class"],
            "fallback_name": meta["fallback_name"],
            "s": s,
            "s_min": s_min,
            "c0_real": float(c0.real),
            "c0_imag": float(c0.imag),
            "c0_abs": float(abs(c0)),
            "c_lambda_real": float(c0.real),
            "c_lambda_imag": float(c0.imag),
            "c_lambda_abs": float(abs(c0)),
            "lambda_reg": 0.0,
            "mu_prior_real": 0.0,
            "mu_prior_imag": 0.0,
            "Q": q_val,
            "B_A": None,
            "B_E": None,
            "B_E_available": False,
            "cone_pass": bool(s > s_min),
            "residual_pass": False,
            "d": d_val,
            "D": None,
            "alpha_safe": 0.0 if name in ("flat_from_late", "anchor_interp_from_late") else 1.0,
            "fallback_used": bool(name in ("flat_from_late", "anchor_interp_from_late")),
            "certified_upper_bound_loss_diff": 0.0 if name in ("flat_from_late", "anchor_interp_from_late") else None,
            "causal_per_bin_eps_worst": None,
            "causal_per_bin_eps_bin": None,
        }

    # 1. Baselines
    _register_baseline("old_weights", w_e, None)
    _register_baseline("unregularized_ls_AK", c0 * w_e, b_flat)
    _register_baseline("flat_from_late", b_flat, b_flat)
    _register_baseline("anchor_interp_from_late", b_interp, b_interp)
    _register_baseline("anchor_mean_AK", b_mean, b_flat)
    _register_baseline("zero", np.zeros(m_e, dtype=np.complex128), None)
    _register_baseline("halfband_rotated_plus_late", pred_rolled, b_flat)

    def _register_shrunk(name: str, core_out: dict[str, Any], extra: Mapping[str, Any] | None = None) -> None:
        meta = ARM_METADATA[name]
        predictions[name] = core_out["prediction"].astype(np.complex128, copy=True)
        cert = {
            **base_header,
            "arm": name,
            "certification_class": meta["certification_class"],
            "fallback_name": meta["fallback_name"],
            **core_out["certificate"],
        }
        if extra:
            cert.update(extra)
        certificates[name] = cert

    # 2. Strict conservative no-external-B_E arms (B_E = None => immediate fallback alpha=0)
    b_a_prim, b_e_prim, lam_prim = _physics_budgets(y, m_e, cfg.delta_primary, cfg.quant_var_per_bin)
    _register_shrunk(
        "safe_no_external_BE_flat",
        u5_safe_shrinkage_core(
            x=x,
            y=y,
            W_E=w_e,
            b_E=b_flat,
            s_min=s_min,
            B_A=b_a_prim,
            B_E=None,
            lambda_reg=lam_prim,
            mu_prior=mu,
            force_fallback=True,
        ),
        {"delta_prior": None, "reason": "no_external_BE_certificate"},
    )
    _register_shrunk(
        "safe_no_external_BE_anchor_interp",
        u5_safe_shrinkage_core(
            x=x,
            y=y,
            W_E=w_e,
            b_E=b_interp,
            s_min=s_min,
            B_A=b_a_prim,
            B_E=None,
            lambda_reg=lam_prim,
            mu_prior=mu,
            force_fallback=True,
        ),
        {"delta_prior": None, "reason": "no_external_BE_certificate"},
    )

    # 3. Locked primary physics-budgeted certified arms (delta = 0.25)
    _register_shrunk(
        "u5_safe_flat",
        u5_safe_shrinkage_core(
            x=x,
            y=y,
            W_E=w_e,
            b_E=b_flat,
            s_min=s_min,
            B_A=b_a_prim,
            B_E=b_e_prim,
            lambda_reg=lam_prim,
            mu_prior=mu,
        ),
        {"delta_prior": cfg.delta_primary},
    )
    _register_shrunk(
        "u5_safe_anchor_interp",
        u5_safe_shrinkage_core(
            x=x,
            y=y,
            W_E=w_e,
            b_E=b_interp,
            s_min=s_min,
            B_A=b_a_prim,
            B_E=b_e_prim,
            lambda_reg=lam_prim,
            mu_prior=mu,
        ),
        {"delta_prior": cfg.delta_primary},
    )
    _register_shrunk(
        "u5_safe_flat_ls",
        u5_safe_shrinkage_core(
            x=x,
            y=y,
            W_E=w_e,
            b_E=b_flat,
            s_min=s_min,
            B_A=b_a_prim,
            B_E=b_e_prim,
            lambda_reg=0.0,
            mu_prior=mu,
        ),
        {"delta_prior": cfg.delta_primary},
    )

    # 4. Pre-registered prior-budget sensitivity grid (delta in {0.10, 0.50, 0.75})
    for delta, arm_name in (
        (0.10, "u5_safe_flat_delta_010"),
        (0.50, "u5_safe_flat_delta_050"),
        (0.75, "u5_safe_flat_delta_075"),
    ):
        b_a_d, b_e_d, lam_d = _physics_budgets(y, m_e, delta, cfg.quant_var_per_bin)
        _register_shrunk(
            arm_name,
            u5_safe_shrinkage_core(
                x=x,
                y=y,
                W_E=w_e,
                b_E=b_flat,
                s_min=s_min,
                B_A=b_a_d,
                B_E=b_e_d,
                lambda_reg=lam_d,
                mu_prior=mu,
            ),
            {"delta_prior": delta},
        )

    # 5. Observational uncertified empirical-residual adaptive shrinkage (zero free hyperparameters)
    if k == 1:
        # K=1 is UNIDENTIFIABLE (0 orthogonal residual dims) => honest fallback
        for arm_name, fb_vec in (
            ("obs_empirical_shrink_flat", b_flat),
            ("obs_empirical_shrink_anchor_interp", b_interp),
        ):
            _register_shrunk(
                arm_name,
                u5_safe_shrinkage_core(
                    x=x,
                    y=y,
                    W_E=w_e,
                    b_E=fb_vec,
                    s_min=s_min,
                    B_A=None,
                    B_E=None,
                    lambda_reg=0.0,
                    mu_prior=mu,
                    force_fallback=True,
                ),
                {"empirical_sigma_perp_sq": None, "reason": "K1_unidentifiable_zero_residual_dof"},
            )
    else:
        sig_perp_sq = max(q_val / float(k - 1), cfg.quant_var_per_bin)
        b_a_emp = math.sqrt(float(k) * sig_perp_sq)
        b_e_emp = math.sqrt(float(m_e) * sig_perp_sq)
        for arm_name, fb_vec in (
            ("obs_empirical_shrink_flat", b_flat),
            ("obs_empirical_shrink_anchor_interp", b_interp),
        ):
            _register_shrunk(
                arm_name,
                u5_safe_shrinkage_core(
                    x=x,
                    y=y,
                    W_E=w_e,
                    b_E=fb_vec,
                    s_min=s_min,
                    B_A=b_a_emp,
                    B_E=b_e_emp,
                    lambda_reg=sig_perp_sq,
                    mu_prior=mu,
                ),
                {"empirical_sigma_perp_sq": float(sig_perp_sq)},
            )

    if tuple(predictions.keys()) != ARM_NAMES:
        raise RuntimeError("Arm catalog mismatch inside predict_packet_all_arms")
    return predictions, certificates


def complex_array_sha256(arr: np.ndarray) -> str:
    """Deterministic SHA-256 of a complex128 array via little-endian float64 real/imag bytes."""
    c = np.ascontiguousarray(arr, dtype=np.complex128)
    re = np.ascontiguousarray(c.real, dtype="<f8")
    im = np.ascontiguousarray(c.imag, dtype="<f8")
    h = hashlib.sha256()
    h.update(re.tobytes())
    h.update(im.tobytes())
    return h.hexdigest()


def build_prediction_set(
    test_records: Sequence[Mapping[str, Any]],
    *,
    k: int,
    eval_domain: Sequence[int],
    domain_name: str,
    config: PreRegisteredConfig | None = None,
) -> dict[str, Any]:
    """Generate the shared complex PredictionSet for one (domain, K) across all 26 test packets.

    Strictly causal: only extracts ``record["C"][A_K]`` and passes it to
    ``predict_packet_all_arms``; ``record["C"][eval_domain]`` is never touched here.
    """
    cfg = config or PreRegisteredConfig()
    anchors_tuple = anchor_set(k)
    eval_tuple = tuple(int(b) for b in eval_domain)

    per_arm_preds: dict[str, list[np.ndarray]] = {arm: [] for arm in ARM_NAMES}
    per_arm_certs: dict[str, list[dict[str, Any]]] = {arm: [] for arm in ARM_NAMES}
    packet_meta: list[dict[str, Any]] = []

    for rec in test_records:
        # Causal visible view: ONLY anchor values y = C[A_K] cross into the predictor.
        visible_values = np.asarray(rec["C"], dtype=np.complex128)[list(anchors_tuple)].copy()
        preds, certs = predict_packet_all_arms(
            W=rec["W"],
            visible_anchors=anchors_tuple,
            visible_values=visible_values,
            eval_domain=eval_tuple,
            packet_id=int(rec["packet_id"]),
            write_packet=int(rec["write_packet"]),
            mode_ntx=int(rec["mode_ntx"]),
            config=cfg,
        )
        packet_meta.append(
            {
                "mode_ntx": int(rec["mode_ntx"]),
                "write_packet": int(rec["write_packet"]),
                "packet_id": int(rec["packet_id"]),
            }
        )
        for arm in ARM_NAMES:
            per_arm_preds[arm].append(preds[arm])
            per_arm_certs[arm].append(certs[arm])

    stacked_preds = {arm: np.stack(rows, axis=0) for arm, rows in per_arm_preds.items()}
    pred_hashes = {arm: complex_array_sha256(mat) for arm, mat in stacked_preds.items()}

    return {
        "domain_name": domain_name,
        "K": int(k),
        "anchors_zero_based": list(anchors_tuple),
        "eval_domain_zero_based": list(eval_tuple),
        "shape_identifiability": "UNIDENTIFIABLE" if k == 1 else "IDENTIFIABLE_PARTIAL",
        "packets": packet_meta,
        "predictions": stacked_preds,
        "prediction_sha256": pred_hashes,
        "causal_certificates": per_arm_certs,
    }


def serialize_emit_payload(
    prediction_sets: Mapping[str, Mapping[int, Mapping[str, Any]]],
    *,
    config: PreRegisteredConfig,
) -> dict[str, Any]:
    """Build a strictly causal, truth-free JSON payload for Blind Auditor emit sign-off."""
    domains_out: dict[str, Any] = {}
    for domain_name, by_k in prediction_sets.items():
        k_out: dict[str, Any] = {}
        for k, pset in sorted(by_k.items()):
            arms_out: dict[str, Any] = {}
            for arm in ARM_NAMES:
                mat = pset["predictions"][arm]
                arms_out[arm] = {
                    "prediction_sha256": pset["prediction_sha256"][arm],
                    "shape": list(mat.shape),
                    "real": mat.real.tolist(),
                    "imag": mat.imag.tolist(),
                    "causal_certificates": pset["causal_certificates"][arm],
                }
            k_out[f"K={k}"] = {
                "K": int(k),
                "anchors_zero_based": pset["anchors_zero_based"],
                "eval_domain_zero_based": pset["eval_domain_zero_based"],
                "shape_identifiability": pset["shape_identifiability"],
                "packets": pset["packets"],
                "arms": arms_out,
            }
        domains_out[domain_name] = k_out

    return {
        "schema": "stage10.csi.emit_predictions.v1",
        "source_commit": SOURCE_COMMIT,
        "source_sha256": SOURCE_SHA256,
        "write_packets": list(WRITE_PACKETS),
        "anchors_frozen_order": list(ANCHORS),
        "common_blind_domain": list(E_COMMON),
        "pre_registered_config": config.to_dict(),
        "arm_metadata": ARM_METADATA,
        "domains": domains_out,
    }
