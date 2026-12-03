"""Strictly causal visible_view builders & isolated truth extractors for Step 1B SDR.

Design Invariants
-----------------
1. Zero hardcoded local paths: raw SDR cache must be passed via ``data_cache`` argument
   or ``EMFF_DATA_CACHE`` environment variable.
2. All 30 corpus files are SHA-256 verified against ``research/stage9a/inputs.json``
   (read-only; ``research/stage9a/`` is never modified).
3. Emitters NEVER receive ``truth``, ``payoff``, ``source_QPSK.dat``, or future
   payload symbols/samples. Every visible view is an immutable dataclass carrying only
   authorized visible pilots, causal noise samples, received payload IQ at decision time,
   and explicit ``(capture_id, timestamp_or_tti, operator_version, decision_cutoff)``.
4. Ground truth is extracted exclusively via ``extract_isolated_truth`` in a physically
   separate code path and written to ``truth_isolated.json`` for ``blind_score.py``.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import zipfile
from dataclasses import dataclass, fields
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
from numpy.lib.stride_tricks import sliding_window_view

SDR_DIR = Path(__file__).resolve().parent
STAGE10_DIR = SDR_DIR.parent
RESEARCH_DIR = STAGE10_DIR.parent
REPO_ROOT = RESEARCH_DIR.parent
STAGE9A_DIR = RESEARCH_DIR / "stage9a"
INPUTS_MANIFEST_PATH = STAGE9A_DIR / "inputs.json"
OFFLINE_ANCHORS_PATH = STAGE9A_DIR / "routing_anchors.json"

# ---------------------------------------------------------------------------
# Frozen physical & split constants (matching Stage 9A/9B without touching 9A)
# ---------------------------------------------------------------------------

# 435 MHz OFDM
OFDM_N_TTI = 742
OFDM_PILOT_SYM = 2
OFDM_PAYLOAD_SYM = 8
OFDM_PILOT_SCS = np.array(
    [13, 21, 29, 37, 45, 53, 61, 69, 77, 85, 93, 101, 109, 114], dtype=np.int64
)
OFDM_PILOT_TX = np.resize(
    0.7 * np.array([-1.0 - 1.0j, -1.0 + 1.0j, 1.0 - 1.0j, 1.0 + 1.0j], dtype=np.complex128),
    len(OFDM_PILOT_SCS),
)
OFDM_USED_SCS = np.array([k for k in range(13, 115) if k != 64], dtype=np.int64)
OFDM_GUARD_SCS = np.array(list(range(0, 6)) + list(range(122, 128)), dtype=np.int64)
OFDM_CARRIERS_4 = np.array([29, 45, 77, 93], dtype=np.int64)
OFDM_TRAIN_SPAN = (0, 340)
OFDM_CAL_SPAN = (340, 502)
OFDM_TEST_SPAN = (502, 742)
OFDM_BURST_SPAN = (655, 665)  # inclusive known burst span

# Pluto 850 MHz
PLUTO_SPS = 20
PLUTO_FRAME_SYMS = 126
PLUTO_FRAME_SAMPLES = PLUTO_SPS * PLUTO_FRAME_SYMS  # 2520
PLUTO_BARKER_13 = np.array([1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1], dtype=np.float64)
PLUTO_HEADER_26 = np.tile((0.707 + 0.707j) * PLUTO_BARKER_13, 2)
PLUTO_HEADER_21 = PLUTO_HEADER_26[:21].copy()
PLUTO_NEW_PILOT_IDX = np.array([6, 19], dtype=np.int64)
PLUTO_PAYLOAD_IDX = np.array([32, 54, 76, 98], dtype=np.int64)
PLUTO_TRAIN_SPAN = (0, 3360)
PLUTO_TEST_SPAN = (4800, 7040)
PLUTO_STRIDE = 4
PLUTO_REFINE_HORIZON = 19  # < 1 symbol causal local peak refinement

# CTTC X310
CTTC_FS_RX = 2_000_000.0
CTTC_FS_SYM = 500_000.0
CTTC_LOOP_SYMS = 500_000
CTTC_STRIDE = 1024
CTTC_TRAIN_SRC = (0, 160_000)
CTTC_TEST_SRC = (334_096, 455_000)
CTTC_OLD_PILOT_OFF = 0
CTTC_NEW_PILOT_OFFS = np.array([126, 127], dtype=np.int64)
CTTC_PAYLOAD_OFFS = np.array([135, 155, 175, 199], dtype=np.int64)
CTTC_ALL_OFFS = np.array([0, 126, 127, 135, 155, 175, 199], dtype=np.int64)
CTTC_CAUSAL_PREAMBLE_LEN_COARSE = 256
CTTC_CAUSAL_PREAMBLE_LEN_CFO = 16384
CTTC_CAUSAL_PREAMBLE_LEN_TIMING = 4096

# Controlled Digital Intervention pre-registered constants
CONTROLLED_PLUTO_CFO_OMEGA = 0.015  # rad/symbol on f+1 after symbol 0
CONTROLLED_CTTC_CFO_OMEGA = 0.012   # rad/symbol across packet after offset 0
CONTROLLED_OFDM_MAX_CLEAN_TTIS = 50
CONTROLLED_CONDITIONS_IQ = ("identity_sham", "phase_jump_pi", "cfo_ramp_pos", "cfo_ramp_neg")
CONTROLLED_CONDITIONS_OFDM = ("identity_sham", "collinear_pi_jump")

FORBIDDEN_VIEW_ATTRS = frozenset(
    {"truth", "ground_truth", "payoff", "labels", "labels_truth", "tx_payload", "source_bits"}
)


# ---------------------------------------------------------------------------
# Strict visible_view dataclasses (ZERO truth / future fields)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OfdmTtiView:
    """Strictly causal single-TTI view for 435 MHz OFDM replay."""

    capture_id: str
    tti: int
    split: str
    operator_version: str
    decision_cutoff: dict[str, int]
    pilot_scs: np.ndarray
    pilot_tx: np.ndarray
    rx_pilots: np.ndarray  # shape (14,), symbol 2 only
    causal_guard_sym02_var: float
    causal_guard_prior_tti_var: float
    rx_payload_sym8_used: np.ndarray  # shape (101,), symbol 8 active SCs
    used_scs: np.ndarray
    carriers_4_used_pos: np.ndarray


@dataclass(frozen=True)
class PlutoFramePairView:
    """Strictly causal frame-pair view for Pluto 850 MHz."""

    capture_id: str
    pair_id: str
    split: str
    sync_mode: str  # "causal_lock" or "offline_upper_bound"
    col_old: int
    col_new: int
    operator_version: str
    decision_cutoff: dict[str, int]
    lock_ok_old: bool
    lock_ok_new: bool
    start_old: int
    start_new: int
    lock_sample_index_old: int
    lock_sample_index_new: int
    first_payload_sample_index_new: int
    causal_lock_ok: bool
    causal_margin_samples: int
    lock_score_new: float
    header_tx_21: np.ndarray
    rx_old_hdr_21: np.ndarray
    new_pilot_indices: np.ndarray
    new_pilot_tx: np.ndarray
    rx_new_pilots: np.ndarray
    payload_indices: np.ndarray
    rx_new_payload: np.ndarray
    causal_old_hdr_resid_var: float


@dataclass(frozen=True)
class CttcPacketView:
    """Strictly causal packet view for CTTC X310 (no source_QPSK.dat or payload map)."""

    capture_id: str
    packet_id: str
    split: str
    sync_mode: str  # "causal_sync" or "offline_upper_bound"
    loop_id: int
    operator_version: str
    decision_cutoff: dict[str, int]
    rx_old_0: complex
    tx_old_0: complex
    rx_new_pilots: np.ndarray  # shape (2,) at offsets 126, 127
    tx_new_pilots: np.ndarray  # shape (2,) authorized protocol pilots only
    rx_payload: np.ndarray     # shape (4,) at offsets 135, 155, 175, 199
    payload_offsets: np.ndarray
    causal_silent_noise_var: float
    swapped_old_h0: complex    # deterministic within-capture donor h0 for swap control


def assert_view_clean(view: Any) -> None:
    """Runtime guard asserting a visible_view contains zero truth/payoff attributes."""
    names = {f.name for f in fields(view)}
    leaked = names & FORBIDDEN_VIEW_ATTRS
    if leaked:
        raise RuntimeError(f"CAUSAL ISOLATION VIOLATION: view contains forbidden fields {sorted(leaked)}")


# ---------------------------------------------------------------------------
# Cache resolution & 30-file SHA-256 verification
# ---------------------------------------------------------------------------


def resolve_data_cache(cli_arg: Path | str | None = None) -> Path:
    """Resolve raw SDR data cache directory from CLI arg or EMFF_DATA_CACHE."""
    raw = str(cli_arg) if cli_arg is not None else os.environ.get("EMFF_DATA_CACHE", "")
    if not raw.strip():
        raise ValueError("Missing SDR data cache: pass --data-cache or set EMFF_DATA_CACHE.")
    path = Path(raw).expanduser().resolve()
    if not path.is_dir():
        raise FileNotFoundError("SDR data cache directory does not exist.")
    return path


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(4 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_corpus_inputs(data_cache: Path) -> dict[str, Any]:
    """Verify all 30 raw SDR corpus files against read-only stage9a/inputs.json."""
    manifest = json.loads(INPUTS_MANIFEST_PATH.read_text(encoding="utf-8"))
    files = manifest["files"]
    verified = 0
    for entry in files:
        fpath = data_cache / entry["name"]
        if not fpath.is_file():
            raise FileNotFoundError(f"Missing SDR corpus file: {entry['name']}")
        if fpath.stat().st_size != int(entry["bytes"]):
            raise ValueError(
                f"Size mismatch for {entry['name']}: expected {entry['bytes']}, got {fpath.stat().st_size}"
            )
        digest = _sha256_file(fpath)
        if digest != entry["sha256"]:
            raise ValueError(f"SHA-256 mismatch for {entry['name']}")
        verified += 1
    return {
        "verified_files": verified,
        "manifest_sha256": _sha256_file(INPUTS_MANIFEST_PATH),
        "sources": manifest["sources"],
    }


def _opaque_id(tag: str, length: int = 16) -> str:
    return hashlib.sha256(tag.encode("utf-8")).hexdigest()[:length]


def _deterministic_derangement_order(ids: Sequence[str], salt: str) -> np.ndarray:
    """Deterministic single-cycle derangement (no fixed points) independent of truth."""
    n = len(ids)
    if n < 2:
        return np.arange(n, dtype=np.int64)
    keys = [hashlib.sha256(f"{salt}/{item}".encode("utf-8")).hexdigest() for item in ids]
    order = np.argsort(keys)
    perm = np.empty(n, dtype=np.int64)
    for pos in range(n):
        perm[order[pos]] = order[(pos + 1) % n]
    assert np.all(perm != np.arange(n))
    return perm


# ---------------------------------------------------------------------------
# 1. 435 MHz OFDM loader -> visible views & isolated truth
# ---------------------------------------------------------------------------


def _load_ofdm_raw(data_cache: Path) -> tuple[np.ndarray, np.ndarray, list[int]]:
    path = data_cache / "ofdm" / "ofdm_valset_4_8_sdr.pth"
    with zipfile.ZipFile(path) as zf:
        prefix = "ofdm_testset_4_8_sdr/data/"
        grid = np.stack(
            [np.frombuffer(zf.read(prefix + str(i)), "<c8").reshape(14, 128) for i in range(OFDM_N_TTI)]
        ).astype(np.complex128)
        labels = np.stack(
            [
                np.frombuffer(zf.read(prefix + str(i + OFDM_N_TTI)), "<f4").reshape(1400, 4)
                for i in range(OFDM_N_TTI)
            ]
        )
    if not np.all((labels == 0) | (labels == 1)):
        raise ValueError("OFDM labels must be strictly binary.")
    labels_i8 = labels.astype(np.int8)
    pilot_set = set(OFDM_PILOT_SCS.tolist())
    used_list = OFDM_USED_SCS.tolist()
    coords = [(s, k) for s in range(14) for k in used_list if s != OFDM_PILOT_SYM or k not in pilot_set]
    sym8_label_idx = [coords.index((OFDM_PAYLOAD_SYM, int(k))) for k in used_list]
    return grid, labels_i8, sym8_label_idx


def _ofdm_split_name(tti: int) -> str:
    if OFDM_TRAIN_SPAN[0] <= tti < OFDM_TRAIN_SPAN[1]:
        return "train"
    if OFDM_CAL_SPAN[0] <= tti < OFDM_CAL_SPAN[1]:
        return "cal"
    return "test"


def build_ofdm_views_and_truth(
    data_cache: Path,
) -> tuple[list[OfdmTtiView], dict[str, Any]]:
    """Build strictly causal per-TTI views (t=0..741) and isolated truth dict."""
    grid, labels_i8, sym8_label_idx = _load_ofdm_raw(data_cache)
    carriers_4_used_pos = np.array(
        [int(np.where(OFDM_USED_SCS == c)[0][0]) for c in OFDM_CARRIERS_4], dtype=np.int64
    )

    guard_sym02_vars = np.mean(np.abs(grid[:, :3, OFDM_GUARD_SCS]) ** 2, axis=(1, 2))
    guard_all_vars = np.mean(np.abs(grid[:, :, OFDM_GUARD_SCS]) ** 2, axis=(1, 2))

    views: list[OfdmTtiView] = []
    truth_by_tti: dict[str, dict[str, Any]] = {}

    for t in range(OFDM_N_TTI):
        prior_var = float(guard_all_vars[t - 1]) if t > 0 else float(guard_sym02_vars[0])
        v = OfdmTtiView(
            capture_id="ofdm_435",
            tti=int(t),
            split=_ofdm_split_name(t),
            operator_version="ofdm_causal_v1",
            decision_cutoff={"tti": int(t), "max_gating_symbol": OFDM_PILOT_SYM, "payload_symbol": OFDM_PAYLOAD_SYM},
            pilot_scs=OFDM_PILOT_SCS.copy(),
            pilot_tx=OFDM_PILOT_TX.copy(),
            rx_pilots=grid[t, OFDM_PILOT_SYM, OFDM_PILOT_SCS].copy(),
            causal_guard_sym02_var=float(guard_sym02_vars[t]),
            causal_guard_prior_tti_var=prior_var,
            rx_payload_sym8_used=grid[t, OFDM_PAYLOAD_SYM, OFDM_USED_SCS].copy(),
            used_scs=OFDM_USED_SCS.copy(),
            carriers_4_used_pos=carriers_4_used_pos.copy(),
        )
        assert_view_clean(v)
        views.append(v)

        bits_used_b0 = labels_i8[t, sym8_label_idx, 0].astype(int).tolist()
        bits_4car_b0 = [bits_used_b0[int(p)] for p in carriers_4_used_pos]
        truth_by_tti[str(t)] = {
            "tti": int(t),
            "split": _ofdm_split_name(t),
            "sym8_used_bit0": bits_used_b0,
            "sym8_4car_bit0": bits_4car_b0,
        }

    truth = {
        "capture_id": "ofdm_435",
        "used_scs": OFDM_USED_SCS.tolist(),
        "carriers_4": OFDM_CARRIERS_4.tolist(),
        "carriers_4_used_pos": carriers_4_used_pos.tolist(),
        "train_span": list(OFDM_TRAIN_SPAN),
        "cal_span": list(OFDM_CAL_SPAN),
        "test_span": list(OFDM_TEST_SPAN),
        "burst_span_inclusive": list(OFDM_BURST_SPAN),
        "by_tti": truth_by_tti,
    }
    return views, truth


# ---------------------------------------------------------------------------
# 2. Pluto 850 MHz loader -> causal lock vs offline x[:2920] upper bound
# ---------------------------------------------------------------------------


def _pluto_norm_corr_single(x: np.ndarray, start: int, hdr: np.ndarray, en_hdr: float) -> float:
    """Evaluate normalized matched-filter score at a single offset reading ONLY x[start + 20*(0..L-1)]."""
    taps = x[start + PLUTO_SPS * np.arange(len(hdr))]
    num = float(np.abs(np.vdot(hdr, taps)) ** 2)
    den = float(np.sum(taps.real**2 + taps.imag**2) * en_hdr)
    return num / max(den, 1e-30)


def calibrate_pluto_causal_threshold(rx_data: np.ndarray) -> dict[str, float]:
    """Calibrate causal preamble detection threshold strictly on Pluto train columns [0, 3360)."""
    en_hdr = float(np.vdot(PLUTO_HEADER_21, PLUTO_HEADER_21).real)
    train_cols = np.arange(PLUTO_TRAIN_SPAN[0], PLUTO_TRAIN_SPAN[1] - 1, PLUTO_STRIDE, dtype=np.int64)
    idx_grid = np.arange(PLUTO_FRAME_SAMPLES)[:, None] + PLUTO_SPS * np.arange(21)[None, :]
    peaks: list[float] = []
    bg_maxes: list[float] = []
    for f in train_cols:
        for col in (int(f), int(f + 1)):
            x = np.asarray(rx_data[:, col], dtype=np.complex128)
            win = x[idx_grid]
            corr = np.abs(win @ PLUTO_HEADER_21.conj()) ** 2
            en = np.sum(win.real**2 + win.imag**2, axis=1)
            nc = corr / np.maximum(en * en_hdr, 1e-30)
            pk = int(np.argmax(nc))
            peaks.append(float(nc[pk]))
            # Exclude main lobe modulo the 2520-sample Pluto frame repetition period
            offs = np.arange(len(nc))
            circ_dist = np.minimum((offs - pk) % PLUTO_FRAME_SAMPLES, (pk - offs) % PLUTO_FRAME_SAMPLES)
            mask = circ_dist > 30
            bg_maxes.append(float(np.max(nc[mask])))
    peak_min = float(min(peaks))
    bg_max = float(max(bg_maxes))
    tau = 0.5 * (peak_min + bg_max)
    return {
        "tau_lock": float(tau),
        "train_peak_min": peak_min,
        "train_peak_q01": float(np.quantile(peaks, 0.01)),
        "train_peak_median": float(np.median(peaks)),
        "train_bg_max": bg_max,
        "train_bg_q99": float(np.quantile(bg_maxes, 0.99)),
        "train_columns_used": int(len(peaks)),
    }


def pluto_causal_streaming_lock(
    x: np.ndarray,
    tau_lock: float,
    refine_horizon: int = PLUTO_REFINE_HORIZON,
) -> tuple[bool, int, int, float]:
    """Strict causal streaming preamble lock.

    Evaluates candidate start offsets s = 0, 1, ..., 2519 sequentially, reading ONLY
    samples up to ``s + 20 * 20 = s + 400``. On the FIRST offset ``s_trig`` where
    normalized correlation >= ``tau_lock``, refines strictly within
    ``[s_trig, s_trig + refine_horizon]`` and stops immediately.

    Returns ``(lock_ok, s_lock, lock_sample_index, score)`` where ``lock_sample_index``
    is the exact highest sample index ever read to produce ``s_lock``.
    """
    en_hdr = float(np.vdot(PLUTO_HEADER_21, PLUTO_HEADER_21).real)
    hdr_conj = PLUTO_HEADER_21.conj()
    offsets = PLUTO_SPS * np.arange(21, dtype=np.int64)
    s_trig: int | None = None

    # Stream in small 64-sample causal chunks so we stop immediately on trigger without reading future.
    chunk = 64
    for s0 in range(0, PLUTO_FRAME_SAMPLES, chunk):
        s1 = min(PLUTO_FRAME_SAMPLES, s0 + chunk)
        s_vec = np.arange(s0, s1, dtype=np.int64)
        win = x[s_vec[:, None] + offsets[None, :]]
        corr = np.abs(win @ hdr_conj) ** 2
        en = np.sum(win.real**2 + win.imag**2, axis=1)
        nc = corr / np.maximum(en * en_hdr, 1e-30)
        hits = np.where(nc >= tau_lock)[0]
        if len(hits) > 0:
            s_trig = int(s0 + int(hits[0]))
            break

    if s_trig is None:
        return False, -1, PLUTO_FRAME_SAMPLES + PLUTO_SPS * 20, 0.0

    s_end = min(len(x) - PLUTO_SPS * 20 - 1, s_trig + refine_horizon)
    s_ref = np.arange(s_trig, s_end + 1, dtype=np.int64)
    win_ref = x[s_ref[:, None] + offsets[None, :]]
    corr_ref = np.abs(win_ref @ hdr_conj) ** 2
    en_ref = np.sum(win_ref.real**2 + win_ref.imag**2, axis=1)
    nc_ref = corr_ref / np.maximum(en_ref * en_hdr, 1e-30)
    best_rel = int(np.argmax(nc_ref))
    s_lock = int(s_trig + best_rel)
    lock_sample_index = int(s_end + PLUTO_SPS * 20)
    return True, s_lock, lock_sample_index, float(nc_ref[best_rel])


def pluto_offline_lock_x2920(x: np.ndarray) -> tuple[bool, int, int, float]:
    """Legacy Stage 9B full-window ``x[:2920]`` argmax alignment (offline upper bound)."""
    en_hdr = float(np.vdot(PLUTO_HEADER_21, PLUTO_HEADER_21).real)
    sw = sliding_window_view(x[:2920].reshape(-1, PLUTO_SPS).T, 21, axis=1)
    corr = np.abs(sw @ PLUTO_HEADER_21.conj()) ** 2
    en = np.sum(sw.real**2 + sw.imag**2, axis=2)
    nc = (corr / np.maximum(en * en_hdr, 1e-30)).T.ravel()
    s_lock = int(np.argmax(nc))
    return True, s_lock, 2919, float(nc[s_lock])


def build_pluto_views_and_truth(
    data_cache: Path,
) -> tuple[dict[str, dict[str, list[PlutoFramePairView]]], dict[str, Any], dict[str, Any]]:
    """Build Pluto causal_lock & offline_upper_bound views, lock audit, and isolated truth."""
    from scipy.io import loadmat

    path = data_cache / "pluto" / "QPSKlink.mat"
    mat = loadmat(path, variable_names=["Rx_data", "Tx_data"])
    rx_data = mat["Rx_data"]
    tx_data = mat["Tx_data"]

    cal_info = calibrate_pluto_causal_threshold(rx_data)
    tau_lock = cal_info["tau_lock"]

    x_hdr_mat = np.column_stack([PLUTO_HEADER_21, np.ones(21, dtype=np.complex128)])
    pinv_hdr = np.linalg.pinv(x_hdr_mat)

    views_by_mode: dict[str, dict[str, list[PlutoFramePairView]]] = {
        "causal_lock": {"train": [], "test": []},
        "offline_upper_bound": {"train": [], "test": []},
    }
    truth_by_pair: dict[str, dict[str, Any]] = {}
    train_truth_bits_list: list[list[int]] = []

    lock_audit: dict[str, Any] = {
        "train_calibration": cal_info,
        "refine_horizon_samples": PLUTO_REFINE_HORIZON,
        "header_symbols_disclosed": 21,
        "first_scored_payload_symbol": int(PLUTO_PAYLOAD_IDX[0]),
        "last_scored_payload_symbol": int(PLUTO_PAYLOAD_IDX[-1]),
    }

    for split_name, (lo, hi) in (("train", PLUTO_TRAIN_SPAN), ("test", PLUTO_TEST_SPAN)):
        cols = np.arange(lo, hi - 1, PLUTO_STRIDE, dtype=np.int64)
        causal_locked = 0
        causal_strict_ok = 0
        causal_margins: list[int] = []
        exact_match_vs_offline = 0
        offline_lookahead_past_sym32 = 0
        offline_lookahead_past_sym98 = 0

        for f in cols:
            col_old = int(f)
            col_new = int(f + 1)
            pair_id = f"pluto_{split_name}_{col_old}_{col_new}"
            x_old = np.asarray(rx_data[:, col_old], dtype=np.complex128)
            x_new = np.asarray(rx_data[:, col_new], dtype=np.complex128)

            # Ground truth bits for symbols [32, 54, 76, 98] in frame f+1 (isolated!)
            bits_new = (tx_data[PLUTO_PAYLOAD_IDX, col_new].real > 0.0).astype(int).tolist()
            truth_by_pair[pair_id] = {
                "pair_id": pair_id,
                "split": split_name,
                "col_old": col_old,
                "col_new": col_new,
                "bits": bits_new,
            }
            if split_name == "train":
                train_truth_bits_list.append(bits_new)

            locks: dict[str, tuple[tuple[bool, int, int, float], tuple[bool, int, int, float]]] = {
                "causal_lock": (
                    pluto_causal_streaming_lock(x_old, tau_lock, PLUTO_REFINE_HORIZON),
                    pluto_causal_streaming_lock(x_new, tau_lock, PLUTO_REFINE_HORIZON),
                ),
                "offline_upper_bound": (
                    pluto_offline_lock_x2920(x_old),
                    pluto_offline_lock_x2920(x_new),
                ),
            }

            c_ok_new, c_s_new, c_ls_new, _ = locks["causal_lock"][1]
            _, o_s_new, o_ls_new, _ = locks["offline_upper_bound"][1]
            if c_ok_new:
                causal_locked += 1
                first_pay_c = c_s_new + PLUTO_SPS * int(PLUTO_PAYLOAD_IDX[0])
                if c_ls_new < first_pay_c:
                    causal_strict_ok += 1
                causal_margins.append(int(first_pay_c - c_ls_new))
                if c_s_new == o_s_new:
                    exact_match_vs_offline += 1
            if o_ls_new >= o_s_new + PLUTO_SPS * int(PLUTO_PAYLOAD_IDX[0]):
                offline_lookahead_past_sym32 += 1
            if o_ls_new >= o_s_new + PLUTO_SPS * int(PLUTO_PAYLOAD_IDX[-1]):
                offline_lookahead_past_sym98 += 1

            for mode_name, ((ok_o, s_o, ls_o, _), (ok_n, s_n, ls_n, sc_n)) in locks.items():
                if ok_o and s_o >= 0:
                    hdr_old_rx = x_old[s_o + PLUTO_SPS * np.arange(21)]
                    w_old = pinv_hdr @ hdr_old_rx
                    rv_old = float(np.mean(np.abs(hdr_old_rx - x_hdr_mat @ w_old) ** 2))
                else:
                    hdr_old_rx = np.zeros(21, dtype=np.complex128)
                    rv_old = 1.0

                if ok_n and s_n >= 0:
                    rx_pil = x_new[s_n + PLUTO_SPS * PLUTO_NEW_PILOT_IDX]
                    rx_pay = x_new[s_n + PLUTO_SPS * PLUTO_PAYLOAD_IDX]
                    first_pay_samp = int(s_n + PLUTO_SPS * int(PLUTO_PAYLOAD_IDX[0]))
                    last_pilot_samp = int(s_n + PLUTO_SPS * int(PLUTO_NEW_PILOT_IDX[-1]))
                else:
                    rx_pil = np.zeros(len(PLUTO_NEW_PILOT_IDX), dtype=np.complex128)
                    rx_pay = np.zeros(len(PLUTO_PAYLOAD_IDX), dtype=np.complex128)
                    first_pay_samp = -1
                    last_pilot_samp = -1

                margin = int(first_pay_samp - ls_n) if (ok_n and first_pay_samp >= 0) else -1
                strict_ok = bool(ok_n and ls_n < first_pay_samp)
                v = PlutoFramePairView(
                    capture_id="pluto_850",
                    pair_id=pair_id,
                    split=split_name,
                    sync_mode=mode_name,
                    col_old=col_old,
                    col_new=col_new,
                    operator_version=f"pluto_{mode_name}_v1",
                    decision_cutoff={
                        "col_old": col_old,
                        "col_new": col_new,
                        "lock_sample_index_new": int(ls_n),
                        "last_pilot_sample_index_new": int(last_pilot_samp),
                        "first_payload_sample_index_new": int(first_pay_samp),
                    },
                    lock_ok_old=bool(ok_o),
                    lock_ok_new=bool(ok_n),
                    start_old=int(s_o),
                    start_new=int(s_n),
                    lock_sample_index_old=int(ls_o),
                    lock_sample_index_new=int(ls_n),
                    first_payload_sample_index_new=int(first_pay_samp),
                    causal_lock_ok=strict_ok,
                    causal_margin_samples=margin,
                    lock_score_new=float(sc_n),
                    header_tx_21=PLUTO_HEADER_21.copy(),
                    rx_old_hdr_21=hdr_old_rx.copy(),
                    new_pilot_indices=PLUTO_NEW_PILOT_IDX.copy(),
                    new_pilot_tx=PLUTO_HEADER_26[PLUTO_NEW_PILOT_IDX].copy(),
                    rx_new_pilots=rx_pil.copy(),
                    payload_indices=PLUTO_PAYLOAD_IDX.copy(),
                    rx_new_payload=rx_pay.copy(),
                    causal_old_hdr_resid_var=rv_old,
                )
                assert_view_clean(v)
                views_by_mode[mode_name][split_name].append(v)

        n_pairs = int(len(cols))
        lock_audit[split_name] = {
            "n_pairs": n_pairs,
            "causal_locked": causal_locked,
            "causal_strict_ok": causal_strict_ok,
            "causal_strict_ok_rate": float(causal_strict_ok / max(n_pairs, 1)),
            "causal_margin_min_samples": int(min(causal_margins)) if causal_margins else -1,
            "causal_margin_median_samples": float(np.median(causal_margins)) if causal_margins else -1.0,
            "causal_margin_max_samples": int(max(causal_margins)) if causal_margins else -1,
            "exact_match_vs_offline": exact_match_vs_offline,
            "offline_x2920_lookahead_past_sym32_count": offline_lookahead_past_sym32,
            "offline_x2920_lookahead_past_sym32_rate": float(offline_lookahead_past_sym32 / max(n_pairs, 1)),
            "offline_x2920_lookahead_past_sym98_count": offline_lookahead_past_sym98,
            "offline_x2920_lookahead_past_sym98_rate": float(offline_lookahead_past_sym98 / max(n_pairs, 1)),
        }

    # Train-only Laplace-smoothed position prior (disclosed as train-split statistic for position-prior control)
    train_arr = np.asarray(train_truth_bits_list, dtype=np.float64)
    pos_prior_train = ((np.sum(train_arr, axis=0) + 1.0) / (len(train_arr) + 2.0)).tolist()
    lock_audit["train_position_prior_p1"] = [float(p) for p in pos_prior_train]

    truth = {
        "capture_id": "pluto_850",
        "payload_indices": PLUTO_PAYLOAD_IDX.tolist(),
        "train_position_prior_p1": [float(p) for p in pos_prior_train],
        "by_pair": truth_by_pair,
    }
    return views_by_mode, lock_audit, truth


# ---------------------------------------------------------------------------
# 3. CTTC X310 loader -> strict causal sync calibration vs offline anchors
# ---------------------------------------------------------------------------


def _silent_prefix_noise_var(file_path: Path) -> float:
    """Strictly causal pre-transmission noise floor from t in [0.10s, 0.85s] (200k..1.7M)."""
    y = np.memmap(file_path, dtype="<c8", mode="r")
    blk_len = 20_000
    pwrs = [float(np.mean(np.abs(y[bi * blk_len : (bi + 1) * blk_len]) ** 2)) for bi in range(10, 85)]
    med_p = float(np.median(np.sort(pwrs)[:45]))
    good = [p for p in pwrs if 0.7 * med_p <= p <= 1.3 * med_p]
    del y
    return float(np.mean(good)) if good else med_p


def _parabolic_peak(ym1: float, y0: float, yp1: float) -> float:
    denom = ym1 - 2.0 * y0 + yp1
    if abs(denom) < 1e-30:
        return 0.0
    return float(np.clip(0.5 * (ym1 - yp1) / denom, -0.5, 0.5))


def calibrate_cttc_causal_sync(data_cache: Path) -> dict[str, dict[str, Any]]:
    """Calibrate (bit_alignment, base, sps_eff) strictly from train_loops 0..3 & train preamble [0, 16384).

    Audit note: ``stage9a/routing_anchors.json`` was generated using 5 checkpoints at
    t = 2, 4, 6, 8, 10 s, touching test-future samples (test_loops begin at t ~ 6.2-6.7 s).
    This function touches ONLY samples strictly prior to test_loops (max t <= 5.05 s)
    and ONLY train-split source symbols [0, 16384) inside CTTC_TRAIN_SRC = [0, 160000).
    """
    work = data_cache / "cttc" / "work"
    bits = np.fromfile(work / "sources" / "source_QPSK.dat", dtype=np.uint8).astype(np.int8)
    syms_even = ((1 - 2 * bits[::2]) + 1j * (1 - 2 * bits[1::2])) / math.sqrt(2.0)
    syms_odd = ((1 - 2 * np.roll(bits, -1)[::2]) + 1j * (1 - 2 * np.roll(bits, -1)[1::2])) / math.sqrt(2.0)
    offline_anchors = json.loads(OFFLINE_ANCHORS_PATH.read_text(encoding="utf-8"))

    l_c = CTTC_CAUSAL_PREAMBLE_LEN_COARSE
    s_start = 2_900_000
    n_sym_win = 505_000
    nfft = 1 << 19
    cfo_grid = np.array([-1500.0, -750.0, 0.0, 750.0, 1500.0], dtype=np.float64)
    n_c = np.arange(l_c, dtype=np.float64)

    ref_ffts: dict[tuple[int, float], np.ndarray] = {}
    for al_id, pre in ((0, syms_even[:l_c]), (1, syms_odd[:l_c])):
        for cfo in cfo_grid:
            ref_rot = (pre * np.exp(2j * math.pi * float(cfo) * n_c / CTTC_FS_SYM)).astype(np.complex64)
            ref_ffts[(al_id, float(cfo))] = np.conj(np.fft.fft(ref_rot, n=nfft))

    cal_results: dict[str, dict[str, Any]] = {}
    for off in offline_anchors:
        cid = off["capture_id"]
        rx_path = work / "data" / cid / "file_2.dat"
        y = np.memmap(rx_path, dtype="<c8", mode="r")
        n_samples = len(y)

        off_sps = float(off["sps_eff"])
        off_base = float(off["anchor_rx_pos"]) - float(off["anchor_src_sym"]) * off_sps
        while off_base < 2_900_000.0:
            off_base += float(CTTC_LOOP_SYMS) * off_sps
        n_loops_off = int((n_samples - off_base) // (float(CTTC_LOOP_SYMS) * off_sps))
        train_loops_count = n_loops_off // 2  # 4 on all 9 captures

        best = (-1.0, 0, 0, 0, 0.0)
        for ph in range(4):
            seg = np.asarray(y[s_start + ph : s_start + ph + 4 * n_sym_win : 4], dtype=np.complex64)
            f_seg = np.fft.fft(seg, n=nfft)
            for al_id in (0, 1):
                for cfo in cfo_grid:
                    corr = np.fft.ifft(f_seg * ref_ffts[(al_id, float(cfo))])[: n_sym_win - l_c]
                    mag = np.abs(corr)
                    idx_m = int(np.argmax(mag))
                    p_loc = float(np.linalg.norm(seg[idx_m : idx_m + l_c]))
                    sc = float(mag[idx_m]) / (p_loc * math.sqrt(l_c) + 1e-30)
                    if sc > best[0]:
                        best = (sc, al_id, ph, idx_m, float(cfo))

        sc0, al0, ph0, idx0, cfo0 = best
        pre_ref = syms_even if al0 == 0 else syms_odd
        lock_pos: list[float] = []
        cfo_ml_list: list[float] = []
        ls_cfo = CTTC_CAUSAL_PREAMBLE_LEN_CFO
        l_tim = CTTC_CAUSAL_PREAMBLE_LEN_TIMING
        n_tim = np.arange(l_tim, dtype=np.float64)

        for lp in range(train_loops_count):
            est = s_start + ph0 + 4 * idx0 + lp * 2_000_000
            ql = np.asarray(y[est : est + 4 * ls_cfo : 4], dtype=np.complex128)
            z = ql * np.conj(pre_ref[:ls_cfo])
            nfft_z = 131072
            sz = np.abs(np.fft.fft(z * np.hanning(ls_cfo), n=nfft_z))
            fz = np.fft.fftfreq(nfft_z, d=1.0 / CTTC_FS_SYM)
            cfo_ml = float(fz[int(np.argmax(sz))])
            cfo_ml_list.append(cfo_ml)

            taps = np.empty(17, dtype=np.float64)
            for ti, dt in enumerate(range(-8, 9)):
                qt = np.asarray(y[est + dt : est + dt + 4 * l_tim : 4], dtype=np.complex128)
                qt = qt * np.exp(-2j * math.pi * cfo_ml * n_tim / CTTC_FS_SYM)
                taps[ti] = abs(np.mean(qt * np.conj(pre_ref[:l_tim])))
            pt = int(np.argmax(taps))
            fdt = _parabolic_peak(float(taps[pt - 1]), float(taps[pt]), float(taps[pt + 1])) if 0 < pt < 16 else 0.0
            lock_pos.append(float(est + (pt - 8)) + fdt)

        lps_x = np.arange(train_loops_count, dtype=np.float64) * float(CTTC_LOOP_SYMS)
        slope, intercept = np.polyfit(lps_x, np.array(lock_pos, dtype=np.float64), 1)
        causal_sps = float(slope)
        causal_base = float(intercept)
        n_loops_causal = int((n_samples - causal_base) // (float(CTTC_LOOP_SYMS) * causal_sps))
        cal_max_sample = int(math.ceil(lock_pos[-1])) + 4 * ls_cfo + 16
        test_start_sample_causal = int(
            math.floor(causal_base + (train_loops_count * float(CTTC_LOOP_SYMS) + float(CTTC_TEST_SRC[0])) * causal_sps)
        )
        test_start_sample_off = int(
            math.floor(off_base + (train_loops_count * float(CTTC_LOOP_SYMS) + float(CTTC_TEST_SRC[0])) * off_sps)
        )
        last_test_loop = n_loops_off - 1
        end_pos_causal = causal_base + (last_test_loop * float(CTTC_LOOP_SYMS) + float(CTTC_TEST_SRC[1])) * causal_sps
        end_pos_off = off_base + (last_test_loop * float(CTTC_LOOP_SYMS) + float(CTTC_TEST_SRC[1])) * off_sps

        del y
        cal_results[cid] = {
            "capture_id": cid,
            "causal_bit_alignment": int(al0),
            "offline_bit_alignment": int(off["bit_alignment"]),
            "bit_alignment_match": bool(int(al0) == int(off["bit_alignment"])),
            "coarse_lock_corr": float(sc0),
            "coarse_cfo_hz": float(cfo0),
            "causal_train_cfo_median_hz": float(np.median(cfo_ml_list)),
            "causal_base": causal_base,
            "causal_sps_eff": causal_sps,
            "causal_n_loops": n_loops_causal,
            "offline_base": off_base,
            "offline_sps_eff": off_sps,
            "offline_n_loops": n_loops_off,
            "causal_cal_max_sample": cal_max_sample,
            "causal_cal_max_time_sec": float(cal_max_sample / CTTC_FS_RX),
            "test_start_sample": test_start_sample_causal,
            "test_start_time_sec": float(test_start_sample_causal / CTTC_FS_RX),
            "offline_test_start_sample": test_start_sample_off,
            "strictly_causal_sync": bool(cal_max_sample < test_start_sample_causal),
            "offline_anchor_touches_test_future": True,
            "offline_anchor_checkpoints_sec": [2.0, 4.0, 6.0, 8.0, 10.0],
            "base_diff_samples": float(causal_base - off_base),
            "test_end_timing_diff_samples": float(end_pos_causal - end_pos_off),
            "sps_diff_ppm": float((causal_sps - off_sps) / 4.0 * 1e6),
        }
    return cal_results


def build_cttc_views_and_truth(
    data_cache: Path,
) -> tuple[dict[str, dict[str, dict[str, list[CttcPacketView]]]], dict[str, dict[str, Any]], dict[str, Any]]:
    """Build CTTC views for both causal_sync (primary) & offline_upper_bound, plus isolated truth."""
    work = data_cache / "cttc" / "work"
    bits = np.fromfile(work / "sources" / "source_QPSK.dat", dtype=np.uint8).astype(np.int8)
    sync_audit = calibrate_cttc_causal_sync(data_cache)
    offline_anchors = json.loads(OFFLINE_ANCHORS_PATH.read_text(encoding="utf-8"))

    views_by_mode: dict[str, dict[str, dict[str, list[CttcPacketView]]]] = {
        "causal_sync": {},
        "offline_upper_bound": {},
    }
    truth_by_capture: dict[str, dict[str, Any]] = {}

    for off in offline_anchors:
        cid = off["capture_id"]
        audit = sync_audit[cid]
        rx_path = work / "data" / cid / "file_2.dat"
        sil_var = _silent_prefix_noise_var(rx_path)
        audit["silent_prefix_noise_var"] = float(sil_var)

        y = np.memmap(rx_path, dtype="<c8", mode="r")
        al_c = int(audit["causal_bit_alignment"])
        al_o = int(audit["offline_bit_alignment"])
        if al_c != al_o:
            raise RuntimeError(f"Causal bit_alignment mismatch for {cid}: {al_c} != {al_o}")

        src_bits = np.roll(bits, -al_o)
        syms = ((1 - 2 * src_bits[::2]) + 1j * (1 - 2 * src_bits[1::2])) / math.sqrt(2.0)

        n_loops = int(audit["causal_n_loops"])
        train_loops = np.arange(0, n_loops // 2, dtype=np.int64)
        test_loops = np.arange(n_loops // 2, n_loops, dtype=np.int64)
        assert set(train_loops.tolist()).isdisjoint(test_loops.tolist())
        assert CTTC_TRAIN_SRC[1] + 4096 <= CTTC_TEST_SRC[0]

        views_by_mode["causal_sync"][cid] = {"train": [], "test": []}
        views_by_mode["offline_upper_bound"][cid] = {"train": [], "test": []}
        truth_packets: dict[str, dict[str, Any]] = {}

        mode_specs = (
            ("causal_sync", float(audit["causal_base"]), float(audit["causal_sps_eff"])),
            ("offline_upper_bound", float(audit["offline_base"]), float(audit["offline_sps_eff"])),
        )

        for split_name, lps, (lo, hi) in (
            ("train", train_loops, CTTC_TRAIN_SRC),
            ("test", test_loops, CTTC_TEST_SRC),
        ):
            starts = np.arange(lo + 128, hi - 256, CTTC_STRIDE, dtype=np.int64)
            loop_arr = np.repeat(lps, len(starts))
            start_arr = np.tile(starts, len(lps))
            pkt_ids = [f"{cid}_{split_name}_L{int(lp)}_S{int(st)}" for lp, st in zip(loop_arr, start_arr)]
            swap_perm = _deterministic_derangement_order(pkt_ids, f"stage10-cttc-swap/{cid}/{split_name}")

            k_mat = start_arr[:, None] + CTTC_ALL_OFFS[None, :]
            tx_mat = syms[k_mat]

            # Record isolated ground truth once per packet (invariant to receiver sync mode)
            for row_i, pid in enumerate(pkt_ids):
                truth_packets[pid] = {
                    "packet_id": pid,
                    "capture_id": cid,
                    "split": split_name,
                    "loop_id": int(loop_arr[row_i]),
                    "bits": (tx_mat[row_i, 3:].real > 0.0).astype(int).tolist(),
                }

            for mode_name, base_pos, sps_val in mode_specs:
                positions = base_pos + (loop_arr[:, None] * float(CTTC_LOOP_SYMS) + k_mat) * sps_val
                idx = positions.astype(np.int64)
                frac = positions - idx
                samples = (1.0 - frac) * y[idx] + frac * y[idx + 1]
                h0_all = samples[:, 0] / tx_mat[:, 0]
                cutoff_samples = np.ceil(positions[:, 2]).astype(np.int64) + 1  # after offset 127 interpolation

                for row_i, pid in enumerate(pkt_ids):
                    donor_i = int(swap_perm[row_i])
                    v = CttcPacketView(
                        capture_id=cid,
                        packet_id=pid,
                        split=split_name,
                        sync_mode=mode_name,
                        loop_id=int(loop_arr[row_i]),
                        operator_version=f"cttc_{mode_name}_v1",
                        decision_cutoff={
                            "loop_id": int(loop_arr[row_i]),
                            "last_pilot_sample": int(cutoff_samples[row_i]),
                            "first_payload_sample": int(math.floor(positions[row_i, 3])),
                        },
                        rx_old_0=complex(samples[row_i, 0]),
                        tx_old_0=complex(tx_mat[row_i, 0]),
                        rx_new_pilots=samples[row_i, 1:3].copy(),
                        tx_new_pilots=tx_mat[row_i, 1:3].copy(),
                        rx_payload=samples[row_i, 3:].copy(),
                        payload_offsets=CTTC_PAYLOAD_OFFS.copy(),
                        causal_silent_noise_var=float(sil_var),
                        swapped_old_h0=complex(h0_all[donor_i]),
                    )
                    assert_view_clean(v)
                    views_by_mode[mode_name][cid][split_name].append(v)

        del y
        truth_by_capture[cid] = {
            "capture_id": cid,
            "bit_alignment": al_o,
            "n_loops": n_loops,
            "train_loops": train_loops.tolist(),
            "test_loops": test_loops.tolist(),
            "packets": truth_packets,
        }

    truth = {
        "captures": [off["capture_id"] for off in offline_anchors],
        "payload_offsets": CTTC_PAYLOAD_OFFS.tolist(),
        "by_capture": truth_by_capture,
    }
    return views_by_mode, sync_audit, truth


# ---------------------------------------------------------------------------
# 4. Controlled Digital Intervention Arm (Physically Separate from Natural Arm)
# ---------------------------------------------------------------------------


def build_controlled_views(
    ofdm_views: Sequence[OfdmTtiView],
    pluto_causal_test: Sequence[PlutoFramePairView],
    cttc_causal_test_by_cap: Mapping[str, Sequence[CttcPacketView]],
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Build physically separate controlled digital-replay views paired by mother record.

    Applies pre-registered deterministic phase-jump and CFO-ramp perturbations paired
    with ``identity_sham`` on copies of the exact same test mother records, reusing
    each mother record's real payload ground truth.

    Physical caveat (explicitly recorded in manifest):
    Time-domain CFO multiplication ``x[n] -> x[n] exp(j omega n)`` corresponds in the
    DFT frequency domain to ``F D_phi F*``, which introduces inter-carrier interference
    (ICI) rather than independent diagonal per-bin scaling.
    """
    # A. Pluto controlled views (all 560 causal test mother records x 4 conditions)
    pluto_ctrl: dict[str, list[PlutoFramePairView]] = {c: [] for c in CONTROLLED_CONDITIONS_IQ}
    for v in pluto_causal_test:
        for cond in CONTROLLED_CONDITIONS_IQ:
            if cond == "identity_sham":
                pil_rot = np.ones(len(v.new_pilot_indices), dtype=np.complex128)
                pay_rot = np.ones(len(v.payload_indices), dtype=np.complex128)
            elif cond == "phase_jump_pi":
                # Pure carrier phase jump of +pi on frame f+1 (after old frame f)
                pil_rot = np.full(len(v.new_pilot_indices), -1.0 + 0.0j, dtype=np.complex128)
                pay_rot = np.full(len(v.payload_indices), -1.0 + 0.0j, dtype=np.complex128)
            elif cond == "cfo_ramp_pos":
                # Time-domain CFO ramp exp(+j omega * n) on frame f+1 relative to symbol 0
                pil_rot = np.exp(1j * CONTROLLED_PLUTO_CFO_OMEGA * v.new_pilot_indices.astype(np.float64))
                pay_rot = np.exp(1j * CONTROLLED_PLUTO_CFO_OMEGA * v.payload_indices.astype(np.float64))
            elif cond == "cfo_ramp_neg":
                pil_rot = np.exp(-1j * CONTROLLED_PLUTO_CFO_OMEGA * v.new_pilot_indices.astype(np.float64))
                pay_rot = np.exp(-1j * CONTROLLED_PLUTO_CFO_OMEGA * v.payload_indices.astype(np.float64))
            else:
                raise ValueError(f"Unknown condition: {cond}")

            cv = PlutoFramePairView(
                capture_id=v.capture_id,
                pair_id=v.pair_id,  # mother_record_id preserved for exact 1-to-1 pairing
                split="controlled_test",
                sync_mode=f"controlled_{cond}",
                col_old=v.col_old,
                col_new=v.col_new,
                operator_version=f"pluto_ctrl_{cond}_v1",
                decision_cutoff=dict(v.decision_cutoff),
                lock_ok_old=v.lock_ok_old,
                lock_ok_new=v.lock_ok_new,
                start_old=v.start_old,
                start_new=v.start_new,
                lock_sample_index_old=v.lock_sample_index_old,
                lock_sample_index_new=v.lock_sample_index_new,
                first_payload_sample_index_new=v.first_payload_sample_index_new,
                causal_lock_ok=v.causal_lock_ok,
                causal_margin_samples=v.causal_margin_samples,
                lock_score_new=v.lock_score_new,
                header_tx_21=v.header_tx_21.copy(),
                rx_old_hdr_21=v.rx_old_hdr_21.copy(),
                new_pilot_indices=v.new_pilot_indices.copy(),
                new_pilot_tx=v.new_pilot_tx.copy(),
                rx_new_pilots=(v.rx_new_pilots * pil_rot).copy(),
                payload_indices=v.payload_indices.copy(),
                rx_new_payload=(v.rx_new_payload * pay_rot).copy(),
                causal_old_hdr_resid_var=v.causal_old_hdr_resid_var,
            )
            assert_view_clean(cv)
            pluto_ctrl[cond].append(cv)

    # B. CTTC controlled views (deterministic even-stride mother subset across ALL 9 captures x 4 conditions)
    # Using stride-2 over each capture's causal test packets gives 2,242 mother records across all 9 captures
    # (236 or 295 per capture), keeping emit JSONL compact while preserving full 9-capture balance.
    cttc_ctrl: dict[str, dict[str, list[CttcPacketView]]] = {c: {} for c in CONTROLLED_CONDITIONS_IQ}
    cttc_mother_counts: dict[str, int] = {}
    for cid, pkts in cttc_causal_test_by_cap.items():
        mothers = list(pkts[::2])
        cttc_mother_counts[cid] = len(mothers)
        for cond in CONTROLLED_CONDITIONS_IQ:
            cttc_ctrl[cond][cid] = []
        for v in mothers:
            for cond in CONTROLLED_CONDITIONS_IQ:
                if cond == "identity_sham":
                    pil_rot = np.ones(2, dtype=np.complex128)
                    pay_rot = np.ones(len(v.payload_offsets), dtype=np.complex128)
                elif cond == "phase_jump_pi":
                    # Step phase jump +pi injected between old offset 0 and new offsets 126, 127
                    pil_rot = np.full(2, -1.0 + 0.0j, dtype=np.complex128)
                    pay_rot = np.full(len(v.payload_offsets), -1.0 + 0.0j, dtype=np.complex128)
                elif cond == "cfo_ramp_pos":
                    pil_rot = np.exp(1j * CONTROLLED_CTTC_CFO_OMEGA * CTTC_NEW_PILOT_OFFS.astype(np.float64))
                    pay_rot = np.exp(1j * CONTROLLED_CTTC_CFO_OMEGA * v.payload_offsets.astype(np.float64))
                elif cond == "cfo_ramp_neg":
                    pil_rot = np.exp(-1j * CONTROLLED_CTTC_CFO_OMEGA * CTTC_NEW_PILOT_OFFS.astype(np.float64))
                    pay_rot = np.exp(-1j * CONTROLLED_CTTC_CFO_OMEGA * v.payload_offsets.astype(np.float64))
                else:
                    raise ValueError(f"Unknown condition: {cond}")

                cv = CttcPacketView(
                    capture_id=v.capture_id,
                    packet_id=v.packet_id,  # mother_record_id preserved
                    split="controlled_test",
                    sync_mode=f"controlled_{cond}",
                    loop_id=v.loop_id,
                    operator_version=f"cttc_ctrl_{cond}_v1",
                    decision_cutoff=dict(v.decision_cutoff),
                    rx_old_0=v.rx_old_0,
                    tx_old_0=v.tx_old_0,
                    rx_new_pilots=(v.rx_new_pilots * pil_rot).copy(),
                    tx_new_pilots=v.tx_new_pilots.copy(),
                    rx_payload=(v.rx_payload * pay_rot).copy(),
                    payload_offsets=v.payload_offsets.copy(),
                    causal_silent_noise_var=v.causal_silent_noise_var,
                    swapped_old_h0=v.swapped_old_h0,
                )
                assert_view_clean(cv)
                cttc_ctrl[cond][cid].append(cv)

    # C. OFDM controlled collinear pi-jump audit on clean pre-burst test TTIs (502..654)
    # Demonstrates Q == 0 identically under whole-band collinear phase jump while gain_innov catches 100%.
    clean_preburst: list[OfdmTtiView] = []
    for v in ofdm_views:
        if 505 <= v.tti <= 650:
            h = v.rx_pilots / v.pilot_tx
            a = np.interp(v.pilot_scs[1::2], v.pilot_scs[::2], h[::2])
            b = np.interp(v.pilot_scs[::2], v.pilot_scs[1::2], h[1::2])
            eo = float((np.sum(np.abs(a - h[1::2]) ** 2) + np.sum(np.abs(b - h[::2]) ** 2)) / max(float(np.sum(np.abs(h) ** 2)), 1e-18))
            if eo < 0.15:
                clean_preburst.append(v)
        if len(clean_preburst) >= CONTROLLED_OFDM_MAX_CLEAN_TTIS:
            break

    ofdm_ctrl: dict[str, list[tuple[OfdmTtiView, OfdmTtiView, OfdmTtiView]]] = {
        c: [] for c in CONTROLLED_CONDITIONS_OFDM
    }
    for v in clean_preburst:
        prev_v = ofdm_views[v.tti - 1]
        for cond in CONTROLLED_CONDITIONS_OFDM:
            rot = (-1.0 + 0.0j) if cond == "collinear_pi_jump" else (1.0 + 0.0j)
            cv = OfdmTtiView(
                capture_id=v.capture_id,
                tti=v.tti,
                split="controlled_test",
                operator_version="ofdm_ctrl_blind_v1",
                decision_cutoff=dict(v.decision_cutoff),
                pilot_scs=v.pilot_scs.copy(),
                pilot_tx=v.pilot_tx.copy(),
                rx_pilots=(v.rx_pilots * rot).copy(),
                causal_guard_sym02_var=v.causal_guard_sym02_var,
                causal_guard_prior_tti_var=v.causal_guard_prior_tti_var,
                rx_payload_sym8_used=(v.rx_payload_sym8_used * rot).copy(),
                used_scs=v.used_scs.copy(),
                carriers_4_used_pos=v.carriers_4_used_pos.copy(),
            )
            assert_view_clean(cv)
            # Pass (prev_tti_view, pre_jump_ref_view, observed_view) strictly blindly
            ofdm_ctrl[cond].append((prev_v, v, cv))

    controlled_manifest = {
        "schema_version": "stage10.sdr.controlled_manifest.v1",
        "arm": "controlled_digital_intervention",
        "physically_separated_from_natural_arm": True,
        "physical_ici_caveat": (
            "Time-domain CFO multiplication x[n] -> x[n] * exp(j * phi[n]) corresponds in the "
            "frequency domain to the dense operator F D_phi F*, which generally produces "
            "inter-carrier interference (ICI) and is NEVER claimed to be independent per-bin scaling. "
            "Controlled results are digital intervention replays paired 1-to-1 by mother_record_id "
            "against identity_sham, reusing real payload ground truth."
        ),
        "pluto": {
            "mother_record_count": len(pluto_causal_test),
            "conditions": list(CONTROLLED_CONDITIONS_IQ),
            "cfo_omega_rad_per_sym": CONTROLLED_PLUTO_CFO_OMEGA,
            "phase_jump_rad": math.pi,
        },
        "cttc": {
            "captures": list(cttc_mother_counts.keys()),
            "mother_record_count_per_capture": cttc_mother_counts,
            "mother_record_count_total": int(sum(cttc_mother_counts.values())),
            "conditions": list(CONTROLLED_CONDITIONS_IQ),
            "cfo_omega_rad_per_sym": CONTROLLED_CTTC_CFO_OMEGA,
            "phase_jump_rad": math.pi,
        },
        "ofdm_collinear_audit": {
            "mother_tti_count": len(clean_preburst),
            "mother_ttis": [int(v.tti) for v in clean_preburst],
            "conditions": list(CONTROLLED_CONDITIONS_OFDM),
            "phase_jump_rad": math.pi,
            "purpose": "Verify Q == 0 blind spot for collinear whole-band phase jumps is caught 100% by explicit complex gain innovation.",
        },
    }

    controlled_views = {
        "pluto": pluto_ctrl,
        "cttc": cttc_ctrl,
        "ofdm": ofdm_ctrl,
    }
    return controlled_views, controlled_manifest
