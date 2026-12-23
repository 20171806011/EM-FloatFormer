"""Pure-CPU DSP, Calibration, Anti-Shortcut & Waveform Primitives for PB-v2 / LV5-ANG-v1.

This module implements the standalone mathematical and algorithmic primitives
for the PB-v2 archive-replay design and the pre-registered LV5-ANG-v1 single-coax
protocol without modifying frozen Stage 21 archives or requiring the raw 4 GB
IQ binary cache.

Provenance tags:
  - Archive replay design: HISTORICAL_OFFLINE_ARCHIVE / ARCHIVE_REPLAY
  - Single-coax protocol: PRE_REGISTERED_NOT_YET_COLLECTED (CONTROLLED_CABLED_RF)
  - Shielded OTA status: FRESH_SHIELDED_OTA_8_4_8_PENDING
  - Energy accounting: ZERO_FABRICATED_JOULES = true
"""

from __future__ import annotations

import math
from typing import Any

import numpy as np
from scipy.stats import rankdata

SEC83_FIXED_BIN_EDGES: tuple[float, ...] = (0.0, 0.05, 0.15, 0.30, 0.50, 0.75, 1.0, 1.5, 2.0)
TRIANGLES_K4: tuple[tuple[int, int, int], ...] = (
    (0, 1, 2),
    (0, 1, 3),
    (0, 2, 3),
    (1, 2, 3),
)
QPSK_CONSTELLATION: np.ndarray = np.array(
    [1.0 + 1.0j, -1.0 + 1.0j, -1.0 - 1.0j, 1.0 - 1.0j],
    dtype=np.complex128,
) / math.sqrt(2.0)
BARKER26_SEQ: np.ndarray = np.array(
    [
        1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1,
        1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1,
    ],
    dtype=np.float64,
)
EPS_ISI_CRIT_UNIVERSAL: float = ((1.0 - (math.pi / 16.0) ** 2 / 6.0) - 0.75) / (
    1.0 + (1.0 - (math.pi / 16.0) ** 2 / 6.0)
)
PRINCIPAL_BRANCH_PHASE_BOUND_RAD: float = 2.0 * math.pi / 3.0


def canonical_power(x: np.ndarray) -> np.ndarray:
    """Compute C4-bitwise-invariant pointwise power P = min(re^2, im^2) + max(re^2, im^2)."""
    arr = np.asarray(x, dtype=np.complex128)
    re2 = np.square(arr.real)
    im2 = np.square(arr.imag)
    pwr = np.minimum(re2, im2) + np.maximum(re2, im2)
    return np.where(pwr == 0.0, 0.0, pwr)


def zero_phase_control(x: np.ndarray) -> np.ndarray:
    """Destroy all phase while preserving exact canonical pointwise power."""
    return np.sqrt(canonical_power(x)).astype(np.complex128)


def unit_project(z: np.ndarray, eps: float = 1e-12) -> np.ndarray:
    """Pure-angle unit projection z -> exp(i * atan2(Im z, Re z)) with zero guard."""
    arr = np.asarray(z, dtype=np.complex128)
    mag = np.abs(arr)
    out = np.zeros_like(arr, dtype=np.complex128)
    mask = mag > eps
    ang = np.arctan2(arr.imag[mask], arr.real[mask])
    out[mask] = np.cos(ang) + 1j * np.sin(ang)
    return out


def qpsk_hard_slice(z: np.ndarray) -> np.ndarray:
    """Nearest-neighbor Gray-aligned QPSK hard decision in {(+/-1 +/- i)/sqrt(2)}."""
    arr = np.asarray(z, dtype=np.complex128)
    re = np.where(arr.real >= 0.0, 1.0, -1.0)
    im = np.where(arr.imag >= 0.0, 1.0, -1.0)
    return (re + 1j * im) / math.sqrt(2.0)


def wilson_4seg_triangles(v: np.ndarray) -> list[dict[str, float]]:
    """Compute exact per-triangle Bargmann-Wilson holonomy invariants for 4 equal segments."""
    arr = np.asarray(v, dtype=np.complex128).ravel()
    seg_len = arr.size // 4
    if seg_len < 1:
        raise ValueError("Input vector must have at least 4 samples.")
    segs = [arr[m * seg_len : (m + 1) * seg_len] for m in range(4)]
    norms = [float(np.linalg.norm(s)) for s in segs]

    def gram(i: int, j: int) -> complex:
        if norms[i] <= 1e-15 or norms[j] <= 1e-15:
            return 0.0 + 0.0j
        return complex(np.vdot(segs[i], segs[j]) / (norms[i] * norms[j]))

    rows: list[dict[str, float]] = []
    for i, j, k in TRIANGLES_K4:
        w = gram(i, j) * gram(j, k) * gram(k, i)
        w_abs = abs(w)
        phi = math.atan2(w.imag, w.real) if w_abs > 1e-15 else 0.0
        r = abs(1.0 - w)
        r_mag = 1.0 - w_abs
        # Standardized convention: r_phi = |1 - W/|W|| = 2 * sin(|Phi| / 2) in [0, 2]
        r_phi = abs(1.0 - (w / w_abs)) if w_abs > 1e-15 else 0.0
        lhs = r * r
        rhs = r_mag * r_mag + 2.0 * w_abs * (1.0 - math.cos(phi))
        ang_share = (2.0 * w_abs * (1.0 - math.cos(phi))) / rhs if rhs > 1e-30 else 0.0
        rows.append(
            {
                "w_real": float(w.real),
                "w_imag": float(w.imag),
                "w_abs": float(w_abs),
                "phi_rad": float(phi),
                "r": float(r),
                "r_mag": float(r_mag),
                "r_phi": float(r_phi),
                "identity_err": float(abs(lhs - rhs)),
                "ang_share": float(ang_share),
            }
        )
    return rows


def decomposed_holonomy_metrics(v: np.ndarray) -> dict[str, float]:
    """Return 4-triangle averaged (r, r_mag, r_phi, phi_rad, w_abs, std_w_abs, ang_share)."""
    rows = wilson_4seg_triangles(v)
    w_abs_vals = [x["w_abs"] for x in rows]
    return {
        "r": float(np.mean([x["r"] for x in rows])),
        "r_mag": float(np.mean([x["r_mag"] for x in rows])),
        "r_phi": float(np.mean([x["r_phi"] for x in rows])),
        "phi_rad": float(np.mean([x["phi_rad"] for x in rows])),
        "abs_phi_rad": float(np.mean([abs(x["phi_rad"]) for x in rows])),
        "w_abs_mean": float(np.mean(w_abs_vals)),
        "w_abs_min": float(np.min(w_abs_vals)),
        "w_abs_max": float(np.max(w_abs_vals)),
        "w_abs_std": float(np.std(w_abs_vals)),
        "ang_share": float(np.mean([x["ang_share"] for x in rows])),
        "max_identity_err": float(max(x["identity_err"] for x in rows)),
    }


def moose_cfo_est(y: np.ndarray) -> float:
    """Moose (1994) two-half-block phase-difference CFO estimator (rad/sample)."""
    arr = np.asarray(y, dtype=np.complex128).ravel()
    half = arr.size // 2
    if half < 1:
        raise ValueError("Input must contain at least 2 samples.")
    corr = np.vdot(arr[:half], arr[half : 2 * half])
    if abs(corr) <= 1e-15:
        return 0.0
    return float(math.atan2(corr.imag, corr.real) / float(half))


def fitz_cfo_est(y: np.ndarray, max_lag: int | None = None) -> float:
    """Fitz (1994) multi-lag correlation-angle CFO estimator (rad/sample)."""
    arr = np.asarray(y, dtype=np.complex128).ravel()
    n = arr.size
    if n < 3:
        raise ValueError("Input must contain at least 3 samples.")
    n_lag = max_lag if max_lag is not None else max(1, n // 4)
    n_lag = min(n_lag, n - 1)
    acc = 0.0
    for m in range(1, n_lag + 1):
        r_m = np.vdot(arr[:-m], arr[m:])
        if abs(r_m) > 1e-15:
            acc += math.atan2(r_m.imag, r_m.real)
    denom = float(n_lag * (n_lag + 1)) / 2.0
    return float(acc / denom)


def kay_cfo_est(y: np.ndarray) -> float:
    """Kay (1989) parabolic-windowed lag-1 phase-difference CFO estimator (rad/sample)."""
    arr = np.asarray(y, dtype=np.complex128).ravel()
    n = arr.size
    if n < 2:
        raise ValueError("Input must contain at least 2 samples.")
    diffs = np.conj(arr[:-1]) * arr[1:]
    angles = np.arctan2(diffs.imag, diffs.real)
    idx = np.arange(n - 1, dtype=np.float64)
    denom = float(n * (n * n - 1)) / 6.0
    weights = (1.5 * n / (n * n - 1.0)) * (1.0 - np.square((idx - (n / 2.0 - 1.0)) / (n / 2.0)))
    if not math.isfinite(denom) or denom <= 0.0:
        return 0.0
    return float(np.sum(weights * angles))


def qpsk_soft_llr_post_err(y_eq: np.ndarray, sigma2: float | None = None) -> float:
    """Soft-LLR posterior mean symbol-error probability baseline for equalized QPSK."""
    arr = np.asarray(y_eq, dtype=np.complex128).ravel()
    if arr.size == 0:
        return 0.5
    if sigma2 is None:
        s_hat = qpsk_hard_slice(arr)
        est_var = float(np.mean(np.abs(arr - s_hat) ** 2))
        sigma2_eff = max(est_var, 1e-6)
    else:
        sigma2_eff = max(float(sigma2), 1e-6)
    # Independent I/Q bit LLRs for unit-energy QPSK: |L_b| = 2*sqrt(2)*|re/im| / sigma2
    scale = 2.0 * math.sqrt(2.0) / sigma2_eff
    llr_re = np.clip(scale * np.abs(arr.real), 0.0, 60.0)
    llr_im = np.clip(scale * np.abs(arr.imag), 0.0, 60.0)
    p_corr_re = 1.0 / (1.0 + np.exp(-llr_re))
    p_corr_im = 1.0 / (1.0 + np.exp(-llr_im))
    p_sym_err = 1.0 - p_corr_re * p_corr_im
    return float(np.mean(p_sym_err))


def tie_aware_auroc(scores: np.ndarray, labels: np.ndarray) -> float:
    """Exact tie-aware Mann-Whitney AUROC (ties weighted 0.5)."""
    s = np.asarray(scores, dtype=np.float64).ravel()
    y = np.asarray(labels, dtype=np.int64).ravel()
    if s.shape != y.shape:
        raise ValueError("scores and labels must have identical shape.")
    n_pos = int(np.sum(y == 1))
    n_neg = int(np.sum(y == 0))
    if n_pos == 0 or n_neg == 0:
        raise ValueError("Both positive and negative classes are required for AUROC.")
    ranks = rankdata(s, method="average")
    u_pos = float(np.sum(ranks[y == 1])) - n_pos * (n_pos + 1.0) / 2.0
    return float(u_pos / float(n_pos * n_neg))


def brier_score(probs: np.ndarray, labels: np.ndarray) -> float:
    """Proper quadratic Brier score."""
    p = np.asarray(probs, dtype=np.float64).ravel()
    y = np.asarray(labels, dtype=np.float64).ravel()
    return float(np.mean(np.square(p - y)))


def ece_10bin(probs: np.ndarray, labels: np.ndarray, n_bins: int = 10) -> float:
    """Standard equal-width [0, 1] reliability ECE."""
    p = np.clip(np.asarray(probs, dtype=np.float64).ravel(), 0.0, 1.0)
    y = np.asarray(labels, dtype=np.float64).ravel()
    n = p.size
    if n == 0:
        return 0.0
    edges = np.linspace(0.0, 1.0, n_bins + 1)
    ece = 0.0
    for b in range(n_bins):
        lo, hi = edges[b], edges[b + 1]
        if b < n_bins - 1:
            mask = (p >= lo) & (p < hi)
        else:
            mask = (p >= lo) & (p <= hi)
        cnt = int(np.sum(mask))
        if cnt > 0:
            ece += (cnt / float(n)) * abs(float(np.mean(p[mask])) - float(np.mean(y[mask])))
    return float(ece)


def fit_apply_jeffreys_bin_calibrator(
    train_scores: np.ndarray,
    train_labels: np.ndarray,
    eval_scores: np.ndarray,
    *,
    mode: str = "adaptive_quantile",
    n_bins: int = 8,
    fixed_edges: tuple[float, ...] = SEC83_FIXED_BIN_EDGES,
) -> np.ndarray:
    """Fit 8-bin Jeffreys Beta(1/2, 1/2) posterior calibrator and predict probabilities."""
    xs = np.asarray(train_scores, dtype=np.float64).ravel()
    ys = np.asarray(train_labels, dtype=np.float64).ravel()
    xe = np.asarray(eval_scores, dtype=np.float64).ravel()
    if mode == "fixed_sec83":
        edges = np.asarray(fixed_edges, dtype=np.float64)
    elif mode == "adaptive_quantile":
        qs = np.linspace(0.0, 1.0, n_bins + 1)
        raw_edges = np.quantile(xs, qs)
        uniq = np.unique(raw_edges)
        if uniq.size < 2:
            edges = np.array([float(uniq[0]) - 1e-6, float(uniq[0]) + 1e-6], dtype=np.float64)
        else:
            edges = uniq
    else:
        raise ValueError(f"Unsupported calibration mode: {mode}")

    n_actual = edges.size - 1
    bin_probs = np.empty(n_actual, dtype=np.float64)
    for b in range(n_actual):
        lo, hi = edges[b], edges[b + 1]
        if b < n_actual - 1:
            mask = (xs >= lo) & (xs < hi)
        else:
            mask = (xs >= lo) & (xs <= hi)
        cnt = float(np.sum(mask))
        pos = float(np.sum(ys[mask])) if cnt > 0 else 0.0
        bin_probs[b] = (pos + 0.5) / (cnt + 1.0)

    idx = np.searchsorted(edges[1:-1], xe, side="right")
    idx = np.clip(idx, 0, n_actual - 1)
    return bin_probs[idx]


def pareto_voi_score(
    scores: np.ndarray,
    delta_ser_lut: np.ndarray,
    delta_fer_lut: np.ndarray,
    edges: np.ndarray,
    *,
    w_ser: float = 0.5,
) -> np.ndarray:
    """Evaluate normalized Pareto Value-of-Information blend w*dSER_norm + (1-w)*dFER_norm."""
    if not (0.0 <= w_ser <= 1.0):
        raise ValueError("w_ser must lie in [0, 1].")
    s = np.asarray(scores, dtype=np.float64).ravel()
    idx = np.clip(np.searchsorted(edges[1:-1], s, side="right"), 0, delta_ser_lut.size - 1)
    ser_hat = delta_ser_lut[idx]
    fer_hat = delta_fer_lut[idx]
    return float(w_ser) * ser_hat + (1.0 - float(w_ser)) * fer_hat


def nested_5fold_voi_trigger(
    scores: np.ndarray,
    batch_ids: np.ndarray,
    delta_ser: np.ndarray,
    delta_fer: np.ndarray,
    k_per_batch: np.ndarray | dict[int, int],
    *,
    w_ser: float = 0.5,
    n_bins: int = 10,
) -> dict[str, Any]:
    """Run batch-grouped nested 5-fold CV Pareto VoI selection with strict train-only LUTs."""
    s = np.asarray(scores, dtype=np.float64).ravel()
    bids = np.asarray(batch_ids, dtype=np.int64).ravel()
    ds = np.asarray(delta_ser, dtype=np.float64).ravel()
    df = np.asarray(delta_fer, dtype=np.float64).ravel()
    uniq_batches = np.unique(bids)
    n_batches = uniq_batches.size
    if n_batches < 5:
        raise ValueError("Need at least 5 distinct batches for 5-fold CV.")

    fold_map = {int(b): int(i % 5) for i, b in enumerate(uniq_batches)}
    selected = np.zeros(s.size, dtype=bool)
    for fold in range(5):
        tr_mask = np.array([fold_map[int(b)] != fold for b in bids], dtype=bool)
        te_batches = [int(b) for b in uniq_batches if fold_map[int(b)] == fold]
        raw_edges = np.quantile(s[tr_mask], np.linspace(0.0, 1.0, n_bins + 1))
        edges = np.unique(raw_edges)
        if edges.size < 2:
            edges = np.array([float(edges[0]) - 1e-6, float(edges[0]) + 1e-6], dtype=np.float64)
        nb = edges.size - 1
        ser_lut = np.zeros(nb, dtype=np.float64)
        fer_lut = np.zeros(nb, dtype=np.float64)
        tr_s, tr_ds, tr_df = s[tr_mask], ds[tr_mask], df[tr_mask]
        tr_idx = np.clip(np.searchsorted(edges[1:-1], tr_s, side="right"), 0, nb - 1)
        for b in range(nb):
            bm = tr_idx == b
            if np.any(bm):
                ser_lut[b] = float(np.mean(tr_ds[bm]))
                fer_lut[b] = float(np.mean(tr_df[bm]))
        ser_scale = max(float(np.max(ser_lut) - np.min(ser_lut)), 1e-12)
        fer_scale = max(float(np.max(fer_lut) - np.min(fer_lut)), 1e-12)
        ser_norm = (ser_lut - float(np.min(ser_lut))) / ser_scale
        fer_norm = (fer_lut - float(np.min(fer_lut))) / fer_scale
        for bid in te_batches:
            bm_te = np.flatnonzero(bids == bid)
            if isinstance(k_per_batch, dict):
                k_val = int(k_per_batch[bid])
            else:
                k_val = int(k_per_batch[int(np.searchsorted(uniq_batches, bid))])
            k_val = max(0, min(k_val, bm_te.size))
            if k_val == 0:
                continue
            voi_vals = pareto_voi_score(s[bm_te], ser_norm, fer_norm, edges, w_ser=w_ser)
            order = np.argsort(-voi_vals, kind="mergesort")
            selected[bm_te[order[:k_val]]] = True

    return {
        "w_ser": float(w_ser),
        "n_batches": int(n_batches),
        "total_selected": int(np.sum(selected)),
        "mean_delta_ser_gain": float(np.mean(np.where(selected, ds, 0.0))),
        "mean_delta_fer_gain": float(np.mean(np.where(selected, df, 0.0))),
        "selected_mask": selected,
    }


def pluto_phase_pure_receiver_score(
    raw_col: np.ndarray,
    *,
    use_coarse_dc: bool = False,
    use_header_corr_gate: bool = False,
    unit_modulus_cfo: bool = True,
    use_unit_barker_timing: bool = True,
    sps: int = 1,
) -> dict[str, float]:
    """Minimal phase-pure vs literal-DC receiver path on a single Barker-26 + QPSK column.

    Demonstrates the exact real-axis zero-crossing sign-flip mechanism (Im(dc0)==0)
    and verifies that stripping coarse DC removal + amplitude gating with unit-modulus
    4th-power CFO forces ZERO_PHASE packets to constant r = 0.0 identically.
    """
    hdr = BARKER26_SEQ * ((1.0 + 1.0j) / math.sqrt(2.0))
    sig = np.asarray(raw_col, dtype=np.complex128).ravel()
    if use_unit_barker_timing and sps == 1:
        sig_for_timing = unit_project(sig)
    else:
        sig_for_timing = sig
    # At sps==1 (symbol-spaced), locate the 26-symbol Barker header by max |corr|
    n_hdr = hdr.size
    if sig_for_timing.size < n_hdr + 4:
        raise ValueError("Column shorter than header + 4 payload symbols.")
    best_idx = 0
    best_val = -1.0
    if sig_for_timing.size > n_hdr + 100:
        max_start = sig_for_timing.size - n_hdr - 100
        for st in range(0, max_start + 1, max(1, sps)):
            seg = sig_for_timing[st : st + n_hdr * sps : sps]
            val = abs(complex(np.vdot(hdr, seg)))
            if val > best_val:
                best_val = val
                best_idx = st
    pkt = sig[best_idx : best_idx + (n_hdr + 100) * sps : sps]
    if pkt.size < n_hdr + 4:
        pkt = sig[: min(sig.size, n_hdr + 100)]

    dc0 = 0.0 + 0.0j
    if use_coarse_dc:
        design = np.column_stack([hdr, np.ones(n_hdr, dtype=np.complex128)])
        coeffs, _, _, _ = np.linalg.lstsq(design, pkt[:n_hdr], rcond=None)
        dc0 = complex(coeffs[1])
        pkt = pkt - dc0

    if use_header_corr_gate:
        h_std = np.linalg.norm(hdr - np.mean(hdr))
        p_std = np.linalg.norm(pkt[:n_hdr] - np.mean(pkt[:n_hdr]))
        corr_norm = (
            abs(complex(np.vdot(hdr - np.mean(hdr), pkt[:n_hdr] - np.mean(pkt[:n_hdr]))))
            / max(h_std * p_std, 1e-15)
        )
        if corr_norm < 0.35:
            return {"r": 2.0, "r_mag": 1.0, "r_phi": 0.0, "erased": 1.0, "dc0_imag": float(dc0.imag)}

    rms = max(float(np.sqrt(np.mean(np.abs(pkt) ** 2))), 1e-12)
    y_norm = pkt / rms
    y_cfo_in = unit_project(y_norm) if unit_modulus_cfo else y_norm
    z4 = np.power(y_cfo_in, 4)
    n_fft = 1024
    spec = np.abs(np.fft.fft(z4, n=n_fft))
    k_peak = int(np.argmax(spec))
    k_signed = k_peak if k_peak <= n_fft // 2 else k_peak - n_fft
    omega_hat = (2.0 * math.pi * k_signed / n_fft) / 4.0
    t_idx = np.arange(y_norm.size, dtype=np.float64)
    y_derot = y_norm * np.exp(-1j * omega_hat * t_idx)
    h_hat = np.vdot(hdr, y_derot[:n_hdr]) / float(n_hdr)
    if abs(h_hat) <= 1e-15:
        return {"r": 2.0, "r_mag": 1.0, "r_phi": 0.0, "erased": 1.0, "dc0_imag": float(dc0.imag)}
    y_eq = y_derot[n_hdr:] / h_hat
    v_dd = unit_project(y_eq) * np.conj(qpsk_hard_slice(y_eq))
    m = decomposed_holonomy_metrics(v_dd)
    return {
        "r": m["r"],
        "r_mag": m["r_mag"],
        "r_phi": m["r_phi"],
        "erased": 0.0,
        "dc0_real": float(dc0.real),
        "dc0_imag": float(dc0.imag),
        "omega_hat": float(omega_hat),
    }


def build_3blk_qpsk_waveforms(chips_per_block: int = 20) -> dict[str, list[np.ndarray]]:
    """Construct LV5-ANG-v1 0-dB-PAPR constant-modulus waveforms (L = 3 * chips_per_block).

    CURVED(+) and CURVED(-) are strict triangle-by-triangle iso-radial chiral twins
    (exact W_c = (3 +/- 4i)/27 on all 4 triangles).
    FLAT(0) uses k = (0, 4, 5, 29) flipped chips at L=60 (scaled proportionally if needed)
    and serves strictly as a MEAN-iso-radial auxiliary control (heterogeneous per-triangle |W_c|).
    """
    c = int(chips_per_block)
    if c < 1 or (3 * c) % 60 != 0:
        raise ValueError("chips_per_block must be a positive multiple of 20 for exact k=(0,4,5,29) scaling.")
    scale = (3 * c) // 60
    def rep(vals: list[complex]) -> np.ndarray:
        return np.repeat(np.array(vals, dtype=np.complex128), c)

    curved_pos = [rep([1, 1, 1]), rep([1, 1j, 1]), rep([1, -1, 1]), rep([1, -1j, 1])]
    curved_neg = [rep([1, 1, 1]), rep([1, -1j, 1]), rep([1, -1, 1]), rep([1, 1j, 1])]
    flat_aux = []
    for k0 in (0, 4, 5, 29):
        seg = np.ones(3 * c, dtype=np.complex128)
        seg[: k0 * scale] = -1.0 + 0.0j
        flat_aux.append(seg)
    return {
        "CURVED_POS": curved_pos,
        "CURVED_NEG": curved_neg,
        "FLAT_AUX": flat_aux,
    }


def mc_tail_pvalue_phipson_smyth(n_exceed: int, n_draws: int) -> float:
    """Exact permutation / Monte Carlo tail p-value (c + 1) / (B + 1) (Phipson & Smyth, 2010)."""
    if n_draws <= 0 or n_exceed < 0 or n_exceed > n_draws:
        raise ValueError("Invalid exceedance count or number of draws.")
    return float(n_exceed + 1) / float(n_draws + 1)
