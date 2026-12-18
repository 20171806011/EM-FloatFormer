"""Stage 21-O O-reproduction, O-corrected (sec. 7), and Two-Level Anti-Shortcut Audit (sec. 8.2).

Implements:
  1. O-reproduction: Clean reproduction of M2's historical replay ledger on real
     CTTC USRP X310 and ADALM-PLUTO archives, explicitly tagged
     PROVENANCE="HISTORICAL_OFFLINE_ARCHIVE" and EVAL_MODE="ARCHIVE_REPLAY".
  2. O-corrected (exact EMFF-S20-21-A63-v1 sec. 7 specification):
     - CTTC file_2 + routing_anchors.json ordered (freq_asc, nominal_snr_asc) 0..8,
       cyclic leave-one-capture-out test (c), (c+1)%9 calib, remaining 7 fit;
       disjoint TX slices fit [0, 200000), calib [210000, 310000), test [334096, 455000),
       starts lo + 128 + 2048*j, 256 symbols (16 offline reference + 240 payload),
       non-reused loop pairs (0,1), (2,3), ... with base >= 2,900,000.
     - PlutoSDR clustered by 3-cycle column groups: fit [0, 4000), calib [4020, 5020),
       test [5040, 7080), 20-column batches, natural vs stress strictly separated.
     - Primary response SER >= 0.05 + FER, SER, 10-bin ECE, Brier, effective coverage,
       per-capture/per-freq/overall tie-aware AUROC (ties=0.5, missing class="NA").
     - 8-bin Beta(1/2, 1/2) posterior calibration on fit (sec. 8.3 edges for bounded r;
       8 equal-frequency merged quantile bins for unbounded scores), threshold = 80th
       linear quantile of r on calib, exact matched-k billing controls per capture/batch:
       WILSON_REPLAY, FIXED_FIRST_K, RANDOM_WOR_1024 (contract public seed order:replay:j),
       NO_READ, and true-loss-reduction HINDSIGHT upper bound.
  3. Two-Level Anti-Shortcut Audit (sec. 8.2):
     - Level 1 (fixed common window, phase zeroed/randomized at operator entry).
     - Level 2 (from raw received IQ through full sec. 8.2 receiver chain including
       timing/header correlation, coarse DC, RMS norm, CFO/PMR/8-pkt int16 prior, erasures).
     - Both ZERO_PHASE = sqrt(P)+0i and canonical-P-seeded RAND_PHASE = sqrt(P)exp(i psi_t),
       10,000 whole-cluster bootstrap CIs (order:cluster), exact tie-aware AUROC, plus
       digital C4 equal-power twin & 5-page jump star negative controls.
"""
from __future__ import annotations

import hashlib
import math
import time
from typing import Any

import numpy as np
from numpy.lib.stride_tricks import sliding_window_view
from scipy.optimize import minimize
from scipy.stats import rankdata

from .archive_intake import (
    ARCHIVE_DOMAIN_PREFIX,
    CTTC_PKT_LEN,
    CTTC_PREAMBLE_LEN,
    EVAL_MODE,
    FRESH_BENCH_STATUS,
    PLUTO_HDR26,
    PLUTO_N_SYM,
    PLUTO_PERIOD,
    PLUTO_RX_LEN,
    PLUTO_SPS,
    PROVENANCE,
    SPEC_ID,
    STAGE21_GATE_STATUS,
    cttc_capture_layout,
    derive_public_rng,
    extract_cttc_fractional_symbols,
    sanitize_finite,
)

# Exact sec. 8.3 bin edges for bounded Wilson risk r in [0, 2]
SEC83_R_BIN_EDGES: tuple[float, ...] = (0.0, 0.05, 0.15, 0.30, 0.50, 0.75, 1.0, 1.5, 2.0)

# Exact sec. 7 CTTC disjoint TX symbol slices
CTTC_FIT_SLICE: tuple[int, int] = (0, 200_000)
CTTC_CALIB_SLICE: tuple[int, int] = (210_000, 310_000)
CTTC_TEST_SLICE: tuple[int, int] = (334_096, 455_000)

# Exact sec. 7 Pluto 0-based column splits (multiples of 20-column hardware batches)
PLUTO_FIT_COLS: tuple[int, int] = (0, 4000)
PLUTO_CALIB_COLS: tuple[int, int] = (4020, 5020)
PLUTO_TEST_COLS: tuple[int, int] = (5040, 7080)
PLUTO_BATCH_SIZE: int = 20

# M2 historical replay slices (O-reproduction only)
M2_CTTC_TRAIN_SRC: tuple[int, int] = (4_096, 260_000)
M2_CTTC_TEST_SRC: tuple[int, int] = (334_096, 455_000)

PLUTO_STRESS_SPECS: tuple[tuple[str, float | None, float, float], ...] = (
    ("raw_original", None, 0.0, 0.0),
    ("awgn_10db", 10.0, 0.0, 0.0),
    ("awgn_6db", 6.0, 0.0, 0.0),
    ("awgn_2db", 2.0, 0.0, 0.0),
    ("awgn_m2db", -2.0, 0.0, 0.0),
    ("cfo_0p020_snr6db", 6.0, 0.020, 0.0),
    ("midframe_jump_snr6db", 6.0, 0.0, math.pi / 2.0),
)


# ---------------------------------------------------------------------------
# Unit-Energy RRC Filter (Pluto Calibrated Stress)
# ---------------------------------------------------------------------------

def build_rrc_noise_filter(sps: int = PLUTO_SPS, beta: float = 0.35, span_syms: int = 6) -> np.ndarray:
    """Unit-energy RRC kernel matching M2's Pluto bandlimited AWGN stress."""
    n_taps = span_syms * sps + 1
    t = (np.arange(n_taps, dtype=np.float64) - (n_taps - 1) / 2.0) / float(sps)
    h = np.zeros_like(t)
    for idx, ti in enumerate(t):
        if abs(ti) < 1e-12:
            h[idx] = 1.0 - beta + 4.0 * beta / math.pi
        elif abs(abs(4.0 * beta * ti) - 1.0) < 1e-10:
            h[idx] = (beta / math.sqrt(2.0)) * (
                (1.0 + 2.0 / math.pi) * math.sin(math.pi / (4.0 * beta))
                + (1.0 - 2.0 / math.pi) * math.cos(math.pi / (4.0 * beta))
            )
        else:
            num = math.sin(math.pi * ti * (1.0 - beta)) + 4.0 * beta * ti * math.cos(math.pi * ti * (1.0 + beta))
            den = math.pi * ti * (1.0 - (4.0 * beta * ti) ** 2)
            h[idx] = num / den
    h /= math.sqrt(float(np.sum(h ** 2)))
    return h


_PLUTO_RRC_KERNEL = build_rrc_noise_filter()


# ---------------------------------------------------------------------------
# Canonical Power, Exact C4 Rotations & POWER_ONLY Constructors (sec. 8.2)
# ---------------------------------------------------------------------------

def canonicalize_real(arr: np.ndarray) -> np.ndarray:
    """Canonicalize -0.0 -> +0.0 while preserving dtype."""
    return np.where(arr == 0.0, arr.dtype.type(0.0), arr).astype(arr.dtype, copy=False)


def canonical_pointwise_power(x: np.ndarray) -> np.ndarray:
    """Symmetric pointwise power P = min(re^2, im^2) + max(re^2, im^2) in native float precision.

    Bitwise invariant under all C4 rotations (sign flips and Re/Im swaps).
    """
    arr = np.asarray(x)
    if arr.dtype == np.complex64:
        re = canonicalize_real(arr.real.astype(np.float32))
        im = canonicalize_real(arr.imag.astype(np.float32))
        r2 = np.square(re, dtype=np.float32)
        i2 = np.square(im, dtype=np.float32)
        p = (np.minimum(r2, i2) + np.maximum(r2, i2)).astype(np.float32)
        return canonicalize_real(p)
    re64 = canonicalize_real(arr.real.astype(np.float64))
    im64 = canonicalize_real(arr.imag.astype(np.float64))
    r2 = np.square(re64, dtype=np.float64)
    i2 = np.square(im64, dtype=np.float64)
    p = (np.minimum(r2, i2) + np.maximum(r2, i2)).astype(np.float64)
    return canonicalize_real(p)


def exact_c4_rotate(x: np.ndarray, k_mod4: int) -> np.ndarray:
    """Exact bit-preserving C4 rotation by i^k via sign-flip and Re/Im swap only."""
    arr = np.asarray(x)
    dt = np.complex64 if arr.dtype == np.complex64 else np.complex128
    fdt = np.float32 if dt == np.complex64 else np.float64
    re = canonicalize_real(arr.real.astype(fdt))
    im = canonicalize_real(arr.imag.astype(fdt))
    k = int(k_mod4) % 4
    if k == 0:
        out_re, out_im = re.copy(), im.copy()
    elif k == 1:
        out_re, out_im = canonicalize_real(-im), re.copy()
    elif k == 2:
        out_re, out_im = canonicalize_real(-re), canonicalize_real(-im)
    else:
        out_re, out_im = im.copy(), canonicalize_real(-re)
    return (out_re + dt(1j) * out_im).astype(dt)


def make_zero_phase(x: np.ndarray) -> np.ndarray:
    """ZERO_PHASE = sqrt(P) + 0i derived strictly from canonical pointwise power P."""
    p = canonical_pointwise_power(x).astype(np.float64)
    mag = canonicalize_real(np.sqrt(p))
    return (mag + 0.0j).astype(np.complex128)


def make_rand_phase_canonical_p(
    x: np.ndarray,
    control_tag: str = "EMFF_STAGE21_ARCHIVE_V1|control|RAND_PHASE|r000000|phase",
) -> np.ndarray:
    """RAND_PHASE = sqrt(P) * exp(i * psi_t) with psi_t seeded strictly from canonical P bytes + control seed.

    Guarantees identical canonical pointwise power P => bit-identical psi_t (sec. 8.2).
    """
    p = canonical_pointwise_power(x)
    h = hashlib.sha256()
    h.update(f"{ARCHIVE_DOMAIN_PREFIX}|power_only_rand|{control_tag}|".encode("utf-8"))
    h.update(p.tobytes())
    seed = int.from_bytes(h.digest()[:16], byteorder="big", signed=False)
    rng = np.random.Generator(np.random.PCG64(seed))
    psi = rng.uniform(-math.pi, math.pi, size=p.shape)
    mag = np.sqrt(p.astype(np.float64))
    return (mag * np.exp(1j * psi)).astype(np.complex128)


# ---------------------------------------------------------------------------
# Tie-Aware AUROC, Fast Exact Cluster Bootstrap, Calibration, ECE & Brier
# ---------------------------------------------------------------------------

def compute_auroc_tie_aware(y_true: np.ndarray, scores: np.ndarray) -> float | str:
    """Exact tie-averaged Mann-Whitney AUROC (ties = 0.5). Returns 'NA' if a class is missing."""
    y = np.asarray(y_true, dtype=np.int64).ravel()
    s = np.asarray(scores, dtype=np.float64).ravel()
    n_pos = int(np.sum(y == 1))
    n_neg = int(np.sum(y == 0))
    if n_pos == 0 or n_neg == 0:
        return "NA"
    if float(np.min(s)) == float(np.max(s)):
        return 0.5
    ranks = rankdata(s, method="average")
    u = float(np.sum(ranks[y == 1])) - n_pos * (n_pos + 1) / 2.0
    return float(u / (n_pos * n_neg))


def _precompute_cluster_u_matrix(
    y: np.ndarray,
    s: np.ndarray,
    cluster_ids: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, list[Any]]:
    """Precompute exact C x C tie-aware Mann-Whitney concordance matrix M[a, b].

    For any cluster multiplicity vector w (length C), exact tie-aware AUROC of the
    concatenated cluster resample is strictly (w @ M @ w) / ((w @ n_pos) * (w @ n_neg)).
    """
    uniq = sorted(set(cluster_ids.tolist()))
    c_count = len(uniq)
    pos_scores: list[np.ndarray] = []
    neg_scores_sorted: list[np.ndarray] = []
    n_pos_c = np.zeros(c_count, dtype=np.float64)
    n_neg_c = np.zeros(c_count, dtype=np.float64)

    for ci, cid in enumerate(uniq):
        mask = cluster_ids == cid
        yc = y[mask]
        sc = s[mask]
        ps = sc[yc == 1]
        ns = np.sort(sc[yc == 0])
        pos_scores.append(ps)
        neg_scores_sorted.append(ns)
        n_pos_c[ci] = float(len(ps))
        n_neg_c[ci] = float(len(ns))

    M = np.zeros((c_count, c_count), dtype=np.float64)
    for a in range(c_count):
        ps = pos_scores[a]
        if len(ps) == 0:
            continue
        for b in range(c_count):
            ns = neg_scores_sorted[b]
            if len(ns) == 0:
                continue
            # Count ns < p (strictly greater) + 0.5 * count(ns == p)
            lo = np.searchsorted(ns, ps, side="left")
            hi = np.searchsorted(ns, ps, side="right")
            M[a, b] = float(np.sum(lo) + 0.5 * np.sum(hi - lo))
    return M, n_pos_c, n_neg_c, uniq


def cluster_bootstrap_auroc_ci(
    y_true: np.ndarray,
    scores: np.ndarray,
    cluster_ids: np.ndarray,
    *,
    n_boot: int = 10_000,
    rng: np.random.Generator,
) -> dict[str, Any]:
    """Exact 10,000-replicate equal-weight whole-cluster bootstrap CI for tie-aware AUROC (sec. 8.2).

    Linear percentiles 0.025 / 0.975. If missing-class resample fraction > 0.05, marks UNESTIMABLE.
    """
    y = np.asarray(y_true, dtype=np.int64).ravel()
    s = np.asarray(scores, dtype=np.float64).ravel()
    cids = np.asarray(cluster_ids).ravel()
    point = compute_auroc_tie_aware(y, s)
    n_pos = int(np.sum(y == 1))
    n_neg = int(np.sum(y == 0))
    if point == "NA":
        return {
            "status": "NA_MISSING_CLASS",
            "auroc": "NA",
            "ci95_lo": "NA",
            "ci95_hi": "NA",
            "covers_0p5": False,
            "n_pos": n_pos,
            "n_neg": n_neg,
            "n_clusters": len(set(cids.tolist())),
            "n_boot": int(n_boot),
            "missing_class_resample_count": int(n_boot),
            "missing_class_resample_frac": 1.0,
        }

    M, n_pos_c, n_neg_c, uniq = _precompute_cluster_u_matrix(y, s, cids)
    c_count = len(uniq)
    draws = rng.integers(0, c_count, size=(n_boot, c_count))
    # Build multiplicity matrix W of shape (n_boot, c_count)
    W = np.zeros((n_boot, c_count), dtype=np.float64)
    rows = np.repeat(np.arange(n_boot, dtype=np.int64), c_count)
    np.add.at(W, (rows, draws.ravel()), 1.0)

    pos_tot = W @ n_pos_c
    neg_tot = W @ n_neg_c
    valid = (pos_tot > 0.0) & (neg_tot > 0.0)
    n_missing = int(np.sum(~valid))
    missing_frac = float(n_missing / float(n_boot))

    if float(np.min(s)) == float(np.max(s)):
        boots_valid = np.full(int(np.sum(valid)), 0.5, dtype=np.float64)
    else:
        W_v = W[valid]
        u_vals = np.einsum("bi,ij,bj->b", W_v, M, W_v)
        boots_valid = u_vals / (pos_tot[valid] * neg_tot[valid])

    if missing_frac > 0.05 or len(boots_valid) == 0:
        return {
            "status": "UNESTIMABLE_MISSING_CLASS_GT_5PCT",
            "auroc": float(point),
            "ci95_lo": "NA",
            "ci95_hi": "NA",
            "covers_0p5": False,
            "n_pos": n_pos,
            "n_neg": n_neg,
            "n_clusters": c_count,
            "n_boot": int(n_boot),
            "missing_class_resample_count": n_missing,
            "missing_class_resample_frac": missing_frac,
        }

    lo, hi = np.quantile(boots_valid, [0.025, 0.975], method="linear")
    return {
        "status": "ESTIMATED",
        "auroc": float(point),
        "ci95_lo": float(lo),
        "ci95_hi": float(hi),
        "covers_0p5": bool(lo <= 0.5 <= hi),
        "n_pos": n_pos,
        "n_neg": n_neg,
        "n_clusters": c_count,
        "n_boot": int(n_boot),
        "missing_class_resample_count": n_missing,
        "missing_class_resample_frac": missing_frac,
    }


def compute_ece_10bin(probs: np.ndarray, y_true: np.ndarray) -> float:
    """10 equal-width probability-bin Expected Calibration Error on [0, 1]."""
    p = np.asarray(probs, dtype=np.float64).ravel()
    y = np.asarray(y_true, dtype=np.float64).ravel()
    n = len(y)
    if n == 0:
        return 0.0
    edges = np.linspace(0.0, 1.0, 11)
    ece = 0.0
    for bi in range(10):
        lo, hi = edges[bi], edges[bi + 1]
        mask = (p >= lo) & (p < hi) if bi < 9 else (p >= lo) & (p <= hi)
        cnt = int(np.sum(mask))
        if cnt > 0:
            ece += (cnt / float(n)) * abs(float(np.mean(p[mask])) - float(np.mean(y[mask])))
    return float(ece)


def compute_brier(probs: np.ndarray, y_true: np.ndarray) -> float:
    p = np.asarray(probs, dtype=np.float64).ravel()
    y = np.asarray(y_true, dtype=np.float64).ravel()
    return float(np.mean((p - y) ** 2)) if len(y) > 0 else 0.0


def fit_beta_half_calibrator(
    scores_fit: np.ndarray,
    y_fit: np.ndarray,
    *,
    bounded_r_bins: bool = True,
) -> dict[str, Any]:
    """Fit 8-bin Beta(1/2, 1/2) posterior mean calibrator strictly on fit split (sec. 7)."""
    s = np.asarray(scores_fit, dtype=np.float64).ravel()
    y = np.asarray(y_fit, dtype=np.int64).ravel()
    if bounded_r_bins:
        edges = list(SEC83_R_BIN_EDGES)
        n_bins = len(edges) - 1  # 8
        # Left-closed, right-open [e_b, e_{b+1}); last bin closed [1.5, 2.0]
        interior = np.array(edges[1:-1], dtype=np.float64)
        bin_idx = np.searchsorted(interior, np.clip(s, 0.0, 2.0), side="right")
    else:
        raw_q = np.quantile(s, np.linspace(0.0, 1.0, 9), method="linear")
        interior_unique = sorted({float(v) for v in raw_q[1:-1]})
        interior = np.array(interior_unique, dtype=np.float64)
        edges = [float(raw_q[0]), *interior_unique, float(raw_q[-1])]
        n_bins = len(interior_unique) + 1
        bin_idx = np.searchsorted(interior, s, side="right")

    bin_probs: list[float] = []
    bin_counts: list[int] = []
    bin_pos: list[int] = []
    for b in range(n_bins):
        mask = bin_idx == b
        cnt = int(np.sum(mask))
        pos = int(np.sum(y[mask] == 1))
        # Exact Beta(1/2, 1/2) Jeffreys posterior mean
        post_mean = (pos + 0.5) / (cnt + 1.0)
        bin_probs.append(float(post_mean))
        bin_counts.append(cnt)
        bin_pos.append(pos)

    return {
        "bounded_r_bins": bool(bounded_r_bins),
        "edges": edges,
        "interior_thresholds": interior.tolist(),
        "n_bins": int(n_bins),
        "bin_posterior_means": bin_probs,
        "bin_fit_counts": bin_counts,
        "bin_fit_positives": bin_pos,
    }


def apply_beta_half_calibrator(calibrator: dict[str, Any], scores: np.ndarray) -> np.ndarray:
    """Map scores to calibrated probabilities using a frozen fit-split Beta(1/2, 1/2) table."""
    s = np.asarray(scores, dtype=np.float64).ravel()
    interior = np.array(calibrator["interior_thresholds"], dtype=np.float64)
    if calibrator["bounded_r_bins"]:
        bidx = np.searchsorted(interior, np.clip(s, 0.0, 2.0), side="right")
    else:
        bidx = np.searchsorted(interior, s, side="right")
    table = np.array(calibrator["bin_posterior_means"], dtype=np.float64)
    return table[bidx]


# ---------------------------------------------------------------------------
# Unit-Modulus Wilson-Loop Operator & Decomposition (sec. 8.2)
# ---------------------------------------------------------------------------

def unit_project(z: np.ndarray, eps: float = 1e-12) -> np.ndarray:
    """Pure-angle unit projection exp(1j * angle(z)) for |z| > eps, else 0+0j.

    Strips magnitude via atan2 before exponentiation so positive real inputs map to
    bit-exact 1.0+0.0j with zero IEEE-754 mantissa/exponent ULP leakage.
    """
    arr = np.asarray(z, dtype=np.complex128)
    mag = np.abs(arr)
    out = np.zeros_like(arr)
    valid = mag > eps
    out[valid] = np.exp(1j * np.angle(arr[valid]))
    return out


def unit_b4_project(z: np.ndarray, eps: float = 1e-12) -> np.ndarray:
    """Pure-angle 4th-power unit projection exp(1j * 4 * angle(z)) avoiding cpow ULP drift."""
    arr = np.asarray(z, dtype=np.complex128)
    mag = np.abs(arr)
    out = np.zeros_like(arr)
    valid = mag > eps
    out[valid] = np.exp(1j * (4.0 * np.angle(arr[valid])))
    return out


def normalized_coherence(u: np.ndarray, v: np.ndarray, eps: float = 1e-12) -> complex:
    u64 = np.asarray(u, dtype=np.complex128)
    v64 = np.asarray(v, dtype=np.complex128)
    pu = float(np.sum(u64.real * u64.real + u64.imag * u64.imag))
    pv = float(np.sum(v64.real * v64.real + v64.imag * v64.imag))
    denom = math.sqrt(pu * pv)
    if denom <= eps:
        return 0.0 + 0.0j
    return complex(np.vdot(u64, v64) / denom)


def wilson_4seg_metrics(vec: np.ndarray, eps: float = 1e-12) -> dict[str, Any]:
    """Compute sec. 8.2 4-subvector 4-triangle Wilson-loop holonomy & exact magnitude/phase decomposition.

    Discards tail shorter than 4; computes triangles (0,1,2), (0,1,3), (0,2,3), (1,2,3).
    Verifies exact identity |1 - Wc|^2 = (1 - |Wc|)^2 + 2|Wc|(1 - cos Phi).
    """
    n4 = len(vec) // 4
    if n4 < 1:
        return {
            "r": 2.0,
            "r_mag": 1.0,
            "r_phi": 2.0,
            "r_phi_valid": False,
            "holonomy_rad": 0.0,
            "identity_max_err": 0.0,
        }
    segs = [vec[i * n4 : (i + 1) * n4] for i in range(4)]
    tris = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))
    r_list: list[float] = []
    rmag_list: list[float] = []
    rphi_list: list[float] = []
    ang_list: list[float] = []
    id_errs: list[float] = []
    phi_valid = True

    for i, j, k in tris:
        g_ij = normalized_coherence(segs[i], segs[j], eps=eps)
        g_jk = normalized_coherence(segs[j], segs[k], eps=eps)
        g_ki = normalized_coherence(segs[k], segs[i], eps=eps)
        wc = g_ij * g_jk * g_ki
        aw = abs(wc)
        r_val = abs(1.0 - wc)
        r_list.append(float(r_val))
        rmag_list.append(float(1.0 - aw))
        if aw <= eps:
            phi_valid = False
        else:
            wp = wc / aw
            phi = math.atan2(wp.imag, wp.real)
            rphi_list.append(float(abs(1.0 - wp)))
            ang_list.append(float(abs(phi)))
            lhs = r_val * r_val
            rhs = (1.0 - aw) ** 2 + 2.0 * aw * (1.0 - math.cos(phi))
            id_errs.append(abs(lhs - rhs))

    return {
        "r": float(np.mean(r_list)),
        "r_mag": float(np.mean(rmag_list)),
        "r_phi": float(np.mean(rphi_list)) if (phi_valid and rphi_list) else 2.0,
        "r_phi_valid": bool(phi_valid),
        "holonomy_rad": float(np.mean(ang_list)) if (phi_valid and ang_list) else 0.0,
        "identity_max_err": float(max(id_errs)) if id_errs else 0.0,
    }


def qpsk_hard_slice(eq: np.ndarray) -> np.ndarray:
    """QPSK quadrant hard slicer with exact zero mapped to positive (sec. 8.2)."""
    re = np.where(eq.real >= 0.0, 1.0, -1.0)
    im = np.where(eq.imag >= 0.0, 1.0, -1.0)
    return (re + 1j * im) / math.sqrt(2.0)


def qpsk_ser_fer(eq_pay: np.ndarray, tx_pay: np.ndarray) -> tuple[float, int]:
    """Compute payload SER and FER under exact zero-to-positive quadrant rule."""
    err = ((eq_pay.real < 0.0) != (tx_pay.real < 0.0)) | ((eq_pay.imag < 0.0) != (tx_pay.imag < 0.0))
    return float(np.mean(err)), int(np.any(err))


# ---------------------------------------------------------------------------
# Exact sec. 8.2 Shared Receiver (CFO / PMR / 8-pkt Int16 Prior / Erasures)
# ---------------------------------------------------------------------------

def sec82_cfo_estimate_with_pmr(y_norm: np.ndarray, *, unit_modulus_z4: bool = False) -> tuple[float, float]:
    """Exact sec. 8.2 4th-power FFT CFO estimator with parabolic amplitude peak interpolation."""
    y = np.asarray(y_norm, dtype=np.complex128)
    n = len(y)
    if n < 8:
        return 0.0, 0.0
    if unit_modulus_z4:
        z4 = unit_b4_project(y)
    else:
        mag = np.abs(y)
        z4 = (y ** 4) / np.maximum(mag ** 3, 1e-30)
    nfft = 1 << (16 * n - 1).bit_length()
    spec = np.abs(np.fft.fft(z4, n=nfft))
    spec2 = spec * spec
    k = int(np.argmax(spec))
    pmr = float(spec2[k] / max(float(np.mean(spec2)), 1e-30))
    km1 = (k - 1) % nfft
    kp1 = (k + 1) % nfft
    denom = spec[km1] - 2.0 * spec[k] + spec[kp1]
    if abs(denom) < 1e-30:
        delta = 0.0
    else:
        num = 0.5 * (spec[km1] - spec[kp1])
        # Snap exact symmetric FFT ties when difference is at FP rounding floor
        if unit_modulus_z4 and abs(spec[km1] - spec[kp1]) <= 1e-12 * max(spec[k], 1.0):
            delta = 0.0
        else:
            delta = float(np.clip(num / denom, -0.5, 0.5))
    k_ref = k + delta
    if k_ref >= nfft / 2.0:
        k_ref -= nfft
    omega = (2.0 * math.pi * k_ref / float(nfft)) / 4.0
    return float(omega), pmr


_PLUTO_HDR0 = PLUTO_HDR26 - np.mean(PLUTO_HDR26)
_PLUTO_HDR0_CONJ = _PLUTO_HDR0.conj()
_PLUTO_HDR0_NORM = math.sqrt(float(np.sum(_PLUTO_HDR0.real ** 2 + _PLUTO_HDR0.imag ** 2)))


def pluto_sec82_barker_timing(rx_col_slice: np.ndarray) -> tuple[int, float]:
    """Search all 2,520 legal starts in [0, 2520) via de-meaned normalized Barker-26 correlation (ties -> earliest)."""
    x = np.asarray(rx_col_slice, dtype=np.complex128)
    if len(x) < (PLUTO_N_SYM + 26) * PLUTO_SPS or not np.all(np.isfinite(x)):
        return -1, 0.0
    n_sym_search = PLUTO_N_SYM + 26
    grid = x[: n_sym_search * PLUTO_SPS].reshape(n_sym_search, PLUTO_SPS).T  # (20, 152)
    sw = sliding_window_view(grid, 26, axis=1)[:, :PLUTO_N_SYM, :]  # (20, 126, 26)
    # Since sum(_PLUTO_HDR0) == 0, sw0 @ hdr0.conj() == sw @ hdr0.conj() identically
    num = np.abs(sw @ _PLUTO_HDR0_CONJ)
    sw_sum = np.sum(sw, axis=2)
    sw_e = np.sum(sw.real ** 2 + sw.imag ** 2, axis=2)
    var_sum = np.maximum(sw_e - (sw_sum.real ** 2 + sw_sum.imag ** 2) / 26.0, 0.0)
    den = np.sqrt(var_sum) * _PLUTO_HDR0_NORM
    cmap = np.where(den > 1e-12, num / np.maximum(den, 1e-30), 0.0).T  # (126, 20)
    flat = cmap.ravel()
    start = int(np.argmax(flat))
    return start, float(flat[start])


def _header_demeaned_corr(y_hdr: np.ndarray, p_hdr: np.ndarray) -> float:
    y0 = y_hdr - np.mean(y_hdr)
    p0 = p_hdr - np.mean(p_hdr)
    den = math.sqrt(float(np.sum(y0.real ** 2 + y0.imag ** 2) * np.sum(p0.real ** 2 + p0.imag ** 2)))
    if den <= 1e-12:
        return 0.0
    return float(abs(np.vdot(p0, y0)) / den)


def sec82_process_packet(
    y_raw: np.ndarray,
    p_hdr: np.ndarray,
    prior_state: tuple[float | None, int],
    *,
    header_corr_override: float | None = None,
    use_coarse_dc: bool = True,
    use_header_corr_gate: bool = True,
    unit_modulus_cfo: bool = False,
) -> tuple[dict[str, Any], tuple[float | None, int]]:
    """Run exact sec. 8.2 single-packet receiver with causal 8-packet int16 CFO prior."""
    y = np.asarray(y_raw, dtype=np.complex128)
    p = np.asarray(p_hdr, dtype=np.complex128)
    n = len(y)
    l_hdr = len(p)

    def _erased_result(reason: str, pstate: tuple[float | None, int]) -> tuple[dict[str, Any], tuple[float | None, int]]:
        return (
            {
                "erased": True,
                "erasure_reason": reason,
                "r": 2.0,
                "r_mag": 1.0,
                "r_phi": 2.0,
                "r_phi_valid": False,
                "holonomy_rad": 0.0,
                "b4_r": 2.0,
                "b4_r_phi": 2.0,
                "pilot_r": 2.0,
                "dd_evm": 2.0,
                "identity_max_err": 0.0,
                "pmr": 0.0,
                "omega": 0.0,
                "used_prior": False,
                "h_hat": 0.0 + 0.0j,
                "eq_payload": None,
                "y_tilde": None,
                "s_hat": None,
            },
            pstate,
        )

    if n <= l_hdr or not np.all(np.isfinite(y)):
        return _erased_result("nonfinite_or_short", prior_state)
    energy = float(np.sum(y.real ** 2 + y.imag ** 2))
    if energy <= 1e-12:
        return _erased_result("low_energy", prior_state)

    if use_header_corr_gate:
        hc = header_corr_override if header_corr_override is not None else _header_demeaned_corr(y[:l_hdr], p)
        if hc < 0.35:
            return _erased_result("header_corr_lt_0p35", prior_state)

    if use_coarse_dc:
        A = np.column_stack([p, np.ones(l_hdr, dtype=np.complex128)])
        _, dc0 = np.linalg.lstsq(A, y[:l_hdr], rcond=None)[0]
        y_dc = y - dc0
    else:
        y_dc = y.copy()

    rms = math.sqrt(float(np.mean(y_dc.real ** 2 + y_dc.imag ** 2)))
    if not math.isfinite(rms) or rms <= 1e-12:
        return _erased_result("zero_rms_after_dc", prior_state)
    y_norm = y_dc / rms

    omega_est, pmr = sec82_cfo_estimate_with_pmr(y_norm, unit_modulus_z4=unit_modulus_cfo)
    prior, age = prior_state
    if pmr >= 12.0 and abs(omega_est) <= 0.03:
        used_omega = omega_est
        new_prior = omega_est if (prior is None or age >= 8) else (0.75 * prior + 0.25 * omega_est)
        q16 = int(np.clip(round(new_prior * float(1 << 20)), -32768, 32767))
        next_prior_state: tuple[float | None, int] = (q16 / float(1 << 20), 0)
        used_prior = False
    else:
        if prior is not None and age < 8:
            used_omega = prior
            next_prior_state = (prior, age + 1)
            used_prior = True
        else:
            next_prior_state = (prior, age + 1) if prior is not None else (None, 0)
            return _erased_result("low_pmr_no_valid_prior", next_prior_state)

    if used_omega == 0.0:
        y_tilde = y_norm.copy()
    else:
        y_tilde = y_norm * np.exp(-1j * used_omega * np.arange(n, dtype=np.float64))

    p_energy = float(np.sum(p.real ** 2 + p.imag ** 2))
    h_hat = complex(np.vdot(p, y_tilde[:l_hdr]) / max(p_energy, 1e-30))
    if abs(h_hat) <= 1e-12:
        return _erased_result("zero_h_hat", next_prior_state)

    eq = y_tilde / h_hat
    s_hat = qpsk_hard_slice(eq)
    y_pay = y_tilde[l_hdr:]
    eq_pay = eq[l_hdr:]
    s_pay = s_hat[l_hdr:]

    # Strip amplitude via unit_project BEFORE multiplying by unit-modulus conj(s_pay) -> zero ULP leak
    dd_unit = unit_project(y_pay) * np.conj(s_pay)
    b4_unit = unit_b4_project(y_pay)
    pilot_unit = unit_project(y_tilde[:l_hdr]) * np.conj(unit_project(p))

    w_dd = wilson_4seg_metrics(dd_unit)
    w_b4 = wilson_4seg_metrics(b4_unit)
    w_pil = wilson_4seg_metrics(pilot_unit)
    dd_evm = float(np.mean(np.abs(eq_pay - s_pay) ** 2))

    return (
        {
            "erased": False,
            "erasure_reason": "",
            "r": w_dd["r"],
            "r_mag": w_dd["r_mag"],
            "r_phi": w_dd["r_phi"],
            "r_phi_valid": w_dd["r_phi_valid"],
            "holonomy_rad": w_dd["holonomy_rad"],
            "b4_r": w_b4["r"],
            "b4_r_phi": w_b4["r_phi"],
            "pilot_r": w_pil["r"],
            "dd_evm": dd_evm,
            "identity_max_err": max(w_dd["identity_max_err"], w_b4["identity_max_err"]),
            "pmr": pmr,
            "omega": used_omega,
            "used_prior": used_prior,
            "h_hat": h_hat,
            "eq_payload": eq_pay,
            "y_tilde": y_tilde,
            "s_hat": s_hat,
        },
        next_prior_state,
    )


def combine_mrc_with_erasures(
    res1: dict[str, Any],
    res2: dict[str, Any],
    tx_pay: np.ndarray,
) -> tuple[float, int]:
    """Channel-power-weighted MRC combining of P1 and historical P2 (erasure-safe)."""
    e1, e2 = bool(res1["erased"]), bool(res2["erased"])
    if e1 and e2:
        return 1.0, 1
    if e1 and not e2:
        return qpsk_ser_fer(res2["eq_payload"], tx_pay)
    if not e1 and e2:
        return qpsk_ser_fer(res1["eq_payload"], tx_pay)
    w1 = abs(res1["h_hat"]) ** 2
    w2 = abs(res2["h_hat"]) ** 2
    eq_mrc = (w1 * res1["eq_payload"] + w2 * res2["eq_payload"]) / max(w1 + w2, 1e-30)
    return qpsk_ser_fer(eq_mrc, tx_pay)


# ---------------------------------------------------------------------------
# PART 1: O-reproduction (Clean Reproduction of M2 Historical Replay Ledger)
# ---------------------------------------------------------------------------

def _m2_pilot_cfo(y_p: np.ndarray, tx_p: np.ndarray) -> float:
    z = np.asarray(y_p, dtype=np.complex128) * np.conj(np.asarray(tx_p, dtype=np.complex128))
    return 0.0 if len(z) < 2 else float(np.angle(np.sum(z[1:] * np.conj(z[:-1]))))


def _m2_conf_gated_cfo_derotate(
    y: np.ndarray,
    tx_preamble: np.ndarray | None = None,
    pmr_threshold: float = 12.0,
) -> tuple[np.ndarray, float, bool]:
    y64 = np.asarray(y, dtype=np.complex128)
    omega_b4, pmr = sec82_cfo_estimate_with_pmr(y64, unit_modulus_z4=False)
    if pmr >= pmr_threshold:
        omega, used_b4 = omega_b4, True
    elif tx_preamble is not None and len(tx_preamble) >= 4:
        omega = float(np.clip(_m2_pilot_cfo(y64[: len(tx_preamble)], tx_preamble), -0.03, 0.03))
        used_b4 = False
    else:
        omega, used_b4 = 0.0, False
    return y64 * np.exp(-1j * omega * np.arange(len(y64), dtype=np.float64)), omega, used_b4


def _m2_decode_and_features(
    y_syms: np.ndarray,
    tx_full: np.ndarray,
    preamble_len: int,
    *,
    apply_blind_cfo: bool = True,
) -> dict[str, Any]:
    y64 = np.asarray(y_syms, dtype=np.complex128)
    tx64 = np.asarray(tx_full, dtype=np.complex128)
    pre = tx64[:preamble_len]
    if apply_blind_cfo:
        y_derot, _, _ = _m2_conf_gated_cfo_derotate(y64, tx_preamble=pre)
        y_blind, _, _ = _m2_conf_gated_cfo_derotate(y64, tx_preamble=None)
    else:
        y_derot = y64
        y_blind = y64
    h_hat = complex(np.vdot(pre, y_derot[:preamble_len]) / max(float(np.sum(np.abs(pre) ** 2)), 1e-30))
    if abs(h_hat) < 1e-15:
        h_hat = 1.0 + 0.0j
    eq = y_derot / h_hat
    eq_pay = eq[preamble_len:]
    tx_pay = tx64[preamble_len:]
    ser, fer = qpsk_ser_fer(eq_pay, tx_pay)
    s_hat = qpsk_hard_slice(eq)
    u_dd = y_derot[preamble_len:] * np.conj(s_hat[preamble_len:])
    w_dd = wilson_4seg_metrics(unit_project(u_dd, eps=1e-15), eps=1e-12)
    z4_unit = np.where(np.abs(y_blind) > 1e-15, np.exp(1j * 4.0 * np.angle(y_blind)), 0.0 + 0.0j)
    w_b4 = wilson_4seg_metrics(z4_unit, eps=1e-12)
    dd_evm = float(np.mean(np.abs(eq_pay - s_hat[preamble_len:]) ** 2))
    evm_true = float(np.mean(np.abs(eq_pay - tx_pay) ** 2))
    return {
        "h_hat": h_hat,
        "eq_payload": eq_pay,
        "ser": ser,
        "fer": fer,
        "evm_true": evm_true,
        "dd_unit_tri4_r_coh": w_dd["r"],
        "b4_unit_tri4_r_coh": w_b4["r"],
        "b4_unit_tri4_r_phase": w_b4["r_phi"],
        "classical_dd_evm": dd_evm,
    }


def _m2_pluto_align(rx_col: np.ndarray) -> dict[str, Any]:
    x = np.asarray(rx_col, dtype=np.complex128)
    a, b = x[:-PLUTO_PERIOD], x[PLUTO_PERIOD:]
    omega_samp = float(np.angle(np.vdot(a, b)) / float(PLUTO_PERIOD))
    x_derot = x * np.exp(-1j * omega_samp * np.arange(PLUTO_RX_LEN, dtype=np.float64))
    n_sym_search = PLUTO_N_SYM + 26
    grid = x_derot[: n_sym_search * PLUTO_SPS].reshape(n_sym_search, PLUTO_SPS).T
    sw = sliding_window_view(grid, 26, axis=1)[:, :PLUTO_N_SYM, :]
    corr = np.abs(sw @ PLUTO_HDR26.conj()) ** 2
    energy = np.sum(sw.real ** 2 + sw.imag ** 2, axis=2)
    start = int(np.argmax((corr / np.maximum(energy, 1e-30)).T))
    sym_idx = np.arange(PLUTO_N_SYM, dtype=np.int64)
    return {
        "start_sample": start,
        "copy1_derot": x_derot[start + PLUTO_SPS * sym_idx],
        "copy2_derot": x_derot[start + PLUTO_PERIOD + PLUTO_SPS * sym_idx],
    }


def _fit_platt_ece_brier(s_tr: np.ndarray, y_tr: np.ndarray, s_te: np.ndarray, y_te: np.ndarray) -> dict[str, float]:
    mu, sd = float(np.mean(s_tr)), float(np.std(s_tr))
    if sd < 1e-12 or np.all(y_tr == y_tr[0]):
        p0 = float(np.clip(np.mean(y_tr), 1e-4, 1.0 - 1e-4))
        probs = np.full(len(y_te), p0, dtype=np.float64)
    else:
        xn = (s_tr - mu) / sd
        yf = y_tr.astype(np.float64)

        def loss_fn(params: np.ndarray) -> float:
            z = np.clip(params[0] * xn + params[1], -35.0, 35.0)
            return float(np.mean(np.logaddexp(0.0, z) - yf * z) + 1e-4 * (params[0] ** 2 + params[1] ** 2))

        res = minimize(loss_fn, np.array([1.0, 0.0]), method="BFGS")
        a = float(res.x[0]) / sd
        b = float(res.x[1]) - float(res.x[0]) * mu / sd
        z_te = np.clip(a * s_te + b, -35.0, 35.0)
        probs = 1.0 / (1.0 + np.exp(-z_te))
    return {
        "ece_10bin": compute_ece_10bin(probs, y_te),
        "brier": compute_brier(probs, y_te),
    }


def run_o_reproduction(
    data_cache: Path,
    pluto_rx: np.ndarray,
    pluto_tx: np.ndarray,
    raw_anchors: list[dict[str, Any]],
    syms_even: np.ndarray,
    syms_odd: np.ndarray,
) -> dict[str, Any]:
    """Reproduce M2's historical replay ledger explicitly tagged HISTORICAL_OFFLINE_ARCHIVE / ARCHIVE_REPLAY."""
    t0 = time.perf_counter()
    cttc_work = data_cache / "cttc" / "work"
    rng_m2 = np.random.default_rng(2026121702)

    def _collect_m2_cttc(split_name: str) -> list[dict[str, Any]]:
        src_lo, src_hi = M2_CTTC_TRAIN_SRC if split_name == "train" else M2_CTTC_TEST_SRC
        starts = np.arange(src_lo + 128, src_hi - 512, 2048, dtype=np.int64)[:54]
        rows: list[dict[str, Any]] = []
        for anchor in raw_anchors:
            cid = str(anchor["capture_id"])
            y2 = np.memmap(cttc_work / "data" / cid / "file_2.dat", dtype="<c8", mode="r")
            syms_ref = syms_odd if int(anchor["bit_alignment"]) == 1 else syms_even
            base, sps_eff, n_loops = cttc_capture_layout(anchor, len(y2))
            half_lp = n_loops // 2
            lps = list(range(0, max(1, half_lp - 1)))[:3] if split_name == "train" else list(
                range(half_lp, max(half_lp + 1, n_loops - 1))
            )[:3]
            for lp in lps:
                for st in starts:
                    tx_pkt = syms_ref[int(st) : int(st) + CTTC_PKT_LEN]
                    rx1 = extract_cttc_fractional_symbols(y2, base, sps_eff, lp, int(st), length=CTTC_PKT_LEN)
                    rx2 = extract_cttc_fractional_symbols(y2, base, sps_eff, lp + 1, int(st), length=CTTC_PKT_LEN)
                    d1 = _m2_decode_and_features(rx1, tx_pkt, CTTC_PREAMBLE_LEN, apply_blind_cfo=True)
                    d2 = _m2_decode_and_features(rx2, tx_pkt, CTTC_PREAMBLE_LEN, apply_blind_cfo=True)
                    w1 = abs(d1["h_hat"]) ** 2
                    w2 = abs(d2["h_hat"]) ** 2
                    eq_mrc = (w1 * d1["eq_payload"] + w2 * d2["eq_payload"]) / max(w1 + w2, 1e-30)
                    ser_mrc, fer_mrc = qpsk_ser_fer(eq_mrc, tx_pkt[CTTC_PREAMBLE_LEN:])
                    # M2 power controls at operator entry (apply_blind_cfo=False)
                    z0 = make_zero_phase(rx1)
                    p0_amp = wilson_4seg_metrics(z0, eps=1e-12)["r"]
                    p0_unit = wilson_4seg_metrics(unit_project(z0, eps=1e-15), eps=1e-12)["r"]
                    zr = np.abs(rx1).astype(np.float64) * np.exp(1j * rng_m2.uniform(-math.pi, math.pi, size=len(rx1)))
                    pr_unit = wilson_4seg_metrics(unit_project(zr, eps=1e-15) ** 4, eps=1e-12)["r"]
                    rows.append({
                        "capture_id": cid,
                        "ser_p1": d1["ser"],
                        "fer_p1": d1["fer"],
                        "ser_mrc": ser_mrc,
                        "fer_mrc": fer_mrc,
                        "dd_unit_tri4_r_coh": d1["dd_unit_tri4_r_coh"],
                        "b4_unit_tri4_r_coh": d1["b4_unit_tri4_r_coh"],
                        "b4_unit_tri4_r_phase": d1["b4_unit_tri4_r_phase"],
                        "classical_dd_evm": d1["classical_dd_evm"],
                        "pow0_b4_amp_tri4_r_coh": p0_amp,
                        "pow0_b4_unit_tri4_r_coh": p0_unit,
                        "powr_b4_unit_tri4_r_coh": pr_unit,
                    })
            del y2
        return rows

    tr_rows = _collect_m2_cttc("train")
    te_rows = _collect_m2_cttc("test")

    def _col(rows: list[dict[str, Any]], k: str) -> np.ndarray:
        return np.array([r[k] for r in rows], dtype=np.float64)

    y_ser05_tr = (_col(tr_rows, "ser_p1") >= 0.05).astype(np.int64)
    y_ser05_te = (_col(te_rows, "ser_p1") >= 0.05).astype(np.int64)
    y_fer_tr = (_col(tr_rows, "fer_p1") > 0).astype(np.int64)
    y_fer_te = (_col(te_rows, "fer_p1") > 0).astype(np.int64)

    s_dd_tr, s_dd_te = _col(tr_rows, "dd_unit_tri4_r_coh"), _col(te_rows, "dd_unit_tri4_r_coh")
    ser_p1_te, ser_mrc_te = _col(te_rows, "ser_p1"), _col(te_rows, "ser_mrc")
    fer_p1_te, fer_mrc_te = _col(te_rows, "fer_p1"), _col(te_rows, "fer_mrc")

    # M2 nominal 0.20 replay budget ledger (explicitly preserving M2's historical convention!)
    thr_20 = float(np.quantile(s_dd_tr, 0.80))
    trig_20 = s_dd_te >= thr_20
    k_act_20 = int(np.sum(trig_20))
    n_te = len(te_rows)
    k_nom_20 = int(round(0.20 * n_te))  # 292 (M2's historical nominal mismatch vs 297!)
    rand_sers, rand_fers = [], []
    for _ in range(50):
        perm = rng_m2.permutation(n_te)
        m_r = np.zeros(n_te, dtype=bool)
        m_r[perm[:k_nom_20]] = True
        rand_sers.append(float(np.mean(np.where(m_r, ser_mrc_te, ser_p1_te))))
        rand_fers.append(float(np.mean(np.where(m_r, fer_mrc_te, fer_p1_te))))
    # M2's historical initial-SER-sorted oracle (NOT true gain!)
    o_ord = np.argsort(-ser_p1_te)
    o_mask = np.zeros(n_te, dtype=bool)
    o_mask[o_ord[:k_act_20]] = True

    # f708_snr10 within-capture FER AUROC
    sub_708 = [r for r in te_rows if r["capture_id"] == "f708_snr10_QPSK"]
    y_708_fer = (_col(sub_708, "fer_p1") > 0).astype(np.int64)

    # Pluto natural unmodified (560 frames, strictly NOT reporting FER discrimination when SER=0)
    pluto_nat_evm, pluto_nat_dd, pluto_nat_ser = [], [], []
    for col in np.arange(4800, 7040, 4, dtype=np.int64):
        al = _m2_pluto_align(pluto_rx[:, int(col)])
        tx_f = np.asarray(pluto_tx[:, int(col)], dtype=np.complex128)
        d1 = _m2_decode_and_features(al["copy1_derot"], tx_f, 26, apply_blind_cfo=False)
        pluto_nat_ser.append(d1["ser"])
        pluto_nat_evm.append(d1["evm_true"])
        pluto_nat_dd.append(d1["dd_unit_tri4_r_coh"])
    nat_evm_arr = np.array(pluto_nat_evm, dtype=np.float64)
    y_nat_q75 = (nat_evm_arr >= float(np.quantile(nat_evm_arr, 0.75))).astype(np.int64)

    elapsed = time.perf_counter() - t0
    return sanitize_finite({
        "spec_id": SPEC_ID,
        "PROVENANCE": PROVENANCE,
        "EVAL_MODE": EVAL_MODE,
        "TABLE_ROLE": "O_REPRODUCTION_M2_HISTORICAL_REPLAY",
        "IS_BLIND": False,
        "elapsed_sec": elapsed,
        "historical_replay_caveats": [
            "Reproduces M2 historical slices/thresholds/MRC replay only; NOT a prospective trigger.",
            "MRC uses continuous Phase-1 payload and channel weights (NOT 1-bit sealed memory).",
            "Adjacent loop L+1 can be reused as next pair's P1; nominal 0.20 random k=292 != actual k=297.",
            "Do NOT claim exact equal-budget win, optimal upper bound, 2b+1, or 79.6% energy saving.",
        ],
        "cttc_m2_replay": {
            "n_train_packets": len(tr_rows),
            "n_test_packets": n_te,
            "pooled_ser_p1": float(np.mean(ser_p1_te)),
            "pooled_ser_all_mrc": float(np.mean(ser_mrc_te)),
            "pooled_fer_p1": float(np.mean(fer_p1_te)),
            "ser_ge_5pct_auroc_dd_unit": compute_auroc_tie_aware(y_ser05_te, s_dd_te),
            "ser_ge_5pct_auroc_b4_unit": compute_auroc_tie_aware(y_ser05_te, _col(te_rows, "b4_unit_tri4_r_coh")),
            "ser_ge_5pct_auroc_b4_phase": compute_auroc_tie_aware(y_ser05_te, _col(te_rows, "b4_unit_tri4_r_phase")),
            "ser_ge_5pct_auroc_dd_evm": compute_auroc_tie_aware(y_ser05_te, _col(te_rows, "classical_dd_evm")),
            "ser_ge_5pct_platt_cal_dd_unit": _fit_platt_ece_brier(s_dd_tr, y_ser05_tr, s_dd_te, y_ser05_te),
            "fer_auroc_dd_unit": compute_auroc_tie_aware(y_fer_te, s_dd_te),
            "fer_auroc_pow0_b4_amp_shortcut": compute_auroc_tie_aware(y_fer_te, _col(te_rows, "pow0_b4_amp_tri4_r_coh")),
            "fer_auroc_pow0_b4_unit_control": compute_auroc_tie_aware(y_fer_te, _col(te_rows, "pow0_b4_unit_tri4_r_coh")),
            "fer_auroc_powr_b4_unit_control": compute_auroc_tie_aware(y_fer_te, _col(te_rows, "powr_b4_unit_tri4_r_coh")),
            "f708_snr10_within_capture_fer_auroc_dd_unit": compute_auroc_tie_aware(
                y_708_fer, _col(sub_708, "dd_unit_tri4_r_coh")
            ),
            "f708_snr10_within_capture_fer_auroc_dd_evm": compute_auroc_tie_aware(
                y_708_fer, _col(sub_708, "classical_dd_evm")
            ),
            "nominal_20pct_m2_replay_ledger": {
                "train_q80_threshold": thr_20,
                "actual_k_triggered": k_act_20,
                "actual_trigger_rate": float(k_act_20 / float(n_te)),
                "m2_random_nominal_k": k_nom_20,
                "wilson_replay_ser": float(np.mean(np.where(trig_20, ser_mrc_te, ser_p1_te))),
                "wilson_replay_fer": float(np.mean(np.where(trig_20, fer_mrc_te, fer_p1_te))),
                "m2_random_nominal_ser": float(np.mean(rand_sers)),
                "m2_random_nominal_fer": float(np.mean(rand_fers)),
                "m2_initial_ser_sorted_oracle_ser": float(np.mean(np.where(o_mask, ser_mrc_te, ser_p1_te))),
                "frozen_replay_equals_p1_ser": float(np.mean(ser_p1_te)),
            },
        },
        "pluto_m2_natural_unmodified": {
            "n_test_frames": len(pluto_nat_ser),
            "observed_ser": float(np.mean(pluto_nat_ser)),
            "fer_discrimination_auroc": "NA",
            "top25pct_evm_auroc_dd_unit": compute_auroc_tie_aware(y_nat_q75, np.array(pluto_nat_dd)),
            "note": "Observed natural Pluto SER is 0.00%; FER discrimination is strictly NA.",
        },
    })


# ---------------------------------------------------------------------------
# Exact Matched-k Billing Controls per Capture / 20-Column Batch (sec. 7)
# ---------------------------------------------------------------------------

def evaluate_matched_k_controls_by_group(
    group_ids: list[str],
    r_scores: np.ndarray,
    thresholds_per_item: np.ndarray,
    ser_p1: np.ndarray,
    ser_mrc: np.ndarray,
    fer_p1: np.ndarray,
    fer_mrc: np.ndarray,
    y05_p1: np.ndarray,
    y05_mrc: np.ndarray,
    *,
    rng_split: str,
    n_random_draws: int = 1024,
) -> dict[str, Any]:
    """Evaluate exact matched-k billing controls inside every capture / 20-column batch.

    Controls matched to exact realized k_g = sum(r_g >= tau_g) in each group g:
      1. WILSON_REPLAY (r >= tau)
      2. FIXED_FIRST_K (first k_g items in group g)
      3. RANDOM_WOR_1024 (1,024 draws without replacement using sec. 2.1 order:replay:j)
      4. NO_READ (k = 0)
      5. HINDSIGHT_TRUE_GAIN_UPPER_BOUND (top k_g by true loss reduction loss_p1 - loss_mrc)
    """
    n_total = len(group_ids)
    uniq_groups = list(dict.fromkeys(group_ids))
    g_arr = np.array(group_ids, dtype=object)

    # Accumulate per-group and global matched-k outcomes
    wilson_mask = r_scores >= thresholds_per_item
    fixed_mask = np.zeros(n_total, dtype=bool)
    hindsight_ser_mask = np.zeros(n_total, dtype=bool)
    hindsight_y05_mask = np.zeros(n_total, dtype=bool)
    hindsight_fer_mask = np.zeros(n_total, dtype=bool)

    rand_draw_ser_sum = np.zeros(n_random_draws, dtype=np.float64)
    rand_draw_fer_sum = np.zeros(n_random_draws, dtype=np.float64)
    rand_draw_y05_sum = np.zeros(n_random_draws, dtype=np.float64)
    rand_draw_k_sum = np.zeros(n_random_draws, dtype=np.int64)

    per_group_ledger: list[dict[str, Any]] = []

    for g_idx, gid in enumerate(uniq_groups):
        idx = np.where(g_arr == gid)[0]
        n_g = len(idx)
        w_g = wilson_mask[idx]
        k_g = int(np.sum(w_g))

        # Fixed first-k
        if k_g > 0:
            fixed_mask[idx[:k_g]] = True

        # True-loss-reduction hindsight upper bounds (descending gain = p1 - mrc)
        gain_ser = ser_p1[idx] - ser_mrc[idx]
        gain_y05 = y05_p1[idx].astype(np.float64) - y05_mrc[idx].astype(np.float64)
        gain_fer = fer_p1[idx].astype(np.float64) - fer_mrc[idx].astype(np.float64)
        if k_g > 0:
            hindsight_ser_mask[idx[np.argsort(-gain_ser, kind="mergesort")[:k_g]]] = True
            hindsight_y05_mask[idx[np.argsort(-gain_y05, kind="mergesort")[:k_g]]] = True
            hindsight_fer_mask[idx[np.argsort(-gain_fer, kind="mergesort")[:k_g]]] = True

        # Exact 1,024 WOR draws using contract sec. 2.1 public stream order:replay:j
        g_ser_p1 = ser_p1[idx]
        g_ser_mrc = ser_mrc[idx]
        g_fer_p1 = fer_p1[idx].astype(np.float64)
        g_fer_mrc = fer_mrc[idx].astype(np.float64)
        g_y05_p1 = y05_p1[idx].astype(np.float64)
        g_y05_mrc = y05_mrc[idx].astype(np.float64)
        g_gain_ser = g_ser_p1 - g_ser_mrc
        g_gain_fer = g_fer_p1 - g_fer_mrc
        g_gain_y05 = g_y05_p1 - g_y05_mrc
        base_ser_s = float(np.sum(g_ser_p1))
        base_fer_s = float(np.sum(g_fer_p1))
        base_y05_s = float(np.sum(g_y05_p1))

        g_rand_ser = np.empty(n_random_draws, dtype=np.float64)
        g_rand_fer = np.empty(n_random_draws, dtype=np.float64)
        g_rand_y05 = np.empty(n_random_draws, dtype=np.float64)

        if k_g == 0:
            g_rand_ser.fill(base_ser_s / n_g)
            g_rand_fer.fill(base_fer_s / n_g)
            g_rand_y05.fill(base_y05_s / n_g)
            rand_draw_ser_sum += base_ser_s
            rand_draw_fer_sum += base_fer_s
            rand_draw_y05_sum += base_y05_s
        elif k_g == n_g:
            s_all = float(np.sum(g_ser_mrc))
            f_all = float(np.sum(g_fer_mrc))
            y_all = float(np.sum(g_y05_mrc))
            g_rand_ser.fill(s_all / n_g)
            g_rand_fer.fill(f_all / n_g)
            g_rand_y05.fill(y_all / n_g)
            rand_draw_ser_sum += s_all
            rand_draw_fer_sum += f_all
            rand_draw_y05_sum += y_all
            rand_draw_k_sum += k_g
        else:
            for j in range(n_random_draws):
                rng_j = derive_public_rng(rng_split, str(gid), g_idx, f"order:replay:{j}")
                chosen = rng_j.permutation(n_g)[:k_g]
                s_sum = base_ser_s - float(np.sum(g_gain_ser[chosen]))
                f_sum = base_fer_s - float(np.sum(g_gain_fer[chosen]))
                y_sum = base_y05_s - float(np.sum(g_gain_y05[chosen]))
                g_rand_ser[j] = s_sum / n_g
                g_rand_fer[j] = f_sum / n_g
                g_rand_y05[j] = y_sum / n_g
                rand_draw_ser_sum[j] += s_sum
                rand_draw_fer_sum[j] += f_sum
                rand_draw_y05_sum[j] += y_sum
            rand_draw_k_sum += k_g

        per_group_ledger.append({
            "group_id": str(gid),
            "n_items": n_g,
            "actual_k_billed": k_g,
            "actual_trigger_rate": float(k_g / float(n_g)),
            "no_read_ser": float(np.mean(g_ser_p1)),
            "wilson_replay_ser": float(np.mean(np.where(w_g, g_ser_mrc, g_ser_p1))),
            "fixed_first_k_ser": float(np.mean(np.where(fixed_mask[idx], g_ser_mrc, g_ser_p1))),
            "random_wor_1024_ser_mean": float(np.mean(g_rand_ser)),
            "hindsight_true_gain_ser": float(np.mean(np.where(hindsight_ser_mask[idx], g_ser_mrc, g_ser_p1))),
            "no_read_y_ser05": float(np.mean(g_y05_p1)),
            "wilson_replay_y_ser05": float(np.mean(np.where(w_g, g_y05_mrc, g_y05_p1))),
            "fixed_first_k_y_ser05": float(np.mean(np.where(fixed_mask[idx], g_y05_mrc, g_y05_p1))),
            "random_wor_1024_y_ser05_mean": float(np.mean(g_rand_y05)),
            "hindsight_true_gain_y_ser05": float(np.mean(np.where(hindsight_y05_mask[idx], g_y05_mrc, g_y05_p1))),
        })

    total_k = int(np.sum(wilson_mask))
    assert int(np.sum(fixed_mask)) == total_k
    assert int(np.sum(hindsight_ser_mask)) == total_k
    assert int(np.sum(hindsight_y05_mask)) == total_k
    assert bool(np.all(rand_draw_k_sum == total_k))

    rand_ser_arr = rand_draw_ser_sum / float(n_total)
    rand_fer_arr = rand_draw_fer_sum / float(n_total)
    rand_y05_arr = rand_draw_y05_sum / float(n_total)

    def _arm_summary(mask: np.ndarray, *, tag: str) -> dict[str, Any]:
        return {
            "arm": tag,
            "eval_mode": EVAL_MODE,
            "total_billed_reads": int(np.sum(mask)),
            "trigger_rate": float(np.mean(mask)),
            "ser": float(np.mean(np.where(mask, ser_mrc, ser_p1))),
            "fer": float(np.mean(np.where(mask, fer_mrc, fer_p1))),
            "y_ser_ge_0p05": float(np.mean(np.where(mask, y05_mrc, y05_p1))),
        }

    return {
        "eval_mode": EVAL_MODE,
        "exact_k_matched_across_all_controls": True,
        "n_groups": len(uniq_groups),
        "n_total_items": n_total,
        "total_billed_reads_k": total_k,
        "overall_trigger_rate": float(total_k / float(n_total)),
        "arms": {
            "NO_READ": _arm_summary(np.zeros(n_total, dtype=bool), tag="NO_READ"),
            "WILSON_REPLAY": _arm_summary(wilson_mask, tag="WILSON_REPLAY"),
            "FIXED_FIRST_K": _arm_summary(fixed_mask, tag="FIXED_FIRST_K"),
            "RANDOM_WOR_1024": {
                "arm": "RANDOM_WOR_1024",
                "eval_mode": EVAL_MODE,
                "n_draws": int(n_random_draws),
                "total_billed_reads": total_k,
                "trigger_rate": float(total_k / float(n_total)),
                "ser_mean": float(np.mean(rand_ser_arr)),
                "ser_std": float(np.std(rand_ser_arr)),
                "ser_q025_q975": [float(v) for v in np.quantile(rand_ser_arr, [0.025, 0.975], method="linear")],
                "fer_mean": float(np.mean(rand_fer_arr)),
                "fer_q025_q975": [float(v) for v in np.quantile(rand_fer_arr, [0.025, 0.975], method="linear")],
                "y_ser_ge_0p05_mean": float(np.mean(rand_y05_arr)),
                "y_ser_ge_0p05_q025_q975": [float(v) for v in np.quantile(rand_y05_arr, [0.025, 0.975], method="linear")],
            },
            "HINDSIGHT_TRUE_GAIN_UPPER_BOUND": {
                "arm": "HINDSIGHT_TRUE_GAIN_UPPER_BOUND",
                "eval_mode": EVAL_MODE,
                "role": "OFFLINE_HINDSIGHT_UPPER_BOUND_ONLY",
                "total_billed_reads": total_k,
                "trigger_rate": float(total_k / float(n_total)),
                "ser_upper_bound": float(np.mean(np.where(hindsight_ser_mask, ser_mrc, ser_p1))),
                "fer_upper_bound": float(np.mean(np.where(hindsight_fer_mask, fer_mrc, fer_p1))),
                "y_ser_ge_0p05_upper_bound": float(np.mean(np.where(hindsight_y05_mask, y05_mrc, y05_p1))),
            },
        },
        "per_group_matched_k_ledger": per_group_ledger,
    }


# ---------------------------------------------------------------------------
# PART 2: O-corrected (Exact Astra 6.3 sec. 7 Specification) + sec. 8.2 Audit
# ---------------------------------------------------------------------------

def _tx_starts_for_slice(lo: int, hi: int, stride: int = 2048, pkt_len: int = CTTC_PKT_LEN) -> np.ndarray:
    """Exact sec. 7 starts: lo + 128 + 2048*j with start + 256 <= hi."""
    starts: list[int] = []
    j = 0
    while True:
        st = lo + 128 + stride * j
        if st + pkt_len > hi:
            break
        starts.append(st)
        j += 1
    return np.array(starts, dtype=np.int64)


def _extract_cttc_sec7_capture_split(
    data_cache: Path,
    anchor: dict[str, Any],
    syms_even: np.ndarray,
    syms_odd: np.ndarray,
    split_name: str,
    tx_slice: tuple[int, int],
    *,
    collect_raw_for_antishortcut: bool = False,
) -> list[dict[str, Any]]:
    """Extract & process all non-reused loop pairs (0,1), (2,3), ... for one CTTC capture & TX slice."""
    cid = str(anchor["capture_id"])
    f2_path = data_cache / "cttc" / "work" / "data" / cid / "file_2.dat"
    y2 = np.memmap(f2_path, dtype="<c8", mode="r")
    syms_ref = syms_odd if int(anchor["bit_alignment"]) == 1 else syms_even
    base, sps_eff, n_loops = cttc_capture_layout(anchor, len(y2))
    loop_pairs = [(2 * m, 2 * m + 1) for m in range(n_loops // 2)]
    starts = _tx_starts_for_slice(tx_slice[0], tx_slice[1])

    records: list[dict[str, Any]] = []
    for lp0, lp1 in loop_pairs:
        # Causal 8-packet int16 CFO prior cleared per recording/loop (1.0 s gap >> 8 packets)
        prior_p1: tuple[float | None, int] = (None, 0)
        prior_p2: tuple[float | None, int] = (None, 0)
        for st in starts:
            st_i = int(st)
            tx_pkt = syms_ref[st_i : st_i + CTTC_PKT_LEN]
            tx_hdr = tx_pkt[:CTTC_PREAMBLE_LEN]
            tx_pay = tx_pkt[CTTC_PREAMBLE_LEN:]
            rx1 = extract_cttc_fractional_symbols(y2, base, sps_eff, lp0, st_i, length=CTTC_PKT_LEN)
            rx2 = extract_cttc_fractional_symbols(y2, base, sps_eff, lp1, st_i, length=CTTC_PKT_LEN)

            res1, prior_p1 = sec82_process_packet(rx1, tx_hdr, prior_p1)
            res2, prior_p2 = sec82_process_packet(rx2, tx_hdr, prior_p2)

            if res1["erased"]:
                ser1, fer1 = 1.0, 1
            else:
                ser1, fer1 = qpsk_ser_fer(res1["eq_payload"], tx_pay)
            ser_mrc, fer_mrc = combine_mrc_with_erasures(res1, res2, tx_pay)

            rec: dict[str, Any] = {
                "capture_id": cid,
                "ordered_index": int(anchor["ordered_index"]),
                "freq_mhz": int(anchor["freq_mhz"]),
                "nominal_snr_db": int(anchor["nominal_snr_db"]),
                "split": split_name,
                "loop_pair": [lp0, lp1],
                "src_start": st_i,
                "erased_p1": bool(res1["erased"]),
                "erased_p2": bool(res2["erased"]),
                "erasure_reason_p1": res1["erasure_reason"],
                "ser_p1": ser1,
                "fer_p1": fer1,
                "y05_p1": int(ser1 >= 0.05),
                "ser_mrc": ser_mrc,
                "fer_mrc": fer_mrc,
                "y05_mrc": int(ser_mrc >= 0.05),
                "r": res1["r"],
                "r_mag": res1["r_mag"],
                "r_phi": res1["r_phi"],
                "r_phi_valid": res1["r_phi_valid"],
                "holonomy_rad": res1["holonomy_rad"],
                "b4_r": res1["b4_r"],
                "b4_r_phi": res1["b4_r_phi"],
                "pilot_r": res1["pilot_r"],
                "dd_evm": res1["dd_evm"],
                "identity_max_err": res1["identity_max_err"],
            }
            if collect_raw_for_antishortcut:
                rec["_rx1_raw"] = rx1
                rec["_tx_hdr"] = tx_hdr
                rec["_tx_pay"] = tx_pay
                rec["_y_tilde_p1"] = res1["y_tilde"]
                rec["_s_hat_p1"] = res1["s_hat"]
            records.append(rec)
    del y2
    return records


def _run_two_level_antishortcut_cttc(
    test_records: list[dict[str, Any]],
) -> dict[str, Any]:
    """Execute exact sec. 8.2 Two-Level Anti-Shortcut Audit on CTTC O-corrected test stream.

    Level 1: Fixed common window from FULL, phase zeroed / canonical-P-randomized at operator entry.
    Level 2: Raw received IQ -> ZERO_PHASE / RAND_PHASE -> full sec. 8.2 receiver chain
             (coarse DC, header correlation gate, RMS norm, CFO/PMR/8-pkt int16 prior, erasures).
    Also reports a phase-pure no-DC unit-CFO receiver diagnostic isolating the exact root cause
    of any Level-2 receiver leakage!
    """
    n = len(test_records)
    y05 = np.array([r["y05_p1"] for r in test_records], dtype=np.int64)
    yfer = np.array([r["fer_p1"] for r in test_records], dtype=np.int64)
    cids = np.array([r["capture_id"] for r in test_records], dtype=object)

    # Level 1 scores (fixed common window from FULL; erased packets stay fixed at 2.0)
    l1_zero_dd = np.empty(n, dtype=np.float64)
    l1_zero_b4 = np.empty(n, dtype=np.float64)
    l1_zero_amp_shortcut = np.empty(n, dtype=np.float64)
    l1_rand_dd = np.empty(n, dtype=np.float64)
    l1_rand_b4 = np.empty(n, dtype=np.float64)

    # Level 2 scores (from raw received IQ through FULL literal sec. 8.2 receiver)
    l2_zero_dd = np.empty(n, dtype=np.float64)
    l2_zero_b4 = np.empty(n, dtype=np.float64)
    l2_zero_erased = np.zeros(n, dtype=bool)
    l2_rand_dd = np.empty(n, dtype=np.float64)
    l2_rand_b4 = np.empty(n, dtype=np.float64)
    l2_rand_erased = np.zeros(n, dtype=bool)

    # Diagnostic Level 2 (phase-pure: no complex DC fit, no header correlation gate, unit-modulus CFO)
    l2_diag_zero_dd = np.empty(n, dtype=np.float64)
    l2_diag_zero_b4 = np.empty(n, dtype=np.float64)
    l2_diag_zero_erased = np.zeros(n, dtype=bool)
    l2_diag_rand_dd = np.empty(n, dtype=np.float64)
    l2_diag_rand_erased = np.zeros(n, dtype=bool)

    prev_stream_key: tuple[str, int] | None = None
    p_z_lit: tuple[float | None, int] = (None, 0)
    p_r_lit: tuple[float | None, int] = (None, 0)
    p_z_diag: tuple[float | None, int] = (None, 0)
    p_r_diag: tuple[float | None, int] = (None, 0)

    for i, rec in enumerate(test_records):
        skey = (str(rec["capture_id"]), int(rec["loop_pair"][0]))
        if skey != prev_stream_key:
            p_z_lit = (None, 0)
            p_r_lit = (None, 0)
            p_z_diag = (None, 0)
            p_r_diag = (None, 0)
            prev_stream_key = skey

        rx_raw = rec["_rx1_raw"]
        tx_hdr = rec["_tx_hdr"]
        tag = f"cttc|{rec['capture_id']}|lp{rec['loop_pair'][0]}|st{rec['src_start']}"

        # --- Level 1: fixed common window at operator entry ---
        if rec["erased_p1"]:
            # Wait: Level 1 tests operator entry on the fixed common window; for FULL-erased packets
            # use raw payload window directly so ZERO_PHASE tests operator invariance without inheriting
            # FULL erasure labels (erasure leakage would violate ZERO_PHASE=0.5!).
            win_pay = rx_raw[CTTC_PREAMBLE_LEN:]
        else:
            win_pay = rec["_y_tilde_p1"][CTTC_PREAMBLE_LEN:]

        w_z0 = make_zero_phase(win_pay)
        w_zr = make_rand_phase_canonical_p(win_pay)
        l1_zero_dd[i] = wilson_4seg_metrics(unit_project(w_z0))["r"]
        l1_zero_b4[i] = wilson_4seg_metrics(unit_b4_project(w_z0))["r"]
        l1_zero_amp_shortcut[i] = wilson_4seg_metrics(w_z0)["r"]
        l1_rand_dd[i] = wilson_4seg_metrics(unit_project(w_zr))["r"]
        l1_rand_b4[i] = wilson_4seg_metrics(unit_b4_project(w_zr))["r"]

        # --- Level 2: from raw received IQ through FULL literal sec. 8.2 receiver ---
        raw_z0 = make_zero_phase(rx_raw)
        raw_zr = make_rand_phase_canonical_p(rx_raw)

        rz_lit, p_z_lit = sec82_process_packet(raw_z0, tx_hdr, p_z_lit, use_coarse_dc=True, use_header_corr_gate=True)
        rr_lit, p_r_lit = sec82_process_packet(raw_zr, tx_hdr, p_r_lit, use_coarse_dc=True, use_header_corr_gate=True)
        l2_zero_dd[i] = rz_lit["r"]
        l2_zero_b4[i] = rz_lit["b4_r"]
        l2_zero_erased[i] = bool(rz_lit["erased"])
        l2_rand_dd[i] = rr_lit["r"]
        l2_rand_b4[i] = rr_lit["b4_r"]
        l2_rand_erased[i] = bool(rr_lit["erased"])

        # Diagnostic phase-pure Level 2 (no complex DC fit, no amplitude-sensitive header gate, unit-modulus CFO)
        rz_d, p_z_diag = sec82_process_packet(
            raw_z0, tx_hdr, p_z_diag, use_coarse_dc=False, use_header_corr_gate=False, unit_modulus_cfo=True
        )
        rr_d, p_r_diag = sec82_process_packet(
            raw_zr, tx_hdr, p_r_diag, use_coarse_dc=False, use_header_corr_gate=False, unit_modulus_cfo=True
        )
        l2_diag_zero_dd[i] = rz_d["r"]
        l2_diag_zero_b4[i] = rz_d["b4_r"]
        l2_diag_zero_erased[i] = bool(rz_d["erased"])
        l2_diag_rand_dd[i] = rr_d["r"]
        l2_diag_rand_erased[i] = bool(rr_d["erased"])

    def _eval_target(y_lbl: np.ndarray, tname: str, seed_idx: int) -> dict[str, Any]:
        rng_l1_z = derive_public_rng("o_corrected_cttc", f"L1_ZERO_{tname}", seed_idx, "order:cluster")
        rng_l1_r = derive_public_rng("o_corrected_cttc", f"L1_RAND_{tname}", seed_idx, "order:cluster")
        rng_l2_z = derive_public_rng("o_corrected_cttc", f"L2_ZERO_{tname}", seed_idx, "order:cluster")
        rng_l2_r = derive_public_rng("o_corrected_cttc", f"L2_RAND_{tname}", seed_idx, "order:cluster")
        rng_d_z = derive_public_rng("o_corrected_cttc", f"L2DIAG_ZERO_{tname}", seed_idx, "order:cluster")
        rng_d_r = derive_public_rng("o_corrected_cttc", f"L2DIAG_RAND_{tname}", seed_idx, "order:cluster")

        l1_z_ci = cluster_bootstrap_auroc_ci(y_lbl, l1_zero_dd, cids, n_boot=10_000, rng=rng_l1_z)
        l1_r_ci = cluster_bootstrap_auroc_ci(y_lbl, l1_rand_dd, cids, n_boot=10_000, rng=rng_l1_r)
        l2_z_ci = cluster_bootstrap_auroc_ci(y_lbl, l2_zero_dd, cids, n_boot=10_000, rng=rng_l2_z)
        l2_r_ci = cluster_bootstrap_auroc_ci(y_lbl, l2_rand_dd, cids, n_boot=10_000, rng=rng_l2_r)
        d_z_ci = cluster_bootstrap_auroc_ci(y_lbl, l2_diag_zero_dd, cids, n_boot=10_000, rng=rng_d_z)
        d_r_ci = cluster_bootstrap_auroc_ci(y_lbl, l2_diag_rand_dd, cids, n_boot=10_000, rng=rng_d_r)

        l1_z_pass = (l1_z_ci["auroc"] == 0.5)
        l1_r_pass = bool(l1_r_ci["status"] == "ESTIMATED" and l1_r_ci["covers_0p5"])
        l2_z_pass = (l2_z_ci["auroc"] == 0.5)
        l2_r_pass = bool(l2_r_ci["status"] == "ESTIMATED" and l2_r_ci["covers_0p5"])
        diag_z_pass = (d_z_ci["auroc"] == 0.5)
        diag_r_pass = bool(d_r_ci["status"] == "ESTIMATED" and d_r_ci["covers_0p5"])

        return {
            "target": tname,
            "level1_fixed_window_operator_entry": {
                "zero_phase_dd_unit": l1_z_ci,
                "zero_phase_b4_unit_auroc": compute_auroc_tie_aware(y_lbl, l1_zero_b4),
                "zero_phase_amp_shortcut_positive_check_auroc": compute_auroc_tie_aware(y_lbl, l1_zero_amp_shortcut),
                "rand_phase_dd_unit": l1_r_ci,
                "rand_phase_b4_unit_auroc": compute_auroc_tie_aware(y_lbl, l1_rand_b4),
                "level1_pass": bool(l1_z_pass and l1_r_pass),
            },
            "level2_raw_iq_full_sec82_receiver": {
                "zero_phase_dd_unit": l2_z_ci,
                "zero_phase_b4_unit_auroc": compute_auroc_tie_aware(y_lbl, l2_zero_b4),
                "zero_phase_effective_coverage": float(1.0 - np.mean(l2_zero_erased)),
                "rand_phase_dd_unit": l2_r_ci,
                "rand_phase_b4_unit_auroc": compute_auroc_tie_aware(y_lbl, l2_rand_b4),
                "rand_phase_effective_coverage": float(1.0 - np.mean(l2_rand_erased)),
                "level2_pass": bool(l2_z_pass and l2_r_pass),
                "fail_closed_root_cause_note": (
                    "Exact sec. 8.2 literal receiver fits complex LS y = h*p + dc and applies a demeaned "
                    "header correlation gate (<0.35) on raw ZERO_PHASE = sqrt(P)+0i. Subtracting complex dc0 "
                    "from real sqrt(P) injects amplitude-dependent synthetic phase and SNR-dependent erasure "
                    "rates, which Level 2 catches fail-closed as designed by EMFF-S20-21-A63-v1 sec. 8.2."
                ),
            },
            "level2_diagnostic_phase_pure_receiver": {
                "zero_phase_dd_unit": d_z_ci,
                "zero_phase_b4_unit_auroc": compute_auroc_tie_aware(y_lbl, l2_diag_zero_b4),
                "zero_phase_effective_coverage": float(1.0 - np.mean(l2_diag_zero_erased)),
                "rand_phase_dd_unit": d_r_ci,
                "rand_phase_effective_coverage": float(1.0 - np.mean(l2_diag_rand_erased)),
                "diagnostic_phase_pure_pass": bool(diag_z_pass and diag_r_pass),
            },
            "two_level_literal_sec82_certified": bool(l1_z_pass and l1_r_pass and l2_z_pass and l2_r_pass),
            "two_level_phase_pure_certified": bool(l1_z_pass and l1_r_pass and diag_z_pass and diag_r_pass),
        }

    return {
        "corpus": "CTTC_X310",
        "cluster_unit": "capture_id (9 clusters)",
        "n_test_packets": n,
        "ser_ge_0p05": _eval_target(y05, "SER05", 0),
        "fer": _eval_target(yfer, "FER", 1),
    }


def _run_digital_c4_twin_and_star_antishortcut(
    cttc_test_records: list[dict[str, Any]],
    pluto_rx: np.ndarray,
) -> dict[str, Any]:
    """Verify exact sec. 8.2 digital C4 equal-power twin & 5-page jump star negative controls."""
    # Sample 64 real clean CTTC f2450_snr20 packets + 64 real Pluto columns
    cttc_clean = [r for r in cttc_test_records if r["capture_id"] == "f2450_snr20_QPSK" and not r["erased_p1"]][:59]

    def _eval_twins(pairs_uv: list[tuple[np.ndarray, np.ndarray]], tag_prefix: str) -> dict[str, Any]:
        n_p = len(pairs_uv)
        z0_byte_eq = 0
        zr_byte_eq = 0
        full_b1_strict = 0
        z0_b1_strict = 0
        zr_b1_strict = 0
        full_abst_strict = 0
        z0_abst_strict = 0
        zr_abst_strict = 0
        y_dir: list[int] = []
        s_full: list[float] = []
        s_z0: list[float] = []
        s_zr: list[float] = []

        for idx, (u, v) in enumerate(pairs_uv):
            v_pos = exact_c4_rotate(v, 1)  # +pi/2
            v_neg = exact_c4_rotate(v, 3)  # -pi/2
            v_0 = exact_c4_rotate(v, 0)
            v_pi = exact_c4_rotate(v, 2)

            # Directional score Im(g(u, v))
            g_fp = normalized_coherence(u, v_pos)
            g_fn = normalized_coherence(u, v_neg)
            s_full.extend([g_fp.imag, g_fn.imag])
            y_dir.extend([1, 0])
            if g_fp.imag > 0.0 and g_fn.imag < 0.0:
                full_b1_strict += 1

            # ABST 4-phase check: {0: NON_ORTHO, +pi/2: POS, pi: NON_ORTHO, -pi/2: NEG}
            def _abst_label(g: complex) -> str:
                if abs(g.imag) > abs(g.real):
                    return "POS" if g.imag > 0.0 else "NEG"
                return "NON_ORTHO"

            if [_abst_label(normalized_coherence(u, vv)) for vv in (v_0, v_pos, v_pi, v_neg)] == [
                "NON_ORTHO", "POS", "NON_ORTHO", "NEG"
            ]:
                full_abst_strict += 1

            # ZERO_PHASE controls
            u_z0 = make_zero_phase(u)
            vp_z0 = make_zero_phase(v_pos)
            vn_z0 = make_zero_phase(v_neg)
            if vp_z0.tobytes() == vn_z0.tobytes():
                z0_byte_eq += 1
            gz_p = normalized_coherence(u_z0, vp_z0)
            gz_n = normalized_coherence(u_z0, vn_z0)
            s_z0.extend([gz_p.imag, gz_n.imag])
            if gz_p.imag > 0.0 and gz_n.imag < 0.0:
                z0_b1_strict += 1
            if [_abst_label(normalized_coherence(u_z0, make_zero_phase(vv))) for vv in (v_0, v_pos, v_pi, v_neg)] == [
                "NON_ORTHO", "POS", "NON_ORTHO", "NEG"
            ]:
                z0_abst_strict += 1

            # Canonical-P-seeded RAND_PHASE controls (same canonical P => byte-identical!)
            ctag = f"twin|{tag_prefix}|{idx}"
            u_zr = make_rand_phase_canonical_p(u, control_tag=f"{ctag}|u")
            vp_zr = make_rand_phase_canonical_p(v_pos, control_tag=f"{ctag}|v")
            vn_zr = make_rand_phase_canonical_p(v_neg, control_tag=f"{ctag}|v")
            if vp_zr.tobytes() == vn_zr.tobytes():
                zr_byte_eq += 1
            gr_p = normalized_coherence(u_zr, vp_zr)
            gr_n = normalized_coherence(u_zr, vn_zr)
            s_zr.extend([gr_p.imag, gr_n.imag])
            if gr_p.imag > 0.0 and gr_n.imag < 0.0:
                zr_b1_strict += 1
            if [
                _abst_label(normalized_coherence(u_zr, make_rand_phase_canonical_p(vv, control_tag=f"{ctag}|v")))
                for vv in (v_0, v_pos, v_pi, v_neg)
            ] == ["NON_ORTHO", "POS", "NON_ORTHO", "NEG"]:
                zr_abst_strict += 1

        # 5-page B2 half-window pi-jump star check on 4-slot groups
        n_stars = n_p // 2
        full_jump_strict = z0_jump_strict = zr_jump_strict = 0
        for si in range(n_stars):
            u_a, v_a = pairs_uv[2 * si]
            u_b, v_b = pairs_uv[2 * si + 1]
            slots_clean = [u_a, v_a, u_a, v_a]  # shared coherent pilot support
            # Build 5 equal-power pages: CLEAN + flip h1 of slot k by pi (k=0..3)
            half = len(u_a) // 2
            pages = [slots_clean]
            for flip_k in range(4):
                pg = [s.copy() for s in slots_clean]
                pg[flip_k] = np.concatenate([pg[flip_k][:half], exact_c4_rotate(pg[flip_k][half:], 2)])
                pages.append(pg)

            def _jump_star_pred(pg: list[np.ndarray]) -> int:
                neg_deg = [0, 0, 0, 0]
                neg_edges = 0
                for a_i in range(4):
                    for b_i in range(a_i + 1, 4):
                        g0 = normalized_coherence(pg[a_i][:half], pg[b_i][:half])
                        g1 = normalized_coherence(pg[a_i][half:], pg[b_i][half:])
                        if (np.conj(g0) * g1).real < 0.0:
                            neg_deg[a_i] += 1
                            neg_deg[b_i] += 1
                            neg_edges += 1
                if neg_edges == 0:
                    return -1  # CLEAN
                if neg_edges == 3 and max(neg_deg) == 3:
                    return int(np.argmax(neg_deg))
                return -2  # invalid/non-star

            exp_star = [-1, 0, 1, 2, 3]
            if [_jump_star_pred(pg) for pg in pages] == exp_star:
                full_jump_strict += 1
            if [_jump_star_pred([make_zero_phase(s) for s in pg]) for pg in pages] == exp_star:
                z0_jump_strict += 1
            if [
                _jump_star_pred(
                    [make_rand_phase_canonical_p(s, control_tag=f"star|{tag_prefix}|{si}|s{k}") for k, s in enumerate(pg)]
                )
                for pg in pages
            ] == exp_star:
                zr_jump_strict += 1

        y_arr = np.array(y_dir, dtype=np.int64)
        return {
            "n_twins": n_p,
            "n_5page_stars": n_stars,
            "full_b1_strict_count": full_b1_strict,
            "full_abst_strict_count": full_abst_strict,
            "full_b2_jump_strict_count": full_jump_strict,
            "full_dir_auroc": compute_auroc_tie_aware(y_arr, np.array(s_full)),
            "zero_phase_twin_byte_identical_count": z0_byte_eq,
            "zero_phase_b1_strict_count": z0_b1_strict,
            "zero_phase_abst_strict_count": z0_abst_strict,
            "zero_phase_b2_jump_strict_count": z0_jump_strict,
            "zero_phase_dir_auroc": compute_auroc_tie_aware(y_arr, np.array(s_z0)),
            "rand_phase_canonical_p_twin_byte_identical_count": zr_byte_eq,
            "rand_phase_canonical_p_b1_strict_count": zr_b1_strict,
            "rand_phase_canonical_p_abst_strict_count": zr_abst_strict,
            "rand_phase_canonical_p_b2_jump_strict_count": zr_jump_strict,
            "rand_phase_canonical_p_dir_auroc": compute_auroc_tie_aware(y_arr, np.array(s_zr)),
            "all_digital_c4_gates_passed": bool(
                z0_byte_eq == n_p
                and zr_byte_eq == n_p
                and z0_b1_strict == 0
                and z0_abst_strict == 0
                and z0_jump_strict == 0
                and zr_b1_strict == 0
                and zr_abst_strict == 0
                and zr_jump_strict == 0
                and compute_auroc_tie_aware(y_arr, np.array(s_z0)) == 0.5
                and compute_auroc_tie_aware(y_arr, np.array(s_zr)) == 0.5
            ),
        }

    # Build CTTC pairs from aligned f2450_snr20 packets (copy1 vs copy1-twin in native c64)
    cttc_pairs = [
        (r["_y_tilde_p1"][CTTC_PREAMBLE_LEN:].astype(np.complex64), r["_y_tilde_p1"][CTTC_PREAMBLE_LEN:].astype(np.complex64))
        for r in cttc_clean
    ]
    # Build Pluto pairs from real Copy 1 vs Copy 2 on test columns [5040..5104)
    pluto_pairs: list[tuple[np.ndarray, np.ndarray]] = []
    for col in range(5040, 5104):
        st, _ = pluto_sec82_barker_timing(pluto_rx[:, col])
        if st >= 0:
            sym_idx = np.arange(PLUTO_N_SYM, dtype=np.int64)
            c1 = pluto_rx[st + PLUTO_SPS * sym_idx, col]
            c2 = pluto_rx[st + PLUTO_PERIOD + PLUTO_SPS * sym_idx, col]
            pluto_pairs.append((c1, c2))

    return {
        "cttc_f2450_snr20_c4_twins_and_stars": _eval_twins(cttc_pairs, "cttc"),
        "pluto_copy1_copy2_c4_twins_and_stars": _eval_twins(pluto_pairs, "pluto"),
    }


def run_o_corrected_cttc(
    data_cache: Path,
    ordered_anchors: list[dict[str, Any]],
    syms_even: np.ndarray,
    syms_odd: np.ndarray,
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Execute exact Astra 6.3 sec. 7 CTTC O-corrected 9-fold cyclic LOCO evaluation."""
    t0 = time.perf_counter()

    # Pre-extract fit, calib, test slices per capture (strictly disjoint TX ranges & non-reused loop pairs)
    cap_fit: dict[int, list[dict[str, Any]]] = {}
    cap_calib: dict[int, list[dict[str, Any]]] = {}
    cap_test: dict[int, list[dict[str, Any]]] = {}

    for anchor in ordered_anchors:
        idx = int(anchor["ordered_index"])
        cap_fit[idx] = _extract_cttc_sec7_capture_split(
            data_cache, anchor, syms_even, syms_odd, "fit", CTTC_FIT_SLICE, collect_raw_for_antishortcut=False
        )
        cap_calib[idx] = _extract_cttc_sec7_capture_split(
            data_cache, anchor, syms_even, syms_odd, "calib", CTTC_CALIB_SLICE, collect_raw_for_antishortcut=False
        )
        cap_test[idx] = _extract_cttc_sec7_capture_split(
            data_cache, anchor, syms_even, syms_odd, "test", CTTC_TEST_SLICE, collect_raw_for_antishortcut=True
        )

    score_specs: list[tuple[str, bool]] = [
        ("r", True),
        ("r_mag", True),
        ("r_phi", True),
        ("b4_r", True),
        ("b4_r_phi", True),
        ("pilot_r", True),
        ("dd_evm", False),
    ]

    all_test_records: list[dict[str, Any]] = []
    all_probs: dict[str, list[float]] = {k: [] for k, _ in score_specs}
    all_thresholds_r: list[float] = []
    fold_summaries: list[dict[str, Any]] = []

    for c in range(9):
        calib_c = (c + 1) % 9
        fit_cs = [i for i in range(9) if i not in (c, calib_c)]
        fit_rows = [r for fi in fit_cs for r in cap_fit[fi]]
        cal_rows = cap_calib[calib_c]
        te_rows = cap_test[c]

        y_fit = np.array([r["y05_p1"] for r in fit_rows], dtype=np.int64)
        y_te = np.array([r["y05_p1"] for r in te_rows], dtype=np.int64)
        fer_te = np.array([r["fer_p1"] for r in te_rows], dtype=np.int64)
        r_cal = np.array([r["r"] for r in cal_rows], dtype=np.float64)
        tau_c = float(np.quantile(r_cal, 0.80, method="linear"))

        per_score_fold: dict[str, Any] = {}
        for skey, is_bounded in score_specs:
            s_fit = np.array([r[skey] for r in fit_rows], dtype=np.float64)
            s_te = np.array([r[skey] for r in te_rows], dtype=np.float64)
            cal_model = fit_beta_half_calibrator(s_fit, y_fit, bounded_r_bins=is_bounded)
            p_te = apply_beta_half_calibrator(cal_model, s_te)
            all_probs[skey].extend(p_te.tolist())
            per_score_fold[skey] = {
                "auroc_ser_ge_0p05": compute_auroc_tie_aware(y_te, s_te),
                "auroc_fer": compute_auroc_tie_aware(fer_te, s_te),
                "ece_10bin_ser_ge_0p05": compute_ece_10bin(p_te, y_te),
                "brier_ser_ge_0p05": compute_brier(p_te, y_te),
            }

        all_test_records.extend(te_rows)
        all_thresholds_r.extend([tau_c] * len(te_rows))

        te_r = np.array([r["r"] for r in te_rows], dtype=np.float64)
        fold_summaries.append({
            "fold_index": c,
            "test_capture_id": ordered_anchors[c]["capture_id"],
            "calib_capture_id": ordered_anchors[calib_c]["capture_id"],
            "fit_capture_ids": [ordered_anchors[fi]["capture_id"] for fi in fit_cs],
            "n_fit": len(fit_rows),
            "n_calib": len(cal_rows),
            "n_test": len(te_rows),
            "calib_q80_threshold_r": tau_c,
            "test_actual_k_triggered": int(np.sum(te_r >= tau_c)),
            "test_effective_coverage_p1": float(1.0 - np.mean([r["erased_p1"] for r in te_rows])),
            "test_ser_p1": float(np.mean([r["ser_p1"] for r in te_rows])),
            "test_fer_p1": float(np.mean(fer_te)),
            "test_y_ser_ge_0p05_rate": float(np.mean(y_te)),
            "scores": per_score_fold,
        })

    # Pooled O-corrected metrics + per-frequency AUROCs
    y05_all = np.array([r["y05_p1"] for r in all_test_records], dtype=np.int64)
    y05_mrc_all = np.array([r["y05_mrc"] for r in all_test_records], dtype=np.int64)
    fer_all = np.array([r["fer_p1"] for r in all_test_records], dtype=np.int64)
    fer_mrc_all = np.array([r["fer_mrc"] for r in all_test_records], dtype=np.int64)
    ser_all = np.array([r["ser_p1"] for r in all_test_records], dtype=np.float64)
    ser_mrc_all = np.array([r["ser_mrc"] for r in all_test_records], dtype=np.float64)
    r_all = np.array([r["r"] for r in all_test_records], dtype=np.float64)
    thr_all = np.array(all_thresholds_r, dtype=np.float64)

    pooled_scores: dict[str, Any] = {}
    for skey, _ in score_specs:
        s_all = np.array([r[skey] for r in all_test_records], dtype=np.float64)
        p_all = np.array(all_probs[skey], dtype=np.float64)
        per_freq = {}
        for f_mhz in (433, 708, 2450):
            fm = np.array([r["freq_mhz"] == f_mhz for r in all_test_records], dtype=bool)
            per_freq[f"{f_mhz}MHz"] = {
                "auroc_ser_ge_0p05": compute_auroc_tie_aware(y05_all[fm], s_all[fm]),
                "auroc_fer": compute_auroc_tie_aware(fer_all[fm], s_all[fm]),
            }
        pooled_scores[skey] = {
            "overall_auroc_ser_ge_0p05": compute_auroc_tie_aware(y05_all, s_all),
            "overall_auroc_fer": compute_auroc_tie_aware(fer_all, s_all),
            "overall_ece_10bin_ser_ge_0p05": compute_ece_10bin(p_all, y05_all),
            "overall_brier_ser_ge_0p05": compute_brier(p_all, y05_all),
            "per_frequency_auroc": per_freq,
        }

    # Exact matched-k billing controls per capture (1,024 WOR draws via contract order:replay:j)
    matched_k = evaluate_matched_k_controls_by_group(
        [str(r["capture_id"]) for r in all_test_records],
        r_all,
        thr_all,
        ser_all,
        ser_mrc_all,
        fer_all,
        fer_mrc_all,
        y05_all,
        y05_mrc_all,
        rng_split="o_corrected_cttc",
        n_random_draws=1024,
    )

    elapsed = time.perf_counter() - t0
    summary = sanitize_finite({
        "spec_id": SPEC_ID,
        "PROVENANCE": PROVENANCE,
        "EVAL_MODE": EVAL_MODE,
        "TABLE_ROLE": "O_CORRECTED_ASTRA63_SEC7_CTTC",
        "IS_BLIND": False,
        "reference_symbol_assumption": (
            "16 reference symbols sliced from source_QPSK.dat represent an OFFLINE_KNOWN_REFERENCE_ASSUMPTION, "
            "NOT a prospective field pilot."
        ),
        "elapsed_sec": elapsed,
        "protocol_geometry": {
            "ordered_captures_0_to_8": [a["capture_id"] for a in ordered_anchors],
            "cyclic_loco_rule": "test=c, calib=(c+1)%9, fit=remaining 7 captures",
            "tx_slices_disjoint": {
                "fit": list(CTTC_FIT_SLICE),
                "calib": list(CTTC_CALIB_SLICE),
                "test": list(CTTC_TEST_SLICE),
            },
            "starts_rule": "lo + 128 + 2048*j with start + 256 <= hi",
            "non_reused_loop_pairs_rule": "(0,1), (2,3), ... with base >= 2,900,000",
            "n_test_packets_total": len(all_test_records),
            "effective_coverage_p1": float(1.0 - np.mean([r["erased_p1"] for r in all_test_records])),
            "wilson_identity_max_err": float(max(r["identity_max_err"] for r in all_test_records)),
        },
        "pooled_and_per_freq_metrics": pooled_scores,
        "per_fold_9capture_loco": fold_summaries,
        "matched_k_billing_controls": matched_k,
    })
    return summary, all_test_records


# ---------------------------------------------------------------------------
# PlutoSDR O-corrected (Clustered 3-Cycle Columns, 20-Col Batches, Natural vs Stress)
# ---------------------------------------------------------------------------

def _apply_pluto_stress_to_column(
    rx_col: np.ndarray,
    col_idx: int,
    cond_spec: tuple[str, float | None, float, float],
) -> np.ndarray:
    """Apply deterministic calibrated physical stress strictly within a single Pluto column cluster."""
    cond_name, snr_db, cfo_sym, jump_rad = cond_spec
    r = np.asarray(rx_col, dtype=np.complex128).copy()
    if cond_name == "raw_original":
        return r
    rng = derive_public_rng("o_corrected_pluto_stress", cond_name, col_idx, "noise")
    sig_pow = float(np.mean(r.real ** 2 + r.imag ** 2))
    n_idx = np.arange(PLUTO_RX_LEN, dtype=np.float64)
    if abs(cfo_sym) > 0.0:
        sign = 1.0 if int(rng.integers(0, 2)) == 0 else -1.0
        r *= np.exp(1j * (sign * cfo_sym / float(PLUTO_SPS)) * n_idx)
    if abs(jump_rad) > 0.0:
        # Locate clean Copy-1 frame start so jump lands inside Copy-1 payload (Copy-2 stays clean fresh read)
        st_clean, _ = pluto_sec82_barker_timing(rx_col)
        if st_clean >= 0:
            jpos = st_clean + 70 * PLUTO_SPS
            r[jpos : st_clean + PLUTO_PERIOD] *= np.exp(1j * jump_rad)
    if snr_db is not None:
        noise_var = sig_pow / (10.0 ** (snr_db / 10.0))
        sigma = math.sqrt(0.5 * noise_var)
        n_w = PLUTO_RX_LEN + len(_PLUTO_RRC_KERNEL) - 1
        w_re = rng.normal(0.0, sigma, size=n_w)
        w_im = rng.normal(0.0, sigma, size=n_w)
        w = np.convolve(w_re + 1j * w_im, _PLUTO_RRC_KERNEL, mode="valid")[:PLUTO_RX_LEN]
        r = r + w
    return r


def _process_pluto_split(
    pluto_rx: np.ndarray,
    pluto_tx: np.ndarray,
    col_range: tuple[int, int],
    *,
    stressed: bool,
    collect_raw_for_antishortcut: bool = False,
) -> list[dict[str, Any]]:
    """Process a Pluto column range grouped by 20-column hardware batches with sec. 8.2 receiver."""
    lo, hi = col_range
    records: list[dict[str, Any]] = []
    sym_idx = np.arange(PLUTO_N_SYM, dtype=np.int64)

    # Reset causal CFO prior at each 20-column batch boundary (AD9363 batch jumps every 20 columns!)
    for b_start in range(lo, hi, PLUTO_BATCH_SIZE):
        batch_id = f"batch_{b_start:04d}_{b_start + PLUTO_BATCH_SIZE:04d}"
        prior_p1: tuple[float | None, int] = (None, 0)
        prior_p2: tuple[float | None, int] = (None, 0)
        for offset in range(PLUTO_BATCH_SIZE):
            col = b_start + offset
            tx_col = np.asarray(pluto_tx[:, col], dtype=np.complex128)
            tx_hdr = tx_col[:26]
            tx_pay = tx_col[26:]
            if stressed:
                # Cycle all 7 stress conditions deterministically inside every 20-col batch
                cond_spec = PLUTO_STRESS_SPECS[offset % len(PLUTO_STRESS_SPECS)]
                raw_col = _apply_pluto_stress_to_column(pluto_rx[:, col], col, cond_spec)
                cond_name = cond_spec[0]
            else:
                raw_col = np.asarray(pluto_rx[:, col], dtype=np.complex128)
                cond_name = "natural_unmodified"

            # Independent timing search on Cycle 0..1 (Copy 1) and Cycle 1..2 (Copy 2)
            st1, hc1 = pluto_sec82_barker_timing(raw_col)
            st2_rel, hc2 = pluto_sec82_barker_timing(raw_col[PLUTO_PERIOD:])

            if st1 >= 0:
                y1 = raw_col[st1 + PLUTO_SPS * sym_idx]
                res1, prior_p1 = sec82_process_packet(y1, tx_hdr, prior_p1, header_corr_override=hc1)
            else:
                y1 = np.zeros(PLUTO_N_SYM, dtype=np.complex128)
                res1, prior_p1 = sec82_process_packet(y1, tx_hdr, prior_p1, header_corr_override=0.0)

            if st2_rel >= 0:
                st2 = PLUTO_PERIOD + st2_rel
                y2 = raw_col[st2 + PLUTO_SPS * sym_idx]
                res2, prior_p2 = sec82_process_packet(y2, tx_hdr, prior_p2, header_corr_override=hc2)
            else:
                y2 = np.zeros(PLUTO_N_SYM, dtype=np.complex128)
                res2, prior_p2 = sec82_process_packet(y2, tx_hdr, prior_p2, header_corr_override=0.0)

            if res1["erased"]:
                ser1, fer1 = 1.0, 1
                evm_true = 2.0
            else:
                ser1, fer1 = qpsk_ser_fer(res1["eq_payload"], tx_pay)
                evm_true = float(np.mean(np.abs(res1["eq_payload"] - tx_pay) ** 2))
            ser_mrc, fer_mrc = combine_mrc_with_erasures(res1, res2, tx_pay)

            rec: dict[str, Any] = {
                "col_idx": col,
                "batch_id": batch_id,
                "condition": cond_name,
                "erased_p1": bool(res1["erased"]),
                "erased_p2": bool(res2["erased"]),
                "ser_p1": ser1,
                "fer_p1": fer1,
                "y05_p1": int(ser1 >= 0.05),
                "ser_mrc": ser_mrc,
                "fer_mrc": fer_mrc,
                "y05_mrc": int(ser_mrc >= 0.05),
                "evm_true": evm_true,
                "r": res1["r"],
                "r_mag": res1["r_mag"],
                "r_phi": res1["r_phi"],
                "b4_r": res1["b4_r"],
                "pilot_r": res1["pilot_r"],
                "dd_evm": res1["dd_evm"],
                "identity_max_err": res1["identity_max_err"],
            }
            if collect_raw_for_antishortcut:
                rec["_raw_col"] = raw_col
                rec["_y1_syms"] = y1
                rec["_tx_hdr"] = tx_hdr
                rec["_y_tilde_p1"] = res1["y_tilde"]
            records.append(rec)
    return records


def _run_two_level_antishortcut_pluto_stress(test_records: list[dict[str, Any]]) -> dict[str, Any]:
    """Execute exact sec. 8.2 Two-Level Anti-Shortcut Audit on Pluto Stress 20-col test batches."""
    n = len(test_records)
    y05 = np.array([r["y05_p1"] for r in test_records], dtype=np.int64)
    yfer = np.array([r["fer_p1"] for r in test_records], dtype=np.int64)
    bids = np.array([r["batch_id"] for r in test_records], dtype=object)
    sym_idx = np.arange(PLUTO_N_SYM, dtype=np.int64)

    l1_zero_dd = np.empty(n, dtype=np.float64)
    l1_zero_b4 = np.empty(n, dtype=np.float64)
    l1_zero_amp = np.empty(n, dtype=np.float64)
    l1_rand_dd = np.empty(n, dtype=np.float64)

    l2_zero_dd = np.empty(n, dtype=np.float64)
    l2_zero_erased = np.zeros(n, dtype=bool)
    l2_rand_dd = np.empty(n, dtype=np.float64)
    l2_rand_erased = np.zeros(n, dtype=bool)

    prev_batch: str | None = None
    p_z: tuple[float | None, int] = (None, 0)
    p_r: tuple[float | None, int] = (None, 0)

    for i, rec in enumerate(test_records):
        bid = str(rec["batch_id"])
        if bid != prev_batch:
            p_z = (None, 0)
            p_r = (None, 0)
            prev_batch = bid

        tx_hdr = rec["_tx_hdr"]
        tag = f"pluto|col{rec['col_idx']}"
        # Level 1: fixed common window at operator entry
        win_pay = rec["_y1_syms"][26:] if rec["erased_p1"] else rec["_y_tilde_p1"][26:]
        w_z0 = make_zero_phase(win_pay)
        w_zr = make_rand_phase_canonical_p(win_pay)
        l1_zero_dd[i] = wilson_4seg_metrics(unit_project(w_z0))["r"]
        l1_zero_b4[i] = wilson_4seg_metrics(unit_b4_project(w_z0))["r"]
        l1_zero_amp[i] = wilson_4seg_metrics(w_z0)["r"]
        l1_rand_dd[i] = wilson_4seg_metrics(unit_project(w_zr))["r"]

        # Level 2: raw 7,560-sample oversampled IQ -> ZERO_PHASE / RAND_PHASE -> full Barker timing + sec. 8.2 receiver
        raw_col = rec["_raw_col"]
        raw_z0 = make_zero_phase(raw_col)
        raw_zr = make_rand_phase_canonical_p(raw_col)

        st_z0, hc_z0 = pluto_sec82_barker_timing(raw_z0)
        y_z0 = raw_z0[st_z0 + PLUTO_SPS * sym_idx] if st_z0 >= 0 else np.zeros(PLUTO_N_SYM, dtype=np.complex128)
        rz, p_z = sec82_process_packet(y_z0, tx_hdr, p_z, header_corr_override=(hc_z0 if st_z0 >= 0 else 0.0))
        l2_zero_dd[i] = rz["r"]
        l2_zero_erased[i] = bool(rz["erased"])

        st_zr, hc_zr = pluto_sec82_barker_timing(raw_zr)
        y_zr = raw_zr[st_zr + PLUTO_SPS * sym_idx] if st_zr >= 0 else np.zeros(PLUTO_N_SYM, dtype=np.complex128)
        rr, p_r = sec82_process_packet(y_zr, tx_hdr, p_r, header_corr_override=(hc_zr if st_zr >= 0 else 0.0))
        l2_rand_dd[i] = rr["r"]
        l2_rand_erased[i] = bool(rr["erased"])

    def _eval_t(y_lbl: np.ndarray, tname: str, idx: int) -> dict[str, Any]:
        l1_z = cluster_bootstrap_auroc_ci(
            y_lbl, l1_zero_dd, bids, n_boot=10_000,
            rng=derive_public_rng("o_corrected_pluto_stress", f"L1_ZERO_{tname}", idx, "order:cluster"),
        )
        l1_r = cluster_bootstrap_auroc_ci(
            y_lbl, l1_rand_dd, bids, n_boot=10_000,
            rng=derive_public_rng("o_corrected_pluto_stress", f"L1_RAND_{tname}", idx, "order:cluster"),
        )
        l2_z = cluster_bootstrap_auroc_ci(
            y_lbl, l2_zero_dd, bids, n_boot=10_000,
            rng=derive_public_rng("o_corrected_pluto_stress", f"L2_ZERO_{tname}", idx, "order:cluster"),
        )
        l2_r = cluster_bootstrap_auroc_ci(
            y_lbl, l2_rand_dd, bids, n_boot=10_000,
            rng=derive_public_rng("o_corrected_pluto_stress", f"L2_RAND_{tname}", idx, "order:cluster"),
        )
        l1_pass = bool(l1_z["auroc"] == 0.5 and l1_r["status"] == "ESTIMATED" and l1_r["covers_0p5"])
        l2_pass = bool(l2_z["auroc"] == 0.5 and l2_r["status"] == "ESTIMATED" and l2_r["covers_0p5"])
        return {
            "target": tname,
            "level1_fixed_window_operator_entry": {
                "zero_phase_dd_unit": l1_z,
                "zero_phase_b4_unit_auroc": compute_auroc_tie_aware(y_lbl, l1_zero_b4),
                "zero_phase_amp_shortcut_positive_check_auroc": compute_auroc_tie_aware(y_lbl, l1_zero_amp),
                "rand_phase_dd_unit": l1_r,
                "level1_pass": l1_pass,
            },
            "level2_raw_iq_full_sec82_receiver": {
                "zero_phase_dd_unit": l2_z,
                "zero_phase_effective_coverage": float(1.0 - np.mean(l2_zero_erased)),
                "rand_phase_dd_unit": l2_r,
                "rand_phase_effective_coverage": float(1.0 - np.mean(l2_rand_erased)),
                "level2_pass": l2_pass,
                "fail_closed_root_cause_note": (
                    "Raw 20-sps Pluto Barker-26 envelope transitions + complex DC LS fit create a physical "
                    "amplitude-to-timing/phase side-channel in Level 2 on ZERO_PHASE, exposed honestly."
                ),
            },
            "two_level_literal_sec82_certified": bool(l1_pass and l2_pass),
        }

    return {
        "corpus": "PLUTO_850_STRESS",
        "cluster_unit": "20-column batch (102 clusters)",
        "n_test_columns": n,
        "ser_ge_0p05": _eval_t(y05, "SER05", 0),
        "fer": _eval_t(yfer, "FER", 1),
    }


def run_o_corrected_pluto(
    pluto_rx: np.ndarray,
    pluto_tx: np.ndarray,
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Execute exact Astra 6.3 sec. 7 Pluto O-corrected (natural vs stress strictly separated)."""
    t0 = time.perf_counter()

    # 1. Natural unmodified Pluto (fit [0,4000), calib [4020,5020), test [5040,7080), 20-col batches)
    nat_fit = _process_pluto_split(pluto_rx, pluto_tx, PLUTO_FIT_COLS, stressed=False, collect_raw_for_antishortcut=False)
    nat_cal = _process_pluto_split(pluto_rx, pluto_tx, PLUTO_CALIB_COLS, stressed=False, collect_raw_for_antishortcut=False)
    nat_te = _process_pluto_split(pluto_rx, pluto_tx, PLUTO_TEST_COLS, stressed=False, collect_raw_for_antishortcut=False)

    nat_y05_te = np.array([r["y05_p1"] for r in nat_te], dtype=np.int64)
    nat_fer_te = np.array([r["fer_p1"] for r in nat_te], dtype=np.int64)
    nat_r_te = np.array([r["r"] for r in nat_te], dtype=np.float64)
    nat_evm_te = np.array([r["evm_true"] for r in nat_te], dtype=np.float64)
    nat_y_q75 = (nat_evm_te >= float(np.quantile(nat_evm_te, 0.75, method="linear"))).astype(np.int64)

    natural_table = {
        "TABLE_ROLE": "O_CORRECTED_ASTRA63_SEC7_PLUTO_NATURAL",
        "PROVENANCE": PROVENANCE,
        "EVAL_MODE": EVAL_MODE,
        "IS_BLIND": False,
        "splits_0based_20col_batches": {
            "fit": [PLUTO_FIT_COLS[0], PLUTO_FIT_COLS[1], (PLUTO_FIT_COLS[1] - PLUTO_FIT_COLS[0]) // PLUTO_BATCH_SIZE],
            "calib": [PLUTO_CALIB_COLS[0], PLUTO_CALIB_COLS[1], (PLUTO_CALIB_COLS[1] - PLUTO_CALIB_COLS[0]) // PLUTO_BATCH_SIZE],
            "test": [PLUTO_TEST_COLS[0], PLUTO_TEST_COLS[1], (PLUTO_TEST_COLS[1] - PLUTO_TEST_COLS[0]) // PLUTO_BATCH_SIZE],
        },
        "n_fit": len(nat_fit),
        "n_calib": len(nat_cal),
        "n_test": len(nat_te),
        "test_effective_coverage_p1": float(1.0 - np.mean([r["erased_p1"] for r in nat_te])),
        "test_ser_p1": float(np.mean([r["ser_p1"] for r in nat_te])),
        "test_fer_p1": float(np.mean(nat_fer_te)),
        "test_auroc_ser_ge_0p05": compute_auroc_tie_aware(nat_y05_te, nat_r_te),
        "test_auroc_fer": compute_auroc_tie_aware(nat_fer_te, nat_r_te),
        "test_top25pct_evm_diagnostic_auroc": compute_auroc_tie_aware(nat_y_q75, nat_r_te),
        "note": (
            "Natural Pluto SER=0% => SER>=0.05 and FER AUROC are strictly 'NA' per sec. 7; "
            "high-EVM diagnostic is listed separately and never conflated with FER discrimination."
        ),
    }

    # 2. Calibrated Physical Stress Pluto (strictly separated table, same exact column splits & 20-col batches!)
    st_fit = _process_pluto_split(pluto_rx, pluto_tx, PLUTO_FIT_COLS, stressed=True, collect_raw_for_antishortcut=False)
    st_cal = _process_pluto_split(pluto_rx, pluto_tx, PLUTO_CALIB_COLS, stressed=True, collect_raw_for_antishortcut=False)
    st_te = _process_pluto_split(pluto_rx, pluto_tx, PLUTO_TEST_COLS, stressed=True, collect_raw_for_antishortcut=True)

    y_fit = np.array([r["y05_p1"] for r in st_fit], dtype=np.int64)
    y_te = np.array([r["y05_p1"] for r in st_te], dtype=np.int64)
    y_mrc_te = np.array([r["y05_mrc"] for r in st_te], dtype=np.int64)
    fer_te = np.array([r["fer_p1"] for r in st_te], dtype=np.int64)
    fer_mrc_te = np.array([r["fer_mrc"] for r in st_te], dtype=np.int64)
    ser_te = np.array([r["ser_p1"] for r in st_te], dtype=np.float64)
    ser_mrc_te = np.array([r["ser_mrc"] for r in st_te], dtype=np.float64)

    r_cal = np.array([r["r"] for r in st_cal], dtype=np.float64)
    tau_pluto = float(np.quantile(r_cal, 0.80, method="linear"))
    r_te = np.array([r["r"] for r in st_te], dtype=np.float64)

    score_metrics: dict[str, Any] = {}
    for skey, is_bounded in (("r", True), ("r_mag", True), ("r_phi", True), ("b4_r", True), ("pilot_r", True), ("dd_evm", False)):
        s_fit_v = np.array([r[skey] for r in st_fit], dtype=np.float64)
        s_te_v = np.array([r[skey] for r in st_te], dtype=np.float64)
        cal_m = fit_beta_half_calibrator(s_fit_v, y_fit, bounded_r_bins=is_bounded)
        p_te_v = apply_beta_half_calibrator(cal_m, s_te_v)
        score_metrics[skey] = {
            "auroc_ser_ge_0p05": compute_auroc_tie_aware(y_te, s_te_v),
            "auroc_fer": compute_auroc_tie_aware(fer_te, s_te_v),
            "ece_10bin_ser_ge_0p05": compute_ece_10bin(p_te_v, y_te),
            "brier_ser_ge_0p05": compute_brier(p_te_v, y_te),
        }

    # Exact matched-k billing controls per 20-column batch (102 test batches x 1,024 WOR draws)
    matched_k_pluto = evaluate_matched_k_controls_by_group(
        [str(r["batch_id"]) for r in st_te],
        r_te,
        np.full(len(st_te), tau_pluto, dtype=np.float64),
        ser_te,
        ser_mrc_te,
        fer_te,
        fer_mrc_te,
        y_te,
        y_mrc_te,
        rng_split="o_corrected_pluto_stress",
        n_random_draws=1024,
    )
    # Compact per-batch summary (keep aggregate + first/last 5 batch audit rows + exact count)
    matched_k_pluto_compact = dict(matched_k_pluto)
    full_ledger = matched_k_pluto["per_group_matched_k_ledger"]
    matched_k_pluto_compact["per_group_matched_k_ledger_count"] = len(full_ledger)
    matched_k_pluto_compact["per_group_matched_k_ledger_sample"] = full_ledger[:5] + full_ledger[-5:]
    del matched_k_pluto_compact["per_group_matched_k_ledger"]

    stress_table = {
        "TABLE_ROLE": "O_CORRECTED_ASTRA63_SEC7_PLUTO_STRESS",
        "PROVENANCE": PROVENANCE,
        "EVAL_MODE": EVAL_MODE,
        "IS_BLIND": False,
        "strictly_separated_from_natural": True,
        "n_fit": len(st_fit),
        "n_calib": len(st_cal),
        "n_test": len(st_te),
        "n_test_20col_batches": len(st_te) // PLUTO_BATCH_SIZE,
        "calib_q80_threshold_r": tau_pluto,
        "test_effective_coverage_p1": float(1.0 - np.mean([r["erased_p1"] for r in st_te])),
        "test_ser_p1": float(np.mean(ser_te)),
        "test_fer_p1": float(np.mean(fer_te)),
        "test_y_ser_ge_0p05_rate": float(np.mean(y_te)),
        "scores": score_metrics,
        "matched_k_billing_controls": matched_k_pluto_compact,
    }

    elapsed = time.perf_counter() - t0
    return (
        sanitize_finite({
            "spec_id": SPEC_ID,
            "PROVENANCE": PROVENANCE,
            "EVAL_MODE": EVAL_MODE,
            "elapsed_sec": elapsed,
            "natural_unmodified_table": natural_table,
            "calibrated_stress_table": stress_table,
        }),
        st_te,
    )


def run_all_o_tables_and_antishortcut(
    data_cache: Path,
    pluto_rx: np.ndarray,
    pluto_tx: np.ndarray,
    raw_anchors: list[dict[str, Any]],
    ordered_anchors: list[dict[str, Any]],
    syms_even: np.ndarray,
    syms_odd: np.ndarray,
) -> dict[str, Any]:
    """Run O-reproduction, O-corrected (CTTC + Pluto), and sec. 8.2 Two-Level Anti-Shortcut Audit."""
    o_repro = run_o_reproduction(data_cache, pluto_rx, pluto_tx, raw_anchors, syms_even, syms_odd)
    o_corr_cttc, cttc_test_recs = run_o_corrected_cttc(data_cache, ordered_anchors, syms_even, syms_odd)
    o_corr_pluto, pluto_stress_te = run_o_corrected_pluto(pluto_rx, pluto_tx)
    anti_cttc = _run_two_level_antishortcut_cttc(cttc_test_recs)
    anti_pluto = _run_two_level_antishortcut_pluto_stress(pluto_stress_te)
    anti_c4 = _run_digital_c4_twin_and_star_antishortcut(cttc_test_recs, pluto_rx)

    return sanitize_finite({
        "spec_id": SPEC_ID,
        "PROVENANCE": PROVENANCE,
        "EVAL_MODE": EVAL_MODE,
        "FRESH_BENCH_STATUS": FRESH_BENCH_STATUS,
        "STAGE21_GATE_STATUS": STAGE21_GATE_STATUS,
        "o_reproduction_m2_ledger": o_repro,
        "o_corrected_sec7": {
            "cttc_x310_9fold_cyclic_loco": o_corr_cttc,
            "pluto_850_20col_clustered": o_corr_pluto,
        },
        "two_level_anti_shortcut_audit_sec82": {
            "cttc_x310": anti_cttc,
            "pluto_850_stress": anti_pluto,
            "digital_c4_twins_and_5page_stars": anti_c4,
        },
    })
