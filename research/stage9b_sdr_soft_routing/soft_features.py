"""Q1 continuous-modulus soft-evidence estimators, train-only SNR fit & statistical contract.

Implements exact Model A (Rice/Bessel i1e/i0e) and Model B (i0e-stabilized I_0-sum /
tanh(LLR/2) with Gauss-Legendre CFO quadrature and axis-projected tanh) soft features,
train-fold-only SNR calibration (M2M4 for QPSK, DMRS pilot pairs for OFDM), b-bit
codebook quantizers (zero static binary tables on the wire), and Stage 8A-compatible
cluster-level confidence intervals & Holm-Bonferroni tests.
"""
from __future__ import annotations

import itertools
import math
from typing import Sequence

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy import special
from scipy.stats import t as student_t

ALL_ACTIONS_M4 = np.array(list(itertools.product([0, 1], repeat=4)), dtype=np.int64)
ALL_PM_M4 = 2 * ALL_ACTIONS_M4 - 1


def rho(x: np.ndarray | float) -> np.ndarray:
    """Modified Bessel ratio I_1(x)/I_0(x) = i1e(x)/i0e(x), zero at x=0."""
    arr = np.asarray(x, dtype=np.float64)
    out = np.zeros_like(arr, dtype=np.float64)
    mask = arr > 0.0
    if np.any(mask):
        out[mask] = special.i1e(arr[mask]) / special.i0e(arr[mask])
    return out


def a_posterior(
    z: np.ndarray,
    gamma0: float | np.ndarray,
    gamma: float | np.ndarray,
    times: Sequence[float] | np.ndarray,
    bandwidth: float,
) -> np.ndarray:
    """Exact Q1 Model A posterior first moment q_j(Z) = h_0(|Z_0|) h_j(|Z_j|) e^{i(arg Z_j - arg Z_0)} sinc(bw*t/pi)."""
    z = np.atleast_2d(np.asarray(z, dtype=np.complex128))
    times_arr = np.asarray(times, dtype=np.float64)
    g0 = np.asarray(gamma0, dtype=np.float64)
    g = np.asarray(gamma, dtype=np.float64)
    pilot = rho(2.0 * np.sqrt(g0) * np.abs(z[:, :1])) * np.exp(-1j * np.angle(z[:, :1]))
    data = rho(2.0 * np.sqrt(g) * np.abs(z[:, 1:])) * np.exp(1j * np.angle(z[:, 1:]))
    return pilot * data * np.sinc(bandwidth * times_arr / np.pi)


def b_posterior(
    z: np.ndarray,
    gamma0: float | np.ndarray,
    gamma: float | np.ndarray,
    times: Sequence[float] | np.ndarray,
    bandwidth: float,
    order: int = 64,
) -> np.ndarray:
    """Exact Q1 Model B I_0-sum / tanh(LLR/2) posterior via Gauss-Legendre CFO quadrature."""
    z = np.atleast_2d(np.asarray(z, dtype=np.complex128))
    times_arr = np.asarray(times, dtype=np.float64)
    m = len(times_arr)
    configs = np.array(list(itertools.product((-1, 1), repeat=m)), dtype=np.float64)
    if bandwidth == 0.0:
        nodes = np.array([0.0], dtype=np.float64)
        weights = np.array([1.0], dtype=np.float64)
    else:
        nodes, weights = leggauss(order)
        nodes = float(bandwidth) * nodes
        weights = weights / 2.0
    freqs = np.exp(-1j * nodes[:, None] * times_arr[None, :])
    g0_sqrt = np.sqrt(np.asarray(gamma0, dtype=np.float64))
    g_sqrt = np.sqrt(np.asarray(gamma, dtype=np.float64))
    ans = []
    for start in range(0, len(z), 256):
        blk = z[start : start + 256]
        design = g_sqrt * blk[:, None, 1:] * freqs
        resultant = g0_sqrt * blk[:, None, :1] + design @ configs.T
        radius = 2.0 * np.abs(resultant)
        max_rad = radius.max(axis=(1, 2), keepdims=True)
        density = special.i0e(radius) * np.exp(radius - max_rad)
        masses = (density * weights[None, :, None]).sum(axis=1)
        ans.append((masses @ configs) / masses.sum(axis=1, keepdims=True))
    return np.concatenate(ans, axis=0)


def b_axis_projected(
    z: np.ndarray,
    gamma0: float | np.ndarray,
    gamma: float | np.ndarray,
) -> np.ndarray:
    """Zero-CFO axis-projected tanh(LLR/2) approximation (Q1 MODEL_B.md §3)."""
    z = np.atleast_2d(np.asarray(z, dtype=np.complex128))
    axis = 0.5 * np.angle(np.sum(z[:, 1:] ** 2, axis=1))
    rot = np.exp(-1j * axis)[:, None]
    g0_sqrt = np.sqrt(np.asarray(gamma0, dtype=np.float64))
    g_sqrt = np.sqrt(np.asarray(gamma, dtype=np.float64))
    return np.tanh(2.0 * g0_sqrt * (z[:, :1] * rot).real) * np.tanh(
        2.0 * g_sqrt * (z[:, 1:] * rot).real
    )


def fit_m2m4_train(z_tr: np.ndarray) -> tuple[np.ndarray, float, np.ndarray]:
    """Fit noise std and SNRs (gamma0, gamma) scale-invariantly on train-fold QPSK IQ via M2M4."""
    scale0 = np.sqrt(np.maximum(1e-30, np.mean(np.abs(z_tr) ** 2, axis=0)))
    zn = z_tr / scale0[None, :]
    m2 = np.mean(np.abs(zn) ** 2, axis=0)
    m4 = np.mean(np.abs(zn) ** 4, axis=0)
    a2 = np.sqrt(np.maximum(1e-12, 2.0 * (m2**2) - m4))
    sig2 = np.maximum(1e-12, m2 - a2)
    gamma = a2 / sig2
    return np.sqrt(sig2) * scale0, float(gamma[0]), gamma[1:]


def fit_ofdm_snr_train(h_pairs_tr: np.ndarray, z_tr: np.ndarray) -> tuple[np.ndarray, float, np.ndarray]:
    """Fit noise std and SNRs strictly on train-fold OFDM DMRS pilot-pair differences."""
    sig2_dmrs = max(1e-8, 0.5 * float(np.mean(np.abs(h_pairs_tr[:, :, 0] - h_pairs_tr[:, :, 1]) ** 2)))
    p_sig = np.mean(np.abs(z_tr) ** 2, axis=0)
    gamma = np.maximum(1e-6, (p_sig - sig2_dmrs) / sig2_dmrs)
    sig = np.full(z_tr.shape[1], math.sqrt(sig2_dmrs), dtype=np.float64)
    return sig, float(gamma[0]), gamma[1:]


def build_psi_model_a(z_norm: np.ndarray, gamma0: float, gamma: np.ndarray) -> np.ndarray:
    """Q1 Model A continuous-modulus soft features (Rice/Bessel + QPSK 4th-power harmonic)."""
    m = z_norm.shape[1] - 1
    q = a_posterior(z_norm, gamma0, gamma, np.zeros(m, dtype=np.float64), 0.0)
    h0 = rho(2.0 * np.sqrt(gamma0) * np.abs(z_norm[:, :1]))
    hj = rho(2.0 * np.sqrt(gamma) * np.abs(z_norm[:, 1:]))
    rel4 = np.exp(4j * (np.angle(z_norm[:, 1:]) - np.angle(z_norm[:, :1])))
    q4 = h0 * hj * rel4
    return np.column_stack([q.real, q.imag, h0, hj, q4.real, q4.imag])


def build_psi_model_b(z_norm: np.ndarray, gamma0: float, gamma: np.ndarray) -> np.ndarray:
    """Q1 Model B I_0-sum / tanh(LLR/2) + axis-projected soft features."""
    m = z_norm.shape[1] - 1
    mu = b_posterior(z_norm, gamma0, gamma, np.zeros(m, dtype=np.float64), 0.0, order=1)
    mu_ax = b_axis_projected(z_norm, gamma0, gamma)
    return np.column_stack([mu, np.abs(mu), mu_ax])


def fit_ridge_advantage(
    psi_tr: np.ndarray,
    psi_te: np.ndarray,
    diff_tr: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Fit train-only standardized Ridge advantage predictor for utility difference (plus - minus)."""
    mean = psi_tr.mean(axis=0)
    std = psi_tr.std(axis=0)
    std[std == 0.0] = 1.0
    x_tr = (psi_tr - mean) / std
    x_te = (psi_te - mean) / std
    dm = diff_tr.mean(axis=0)
    reg = (len(x_tr) / 10.0) * np.eye(x_tr.shape[1], dtype=np.float64)
    beta = np.linalg.solve(x_tr.T @ x_tr + reg, x_tr.T @ (diff_tr - dm))
    pred_tr = np.clip(x_tr @ beta + dm, -1.0, 1.0)
    pred_te = np.clip(x_te @ beta + dm, -1.0, 1.0)
    return pred_tr, pred_te


def fit_predict_model_a_codebook(
    d_tr: np.ndarray,
    d_te: np.ndarray,
    bits: int,
    seed: int = 20260901,
) -> np.ndarray:
    """Train-only K=2^b continuous centroid quantizer (no binary table emitted)."""
    k = 1 << bits
    rng = np.random.default_rng(seed)
    best_sse = math.inf
    best_cents = None
    n_tr = len(d_tr)
    for trial in range(4):
        if trial == 0:
            cents = [d_tr[0]]
            for _ in range(k - 1):
                dists = np.min(np.sum((d_tr[:, None, :] - np.asarray(cents)[None, :, :]) ** 2, axis=2), axis=1)
                cents.append(d_tr[int(np.argmax(dists))])
            cents_arr = np.asarray(cents, dtype=np.float64).copy()
        else:
            idx = rng.choice(n_tr, size=min(k, n_tr), replace=False)
            cents_arr = d_tr[idx].copy()
            if len(cents_arr) < k:
                pad = np.repeat(cents_arr[:1], k - len(cents_arr), axis=0)
                cents_arr = np.vstack([cents_arr, pad])
        for _ in range(30):
            dists = np.sum((d_tr[:, None, :] - cents_arr[None, :, :]) ** 2, axis=2)
            lbl = np.argmin(dists, axis=1)
            new_c = cents_arr.copy()
            for r in range(k):
                mask = lbl == r
                if np.any(mask):
                    new_c[r] = d_tr[mask].mean(axis=0)
            if np.allclose(new_c, cents_arr, atol=1e-8):
                cents_arr = new_c
                break
            cents_arr = new_c
        sse = float(np.sum(np.min(np.sum((d_tr[:, None, :] - cents_arr[None, :, :]) ** 2, axis=2), axis=1)))
        if sse < best_sse:
            best_sse = sse
            best_cents = cents_arr
    assert best_cents is not None
    lbl_te = np.argmin(np.sum((d_te[:, None, :] - best_cents[None, :, :]) ** 2, axis=2), axis=1)
    return np.round(np.clip(best_cents[lbl_te], -1.0, 1.0), 6)


def fit_predict_model_b_codebook(
    d_tr: np.ndarray,
    d_te: np.ndarray,
    bits: int,
) -> np.ndarray:
    """Train-only K=2^b binary-direction codebook returning continuous cluster centroids."""
    if d_tr.shape[1] != 4:
        raise ValueError("Model B exhaustive codebook expects m=4 queries")
    k = 1 << bits
    if bits == 4:
        code_pm = ALL_PM_M4
    else:
        scores = d_tr @ ALL_PM_M4.T
        best_sub = max(
            itertools.combinations(range(len(ALL_PM_M4)), k),
            key=lambda s: float(scores[:, s].max(axis=1).mean()),
        )
        code_pm = ALL_PM_M4[list(best_sub)]
    idx_tr = np.argmax(d_tr @ code_pm.T, axis=1)
    idx_te = np.argmax(d_te @ code_pm.T, axis=1)
    cents = np.zeros((k, d_tr.shape[1]), dtype=np.float64)
    for r in range(k):
        mask = idx_tr == r
        if np.any(mask):
            cents[r] = d_tr[mask].mean(axis=0)
        else:
            cents[r] = 1e-4 * code_pm[r]
    return np.round(np.clip(cents[idx_te], -1.0, 1.0), 6)


def fit_spherical_kmeans_codebook(
    q_tr: np.ndarray,
    q_te: np.ndarray,
    bits: int,
    seed: int = 20260902,
) -> float:
    """Q1 Model A continuous (S^1)^m spherical k-means codebook cosine gain."""
    k = 1 << bits
    m = q_tr.shape[1]
    rng = np.random.default_rng(seed)
    best_obj = -math.inf
    best_u = None

    inits = []
    if bits == 1:
        u0 = np.ones((1, m), dtype=np.complex128)
        u0 = u0 / np.abs(u0)
        inits.append(np.vstack([u0, -u0]))
    elif bits == 2 and m == 4:
        tet = np.array(
            [[1, 1, 1, 1], [1, -1, -1, 1], [-1, 1, -1, 1], [-1, -1, 1, 1]],
            dtype=np.complex128,
        )
        inits.append(tet)
    for _ in range(4):
        angles = rng.uniform(-np.pi, np.pi, size=(k, m))
        inits.append(np.exp(1j * angles))

    for u_init in inits:
        u = u_init.copy()
        for _ in range(30):
            sims = np.real(q_tr @ u.conj().T)
            lbl = np.argmax(sims, axis=1)
            new_u = u.copy()
            if bits == 1:
                sgn = np.where(lbl == 0, 1.0, -1.0)
                s_vec = np.sum(sgn[:, None] * q_tr, axis=0)
                amp = np.abs(s_vec)
                u1 = np.where(amp > 1e-12, s_vec / np.maximum(amp, 1e-12), u[0])
                new_u = np.vstack([u1, -u1])
            else:
                for r in range(k):
                    mask = lbl == r
                    if np.any(mask):
                        s_vec = np.sum(q_tr[mask], axis=0)
                        amp = np.abs(s_vec)
                        new_u[r] = np.where(amp > 1e-12, s_vec / np.maximum(amp, 1e-12), u[r])
            if np.allclose(new_u, u, atol=1e-7):
                u = new_u
                break
            u = new_u
        obj = float(np.mean(np.max(np.real(q_tr @ u.conj().T), axis=1)) / m)
        if obj > best_obj:
            best_obj = obj
            best_u = u
    assert best_u is not None
    return float(np.mean(np.max(np.real(q_te @ best_u.conj().T), axis=1)) / m)


def wilson_interval(correct: int, total: int, z: float = 1.959963984540054) -> tuple[float, float]:
    if total <= 0:
        raise ValueError("Total trials must be positive")
    p = correct / total
    denom = 1.0 + (z * z) / total
    center = (p + (z * z) / (2.0 * total)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * total)) / total)) / denom
    return max(0.0, center - half), min(1.0, center + half)


def paired_t_ci_and_lcb(diffs: Sequence[float], alpha: float = 0.05) -> dict[str, float]:
    """Acquisition-level Student-t two-sided 95% CI, 95% one-sided LCB, and two-sided p-value."""
    d = np.asarray(diffs, dtype=np.float64)
    n = int(d.size)
    mean = float(np.mean(d))
    if n < 2:
        return {"mean": mean, "se": 0.0, "ci95_lo": mean, "ci95_hi": mean, "lcb95": mean, "ucb95": mean, "p_two": 1.0}
    sd = float(np.std(d, ddof=1))
    se = sd / math.sqrt(n)
    if se == 0.0:
        p_two = 0.0 if mean != 0.0 else 1.0
        return {"mean": mean, "se": 0.0, "ci95_lo": mean, "ci95_hi": mean, "lcb95": mean, "ucb95": mean, "p_two": p_two}
    t_two = float(student_t.ppf(1.0 - alpha / 2.0, df=n - 1))
    t_one = float(student_t.ppf(1.0 - alpha, df=n - 1))
    p_two = float(2.0 * student_t.sf(abs(mean / se), df=n - 1))
    return {
        "mean": mean,
        "se": se,
        "ci95_lo": mean - t_two * se,
        "ci95_hi": mean + t_two * se,
        "lcb95": mean - t_one * se,
        "ucb95": mean + t_one * se,
        "p_two": p_two,
    }


def cluster_sign_flip_and_boot(
    cluster_diffs: Sequence[float],
    n_boot: int = 10_000,
    seed: int = 20260899,
) -> dict[str, float | int | bool]:
    """Exact 2^G cluster sign-flip p-values + 10,000-resample cluster bootstrap 95% CI & LCB."""
    d = np.asarray(cluster_diffs, dtype=np.float64)
    g = int(d.size)
    obs = float(np.mean(d))
    if g <= 16:
        n_states = 1 << g
        idx = np.arange(n_states, dtype=np.uint32)[:, None]
        bits = (idx >> np.arange(g, dtype=np.uint32)[None, :]) & 1
        signs = np.where(bits == 1, 1.0, -1.0)
        null_means = (signs @ d) / float(g)
        exact = True
    else:
        rng = np.random.default_rng(seed)
        signs = rng.choice(np.array([-1.0, 1.0]), size=(50_000, g))
        null_means = (signs @ d) / float(g)
        n_states = 50_000
        exact = False

    c_gt = int(np.sum(null_means >= obs - 1e-15))
    c_two = int(np.sum(np.abs(null_means) >= abs(obs) - 1e-15))
    p_gt = float(c_gt / n_states) if exact else float((c_gt + 1) / (n_states + 1))
    p_two = float(c_two / n_states) if exact else float((c_two + 1) / (n_states + 1))

    rng_b = np.random.default_rng(seed + 17)
    b_idx = rng_b.integers(0, g, size=(n_boot, g))
    b_means = np.mean(d[b_idx], axis=1)
    return {
        "G": g,
        "exact": exact,
        "n_states": int(n_states),
        "p_sign_flip_gt": p_gt,
        "p_sign_flip_two": p_two,
        "boot95_lo": float(np.percentile(b_means, 2.5)),
        "boot95_hi": float(np.percentile(b_means, 97.5)),
        "boot95_lcb": float(np.percentile(b_means, 5.0)),
    }


def holm_bonferroni(p_values: dict[str, float], alpha: float = 0.05) -> dict[str, dict[str, float | bool]]:
    items = sorted(p_values.items(), key=lambda kv: kv[1])
    m = len(items)
    out: dict[str, dict[str, float | bool]] = {}
    running_max = 0.0
    rejected_so_far = True
    for rank, (name, p) in enumerate(items):
        adj = min(1.0, float(p) * (m - rank))
        running_max = max(running_max, adj)
        rej = rejected_so_far and (running_max <= alpha)
        if not rej:
            rejected_so_far = False
        out[name] = {"p_raw": float(p), "p_holm": float(running_max), "reject_fwer": bool(rej)}
    return out
