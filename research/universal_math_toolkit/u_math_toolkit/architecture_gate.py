"""Pillar 4: Pre-GPU 4-Axis Representation & Complexity Gate.

Implements the static mathematical architecture audit formally verified in `ArchitectureGate.lean`
before committing GPU compute to any multimodal connector / recurrent adapter design:
  Axis 1: Observation-fiber collision floor (`Theorem 4.1` & `Theorem 4.2`)
  Axis 2: Borsuk-Ulam antipodal continuous bottleneck width (`m >= n_indep`)
  Axis 3: Sorted scalar query-code sign-alternation count & depth-`D` ReLU width lower bound
          (`Theorem 4.5` & `Theorem 4.6`)
  Axis 4: Cross-channel unknown sign-convention minimax sample complexity `(1/2)(1 - 1/n)^m`
          (`Theorem 4.7`) + exact non-commutative Householder parity synthesizer (`Theorem 4.3`)
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np


@dataclass(frozen=True)
class ArchitectureAuditReport:
    """Comprehensive 4-axis mathematical pre-screening verdict for host vs. terminal readout."""

    exact_terminal_replay_possible: bool
    disjoint_fiber_collision_pairs: int
    terminal_min_errors_floor: int
    terminal_error_rate_floor: float
    borsuk_ulam_bottleneck_blocked: bool
    required_continuous_summary_dim: int
    disjoint_sign_alternation_pairs: int
    min_untied_relu_width_for_depth: int
    prefix_calibration_samples_for_zero_error: int
    terminal_samples_for_5pct_error: int
    recommended_architecture: str


def build_noncommutative_parity_operators(n_bits: int) -> Dict[str, object]:
    """Construct the exact 2D generalized-Householder pair `(R_axis, R_tilted)` for `n_bits` parity.

    By Theorem 4.3 (`noncommutative_reflection_neg_scalar`), setting `a = 2^(-1/(2*n_bits))`,
    `beta = 1 + a`, and `cos^2(theta) = 2*a / (1 + a)^2` yields:
      - Bit 0 word `(R_axis R_axis_perp R_tilted R_tilted_perp)` = `+a^2 I_2`
      - Bit 1 word `(R_axis R_tilted R_axis R_tilted)`         = `-a^2 I_2`
    so `n_bits` binary commands multiply to `(+-1) * (a^(2*n_bits)) I_2 = (+- 1/2) I_2`!
    """
    if n_bits <= 0:
        raise ValueError("n_bits must be >= 1.")
    a = 2.0 ** (-1.0 / (2.0 * n_bits))
    beta = 1.0 + a
    c_sq = (2.0 * a) / (beta ** 2)
    c = math.sqrt(c_sq)
    s = math.sqrt(max(0.0, 1.0 - c_sq))

    def _house(u: np.ndarray) -> np.ndarray:
        return np.eye(2, dtype=np.float64) - beta * np.outer(u, u)

    k1 = np.array([1.0, 0.0], dtype=np.float64)
    k1_perp = np.array([0.0, 1.0], dtype=np.float64)
    j1 = np.array([c, s], dtype=np.float64)
    j1_perp = np.array([-s, c], dtype=np.float64)

    R_k = _house(k1)
    R_k_perp = _house(k1_perp)
    R_j = _house(j1)
    R_j_perp = _house(j1_perp)

    # Right-action matrices: word0 = R_k @ R_k_perp @ R_j @ R_j_perp, word1 = R_k @ R_j @ R_k @ R_j
    word_0 = R_k @ R_k_perp @ R_j @ R_j_perp
    word_1 = R_k @ R_j @ R_k @ R_j
    word_1_reordered = (R_k @ R_k) @ (R_j @ R_j)

    return {
        "n_bits": n_bits,
        "a": a,
        "beta": beta,
        "cos_theta": c,
        "sin_theta": s,
        "R_k": R_k,
        "R_j": R_j,
        "word_0_matrix": word_0,
        "word_1_matrix": word_1,
        "word_1_reordered_squares": word_1_reordered,
        "word_1_error_vs_neg_a2_I": float(np.linalg.norm(word_1 - (-(a ** 2) * np.eye(2)), ord="fro")),
        "reordered_min_real_eig": float(np.min(np.real(np.linalg.eigvals(word_1_reordered)))),
    }


def _count_disjoint_fiber_collisions(
    obs_rows: np.ndarray,
    labels: np.ndarray,
    tol: float = 1e-9,
) -> int:
    """Group observations into `tol`-quantized fibers and count disjoint discordant pairs."""
    scale = 1.0 / max(tol, 1e-15)
    buckets: Dict[Tuple[int, ...], List[float]] = {}
    for row, y in zip(obs_rows, labels):
        key = tuple(int(round(float(v) * scale)) for v in np.atleast_1d(row))
        buckets.setdefault(key, []).append(float(y))

    disjoint_pairs = 0
    for vals in buckets.values():
        # Greedily pair distinct label values inside the same fiber
        counts: Dict[float, int] = {}
        for v in vals:
            counts[v] = counts.get(v, 0) + 1
        if len(counts) <= 1:
            continue
        total_in_fiber = len(vals)
        max_class = max(counts.values())
        # Maximum number of disjoint heterogeneous pairs in a multiset of size S with max mode M
        # is min(floor(S / 2), S - max_class)!
        disjoint_pairs += min(total_in_fiber // 2, total_in_fiber - max_class)
    return disjoint_pairs


def _count_sorted_disjoint_sign_alternations(
    scalar_codes: np.ndarray,
    signed_labels: np.ndarray,
) -> int:
    """Sort along `scalar_codes` and count non-overlapping adjacent opposite-sign pairs."""
    order = np.argsort(scalar_codes, kind="mergesort")
    y_sorted = signed_labels[order]
    pairs = 0
    idx = 0
    N = len(y_sorted)
    while idx + 1 < N:
        if y_sorted[idx] * y_sorted[idx + 1] < 0.0:
            pairs += 1
            idx += 2
        else:
            idx += 1
    return pairs


def audit_task_architecture(
    terminal_obs: np.ndarray,
    target_labels: np.ndarray,
    *,
    scalar_query_codes: Optional[np.ndarray] = None,
    independent_physical_dof: int = 1,
    one_shot_summary_dim: int = 1,
    untied_relu_depth: int = 2,
    target_error_eps: float = 0.05,
    num_calibration_channels: int = 1,
    fiber_tol: float = 1e-9,
) -> ArchitectureAuditReport:
    """Run all 4 mathematical pre-GPU checks to choose Multi-Tap Readout vs. Prefix-Gated Routing."""
    obs = np.asarray(terminal_obs, dtype=np.float64)
    if obs.ndim == 1:
        obs = obs.reshape(-1, 1)
    y = np.asarray(target_labels, dtype=np.float64).reshape(-1)
    N = y.shape[0]
    if obs.shape[0] != N or N == 0:
        raise ValueError("terminal_obs and target_labels must have matching non-zero sample count N.")

    # Axis 1: Fiber replay & collision lower bound (Theorems 4.1 & 4.2)
    coll_pairs = _count_disjoint_fiber_collisions(obs, y, tol=fiber_tol)
    exact_replay = coll_pairs == 0
    err_rate_floor = float(coll_pairs) / float(N)

    # Axis 2: Borsuk-Ulam antipodal bottleneck check
    bu_blocked = int(one_shot_summary_dim) < int(independent_physical_dof)

    # Axis 3: Scalar query-code alternation & depth-D ReLU width bound (Theorems 4.5 & 4.6)
    alt_pairs = 0
    min_relu_w = 1
    if scalar_query_codes is not None:
        q_codes = np.asarray(scalar_query_codes, dtype=np.float64).reshape(-1)
        if q_codes.shape[0] != N:
            raise ValueError("scalar_query_codes must have length N.")
        alt_pairs = _count_sorted_disjoint_sign_alternations(q_codes, y)
        allowed_mistake_pairs = math.floor(target_error_eps * N)
        forced_changes = max(0, alt_pairs - allowed_mistake_pairs)
        if forced_changes > 0 and untied_relu_depth > 0:
            # 2 * (W + 1)^D >= forced_changes  =>  W >= ceil((forced_changes / 2)^(1/D)) - 1
            req_pieces = math.ceil(forced_changes / 2.0)
            w_float = (float(req_pieces) ** (1.0 / float(untied_relu_depth))) - 1.0
            min_relu_w = max(1, int(math.ceil(w_float - 1e-12)))

    # Axis 4: Unknown channel sign-convention minimax sample complexity (Theorem 4.7)
    n_ch = max(1, int(num_calibration_channels))
    if n_ch == 1:
        term_samples_5pct = 1
    else:
        # (1/2) * (1 - 1/n)^m <= 0.05  =>  m >= ceil(log(1 / 0.10) / (-log(1 - 1/n)))
        term_samples_5pct = int(math.ceil(math.log(1.0 / (2.0 * 0.05)) / (-math.log(1.0 - 1.0 / n_ch))))

    if (not exact_replay) or bu_blocked or (min_relu_w >= 64) or (n_ch >= 4):
        rec = "PREFIX_GATED_ROUTING (Architecture II: strict prefix mask m_EM in {0,1})"
    else:
        rec = "MULTI_TAP_SCHUR_READOUT (Architecture III: zero-invasion frozen host + multi-tap head)"

    return ArchitectureAuditReport(
        exact_terminal_replay_possible=exact_replay,
        disjoint_fiber_collision_pairs=coll_pairs,
        terminal_min_errors_floor=coll_pairs,
        terminal_error_rate_floor=err_rate_floor,
        borsuk_ulam_bottleneck_blocked=bu_blocked,
        required_continuous_summary_dim=int(independent_physical_dof),
        disjoint_sign_alternation_pairs=alt_pairs,
        min_untied_relu_width_for_depth=min_relu_w,
        prefix_calibration_samples_for_zero_error=1,
        terminal_samples_for_5pct_error=term_samples_5pct,
        recommended_architecture=rec,
    )
