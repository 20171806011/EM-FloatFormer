"""Multi-seed Beta-Binomial calibration & Confirm128 power simulator (Dot2API #58 #2/#5).

Implements:
1. Exact Binomial calibration reproducing Dot2API #58 Amendment #2 exact figures:
   - Old gate `[Pr(Bin(16, q) >= 15)]^3` at `q = 0.90 / 0.95 / 0.97`:
     `0.136374 / 0.532938 / 0.774162` (miss at `q=0.97` = `0.225838`, NOT `59.2%`).
   - New root-count gate `sum >= 44 & min >= 13` (without B condition) at
     `q = 0.90 / 0.95 / 0.97`: `0.463266 / 0.905760 / 0.984577`.
   - Single-seed `A-S2` `60/64` i.i.d. pass rate: `0.2205 / 0.7844 / 0.9569`.
   - Per-seed x per-intervention `B|gold_A >= 15/16` & joint 3-intervention reporter.
2. Exact 3D dynamic-programming shared-root Beta-Binomial calibration, seed-level
   Beta-Binomial overdispersion, and heterogeneous `(q_1, q_2, q_3)` calibration.
   Explicitly computes `DEFF`, `N_eff`, and stamps non-independence warnings so
   shared-root screening is NEVER misrepresented as 48 independent confirmation roots.
3. Fully reproducible PCG64 Monte Carlo variance / pairing / seed-dependence /
   family-adjusted power simulator for `stage22_r2_atomic_confirm128` (`n=128`,
   `4` strata x `32` roots), enforcing:
   - `K=16` shuffles NEVER inflate `n=128` to `2048`.
   - Mandatory exact logit metric definition & optional free-answer flip switching.
   - Explicit variance decomposition, Wilson 95% MC CIs, and zero unverified
     `92.3%-98.6%` power claims.
4. Binary paired power simulator (`confirm128` strata / odd stratum).
5. Exact conditional Re-signed PGF null builder with independent-calibration
   status check & split-locked `K=16` arm x layer x root shuffle validator.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import math
from typing import Any, Literal, Mapping, Sequence

import numpy as np
from scipy.special import betaln
from scipy.stats import binom as scipy_binom
from scipy.stats import t as scipy_t

from . import (
    AS2_MIN_PASS,
    AS2_N_ROOTS,
    CONFIRM128_K_SHUFFLES,
    CONFIRM128_MIN_LOGIT_DELTA,
    CONFIRM128_N_ROOTS,
    CONFIRM128_N_STRATA,
    CONFIRM128_ROOTS_PER_STRATUM,
    MULTISEED_N_SEEDS,
    MULTISEED_ROOTS_PER_SEED,
    NEW_GATE_MIN_PER_SEED,
    NEW_GATE_MIN_SUM,
    OLD_GATE_MIN_PER_SEED,
    STATS_V2_SPEC_ID,
)
from .paired_nonzero_inference import (
    assert_finite_json_obj,
    clopper_pearson_bounds,
    tango_score_p_value_counts,
)

FamilyAdjustMethod = Literal["none", "holm", "bonferroni", "iut"]
CalibrationSplitRole = Literal["independent_calibration", "in_sample_estimated", "arm_selected_on_same_split"]


def _wilson_ci_95(k: int, n: int) -> list[float]:
    """Two-sided 95% Wilson score interval for Monte Carlo probability estimates."""
    if n <= 0:
        raise ValueError(f"n must be positive, got {n}")
    z = 1.959963984540054
    z2 = z * z
    p = float(k) / float(n)
    denom = 1.0 + z2 / float(n)
    center = (p + z2 / (2.0 * float(n))) / denom
    half = (z / denom) * math.sqrt((p * (1.0 - p) + z2 / (4.0 * float(n))) / float(n))
    return [float(max(0.0, center - half)), float(min(1.0, center + half))]


def _binom_pmf(n: int, q: float) -> np.ndarray:
    if not (0.0 <= q <= 1.0):
        raise ValueError(f"q must be in [0, 1], got {q!r}")
    return scipy_binom.pmf(np.arange(n + 1), n, q).astype(np.float64)


def _binom_ge(n: int, k: int, q: float) -> float:
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    return float(scipy_binom.sf(k - 1, n, q))


# =============================================================================
# 1. Exact Binomial & Shared-Root Beta-Binomial Multi-Seed Gate Calibration
# =============================================================================

def exact_binomial_gate_calibration(
    q_values: Sequence[float] = (0.90, 0.95, 0.97),
    *,
    n_seeds: int = MULTISEED_N_SEEDS,
    n_roots: int = MULTISEED_ROOTS_PER_SEED,
    old_min_per_seed: int = OLD_GATE_MIN_PER_SEED,
    new_min_sum: int = NEW_GATE_MIN_SUM,
    new_min_per_seed: int = NEW_GATE_MIN_PER_SEED,
    as2_n: int = AS2_N_ROOTS,
    as2_min_pass: int = AS2_MIN_PASS,
) -> dict[str, Any]:
    """Exact i.i.d. Binomial reference calibration for Dot2API #58 Amendment #2."""
    if n_seeds != 3:
        raise ValueError(f"Exact closed 3-seed gate calibration expects n_seeds=3, got {n_seeds}")
    rows: list[dict[str, Any]] = []
    for q_raw in q_values:
        q = float(q_raw)
        if not (0.0 <= q <= 1.0):
            raise ValueError(f"q must be in [0, 1], got {q!r}")
        pmf = _binom_pmf(n_roots, q)
        p_single_old = _binom_ge(n_roots, old_min_per_seed, q)
        old_pass = float(p_single_old ** n_seeds)
        old_miss = float(1.0 - old_pass)

        # Exact 3-fold discrete product over X1, X2, X3 ~ iid Bin(n_roots, q).
        new_pass = 0.0
        for x1 in range(new_min_per_seed, n_roots + 1):
            p1 = float(pmf[x1])
            for x2 in range(new_min_per_seed, n_roots + 1):
                p12 = p1 * float(pmf[x2])
                min_x3 = max(new_min_per_seed, new_min_sum - x1 - x2)
                if min_x3 <= n_roots:
                    new_pass += p12 * float(np.sum(pmf[min_x3:]))

        as2_pass = _binom_ge(as2_n, as2_min_pass, q)
        rows.append({
            "q": q,
            "old_single_seed_ge_min": float(p_single_old),
            "old_gate_pass": old_pass,
            "old_gate_miss": old_miss,
            "new_gate_pass_root_count_only": float(new_pass),
            "new_gate_miss_root_count_only": float(1.0 - new_pass),
            "as2_single_seed_pass_60_of_64": float(as2_pass),
            "as2_single_seed_miss_60_of_64": float(1.0 - as2_pass),
            "includes_b_condition": False,
            "independence_status": "IID_REFERENCE_ONLY_NOT_OBSERVED_SHARED_ROOT_ERROR_RATE",
            "independent_confirmation_roots_claimed": False,
        })

    out = {
        "spec_id": STATS_V2_SPEC_ID,
        "amendment": "DOT58_AMEND_2",
        "model": "exact_iid_binomial_reference",
        "n_seeds": int(n_seeds),
        "n_roots_per_seed": int(n_roots),
        "nominal_root_seed_pairs": int(n_seeds * n_roots),
        "old_gate_rule": f"min_seed >= {old_min_per_seed}/{n_roots} across {n_seeds} seeds",
        "new_gate_rule": f"sum >= {new_min_sum}/{n_seeds * n_roots} AND min_seed >= {new_min_per_seed}/{n_roots} (root count only; B condition separate)",
        "as2_gate_rule": f">= {as2_min_pass}/{as2_n} (engineering veto, not significance test)",
        "never_claim_48_independent_confirmation_roots": True,
        "clopper_pearson_zero_event_1s95": {
            "0/64": clopper_pearson_bounds(0, 64, alpha=0.05)["one_sided_upper"],
            "0/128": clopper_pearson_bounds(0, 128, alpha=0.05)["one_sided_upper"],
            "0/256": clopper_pearson_bounds(0, 256, alpha=0.05)["one_sided_upper"],
        },
        "rows": rows,
    }
    assert_finite_json_obj(out, "exact_binomial_gate_calibration")
    return out


def exact_shared_root_betabinomial_calibration(
    q: float,
    rho_root: float,
    *,
    n_roots: int = MULTISEED_ROOTS_PER_SEED,
    old_min_per_seed: int = OLD_GATE_MIN_PER_SEED,
    new_min_sum: int = NEW_GATE_MIN_SUM,
    new_min_per_seed: int = NEW_GATE_MIN_PER_SEED,
) -> dict[str, Any]:
    """Exact 3D-DP calibration for 3 seeds SHARING `n_roots` latent-difficulty roots.

    Each root `i = 1..n_roots` draws latent success probability `q_i ~ Beta(a, b)`
    with `E[q_i] = q` and intra-root correlation `rho_root = 1 / (a + b + 1)`.
    Conditional on `q_i`, the 3 seeds emit `Y_{s,i} ~ iid Bernoulli(q_i)`.
    Integrating out `q_i` analytically yields exact exchangeable per-root joint
    probabilities `P(y1, y2, y3) = B(a + k, b + 3 - k) / B(a, b)` where `k = y1+y2+y3`.

    Convolving across `n_roots` in 3D state space `(x1, x2, x3) in [0..n_roots]^3`
    computes the exact joint distribution to machine precision (`~1e-15`).
    """
    qf = float(q)
    rho = float(rho_root)
    if not (0.0 < qf < 1.0):
        raise ValueError(f"q must be strictly in (0, 1), got {q!r}")
    if not (0.0 <= rho < 1.0):
        raise ValueError(f"rho_root must be in [0, 1), got {rho_root!r}")
    if n_roots <= 0 or n_roots > 24:
        raise ValueError(f"Exact 3D DP requires 1 <= n_roots <= 24, got {n_roots}")

    n_seeds = 3
    if rho == 0.0:
        alpha_bb: float | None = None
        beta_bb: float | None = None
        p_y = [float((qf ** k) * ((1.0 - qf) ** (n_seeds - k))) for k in range(n_seeds + 1)]
    else:
        conc = (1.0 - rho) / rho
        alpha_bb = qf * conc
        beta_bb = (1.0 - qf) * conc
        log_denom = float(betaln(alpha_bb, beta_bb))
        p_y = [
            float(math.exp(float(betaln(alpha_bb + k, beta_bb + n_seeds - k)) - log_denom))
            for k in range(n_seeds + 1)
        ]

    # Exact 3D dynamic programming over (x1, x2, x3).
    dp = np.zeros((n_roots + 1, n_roots + 1, n_roots + 1), dtype=np.float64)
    dp[0, 0, 0] = 1.0
    bit_patterns = [
        (y1, y2, y3, p_y[y1 + y2 + y3])
        for y1 in (0, 1)
        for y2 in (0, 1)
        for y3 in (0, 1)
    ]
    for step in range(n_roots):
        nxt = np.zeros((step + 2, step + 2, step + 2), dtype=np.float64)
        cur = dp[: step + 1, : step + 1, : step + 1]
        for y1, y2, y3, pw in bit_patterns:
            nxt[y1 : y1 + step + 1, y2 : y2 + step + 1, y3 : y3 + step + 1] += cur * pw
        dp[: step + 2, : step + 2, : step + 2] = nxt

    prob_mass = float(np.sum(dp))
    if abs(prob_mass - 1.0) > 1e-10:
        raise RuntimeError(f"3D DP probability mass drift: {prob_mass}")

    idx = np.arange(n_roots + 1)
    x1, x2, x3 = np.meshgrid(idx, idx, idx, indexing="ij")
    old_mask = (x1 >= old_min_per_seed) & (x2 >= old_min_per_seed) & (x3 >= old_min_per_seed)
    new_mask = (
        (x1 >= new_min_per_seed)
        & (x2 >= new_min_per_seed)
        & (x3 >= new_min_per_seed)
        & ((x1 + x2 + x3) >= new_min_sum)
    )
    old_pass = float(np.sum(dp[old_mask]))
    new_pass = float(np.sum(dp[new_mask]))

    # Exact joint moments across seeds.
    ex1 = float(np.sum(dp * x1))
    ex2 = float(np.sum(dp * x2))
    var_x1 = float(np.sum(dp * (x1 - ex1) ** 2))
    cov_x1_x2 = float(np.sum(dp * (x1 - ex1) * (x2 - ex2)))
    corr_x1_x2 = float(cov_x1_x2 / var_x1) if var_x1 > 0.0 else 0.0
    total_x = x1 + x2 + x3
    var_sum = float(np.sum(dp * (total_x - float(np.sum(dp * total_x))) ** 2))

    deff = 1.0 + (n_seeds - 1) * rho
    n_eff = float((n_roots * n_seeds) / deff)

    return {
        "spec_id": STATS_V2_SPEC_ID,
        "amendment": "DOT58_AMEND_2",
        "model": "exact_shared_root_beta_binomial_3d_dp",
        "q_mean": qf,
        "rho_root": rho,
        "beta_alpha": alpha_bb,
        "beta_beta": beta_bb,
        "n_seeds": n_seeds,
        "n_roots_shared": int(n_roots),
        "nominal_root_seed_pairs": int(n_seeds * n_roots),
        "deff_shared_root": float(deff),
        "effective_independent_root_evals": n_eff,
        "independent_confirmation_roots_claimed": False,
        "never_claim_48_independent_confirmation_roots": True,
        "independence_status": (
            "SHARED_ROOT_NON_INDEPENDENT_NOT_48_INDEPENDENT_CONFIRMATION_ROOTS"
            if rho > 0.0
            else "IID_SPECIAL_CASE_RHO_ZERO_NOT_48_INDEPENDENT_CONFIRMATION_ROOTS"
        ),
        "includes_b_condition": False,
        "old_gate_pass": old_pass,
        "old_gate_miss": float(1.0 - old_pass),
        "new_gate_pass_root_count_only": new_pass,
        "new_gate_miss_root_count_only": float(1.0 - new_pass),
        "expected_count_per_seed": ex1,
        "var_count_per_seed": var_x1,
        "cov_count_across_two_seeds": cov_x1_x2,
        "corr_count_across_two_seeds": corr_x1_x2,
        "var_total_sum_48": var_sum,
        "dp_total_mass": prob_mass,
    }


def exact_seed_betabinomial_calibration(
    q: float,
    rho_seed_dispersion: float,
    *,
    n_seeds: int = MULTISEED_N_SEEDS,
    n_roots: int = MULTISEED_ROOTS_PER_SEED,
    old_min_per_seed: int = OLD_GATE_MIN_PER_SEED,
    new_min_sum: int = NEW_GATE_MIN_SUM,
    new_min_per_seed: int = NEW_GATE_MIN_PER_SEED,
) -> dict[str, Any]:
    """Calibration where each seed independently draws `q_s ~ Beta(a, b)` (seed heterogeneity)."""
    qf = float(q)
    rho = float(rho_seed_dispersion)
    if not (0.0 < qf < 1.0):
        raise ValueError(f"q must be strictly in (0, 1), got {q!r}")
    if not (0.0 <= rho < 1.0):
        raise ValueError(f"rho_seed_dispersion must be in [0, 1), got {rho_seed_dispersion!r}")
    if n_seeds != 3:
        raise ValueError(f"Expects n_seeds=3, got {n_seeds}")

    k_arr = np.arange(n_roots + 1, dtype=np.float64)
    if rho == 0.0:
        pmf = _binom_pmf(n_roots, qf)
        alpha_bb = None
        beta_bb = None
    else:
        conc = (1.0 - rho) / rho
        alpha_bb = qf * conc
        beta_bb = (1.0 - qf) * conc
        log_comb = betaln(1.0, n_roots + 1.0) - betaln(k_arr + 1.0, n_roots - k_arr + 1.0)
        # Stable log C(n, k) = -log(n+1) - betaln(k+1, n-k+1)
        log_comb = -math.log(n_roots + 1.0) - betaln(k_arr + 1.0, n_roots - k_arr + 1.0)
        log_pmf = log_comb + betaln(k_arr + alpha_bb, n_roots - k_arr + beta_bb) - betaln(alpha_bb, beta_bb)
        pmf = np.exp(log_pmf)

    p_single_old = float(np.sum(pmf[old_min_per_seed:]))
    old_pass = float(p_single_old ** n_seeds)
    new_pass = 0.0
    for x1 in range(new_min_per_seed, n_roots + 1):
        for x2 in range(new_min_per_seed, n_roots + 1):
            min_x3 = max(new_min_per_seed, new_min_sum - x1 - x2)
            if min_x3 <= n_roots:
                new_pass += float(pmf[x1] * pmf[x2] * np.sum(pmf[min_x3:]))

    return {
        "spec_id": STATS_V2_SPEC_ID,
        "amendment": "DOT58_AMEND_2",
        "model": "exact_seed_heterogeneous_beta_binomial",
        "q_mean": qf,
        "rho_seed_dispersion": rho,
        "beta_alpha": alpha_bb,
        "beta_beta": beta_bb,
        "n_seeds": int(n_seeds),
        "n_roots_per_seed": int(n_roots),
        "includes_b_condition": False,
        "independent_confirmation_roots_claimed": False,
        "independence_status": "SEED_HETEROGENEOUS_OVERDISPERSED_NOT_48_INDEPENDENT_CONFIRMATION_ROOTS",
        "old_gate_pass": old_pass,
        "old_gate_miss": float(1.0 - old_pass),
        "new_gate_pass_root_count_only": float(new_pass),
        "new_gate_miss_root_count_only": float(1.0 - new_pass),
        "pmf_sum": float(np.sum(pmf)),
    }


def exact_seed_heterogeneous_calibration(
    q_by_seed: Sequence[float],
    *,
    n_roots: int = MULTISEED_ROOTS_PER_SEED,
    old_min_per_seed: int = OLD_GATE_MIN_PER_SEED,
    new_min_sum: int = NEW_GATE_MIN_SUM,
    new_min_per_seed: int = NEW_GATE_MIN_PER_SEED,
) -> dict[str, Any]:
    """Exact calibration for fixed heterogeneous per-seed probabilities `(q1, q2, q3)`."""
    qs = [float(v) for v in q_by_seed]
    if len(qs) != 3:
        raise ValueError(f"Expected 3 seed probabilities, got {len(qs)}")
    pmfs = [_binom_pmf(n_roots, qv) for qv in qs]
    old_pass = float(math.prod(_binom_ge(n_roots, old_min_per_seed, qv) for qv in qs))
    new_pass = 0.0
    for x1 in range(new_min_per_seed, n_roots + 1):
        for x2 in range(new_min_per_seed, n_roots + 1):
            min_x3 = max(new_min_per_seed, new_min_sum - x1 - x2)
            if min_x3 <= n_roots:
                new_pass += float(pmfs[0][x1] * pmfs[1][x2] * np.sum(pmfs[2][min_x3:]))
    return {
        "spec_id": STATS_V2_SPEC_ID,
        "amendment": "DOT58_AMEND_2",
        "model": "exact_fixed_heterogeneous_seeds",
        "q_by_seed": qs,
        "n_roots_per_seed": int(n_roots),
        "includes_b_condition": False,
        "independent_confirmation_roots_claimed": False,
        "independence_status": "HETEROGENEOUS_SEEDS_NOT_48_INDEPENDENT_CONFIRMATION_ROOTS",
        "old_gate_pass": old_pass,
        "old_gate_miss": float(1.0 - old_pass),
        "new_gate_pass_root_count_only": float(new_pass),
        "new_gate_miss_root_count_only": float(1.0 - new_pass),
    }


def mc_verify_shared_root_calibration(
    q: float,
    rho_root: float,
    *,
    n_roots: int = MULTISEED_ROOTS_PER_SEED,
    n_mc: int = 50_000,
    seed: int = 22058,
    old_min_per_seed: int = OLD_GATE_MIN_PER_SEED,
    new_min_sum: int = NEW_GATE_MIN_SUM,
    new_min_per_seed: int = NEW_GATE_MIN_PER_SEED,
) -> dict[str, Any]:
    """Cross-check exact 3D DP via direct latent-Beta Monte Carlo simulation."""
    rng = np.random.Generator(np.random.PCG64(int(seed)))
    if rho_root == 0.0:
        q_mat = np.full((n_mc, n_roots), float(q), dtype=np.float64)
    else:
        conc = (1.0 - rho_root) / rho_root
        q_mat = rng.beta(q * conc, (1.0 - q) * conc, size=(n_mc, n_roots))
    counts = np.empty((n_mc, 3), dtype=np.int64)
    for s in range(3):
        counts[:, s] = np.sum(rng.random((n_mc, n_roots)) < q_mat, axis=1)
    old_ok = np.all(counts >= old_min_per_seed, axis=1)
    new_ok = (np.all(counts >= new_min_per_seed, axis=1)) & (np.sum(counts, axis=1) >= new_min_sum)
    return {
        "n_mc": int(n_mc),
        "seed": int(seed),
        "old_gate_pass_mc": float(np.mean(old_ok)),
        "old_gate_pass_wilson95": _wilson_ci_95(int(np.sum(old_ok)), n_mc),
        "new_gate_pass_mc": float(np.mean(new_ok)),
        "new_gate_pass_wilson95": _wilson_ci_95(int(np.sum(new_ok)), n_mc),
        "corr_x1_x2_mc": float(np.corrcoef(counts[:, 0], counts[:, 1])[0, 1]),
    }


def evaluate_multiseed_b_condition(
    b_given_gold_a_by_seed: Mapping[str, Mapping[str, Sequence[bool | int]]],
    *,
    min_per_seed_per_intervention: int = 15,
    interventions: Sequence[str] = ("T1", "T2", "T12"),
) -> dict[str, Any]:
    """Enforce Dot #58 #2: `B|gold_A >= 15/16` PER seed x PER intervention + joint score.

    Note: clamping (`B|gold_A`) NEVER substitutes for free strict end-to-end scores.
    """
    per_seed_report: dict[str, Any] = {}
    all_pass = True
    n_roots_seen: int | None = None
    for seed_name, intv_map in sorted(b_given_gold_a_by_seed.items()):
        missing = [k for k in interventions if k not in intv_map]
        if missing:
            raise ValueError(f"Seed {seed_name!r} missing interventions {missing}")
        vecs = {}
        counts = {}
        passes = {}
        for k in interventions:
            arr = np.asarray(intv_map[k], dtype=np.int64).ravel()
            if arr.size == 0 or not np.all((arr == 0) | (arr == 1)):
                raise ValueError(f"Invalid binary B|gold_A vector for {seed_name}.{k}")
            if n_roots_seen is None:
                n_roots_seen = int(arr.size)
            elif int(arr.size) != n_roots_seen:
                raise ValueError(f"Mismatched root count in {seed_name}.{k}: {arr.size} != {n_roots_seen}")
            vecs[k] = arr
            c = int(np.sum(arr))
            counts[k] = c
            ok = bool(c >= min_per_seed_per_intervention)
            passes[k] = ok
            all_pass = all_pass and ok
        joint_vec = np.ones(int(n_roots_seen or 0), dtype=np.int64)
        for k in interventions:
            joint_vec &= vecs[k]
        per_seed_report[seed_name] = {
            "n_roots": int(n_roots_seen or 0),
            "counts_by_intervention": counts,
            "passes_by_intervention": passes,
            "all_interventions_pass": bool(all(passes.values())),
            "joint_all_three_interventions_count": int(np.sum(joint_vec)),
            "joint_all_three_interventions_rate": float(np.mean(joint_vec)),
        }
    return {
        "criterion": f"B|gold_A >= {min_per_seed_per_intervention} per seed x per intervention",
        "clamping_replaces_free_strict": False,
        "all_seeds_x_interventions_pass": bool(all_pass),
        "per_seed": per_seed_report,
    }


# =============================================================================
# 2. Confirm128 Monte Carlo Power Simulator (Dot2API #58 Amendment #5)
# =============================================================================

@dataclass(frozen=True)
class Confirm128PowerConfig:
    """Complete pre-registered parameter vector for `confirm128` power simulation."""

    effect_logit: float = CONFIRM128_MIN_LOGIT_DELTA
    min_effect_threshold: float = 0.0
    logit_metric_definition: str = "paired_root_margin_gold_minus_best_alt_free_reply"
    n_roots: int = CONFIRM128_N_ROOTS
    n_strata: int = CONFIRM128_N_STRATA
    k_shuffles: int = CONFIRM128_K_SHUFFLES
    inflate_k_as_n: bool = False
    sd_m2: float = 1.60
    sd_m6: float = 1.60
    rho_pair: float = 0.50
    sd_shuf_noise: float = 0.60
    rho_shuf_common: float = 0.30
    n_seeds: int = 3
    rho_seed_root: float = 0.50
    sd_seed_shift: float = 0.15
    family_adjust: FamilyAdjustMethod = "holm"
    n_family: int = 4
    rho_family: float = 0.25
    effect_other_family_logits: tuple[float, ...] | None = None
    alpha_fwer: float = 0.05
    # Optional joint free-answer flip switching gate (Dot #58 #5).
    require_free_flip: bool = False
    p_flip_m2: float = 0.90
    min_flip_rate: float = 0.85
    # Reproducibility.
    n_mc: int = 3000
    seed: int = 22058

    def validate(self) -> None:
        if self.inflate_k_as_n:
            raise ValueError(
                "FORBIDDEN: `inflate_k_as_n=True`! K=16 shuffles average variance within each root "
                "and MUST NEVER inflate n=128 roots to 2048 (Dot2API #58 Amendment #5)."
            )
        if not self.logit_metric_definition or not self.logit_metric_definition.strip():
            raise ValueError("`logit_metric_definition` must be explicitly specified (non-empty).")
        if self.n_roots < 4 or self.n_strata < 1:
            raise ValueError(f"Invalid n_roots={self.n_roots}, n_strata={self.n_strata}")
        if self.k_shuffles < 1:
            raise ValueError(f"k_shuffles must be >= 1, got {self.k_shuffles}")
        if self.n_seeds < 1:
            raise ValueError(f"n_seeds must be >= 1, got {self.n_seeds}")
        if self.sd_m2 < 0.0 or self.sd_m6 < 0.0 or self.sd_shuf_noise < 0.0 or self.sd_seed_shift < 0.0:
            raise ValueError("Standard deviations must be non-negative")
        if not (-1.0 < self.rho_pair < 1.0):
            raise ValueError(f"rho_pair must be in (-1, 1), got {self.rho_pair}")
        if not (0.0 <= self.rho_shuf_common <= 1.0):
            raise ValueError(f"rho_shuf_common must be in [0, 1], got {self.rho_shuf_common}")
        if not (0.0 <= self.rho_seed_root <= 1.0):
            raise ValueError(f"rho_seed_root must be in [0, 1], got {self.rho_seed_root}")
        if not (0.0 <= self.rho_family < 1.0):
            raise ValueError(f"rho_family must be in [0, 1), got {self.rho_family}")
        if self.family_adjust not in ("none", "holm", "bonferroni", "iut"):
            raise ValueError(f"Unknown family_adjust={self.family_adjust!r}")
        if self.n_family < 1:
            raise ValueError(f"n_family must be >= 1, got {self.n_family}")
        if not (0.0 < self.alpha_fwer < 1.0):
            raise ValueError(f"alpha_fwer must be in (0, 1), got {self.alpha_fwer}")
        if not (0.0 <= self.p_flip_m2 <= 1.0) or not (0.0 <= self.min_flip_rate <= 1.0):
            raise ValueError("Flip probabilities/thresholds must be in [0, 1]")
        if self.n_mc < 100:
            raise ValueError(f"n_mc must be >= 100, got {self.n_mc}")
        if self.effect_other_family_logits is not None and len(self.effect_other_family_logits) != self.n_family - 1:
            raise ValueError(
                f"effect_other_family_logits length must be n_family - 1 ({self.n_family - 1}), "
                f"got {len(self.effect_other_family_logits)}"
            )


def _family_reject_matrix(p_mat: np.ndarray, *, method: FamilyAdjustMethod, alpha_fwer: float) -> np.ndarray:
    """Vectorized rejection indicator (shape `(n_mc, n_family)`) for family adjustment."""
    n_mc, k = p_mat.shape
    if method == "none":
        return p_mat < alpha_fwer
    if method == "bonferroni":
        return p_mat < (alpha_fwer / float(k))
    if method == "iut":
        # In IUT, component 0 passes strictly only when ALL components pass at alpha_fwer.
        all_ok = np.all(p_mat < alpha_fwer, axis=1, keepdims=True)
        return np.repeat(all_ok, k, axis=1)
    # Holm step-down vectorized across rows.
    order = np.argsort(p_mat, axis=1)
    p_sorted = np.take_along_axis(p_mat, order, axis=1)
    thresholds = alpha_fwer / np.arange(k, 0, -1, dtype=np.float64)[None, :]
    fails = p_sorted >= thresholds
    # Any failure at rank r stops all ranks >= r.
    cum_fail = np.cumsum(fails, axis=1) > 0
    rej_sorted = ~cum_fail
    rej = np.empty_like(rej_sorted)
    np.put_along_axis(rej, order, rej_sorted, axis=1)
    return rej


def simulate_confirm128_power(cfg: Confirm128PowerConfig) -> dict[str, Any]:
    """Reproducible Monte Carlo power simulator for `confirm128` paired logit contrast.

    Data-generating model for root `i in 1..n_roots`, seed `s in 1..n_seeds`,
    shuffle `k in 1..k_shuffles`:
        `D_{i,s} = effect_logit + tau_s + u_i + eps_{i,s} + w_i + eta_{i,s,k_avg}`
    where:
    - `Var(u_i) + Var(eps_{i,s}) = var_arm_diff = sd_m2^2 + sd_m6^2 - 2*rho_pair*sd_m2*sd_m6`,
      partitioned by `rho_seed_root` into shared-root (`rho_seed_root * var_arm_diff`)
      and seed-specific root noise (`(1 - rho_seed_root) * var_arm_diff`).
    - Shuffle baseline adds common root variance `rho_shuf_common * sd_shuf_noise^2`
      plus independent shuffle noise reduced to `((1 - rho_shuf_common) * sd_shuf_noise^2) / k_shuffles`.
      Averaging `K` shuffles NEVER increases `df` above `n_roots - 1`!
    - Random seed shift `tau_s ~ N(0, sd_seed_shift^2)` models seed-to-seed drift;
      note that when `tau_s` is shared across all 128 roots within a seed, averaging
      `S` seeds leaves residual seed-level variance `sd_seed_shift^2 / S` which the
      within-sample root t-test CANNOT see (captured honestly here in the MC power
      AND Type-I error rate!).
    """
    cfg.validate()
    rng = np.random.Generator(np.random.PCG64(int(cfg.seed)))

    var_arm_diff = max(0.0, cfg.sd_m2 ** 2 + cfg.sd_m6 ** 2 - 2.0 * cfg.rho_pair * cfg.sd_m2 * cfg.sd_m6)
    var_shuf_total = cfg.sd_shuf_noise ** 2
    var_shuf_common = cfg.rho_shuf_common * var_shuf_total
    var_shuf_avg_k = ((1.0 - cfg.rho_shuf_common) * var_shuf_total) / float(cfg.k_shuffles)

    # Effective variance across roots after averaging n_seeds and k_shuffles.
    var_root_shared = cfg.rho_seed_root * var_arm_diff + var_shuf_common
    var_root_idiosync_avg = ((1.0 - cfg.rho_seed_root) * var_arm_diff + var_shuf_avg_k) / float(cfg.n_seeds)
    var_root_total = var_root_shared + var_root_idiosync_avg
    sd_root_total = math.sqrt(max(0.0, var_root_total))
    var_seed_shift_avg = (cfg.sd_seed_shift ** 2) / float(cfg.n_seeds)
    sd_seed_shift_avg = math.sqrt(max(0.0, var_seed_shift_avg))

    # Effect vector for the K-contrast family (contrast 0 is target M2-act - M6-act).
    if cfg.effect_other_family_logits is None:
        other_effs = tuple(cfg.effect_logit for _ in range(cfg.n_family - 1))
    else:
        other_effs = tuple(float(v) for v in cfg.effect_other_family_logits)
    effects = np.array([cfg.effect_logit, *other_effs], dtype=np.float64)

    n_mc = int(cfg.n_mc)
    n_r = int(cfg.n_roots)
    k_fam = int(cfg.n_family)
    df = n_r - 1
    sqrt_n = math.sqrt(float(n_r))

    # Correlated cross-contrast root noise via common + idiosyncratic decomposition.
    c_load = math.sqrt(cfg.rho_family)
    i_load = math.sqrt(1.0 - cfg.rho_family)

    target_p_vals = np.empty(n_mc, dtype=np.float64)
    target_rejected_family = np.zeros(n_mc, dtype=bool)
    all_rejected_family = np.zeros(n_mc, dtype=bool)
    flip_passed = np.ones(n_mc, dtype=bool)

    chunk = max(1, min(n_mc, 250))
    pos = 0
    while pos < n_mc:
        cur = min(chunk, n_mc - pos)
        if sd_root_total > 0.0:
            # Shared root component across the k_fam contrasts, plus contrast-specific noise.
            z_common = rng.standard_normal((cur, n_r, 1))
            z_ind = rng.standard_normal((cur, n_r, k_fam))
            root_noise = sd_root_total * (c_load * z_common + i_load * z_ind)
        else:
            root_noise = np.zeros((cur, n_r, k_fam), dtype=np.float64)

        if sd_seed_shift_avg > 0.0:
            s_common = rng.standard_normal((cur, 1, 1))
            s_ind = rng.standard_normal((cur, 1, k_fam))
            seed_shift = sd_seed_shift_avg * (c_load * s_common + i_load * s_ind)
        else:
            seed_shift = np.zeros((cur, 1, k_fam), dtype=np.float64)

        # Averaged per-root paired difference (n_roots remains the ONLY sample size!).
        d_mat = effects[None, None, :] + root_noise + seed_shift - cfg.min_effect_threshold
        means = d_mat.mean(axis=1)  # (cur, k_fam)
        sds = d_mat.std(axis=1, ddof=1)
        ses = sds / sqrt_n
        t_stats = np.where(ses > 1e-15, means / np.maximum(ses, 1e-15), np.where(means > 0.0, 1e9, -1e9))
        p_mat = scipy_t.sf(t_stats, df=df)

        target_p_vals[pos : pos + cur] = p_mat[:, 0]
        rej_mat = _family_reject_matrix(p_mat, method=cfg.family_adjust, alpha_fwer=cfg.alpha_fwer)
        target_rejected_family[pos : pos + cur] = rej_mat[:, 0]
        all_rejected_family[pos : pos + cur] = np.all(rej_mat, axis=1)

        if cfg.require_free_flip:
            # Independent binary free-answer switch counts on the n_roots (conservative check).
            flips = rng.binomial(n_r, cfg.p_flip_m2, size=cur) / float(n_r)
            flip_passed[pos : pos + cur] = flips >= cfg.min_flip_rate

        pos += cur

    joint_target = target_rejected_family & flip_passed
    joint_all = all_rejected_family & flip_passed
    n_hit = int(np.sum(joint_target))
    n_hit_logit_only = int(np.sum(target_rejected_family))
    n_hit_all = int(np.sum(joint_all))
    power = float(n_hit / float(n_mc))
    mc_se = math.sqrt(power * (1.0 - power) / float(n_mc))
    unadj_power = float(np.mean(target_p_vals < cfg.alpha_fwer))

    out = {
        "spec_id": STATS_V2_SPEC_ID,
        "amendment": "DOT58_AMEND_5",
        "simulator": "confirm128_paired_logit_monte_carlo",
        "logit_metric_definition": cfg.logit_metric_definition,
        "config": {
            "effect_logit": float(cfg.effect_logit),
            "min_effect_threshold": float(cfg.min_effect_threshold),
            "n_roots": n_r,
            "n_strata": int(cfg.n_strata),
            "k_shuffles": int(cfg.k_shuffles),
            "inflate_k_as_n": False,
            "sd_m2": float(cfg.sd_m2),
            "sd_m6": float(cfg.sd_m6),
            "rho_pair": float(cfg.rho_pair),
            "sd_shuf_noise": float(cfg.sd_shuf_noise),
            "rho_shuf_common": float(cfg.rho_shuf_common),
            "n_seeds": int(cfg.n_seeds),
            "rho_seed_root": float(cfg.rho_seed_root),
            "sd_seed_shift": float(cfg.sd_seed_shift),
            "family_adjust": cfg.family_adjust,
            "n_family": k_fam,
            "rho_family": float(cfg.rho_family),
            "alpha_fwer": float(cfg.alpha_fwer),
            "require_free_flip": bool(cfg.require_free_flip),
            "p_flip_m2": float(cfg.p_flip_m2),
            "min_flip_rate": float(cfg.min_flip_rate),
            "n_mc": n_mc,
            "seed": int(cfg.seed),
        },
        "effective_sample_size_roots": n_r,
        "df_root_t_test": df,
        "k_shuffle_inflated_to_2048": False,
        "variance_decomposition": {
            "var_arm_diff_single_seed": float(var_arm_diff),
            "var_shuf_common_root": float(var_shuf_common),
            "var_shuf_avg_over_k": float(var_shuf_avg_k),
            "var_root_shared_across_seeds": float(var_root_shared),
            "var_root_idiosync_avg_over_seeds": float(var_root_idiosync_avg),
            "effective_sd_root_diff": float(sd_root_total),
            "var_seed_shift_avg_over_seeds": float(var_seed_shift_avg),
        },
        "power_target_unadjusted": unadj_power,
        "power_target_family_adjusted_logit_only": float(n_hit_logit_only / float(n_mc)),
        "power_target_family_adjusted_with_flip": power,
        "power_all_family_with_flip": float(n_hit_all / float(n_mc)),
        "mc_se": float(mc_se),
        "wilson_95_ci": _wilson_ci_95(n_hit, n_mc),
        "has_verified_simulation_backing": True,
        "claim_guard": (
            "Power estimate holds STRICTLY under this exact logged parameter vector "
            "(effect/variance/pairing/seed/family); never publish unverified 92.3%-98.6% claims."
        ),
    }
    assert_finite_json_obj(out, "simulate_confirm128_power")
    return out


def simulate_confirm128_binary_paired_power(
    *,
    p_arm1: float,
    p_arm2: float,
    p01_discordant: float,
    n_roots: int = CONFIRM128_ROOTS_PER_STRATUM,
    margin: float = 0.0,
    alpha: float = 0.0125,
    n_seeds: int = 1,
    rho_seed: float = 0.0,
    n_mc: int = 3000,
    seed: int = 22059,
) -> dict[str, Any]:
    """Paired binary power simulator (exact Tango score for arbitrary margin).

    Verifies `(p11, p10, p01, p00)` obeys exact Frechet-Hoeffding feasibility:
    `max(0, p_arm1 - p_arm2) <= p10 <= min(p_arm1, 1 - p_arm2)`, equivalently
    `max(0, p_arm2 - p_arm1) <= p01 <= min(p_arm2, 1 - p_arm1)`.
    """
    p1, p2, p01 = float(p_arm1), float(p_arm2), float(p01_discordant)
    if not (0.0 <= p1 <= 1.0 and 0.0 <= p2 <= 1.0):
        raise ValueError("p_arm1 and p_arm2 must be in [0, 1]")
    p01_lo = max(0.0, p2 - p1)
    p01_hi = min(p2, 1.0 - p1)
    if p01 < p01_lo - 1e-12 or p01 > p01_hi + 1e-12:
        raise ValueError(
            f"p01_discordant={p01} outside Frechet-Hoeffding feasible range [{p01_lo:.6f}, {p01_hi:.6f}] "
            f"for p_arm1={p1}, p_arm2={p2}."
        )
    p01 = min(p01_hi, max(p01_lo, p01))
    p11 = p2 - p01
    p10 = p1 - p11
    p00 = max(0.0, 1.0 - p11 - p10 - p01)
    probs = np.array([p11, p10, p01, p00], dtype=np.float64)
    probs /= float(np.sum(probs))

    rng = np.random.Generator(np.random.PCG64(int(seed)))
    hits = 0
    if n_seeds == 1:
        draws = rng.multinomial(n_roots, probs, size=n_mc)
        cache: dict[tuple[int, int], bool] = {}
        for i in range(n_mc):
            b = int(draws[i, 1])
            c = int(draws[i, 2])
            key = (b, c)
            ok = cache.get(key)
            if ok is None:
                pv = tango_score_p_value_counts(n_roots, b, c, margin, alternative="greater")
                ok = bool(pv < alpha)
                cache[key] = ok
            if ok:
                hits += 1
    else:
        # Multi-seed correlated paired binary draws sharing the same n_roots via latent normal copula margin shift.
        if not (0.0 <= rho_seed < 1.0):
            raise ValueError(f"rho_seed must be in [0, 1), got {rho_seed!r}")
        for _ in range(n_mc):
            # Generate n_seeds correlated draws per root by mixing a root anchor with independent draws.
            base = rng.choice(4, size=n_roots, p=probs)
            d_sum = np.zeros(n_roots, dtype=np.float64)
            for _s in range(n_seeds):
                keep = rng.random(n_roots) < rho_seed
                alt = rng.choice(4, size=n_roots, p=probs)
                st = np.where(keep, base, alt)
                d_sum += np.where(st == 1, 1.0, np.where(st == 2, -1.0, 0.0))
            d_mean = d_sum / float(n_seeds) - margin
            sd = float(np.std(d_mean, ddof=1))
            if sd <= 1e-15:
                ok = bool(float(np.mean(d_mean)) > 0.0)
            else:
                t_val = float(np.mean(d_mean)) / (sd / math.sqrt(n_roots))
                ok = bool(float(scipy_t.sf(t_val, df=n_roots - 1)) < alpha)
            if ok:
                hits += 1

    power = float(hits / float(n_mc))
    out = {
        "spec_id": STATS_V2_SPEC_ID,
        "amendment": "DOT58_AMEND_5",
        "simulator": "confirm128_paired_binary_power",
        "n_roots": int(n_roots),
        "effective_sample_size_roots": int(n_roots),
        "p_arm1": p1,
        "p_arm2": p2,
        "true_delta": float(p1 - p2),
        "margin": float(margin),
        "cell_probs": {"p11": float(probs[0]), "p10": float(probs[1]), "p01": float(probs[2]), "p00": float(probs[3])},
        "alpha_one_sided": float(alpha),
        "n_seeds": int(n_seeds),
        "rho_seed": float(rho_seed),
        "test_used": "tango_score_1s" if n_seeds == 1 else "root_averaged_paired_t_1s",
        "n_mc": int(n_mc),
        "seed": int(seed),
        "empirical_power": power,
        "mc_se": float(math.sqrt(power * (1.0 - power) / float(n_mc))),
        "wilson_95_ci": _wilson_ci_95(hits, n_mc),
    }
    assert_finite_json_obj(out, "simulate_confirm128_binary_paired_power")
    return out


# =============================================================================
# 3. Conditional Re-Signed PGF Null Builder & Split-Locked Shuffle Verifier
# =============================================================================

def build_resigned_conditional_pgf_null(
    per_root_null_probs: Sequence[float],
    *,
    null_model_name: Literal["uniform", "global_blind", "re_signed_im_blind"] = "re_signed_im_blind",
    observed_hits: int | None = None,
    calibration_split_role: CalibrationSplitRole = "independent_calibration",
) -> dict[str, Any]:
    """Exact discrete Poisson-Binomial PGF convolution over truly independent roots.

    Enforces Dot2API #58 Amendment #5: when null parameters were estimated or an arm
    was selected on the same split, the output is explicitly flagged as
    `calibrated = False` (`IN_SAMPLE_ESTIMATED_OR_SELECTED_REQUIRES_INDEPENDENT_CALIBRATION`).
    """
    probs = [float(p) for p in per_root_null_probs]
    if not probs:
        raise ValueError("per_root_null_probs must be non-empty")
    for i, p in enumerate(probs):
        if not math.isfinite(p) or p < 0.0 or p > 1.0:
            raise ValueError(f"Invalid null probability at root {i}: {p!r}")

    pmf = np.array([1.0], dtype=np.float64)
    for p in probs:
        nxt = np.zeros(pmf.size + 1, dtype=np.float64)
        nxt[:-1] += pmf * (1.0 - p)
        nxt[1:] += pmf * p
        pmf = nxt

    k_grid = np.arange(pmf.size, dtype=np.float64)
    exp_hits = float(np.sum(k_grid * pmf))
    var_hits = float(np.sum(((k_grid - exp_hits) ** 2) * pmf))

    p_upper = None
    if observed_hits is not None:
        oh = int(observed_hits)
        if oh < 0 or oh > len(probs):
            raise ValueError(f"observed_hits={oh} out of range [0, {len(probs)}]")
        p_upper = float(np.sum(pmf[oh:]))

    calibrated = calibration_split_role == "independent_calibration"
    warnings = []
    if not calibrated:
        warnings.append(
            "IN_SAMPLE_ESTIMATED_OR_SELECTED_REQUIRES_INDEPENDENT_CALIBRATION: "
            "PGF null p-values are uncalibrated when parameters are estimated or arms selected on this split."
        )

    out = {
        "spec_id": STATS_V2_SPEC_ID,
        "amendment": "DOT58_AMEND_5",
        "null_model_name": null_model_name,
        "n_independent_roots": len(probs),
        "expected_hits": exp_hits,
        "variance_hits": var_hits,
        "sd_hits": float(math.sqrt(max(0.0, var_hits))),
        "observed_hits": None if observed_hits is None else int(observed_hits),
        "exact_upper_tail_p": p_upper,
        "calibration_split_role": calibration_split_role,
        "calibrated": bool(calibrated),
        "warnings": warnings,
        "pmf": [float(v) for v in pmf.tolist()],
    }
    assert_finite_json_obj(out, "build_resigned_conditional_pgf_null")
    return out


def verify_split_locked_shuffle_plan(
    arm_plans: Mapping[str, Mapping[str, Any]],
    *,
    expected_n_roots: int = CONFIRM128_N_ROOTS,
    expected_k_shuffles: int = CONFIRM128_K_SHUFFLES,
) -> dict[str, Any]:
    """Verify all arms share identical root x layer x split-locked K-shuffle plan.

    Rejects arm-dependent shuffle tags (the `stage22c_runner.py:1029` defect) and
    rejects any plan claiming `n_eff = n_roots * k_shuffles` (e.g. `2048` instead of `128`).
    """
    if len(arm_plans) < 2:
        raise ValueError("Provide at least 2 arms to verify cross-arm shuffle alignment")
    ref_arm, ref = next(iter(arm_plans.items()))
    ref_roots = list(ref["root_ids"])
    ref_layers = list(ref["layer_ids"])
    ref_hashes = list(ref["shuffle_derangement_hashes"])
    ref_tag = str(ref["shuffle_rng_tag"])

    if len(ref_roots) != expected_n_roots or len(set(ref_roots)) != expected_n_roots:
        raise ValueError(f"Reference arm {ref_arm!r} must have {expected_n_roots} unique roots")
    if len(ref_hashes) != expected_k_shuffles:
        raise ValueError(f"Reference arm {ref_arm!r} must have {expected_k_shuffles} derangement hashes")

    for arm_name, plan in arm_plans.items():
        if int(plan.get("claimed_effective_n", expected_n_roots)) != expected_n_roots:
            raise ValueError(
                f"Arm {arm_name!r} claims effective_n={plan.get('claimed_effective_n')}; "
                f"K={expected_k_shuffles} shuffles MUST NEVER inflate n={expected_n_roots}!"
            )
        if list(plan["root_ids"]) != ref_roots:
            raise ValueError(f"root_ids mismatch between {arm_name!r} and {ref_arm!r}")
        if list(plan["layer_ids"]) != ref_layers:
            raise ValueError(f"layer_ids mismatch between {arm_name!r} and {ref_arm!r}")
        if list(plan["shuffle_derangement_hashes"]) != ref_hashes:
            raise ValueError(f"shuffle_derangement_hashes mismatch between {arm_name!r} and {ref_arm!r}")
        if str(plan["shuffle_rng_tag"]) != ref_tag:
            raise ValueError(
                f"Arm-dependent shuffle RNG tag detected: {arm_name!r} has {plan['shuffle_rng_tag']!r} "
                f"!= {ref_tag!r} (replicates stage22c_runner.py:1029 bug!)."
            )

    return {
        "aligned": True,
        "n_arms": len(arm_plans),
        "n_roots_unique": expected_n_roots,
        "effective_sample_size_roots": expected_n_roots,
        "k_shuffles": expected_k_shuffles,
        "k_shuffle_inflated": False,
        "shared_shuffle_rng_tag": ref_tag,
        "n_layers_locked": len(ref_layers),
    }


def _cli() -> None:
    parser = argparse.ArgumentParser(description="Stage 22 Stats v2 multi-seed & Confirm128 power self-check.")
    parser.add_argument("--self-check", action="store_true", help="Emit deterministic calibration + power JSON.")
    args = parser.parse_args()
    if not args.self_check:
        parser.print_help()
        return

    payload = {
        "spec_id": STATS_V2_SPEC_ID,
        "binomial_calibration": exact_binomial_gate_calibration(),
        "shared_root_betabinomial_q97_rho25": exact_shared_root_betabinomial_calibration(0.97, 0.25),
        "confirm128_power_example": simulate_confirm128_power(
            Confirm128PowerConfig(n_mc=1500, seed=22058)
        ),
    }
    assert_finite_json_obj(payload, "multiseed_cli_self_check")
    print(json.dumps(payload, indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    _cli()
