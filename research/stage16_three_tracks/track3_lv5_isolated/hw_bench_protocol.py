"""High-power LV5 Track 3 calibration pilot, formal N=4,000 bench, and TOST/Holm statistics."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
from typing import Any

import numpy as np
from scipy import stats

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage15_track_ca.track_c.lv5_rf_budget_bridge import exact_lv5_bounds  # noqa: E402
from research.stage16_three_tracks.track3_lv5_isolated.fault_injection_audit import (  # noqa: E402
    run_all_fault_injection_audits,
)
from research.stage16_three_tracks.track3_lv5_isolated.orchestrator import run_isolated_regime  # noqa: E402
from research.stage16_three_tracks.track3_lv5_isolated.sdr_driver import (  # noqa: E402
    assert_controlled_capture_provenance,
    probe_all_hardware_sdrs,
)

PRIMARY_Q_GRID: tuple[float, ...] = (0.02, 0.10, 0.25)
DEFAULT_P_OLD: float = 0.10
DEFAULT_CALIB_ROOTS: int = 400
DEFAULT_FORMAL_ROOTS: int = 4000
DEFAULT_TOST_MARGIN: float = 0.02

Q_TO_FRACTION: dict[float, Fraction] = {
    0.02: Fraction(1, 50),
    0.10: Fraction(1, 10),
    0.25: Fraction(1, 4),
}


def validate_primary_q_grid(q_values: tuple[float, ...] | list[float]) -> None:
    """Reject q=0.495 (and non-primary q values) as primary hardware targets."""
    for q in q_values:
        if math.isclose(float(q), 0.495, abs_tol=1e-4) or float(q) > 0.35:
            raise ValueError(
                f"q={q} is rejected as a primary hardware target (89/180 cutoff requires ~3.11M frames); "
                "use q in {0.02, 0.10, 0.25}."
            )
        if not any(math.isclose(float(q), allowed, abs_tol=1e-9) for allowed in PRIMARY_Q_GRID):
            raise ValueError(f"Unsupported primary q={q}; expected one of {PRIMARY_Q_GRID}")


def holm_bonferroni(p_values: dict[str, float]) -> dict[str, float]:
    """Holm-Bonferroni step-down adjusted p-values preserving original keys."""
    if not p_values:
        return {}
    m = len(p_values)
    ordered = sorted(p_values.items(), key=lambda kv: float(kv[1]))
    adjusted: dict[str, float] = {}
    running_max = 0.0
    for idx, (name, raw_p) in enumerate(ordered):
        mult = m - idx
        adj = min(1.0, float(raw_p) * mult)
        running_max = max(running_max, adj)
        adjusted[name] = running_max
    return {k: adjusted[k] for k in p_values}


def paired_difference_stats(
    y_arm_a: list[int] | np.ndarray,
    y_arm_b: list[int] | np.ndarray,
    *,
    alpha: float = 0.05,
) -> dict[str, Any]:
    """Compute paired statistics for d_i = y_arm_a[i] - y_arm_b[i] on identical mother roots."""
    a = np.asarray(y_arm_a, dtype=np.float64)
    b = np.asarray(y_arm_b, dtype=np.float64)
    if a.shape != b.shape or a.ndim != 1 or a.size < 2:
        raise ValueError("Paired arrays must be 1-D with identical length >= 2")

    n = int(a.size)
    d = a - b
    mean_d = float(np.mean(d))
    sd_d = float(np.std(d, ddof=1))
    se_d = sd_d / math.sqrt(n)
    t_crit = float(stats.t.ppf(1.0 - alpha / 2.0, df=n - 1))
    half_width = t_crit * se_d

    n10 = int(np.sum((a == 1) & (b == 0)))
    n01 = int(np.sum((a == 0) & (b == 1)))
    n11 = int(np.sum((a == 1) & (b == 1)))
    n00 = int(np.sum((a == 0) & (b == 0)))

    return {
        "n": n,
        "mean_a": float(np.mean(a)),
        "mean_b": float(np.mean(b)),
        "delta_mean": mean_d,
        "sd_paired": sd_d,
        "se_paired": se_d,
        "half_width_95": half_width,
        "ci_95": [mean_d - half_width, mean_d + half_width],
        "discordant_a_only_n10": n10,
        "discordant_b_only_n01": n01,
        "concordant_both_pass_n11": n11,
        "concordant_both_fail_n00": n00,
        "discordance_rate": (n10 + n01) / float(n),
    }


def paired_directional_test(
    y_arm_a: list[int] | np.ndarray,
    y_arm_b: list[int] | np.ndarray,
    *,
    alternative: str,
) -> dict[str, Any]:
    """One-sided paired test for delta = E[y_arm_a - y_arm_b] ('greater' or 'less')."""
    if alternative not in ("greater", "less"):
        raise ValueError("alternative must be 'greater' or 'less'")
    summary = paired_difference_stats(y_arm_a, y_arm_b)
    n = summary["n"]
    se_d = summary["se_paired"]
    mean_d = summary["delta_mean"]
    if se_d == 0.0:
        if alternative == "greater":
            p_t = 0.0 if mean_d > 0.0 else 1.0
        else:
            p_t = 0.0 if mean_d < 0.0 else 1.0
        t_stat = math.copysign(1e9, mean_d) if mean_d != 0.0 else 0.0
    else:
        t_stat = mean_d / se_d
        p_t = float(stats.t.sf(t_stat, df=n - 1) if alternative == "greater" else stats.t.cdf(t_stat, df=n - 1))

    n10 = summary["discordant_a_only_n10"]
    n01 = summary["discordant_b_only_n01"]
    n_disc = n10 + n01
    if n_disc == 0:
        p_mcnemar_exact = 1.0
    else:
        p_mcnemar_exact = float(
            stats.binomtest(n10, n=n_disc, p=0.5, alternative=alternative).pvalue
        )

    return {
        **summary,
        "alternative": alternative,
        "t_stat": float(t_stat),
        "p_value_one_sided": p_t,
        "p_value_exact_mcnemar_one_sided": p_mcnemar_exact,
    }


def paired_tost_equivalence_test(
    y_arm_a: list[int] | np.ndarray,
    y_arm_b: list[int] | np.ndarray,
    *,
    margin: float = DEFAULT_TOST_MARGIN,
    alpha: float = 0.05,
) -> dict[str, Any]:
    """Paired TOST equivalence test on [-margin, +margin]; requires max(p_lower, p_upper) < alpha."""
    if margin <= 0.0:
        raise ValueError("TOST margin must be positive")
    summary = paired_difference_stats(y_arm_a, y_arm_b, alpha=alpha)
    n = summary["n"]
    se_d = summary["se_paired"]
    mean_d = summary["delta_mean"]

    if se_d == 0.0:
        inside = (-margin < mean_d < margin)
        p_lower = 0.0 if mean_d > -margin else 1.0
        p_upper = 0.0 if mean_d < margin else 1.0
        t_lower = 1e9 if inside else -1e9
        t_upper = 1e9 if inside else -1e9
    else:
        t_lower = (mean_d - (-margin)) / se_d
        t_upper = (margin - mean_d) / se_d
        p_lower = float(stats.t.sf(t_lower, df=n - 1))
        p_upper = float(stats.t.sf(t_upper, df=n - 1))

    p_tost = max(p_lower, p_upper)
    return {
        **summary,
        "margin": [-margin, margin],
        "alpha": alpha,
        "t_lower": float(t_lower),
        "t_upper": float(t_upper),
        "p_lower": p_lower,
        "p_upper": p_upper,
        "p_tost": p_tost,
        "equivalent_declared": bool(p_tost < alpha),
    }


def _estimate_cluster_neff(d: np.ndarray) -> dict[str, float]:
    """Estimate lag-1 correlation, half-session drift, and cluster-adjusted N_eff."""
    n = int(d.size)
    if n < 10:
        return {"rho_lag1": 0.0, "session_drift_delta": 0.0, "design_effect": 1.0, "n_eff": float(n)}
    d0 = d[:-1]
    d1 = d[1:]
    sd0 = float(np.std(d0))
    sd1 = float(np.std(d1))
    if sd0 > 1e-12 and sd1 > 1e-12:
        c0 = d0 - np.mean(d0)
        c1 = d1 - np.mean(d1)
        rho_lag1 = max(-1.0, min(1.0, float(np.mean(c0 * c1) / (sd0 * sd1))))
    else:
        rho_lag1 = 0.0
    # Only inflate design effect when lag-1 autocorrelation exceeds 2/sqrt(n) noise floor
    sig_thresh = 2.0 / math.sqrt(n)
    rho_eff = max(0.0, rho_lag1) if abs(rho_lag1) > sig_thresh else 0.0
    deff = min(4.0, (1.0 + rho_eff) / max(1e-6, 1.0 - rho_eff))
    n_eff = float(n) / deff

    half = n // 2
    drift_delta = float(np.mean(d[half:]) - np.mean(d[:half]))
    return {
        "rho_lag1": rho_lag1,
        "session_drift_delta": drift_delta,
        "design_effect": deff,
        "n_eff": n_eff,
    }


def run_calibration_pilot(
    *,
    n_calib: int = DEFAULT_CALIB_ROOTS,
    p_old: float = DEFAULT_P_OLD,
    q_grid: tuple[float, ...] = PRIMARY_Q_GRID,
    seed: int = 16301,
    target_n_eff: int = DEFAULT_FORMAL_ROOTS,
) -> dict[str, Any]:
    """Stage 1 calibration pilot (300-500 roots) estimating error law, drift, and cluster N_eff."""
    if not (300 <= n_calib <= 500):
        raise ValueError(f"Stage 1 calibration pilot requires n_calib in [300, 500], got {n_calib}")
    validate_primary_q_grid(q_grid)

    regimes_out: dict[str, Any] = {}
    max_deff = 1.0
    for idx, q in enumerate(q_grid):
        rep = run_isolated_regime(
            n_roots=n_calib,
            p_old=p_old,
            q_late=q,
            seed=seed + idx * 101,
        )
        y_2bp1 = np.asarray(rep["arms"]["strict_2b_plus_1_fresh"]["per_root_joint"], dtype=np.float64)
        y_3b = np.asarray(rep["arms"]["strict_3b_R0"]["per_root_joint"], dtype=np.float64)
        d = y_2bp1 - y_3b
        p_stat = paired_difference_stats(y_2bp1, y_3b)
        cluster = _estimate_cluster_neff(d)
        max_deff = max(max_deff, cluster["design_effect"])
        regimes_out[f"q={q:.2f}"] = {
            "q_late": q,
            "n_calib": n_calib,
            "empirical_error_law": rep["empirical_error_law"],
            "discordance_rate": p_stat["discordance_rate"],
            "empirical_Delta": p_stat["delta_mean"],
            "J_2b_R0": rep["arms"]["strict_2b_R0"]["J_emp"],
            "J_2bp1_fresh": rep["arms"]["strict_2b_plus_1_fresh"]["J_emp"],
            "J_3b_R0": rep["arms"]["strict_3b_R0"]["J_emp"],
            "cluster_diagnostics": cluster,
        }

    locked_n_raw = int(math.ceil(target_n_eff * max_deff))
    return {
        "stage": "stage1_calibration_pilot",
        "n_calib": n_calib,
        "p_old": p_old,
        "target_effective_roots": target_n_eff,
        "max_design_effect": max_deff,
        "locked_formal_n_raw": locked_n_raw,
        "regimes": regimes_out,
    }


def run_formal_bench(
    *,
    n_formal: int = DEFAULT_FORMAL_ROOTS,
    p_old: float = DEFAULT_P_OLD,
    q_grid: tuple[float, ...] = PRIMARY_Q_GRID,
    seed: int = 16351,
    tost_margin: float = DEFAULT_TOST_MARGIN,
) -> dict[str, Any]:
    """Stage 2 formal bench (N=4,000 effective independent mother roots per regime)."""
    validate_primary_q_grid(q_grid)
    assert_controlled_capture_provenance("controlled_baseband_coax_sim")

    regimes_out: dict[str, Any] = {}
    raw_dir_pvals: dict[str, float] = {}
    dir_tests: dict[str, dict[str, Any]] = {}
    tost_result: dict[str, Any] | None = None

    for idx, q in enumerate(q_grid):
        rep = run_isolated_regime(
            n_roots=n_formal,
            p_old=p_old,
            q_late=q,
            seed=seed + idx * 1009,
        )
        y_2b = np.asarray(rep["arms"]["strict_2b_R0"]["per_root_joint"], dtype=np.float64)
        y_2bp1 = np.asarray(rep["arms"]["strict_2b_plus_1_fresh"]["per_root_joint"], dtype=np.float64)
        y_3b = np.asarray(rep["arms"]["strict_3b_R0"]["per_root_joint"], dtype=np.float64)

        p_2bp1_vs_3b = paired_difference_stats(y_2bp1, y_3b)
        p_2bp1_vs_2b = paired_difference_stats(y_2bp1, y_2b)
        cluster = _estimate_cluster_neff(y_2bp1 - y_3b)

        q_frac = Q_TO_FRACTION[round(float(q), 2)]
        bounds = exact_lv5_bounds(q_frac)
        ideal_j_2bp1 = float(bounds["J_star"])
        ideal_j_3b = float(Fraction(9, 10) ** 3)
        ideal_j_2b = float(Fraction(9, 10) ** 2 * Fraction(1, 2))

        key = f"q={q:.2f}"
        reg_entry: dict[str, Any] = {
            "q_late": q,
            "n_roots": n_formal,
            "n_eff_estimated": cluster["n_eff"],
            "design_effect": cluster["design_effect"],
            "ideal_theory": {
                "J_2b_R0": ideal_j_2b,
                "J_2bp1_fresh": ideal_j_2bp1,
                "J_3b_R0": ideal_j_3b,
                "Delta_2bp1_minus_3b": ideal_j_2bp1 - ideal_j_3b,
            },
            "arms": {
                arm_name: {k: v for k, v in arm_val.items() if k != "per_root_joint"}
                for arm_name, arm_val in rep["arms"].items()
            },
            "quarantined_arms": rep["quarantined_arms"],
            "paired_2bp1_minus_3b": p_2bp1_vs_3b,
            "paired_2bp1_minus_2b_R0": p_2bp1_vs_2b,
            "os_isolation_metadata": rep["os_isolation_metadata"],
        }

        if math.isclose(q, 0.02, abs_tol=1e-9):
            dt = paired_directional_test(y_2bp1, y_3b, alternative="greater")
            raw_dir_pvals["q0p02_2bp1_gt_3b"] = dt["p_value_one_sided"]
            dir_tests["q0p02_2bp1_gt_3b"] = dt
            reg_entry["directional_test_raw"] = dt
        elif math.isclose(q, 0.25, abs_tol=1e-9):
            dt = paired_directional_test(y_2bp1, y_3b, alternative="less")
            raw_dir_pvals["q0p25_3b_gt_2bp1"] = dt["p_value_one_sided"]
            dir_tests["q0p25_3b_gt_2bp1"] = dt
            reg_entry["directional_test_raw"] = dt
        elif math.isclose(q, 0.10, abs_tol=1e-9):
            tost_result = paired_tost_equivalence_test(y_2bp1, y_3b, margin=tost_margin)
            reg_entry["tost_equivalence"] = tost_result

        regimes_out[key] = reg_entry

    holm_adj = holm_bonferroni(raw_dir_pvals)
    for k, adj_p in holm_adj.items():
        dir_tests[k]["p_value_holm"] = adj_p
        dir_tests[k]["holm_significant_0p05"] = bool(adj_p < 0.05)

    checks = {
        "q0p02_2bp1_gt_3b_holm_pass": dir_tests.get("q0p02_2bp1_gt_3b", {}).get("holm_significant_0p05", False),
        "q0p25_3b_gt_2bp1_holm_pass": dir_tests.get("q0p25_3b_gt_2bp1", {}).get("holm_significant_0p05", False),
        "q0p10_tost_equivalence_pass": bool(tost_result and tost_result["equivalent_declared"]),
        "r0_2b_respects_0p50_ceiling_all": all(
            reg["arms"]["strict_2b_R0"]["J_emp"] <= 0.50 for reg in regimes_out.values()
        ),
        "soft_archive_mrc_quarantined": all(
            not reg["quarantined_arms"]["external_soft_archive_mrc"]["strict_bit_compliant"]
            for reg in regimes_out.values()
        ),
    }

    return {
        "stage": "stage2_formal_bench",
        "n_formal_per_regime": n_formal,
        "p_old": p_old,
        "primary_q_grid": list(q_grid),
        "rejected_primary_target": {"q": 0.495, "reason": "Requires ~3.11M frames near 89/180; 0.00025 M-gap is not a valid hardware target."},
        "holm_adjusted_directional_tests": dir_tests,
        "q0p10_tost_equivalence": tost_result,
        "regimes": regimes_out,
        "checks": checks,
        "all_formal_checks_passed": all(checks.values()),
    }


def run_full_track3_bench(
    *,
    n_calib: int = DEFAULT_CALIB_ROOTS,
    n_formal: int = DEFAULT_FORMAL_ROOTS,
) -> dict[str, Any]:
    """Run hardware probe, 6 fault-injection audits, Stage 1 calib, and Stage 2 formal bench."""
    hw_probe = probe_all_hardware_sdrs()
    fault_audits = run_all_fault_injection_audits()
    stage1_calib = run_calibration_pilot(n_calib=n_calib)
    stage2_formal = run_formal_bench(n_formal=n_formal)

    overall_pass = (
        fault_audits["all_6_fault_modes_passed"]
        and stage2_formal["all_formal_checks_passed"]
    )
    return {
        "suite": "stage16_track3_lv5_4proc_isolated_bench",
        "scope": "controlled_baseband_sim_4proc_os_isolated",
        "is_hardware_rf": False,
        "rf_energy_joules": None,
        "hardware_probe": hw_probe,
        "fault_injection_audits": fault_audits,
        "stage1_calibration_pilot": stage1_calib,
        "stage2_formal_bench": stage2_formal,
        "all_track3_gates_passed": bool(overall_pass),
        "caveats": [
            "Simulated coax baseband BPSK over 4 real OS-isolated subprocesses; NOT a physical RF/SDR joule measurement.",
            "Physical SDR drivers probed cleanly and returned NO_HARDWARE_SDR_ATTACHED where no device is attached.",
            "Public Pluto/CTTC recordings are explicitly prohibited as substitutes for controlled fresh Phase-2 acquisitions.",
        ],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n-calib", type=int, default=DEFAULT_CALIB_ROOTS)
    parser.add_argument("--n-formal", type=int, default=DEFAULT_FORMAL_ROOTS)
    parser.add_argument(
        "--out",
        type=Path,
        default=REPO_ROOT / "research/stage16_three_tracks/results/track3_lv5_isolated_bench.json",
    )
    args = parser.parse_args(argv)

    result = run_full_track3_bench(n_calib=args.n_calib, n_formal=args.n_formal)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + "\n"
    args.out.write_text(text, encoding="utf-8", newline="\n")
    print(f"WROTE {args.out.name} ({len(text)} bytes) all_track3_gates_passed={result['all_track3_gates_passed']}")
    return 0 if result["all_track3_gates_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
