"""Stage 22 Dot2API #58 Statistical Inference & Power Calibration Suite (v2).

Implements Dot2API #58 Amendments #2, #4, and #5 strictly under
`research/stage22_stats_v2/` without mutating any frozen Stage 22 artifact:

- `paired_nonzero_inference`: root-level paired difference confidence intervals
  and test inversion for non-zero margins (`delta_min = +0.20`,
  `delta_NI = -0.05` public / `-0.08` pre-justified blind), explicitly
  rejecting zero-difference McNemar for non-zero margins; exact unconditional
  Chan-Tango trinomial supremum inversion, Tango (1998) asymptotic score
  inversion, studentized cluster bootstrap-t, shifted paired sign-flip
  permutation, exact Clopper-Pearson bounds, and strictly separated IUT, Holm,
  and Bonferroni decision rules with endpoint-role isolation.
- `multiseed_and_power_sim`: exact Binomial and shared-root Beta-Binomial
  calibration for multi-seed root-count gates (explicitly flagging shared-root
  non-independence and never claiming 48 independent confirmation roots), plus
  a reproducible Monte Carlo variance/pairing/seed/family-adjusted power
  simulator for `stage22_r2_atomic_confirm128` (`K=16` shuffles never inflate
  `n=128` to `2048`), binary paired power checks, and conditional PGF null
  construction with independent-calibration enforcement.
"""
from __future__ import annotations

STATS_V2_SPEC_ID = "EMFF-S22-STATS-V2-DOT58"
STATS_V2_AMENDMENTS = ("DOT58_AMEND_2", "DOT58_AMEND_4", "DOT58_AMEND_5")

# Locked margins from Dot2API #58 Amendment #4.
DEFAULT_DELTA_MIN_DEGRADED: float = 0.20
DEFAULT_DELTA_NI_PUBLIC: float = -0.05
DEFAULT_DELTA_NI_BLIND: float = -0.08

# Locked alpha conventions (one-sided unless stated otherwise).
DEFAULT_ALPHA_ONE_SIDED: float = 0.05
DEFAULT_FWER_ONE_SIDED: float = 0.05
DEFAULT_BONFERRONI_PER_TEST_K2: float = 0.025
DEFAULT_HOLM_K2_STEP_THRESHOLDS: tuple[float, float] = (0.025, 0.05)

# Multi-seed screening parameters from Dot2API #58 Amendment #2.
MULTISEED_N_SEEDS: int = 3
MULTISEED_ROOTS_PER_SEED: int = 16
OLD_GATE_MIN_PER_SEED: int = 15
NEW_GATE_MIN_SUM: int = 44
NEW_GATE_MIN_PER_SEED: int = 13
AS2_N_ROOTS: int = 64
AS2_MIN_PASS: int = 60

# Confirm128 parameters from Dot2API #58 Amendment #5.
CONFIRM128_N_ROOTS: int = 128
CONFIRM128_N_STRATA: int = 4
CONFIRM128_ROOTS_PER_STRATUM: int = 32
CONFIRM128_K_SHUFFLES: int = 16
CONFIRM128_MIN_LOGIT_DELTA: float = 1.0

__all__ = [
    "AS2_MIN_PASS",
    "AS2_N_ROOTS",
    "CERTIFIED_BOUND_METHOD",
    "CONFIRM128_K_SHUFFLES",
    "CONFIRM128_MIN_LOGIT_DELTA",
    "CONFIRM128_N_ROOTS",
    "CONFIRM128_N_STRATA",
    "CONFIRM128_ROOTS_PER_STRATUM",
    "DEFAULT_ALPHA_ONE_SIDED",
    "DEFAULT_BNB_TOL",
    "DEFAULT_BONFERRONI_PER_TEST_K2",
    "DEFAULT_DELTA_MIN_DEGRADED",
    "DEFAULT_DELTA_NI_BLIND",
    "DEFAULT_DELTA_NI_PUBLIC",
    "DEFAULT_FWER_ONE_SIDED",
    "DEFAULT_HOLM_K2_STEP_THRESHOLDS",
    "MULTISEED_N_SEEDS",
    "MULTISEED_ROOTS_PER_SEED",
    "NEW_GATE_MIN_PER_SEED",
    "NEW_GATE_MIN_SUM",
    "OLD_GATE_MIN_PER_SEED",
    "STATS_V2_AMENDMENTS",
    "STATS_V2_SPEC_ID",
    "clopper_pearson_bounds",
    "evaluate_hol_mechanism_family",
    "evaluate_hol_paired_root_family",
    "evaluate_independent_control_events",
    "exact_mcnemar_zero_diff",
    "exact_unconditional_p_value_certified",
    "exact_unconditional_p_value_counts",
    "exact_unconditional_paired_diff_test",
]

_LAZY_PAIRED_EXPORTS = frozenset(
    {
        "CERTIFIED_BOUND_METHOD",
        "DEFAULT_BNB_TOL",
        "clopper_pearson_bounds",
        "evaluate_hol_mechanism_family",
        "evaluate_hol_paired_root_family",
        "evaluate_independent_control_events",
        "exact_mcnemar_zero_diff",
        "exact_unconditional_p_value_certified",
        "exact_unconditional_p_value_counts",
        "exact_unconditional_paired_diff_test",
    }
)


def __getattr__(name: str):
    # Lazy re-export avoids runpy RuntimeWarning when executing submodules via `-m`.
    if name in _LAZY_PAIRED_EXPORTS:
        from . import paired_nonzero_inference as _pni

        return getattr(_pni, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
