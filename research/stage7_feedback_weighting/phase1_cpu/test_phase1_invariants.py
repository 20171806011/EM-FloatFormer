"""Self-tests verifying algebraic & statistical invariants of Stage 7 Phase I CPU suite."""
from __future__ import annotations

import math
import sys
from pathlib import Path

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from stats_contract import (  # noqa: E402
    clopper_pearson_ci,
    compute_F_certified,
    empirical_bernstein_ci,
    paired_binary_diff_ci,
    tost_verdict,
    water_fill_value,
)
from run_e1_e2 import _exact_multinomial_partition_expectation, run_e1b  # noqa: E402
from run_e3_stage3 import full_symbol_posteriors  # noqa: E402


def test_water_fill_isotropic_and_rank() -> None:
    # m=8, K=2, lambda=8 -> q=2, blind = (2/8) * (4/5) = 0.20 (NOT 0.50!)
    eigs = np.full(8, 1.0 / 8.0)
    val, s = water_fill_value(eigs, q=2, lam=8.0)
    assert abs(val - 0.20) < 1e-12, val
    assert abs(np.sum(s) - 8.0) < 1e-12
    assert np.sum(s > 1e-12) == 2

    # m=8, K=8, lambda=1 -> q=8, blind = (1/8) / (1 + 1/8) = 1/9
    val8, s8 = water_fill_value(eigs, q=8, lam=1.0)
    assert abs(val8 - 1.0 / 9.0) < 1e-12, val8
    assert abs(np.sum(s8) - 1.0) < 1e-12


def test_e1b_exact_enumeration() -> None:
    res = run_e1b()
    assert res["verdict"] == "PASS"
    assert abs(res["lambda_star"] - 1.0) < 1e-12
    assert res["max_bessel_sum"] <= 1.0 + 1e-12
    assert res["max_16pt_H_error"] <= 1e-12
    assert res["num_kernels_enumerated"] == 6561


def test_multinomial_partition_n1_and_bounds() -> None:
    # At Nq=1, H_hat has eigenvalues (1, 0, ..., 0), so exact E[D] = lam / (1 + lam)
    for k in (2, 8):
        lam = float(k)
        q = min(k, 8)
        v1 = _exact_multinomial_partition_expectation(8, 1, q, lam)
        assert abs(v1 - lam / (1.0 + lam)) < 1e-12, (k, v1)
        # Monotonicity across Nq = 1, 2, 4, 8
        prev = v1
        for nq in (2, 4, 8):
            vn = _exact_multinomial_partition_expectation(8, nq, q, lam)
            assert vn <= prev + 1e-12
            prev = vn


def test_c4_full_symbol_exact_cyclic_invariance() -> None:
    rng = np.random.default_rng(12345)
    a1 = rng.dirichlet([1.0, 2.0, 0.5, 1.5], size=256)
    eta = 0.67
    p0_plus = full_symbol_posteriors(a1, eta, np.zeros(256, dtype=np.int64), np.ones(256))
    p1_plus = full_symbol_posteriors(a1, eta, np.ones(256, dtype=np.int64), np.ones(256))
    # Every row of p1_plus MUST be an exact cyclic shift of p0_plus!
    p0_sorted = np.sort(p0_plus, axis=1)
    p1_sorted = np.sort(p1_plus, axis=1)
    assert np.max(np.abs(p0_sorted - p1_sorted)) < 1e-14
    # MAP probability equals (1 + eta*(|h1| + |h2|)) / 4
    h1 = a1[:, 0] - a1[:, 2]
    h2 = a1[:, 1] - a1[:, 3]
    expected_map = (1.0 + eta * (np.abs(h1) + np.abs(h2))) / 4.0
    assert np.max(np.abs(np.max(p0_plus, axis=1) - expected_map)) < 1e-14
    assert np.max(np.abs(np.max(p1_plus, axis=1) - expected_map)) < 1e-14


def test_certified_F_bounds() -> None:
    # At s=0.5 (tau=2), F(0.5) must strictly exceed eta^2 = (2*Phi(sqrt(0.5)) - 1)^2
    from scipy.special import ndtr
    eta = 2.0 * float(ndtr(math.sqrt(0.5))) - 1.0
    val, lo, hi = compute_F_certified(0.5)
    assert lo <= val <= hi
    assert hi - lo < 1e-10
    assert lo > eta * eta


def test_statistical_helpers() -> None:
    lo, hi = clopper_pearson_ci(50, 100, 0.05)
    assert 0.39 < lo < 0.50 < hi < 0.61
    est, plo, phi = paired_binary_diff_ci(np.array([1, 1, 0, 0] * 50), np.array([0, 0, 0, 0] * 50), 0.05)
    assert abs(est - 0.5) < 1e-12 and plo > 0.35 and phi < 0.65
    assert tost_verdict(-0.01, 0.01, 0.015) == "PASS"
    assert tost_verdict(0.02, 0.05, 0.015) == "FAIL"
    assert tost_verdict(-0.01, 0.02, 0.015) == "INCONCLUSIVE"
    m, blo, bhi, hw = empirical_bernstein_ci(np.zeros(1000), 1.0, 0.03, 10)
    assert m == 0.0 and blo < 0.0 < bhi and hw < 0.05


if __name__ == "__main__":
    test_water_fill_isotropic_and_rank()
    test_e1b_exact_enumeration()
    test_multinomial_partition_n1_and_bounds()
    test_c4_full_symbol_exact_cyclic_invariance()
    test_certified_F_bounds()
    test_statistical_helpers()
    print("ALL_STAGE7_PHASE1_INVARIANTS_PASSED")
