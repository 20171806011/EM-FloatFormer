"""CPU cross-checks for continuous-reference shared evidence routing.

Run: python verify.py --output verification.json
Requires numpy, scipy and mpmath. Complex noise has variance one.
"""

import argparse
import itertools
import json
import math
import os
import platform
from pathlib import Path

for thread_variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[thread_variable] = "1"

import mpmath as mp
import numpy as np
import scipy
from numpy.polynomial.legendre import leggauss
from scipy import integrate, optimize, special


SEED = 20261130


def rho(x):
    return special.i1e(x) / special.i0e(x)


def signs(m):
    return np.array(list(itertools.product((-1, 1), repeat=m)))


def sample(rng, n, gamma0, gamma, times, bandwidth, binary):
    times = np.asarray(times)
    phases = rng.uniform(-np.pi, np.pi, n)
    offsets = rng.uniform(-bandwidth, bandwidth, n)
    if binary:
        labels = rng.choice((-1, 1), size=(n, len(times)))
    else:
        labels = np.exp(1j * rng.uniform(-np.pi, np.pi, (n, len(times))))
    data = np.sqrt(gamma) * labels * np.exp(1j * (phases[:, None] + offsets[:, None] * times))
    pilot = np.sqrt(gamma0) * np.exp(1j * phases)
    clean = np.column_stack((pilot, data))
    noise = (rng.normal(size=clean.shape) + 1j * rng.normal(size=clean.shape)) / np.sqrt(2)
    return clean + noise, labels


def a_posterior(z, gamma0, gamma, times, bandwidth):
    z = np.atleast_2d(z)
    pilot = rho(2 * np.sqrt(gamma0) * np.abs(z[:, :1])) * np.exp(-1j * np.angle(z[:, :1]))
    data = rho(2 * np.sqrt(gamma) * np.abs(z[:, 1:])) * np.exp(1j * np.angle(z[:, 1:]))
    return pilot * data * np.sinc(bandwidth * np.asarray(times) / np.pi)


def b_posterior(z, gamma0, gamma, times, bandwidth, order=48):
    """Uniform-frequency quadrature after analytic integration over phase."""
    z = np.atleast_2d(z)
    times = np.asarray(times)
    configs = signs(len(times))
    if bandwidth == 0:
        nodes, weights = np.array([0.0]), np.array([1.0])
    else:
        nodes, weights = leggauss(order)
        nodes, weights = bandwidth * nodes, weights / 2
    frequencies = np.exp(-1j * nodes[:, None] * times)
    answer = []
    for start in range(0, len(z), 384):
        block = z[start:start + 384]
        design = np.sqrt(gamma) * block[:, None, 1:] * frequencies
        resultant = np.sqrt(gamma0) * block[:, None, :1] + design @ configs.T
        radius = 2 * np.abs(resultant)
        max_radius = radius.max(axis=(1, 2), keepdims=True)
        density = special.i0e(radius) * np.exp(radius - max_radius)
        masses = (density * weights[None, :, None]).sum(axis=1)
        answer.append((masses @ configs) / masses.sum(axis=1, keepdims=True))
    return np.concatenate(answer)


def direct_a(z, gamma0, gamma, time, bandwidth):
    """Integrate the original theta, phi, omega likelihood for one coordinate."""
    angles = np.linspace(-np.pi, np.pi, 80, endpoint=False)
    nodes, weights = leggauss(50)
    theta, phi = angles[:, None, None], angles[None, :, None]
    omega = (bandwidth * nodes)[None, None, :]
    pilot = np.sqrt(gamma0) * np.conj(z[0]) * np.exp(1j * theta)
    data = np.sqrt(gamma) * np.conj(z[1]) * np.exp(1j * (theta + phi + time * omega))
    density = np.exp(2 * (pilot + data).real) * weights
    return np.sum(np.exp(1j * phi) * density) / np.sum(density)


def high_precision_b():
    """One oracle uses the phase likelihood directly at 65 decimal digits."""
    mp.mp.dps = 65
    g0, g = mp.mpf("0.7"), mp.mpf("1.3")
    z = [mp.mpc("1.3", "-0.2"), mp.mpc("-0.43", "0.97"), mp.mpc("0.31", "1.04")]
    configs = list(itertools.product((-1, 1), repeat=2))
    analytic, direct = [], []
    roots = [mp.exp(-2j * mp.pi * k / 128) for k in range(128)]
    for s in configs:
        c = mp.sqrt(g0) * z[0] + mp.sqrt(g) * sum(a * b for a, b in zip(s, z[1:]))
        analytic.append(mp.besseli(0, 2 * abs(c)))
        direct.append(mp.fsum(mp.exp(2 * (c * root).real) for root in roots) / len(roots))
    def moments(values):
        return [mp.fsum(v * s[j] for v, s in zip(values, configs)) / mp.fsum(values) for j in range(2)]
    first, second = moments(analytic), moments(direct)
    error = max(abs(x - y) for x, y in zip(first, second))
    fast = b_posterior([complex(v) for v in z], float(g0), float(g), [1, 2], 0)[0]
    float_error = np.max(np.abs(np.array([float(v) for v in first]) - fast))
    assert error < mp.mpf("1e-55") and float_error < 2e-13
    return {"bessel_moments": [mp.nstr(v, 48) for v in first],
            "mp_absolute_error": mp.nstr(error, 6), "float_absolute_error": float(float_error)}


def cf_checks():
    z = np.array([0.94 - 0.31j, 1.27 + 0.68j, -0.32 + 1.37j])
    rows = []
    for g0, g, bandwidth in [(0.3, 1.8, 0.0), (1.0, 0.65, np.pi), (2.0, 1.0, 1.35 * np.pi)]:
        times = np.array([1.0, 2.0])
        analytic = a_posterior(z, g0, g, times, bandwidth)[0]
        direct = np.array([direct_a(z[[0, j + 1]], g0, g, t, bandwidth) for j, t in enumerate(times)])
        binary = b_posterior(z, g0, g, times, bandwidth, 64)[0]
        binary_fine = b_posterior(z, g0, g, times, bandwidth, 128)[0]
        error = float(np.max(np.abs(analytic - direct)))
        frequency_error = float(np.max(np.abs(binary - binary_fine)))
        assert error < 2e-13 and frequency_error < 5e-13
        if bandwidth == np.pi:
            assert abs(binary[0]) < 1e-13 and abs(binary[1]) > 0.01
        rows.append({"gamma0": g0, "gamma": g, "bandwidth": bandwidth,
                     "absolute_A_moments": np.abs(analytic).tolist(), "B_moments": binary.tolist(),
                     "A_direct_3d_error": error, "B_quadrature_refinement_error": frequency_error})
    return rows


def anchor_checks():
    """Continuous payloads: posterior reference coherence at query time."""
    query = 1.0
    rows = []
    for times in [[0.0], [0.0, 2.0], [0.0, 0.5], [0.0, 2.0, np.sqrt(2)]]:
        energy = np.full(len(times), 3.0 / len(times))
        z = np.array([0.94-0.31j, 1.27+0.68j, -0.32+1.37j])[:len(times)]
        nodes, weights = leggauss(128)
        omega = np.pi * nodes
        c = np.exp(-1j*omega[:, None]*times) @ (np.sqrt(energy)*z)
        radius = 2*np.abs(c)
        posterior = weights*special.i0e(radius)*np.exp(radius - np.max(radius))
        result = np.sum(posterior*rho(radius)*np.exp(-1j*(np.angle(c) + query*omega))) / posterior.sum()
        theta = np.linspace(-np.pi, np.pi, 96, endpoint=False)
        density = np.exp(2*(c[:, None]*np.exp(-1j*theta[None, :])).real)*weights[:, None]
        full = (density*np.exp(-1j*(theta[None, :] + query*omega[:, None]))).sum() / density.sum()
        error = float(abs(result - full))
        assert error < 2e-13
        if times in ([0.0], [0.0, 2.0]):
            assert abs(result) < 1e-13
        else:
            assert abs(result) > 0.01
        rows.append({"times": times, "energy": energy.tolist(), "query_time": query, "bandwidth": np.pi,
                     "reference_coherence_abs": float(abs(result)), "direct_2d_error": error})
    return rows


def scores(moments, actions):
    return (moments @ np.conj(actions).T).real / moments.shape[1]


def best_code(score, budget):
    best, indices = -np.inf, None
    for subset in itertools.combinations(range(score.shape[1]), budget):
        value = score[:, subset].max(axis=1).mean()
        if value > best:
            best, indices = value, subset
    return float(best), indices


def partitions(n, k):
    """Each partition into at most k nonempty encoder cells exactly once."""
    def visit(labels, used):
        if len(labels) == n:
            yield labels
            return
        for index in range(min(k, used + 1)):
            yield from visit(labels + (index,), max(used, index + 1))
    yield from visit((0,), 1)


def grid_checks(rng):
    rows = []
    for binary, g0, g, bandwidth in [(False, 0.45, 1.3, 0), (False, 2.1, 0.7, 1.3),
                                      (True, 0.8, 1.75, 0), (True, 1.1, 0.4, 2.2)]:
        n, times = 7, [1, 2]
        z, _ = sample(rng, n, g0, g, times, bandwidth, binary)
        source = (b_posterior if binary else a_posterior)(z, g0, g, times, bandwidth)
        if binary:
            actions = signs(len(times))
        else:
            actions = np.array(list(itertools.product([1, 1j, -1, -1j], repeat=len(times))))
        score = scores(source, actions)
        for bits in (1, 2):
            budget = 2**bits
            code_value, _ = best_code(score, budget)
            grid_partition, continuous_partition, count = -np.inf, -np.inf, 0
            for partition in partitions(n, budget):
                count += 1
                grid_value, exact = 0.0, 0.0
                for label in set(partition):
                    chosen = np.asarray(partition) == label
                    grid_value += score[chosen].sum(axis=0).max()
                    exact += np.abs(source[chosen].sum(axis=0)).mean()
                grid_partition = max(grid_partition, grid_value / n)
                continuous_partition = max(continuous_partition, exact / n)
            assert abs(code_value - grid_partition) < 5e-13
            assert code_value <= continuous_partition + 5e-13
            if binary:
                assert abs(code_value - continuous_partition) < 5e-13
            rows.append({"model": "B" if binary else "A", "gamma0": g0, "gamma": g, "bandwidth": bandwidth,
                         "bits": bits, "uniform_empirical_atoms": n, "searched_codebooks": math.comb(len(actions), budget),
                         "searched_partitions": count, "grid_opt": code_value, "partition_opt_grid": grid_partition,
                         "partition_opt_all_actions": continuous_partition,
                         "units": "sign correlation (multiply by delta/2)" if binary else "cosine"})
    return rows


def estimate(x):
    return {"estimate": float(x.mean()), "standard_error": float(x.std(ddof=1) / np.sqrt(len(x)))}


def mc_b(rng, n):
    rows = []
    for g0, g, times, bandwidth in [(0.4, 0.75, [1, 2], 0), (1.1, 1.45, [1, 2, 3], 0),
                                     (1.5, 0.85, [1, 2], np.pi)]:
        z, states = sample(rng, n, g0, g, times, bandwidth, True)
        source = b_posterior(z, g0, g, times, bandwidth)
        actions = signs(len(times))
        posterior_scores = scores(source, actions)
        target_scores = scores(states, actions)
        split = n // 3
        for bits in (1, 2):
            _, subset = best_code(posterior_scores[:split], 2**bits)
            selected = np.array(subset)[posterior_scores[split:, subset].argmax(axis=1)]
            idx = np.arange(split, n)
            # Units are BER improvements with delta=0.4, so multiply by 0.2.
            predicted = 0.2 * posterior_scores[idx, selected]
            realized = 0.2 * target_scores[idx, selected]
            residual = estimate(realized - predicted)
            assert abs(residual["estimate"]) < 6 * residual["standard_error"] + 1e-13
            rows.append({"gamma0": g0, "gamma": g, "times": times, "bandwidth": bandwidth,
                         "bits": bits, "code_fit_n": split, "independent_evaluation_n": n - split,
                         "delta": 0.4, "codes": actions[list(subset)].tolist(),
                         "posterior_BER_gain": estimate(predicted), "latent_BER_gain": estimate(realized),
                         "paired_latent_minus_posterior": residual,
                         "unlimited_BER_gain": estimate(0.2 * np.abs(source[split:]).mean(axis=1))})
    return rows


def rice_integral(gamma, fn):
    root = np.sqrt(gamma)
    def integrand(r):
        k = 2 * root * r
        return 2 * r * np.exp(-(r - root)**2) * special.i0e(k) * fn(rho(k))
    return integrate.quad(integrand, 0, np.inf, epsabs=2e-12, epsrel=2e-12)[0]


def binary_integral(gamma, fn):
    def integrand(n):
        reliability = abs(np.tanh(2 * gamma + np.sqrt(2 * gamma) * n))
        return np.exp(-n*n/2) * fn(reliability) / np.sqrt(2 * np.pi)
    split = -np.sqrt(2*gamma)
    return sum(integrate.quad(integrand, lo, hi, epsabs=2e-12, epsrel=2e-12)[0]
               for lo, hi in [(-np.inf, split), (split, np.inf)])


def rd(gamma, alpha, binary):
    integrate_reliability = binary_integral if binary else rice_integral
    if binary:
        response = np.tanh
        def log_normalizer(x):
            return np.logaddexp(x, -x) - np.log(2)
    else:
        response = rho
        def log_normalizer(x):
            return x + np.log(special.i0e(x))
    def rate(lam):
        return integrate_reliability(gamma, lambda r: lam*r*response(lam*r) - log_normalizer(lam*r)) / np.log(2)
    upper = 1.0
    while rate(upper) < alpha:
        upper *= 2
    lam = optimize.brentq(lambda x: rate(x) - alpha, 0, upper, xtol=2e-12)
    return {"lambda": lam, "bits_per_question": rate(lam),
            "correlation_before_pilot_factor": integrate_reliability(gamma, lambda r: r*response(lam*r))}


def limits():
    max_four = integrate.quad(lambda x: 4*x*np.exp(-x*x/2)/np.sqrt(2*np.pi)*special.ndtr(x)**3,
                              -12, 12, epsabs=2e-13)[0]
    rows = []
    for g0, g in [(0.4, 0.75), (1.1, 1.45), (2.0, 0.3)]:
        p = rice_integral(g0, lambda x: x)
        r = rice_integral(g, lambda x: x)
        v = rice_integral(g, lambda x: x*x)
        v_binary = binary_integral(g, lambda x: x*x)
        abs_binary = binary_integral(g, lambda x: x)
        assert abs(abs_binary - special.erf(np.sqrt(g))) < 5e-13
        rows.append({"gamma0": g0, "gamma": g, "A_unlimited": p*r,
                     "A_m_times_G1_squared": p*p*v/np.pi,
                     "A_tetrahedron_m_times_G2_squared": p*p*v/2*(4/3)*max_four**2,
                     "B_sqrt_m_times_G1_over_Ginfty": np.sqrt(2*v_binary/np.pi)/abs_binary,
                     "B_unlimited_as_m_tends_to_infinity_delta_0.4": 0.2*special.erf(np.sqrt(g0))*abs_binary,
                     "A_rate_0.4": rd(g, 0.4, False), "B_rate_0.4": rd(g, 0.4, True)})
    return rows


def b_phase_integral(z, gamma0, gamma, order):
    """Sum over signs coordinatewise before integrating theta (zero CFO)."""
    roots = np.exp(-2j * np.pi * np.arange(order) / order)
    answer = []
    for start in range(0, len(z), 32):
        block = z[start:start + 32]
        projections = 2 * np.sqrt(gamma) * (block[:, None, 1:] * roots[None, :, None]).real
        log_density = (2 * np.sqrt(gamma0) * block[:, :1] * roots).real
        log_density += np.logaddexp(projections, -projections).sum(axis=2)
        density = np.exp(log_density - log_density.max(axis=1, keepdims=True))
        answer.append(np.einsum("ntj,nt->nj", np.tanh(projections), density / density.sum(axis=1, keepdims=True)))
    return np.concatenate(answer)


def finite_size(rng, n):
    g0, g = 0.4, 0.75
    rows = []
    pilot = rice_integral(g0, lambda x: x)
    tetrahedron = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    for m in (12, 48, 192):
        times = np.arange(1, m + 1)
        binary_data, _ = sample(rng, n, g0, g, times, 0, True)
        binary = b_phase_integral(binary_data, g0, g, 192)
        refinement = np.max(abs(b_phase_integral(binary_data[:12], g0, g, 384) - binary[:12]))
        assert refinement < 3e-10
        if m == 12:
            exact = b_posterior(binary_data[:2], g0, g, times, 0)
            assert np.max(abs(exact - binary[:2])) < 2e-12
        numerator = np.sqrt(m) * abs(binary.mean(axis=1))
        denominator = np.abs(binary).mean(axis=1)
        ratio = numerator.mean() / denominator.mean()
        ratio_se = estimate((numerator - ratio * denominator) / denominator.mean())["standard_error"]

        # Rao-Blackwellize the independent reference attenuation. Uniform data phases
        # are invariant under a common shift, even after conditioning on the pilot.
        a_data, _ = sample(rng, n * 2, g0, g, times, 0, False)
        payload = a_data[:, 1:]
        moments = rho(2 * np.sqrt(g) * abs(payload)) * np.exp(1j * np.angle(payload))
        one = pilot * abs(moments.real.mean(axis=1))
        four = pilot * scores(moments, np.tile(tetrahedron, (1, m // 3))).max(axis=1)
        row = {"m": m, "gamma0": g0, "gamma": g, "B_n": n, "A_n": 2*n,
               "B_phase_grid_refinement_max_error_first12": float(refinement),
               "B_sqrt_m_gain_ratio": float(ratio), "B_ratio_delta_method_se": ratio_se}
        for name, gain in [("A_m_G1_squared", one), ("A_m_tetrahedron_gain_squared", four)]:
            mean_gain = estimate(gain)
            row[name] = m * mean_gain["estimate"]**2
            row[name + "_delta_method_se"] = 2*m*mean_gain["estimate"]*mean_gain["standard_error"]
        rows.append(row)
    return rows


def rate_channel_checks(rng, rows):
    output = []
    n = 120000
    for row in rows[:2]:
        g0, g = row["gamma0"], row["gamma"]
        for binary in (False, True):
            model = "B" if binary else "A"
            formula = row[model + "_rate_0.4"]
            lam = formula["lambda"]
            if binary:
                r = np.abs(np.tanh(2*g + np.sqrt(2*g)*rng.normal(size=n)))
                alignment = np.where(rng.random(n) < special.expit(2*lam*r), 1.0, -1.0)
                log_normalizer = np.logaddexp(lam*r, -lam*r) - np.log(2)
            else:
                rad = abs(np.sqrt(g) + (rng.normal(size=n) + 1j*rng.normal(size=n))/np.sqrt(2))
                r = rho(2*np.sqrt(g)*rad)
                alignment = np.cos(rng.vonmises(0, lam*r))
                log_normalizer = lam*r + np.log(special.i0e(lam*r))
            observed_corr = estimate(r * alignment)
            observed_rate = estimate((lam*r*alignment - log_normalizer) / np.log(2))
            assert abs(observed_corr["estimate"] - formula["correlation_before_pilot_factor"]) < 6 * observed_corr["standard_error"]
            assert abs(observed_rate["estimate"] - 0.4) < 6 * observed_rate["standard_error"]
            output.append({"model": model, "gamma0": g0, "gamma": g, "samples": n,
                           "empirical_bits": observed_rate, "empirical_correlation_before_pilot_factor": observed_corr})
    return output


def single_query(rng):
    n, one = 90000, [1.0]
    output = []
    for g in (0.3, 0.9, 2.0):
        z, states = sample(rng, n, g, g, one, 0, True)
        source = b_posterior(z, g, g, one, 0)[:, 0]
        selected = np.sign((z[:, 0].conj()*z[:, 1]).real)
        assert np.all(selected == np.sign(source))
        observed_error = estimate((states[:, 0] != selected).astype(float))
        exact_error = 0.5 * np.exp(-g)
        assert abs(observed_error["estimate"] - exact_error) < 6*observed_error["standard_error"]
        a_data, labels = sample(rng, n, g, g, one, 0, False)
        soft = a_posterior(a_data, g, g, one, 0)[:, 0]
        prior_amplitude = rice_integral(g, lambda x: x)**2
        for bits in (1, 2):
            k = 2**bits
            action = np.exp(2j * np.pi * np.round(np.angle(soft)*k/(2*np.pi))/k)
            observed = estimate((np.conj(action)*labels[:, 0]).real)
            exact = prior_amplitude * np.sinc(1/k)
            assert abs(observed["estimate"] - exact) < 6*observed["standard_error"]
            output.append({"gamma0_equals_gamma": g, "samples": n, "bits": bits,
                           "B_exact_MAP_error": exact_error, "B_observed_MAP_error": observed_error,
                           "A_exact_gain": exact, "A_latent_gain": observed})
    return output


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, default=Path(__file__).with_name("verification.json"))
    ap.add_argument("--samples", type=int, default=30000)
    args = ap.parse_args()
    rng = np.random.default_rng(SEED)
    result = {"seed": SEED, "python": platform.python_version(), "numpy": np.__version__,
              "scipy": scipy.__version__, "mpmath": mp.__version__,
              "mp_B_posterior": high_precision_b(), "CFO": cf_checks(), "multiple_pilots": anchor_checks(),
              "finite_optima": grid_checks(rng),
              "B_holdout": mc_b(rng, args.samples), "quadrature_limits": limits()}
    result["finite_size_checks"] = finite_size(rng, 1800)
    result["rate_test_channel_checks"] = rate_channel_checks(rng, result["quadrature_limits"])
    result["single_query_exact_benchmarks"] = single_query(rng)
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print("PASS; results:", args.output)


if __name__ == "__main__":
    main()
