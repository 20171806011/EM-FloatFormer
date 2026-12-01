"""Reproduce the CPU benchmarks with NumPy. Run with --check to verify the snapshot."""

import argparse
import json
import math
from pathlib import Path

import numpy as np


SNAPSHOT = Path(__file__).with_name("results.json")
POINTS = np.array([1, 1j, -1, -1j])
GRAY = np.array([[0, 0], [0, 1], [1, 1], [1, 0]])


def require(condition, message):
    if not condition:
        raise ValueError(message)


def complex_normal(rng, shape):
    return (rng.standard_normal(shape) + 1j * rng.standard_normal(shape)) / math.sqrt(2)


def wrap(angle):
    return (angle + np.pi) % (2 * np.pi) - np.pi


def bit_llr(equalized, snr):
    """log(P(bit=0)/P(bit=1)) for axis QPSK with cyclic Gray labels."""
    return 2 * snr * np.stack(
        (equalized.real + equalized.imag, equalized.real - equalized.imag), axis=-1
    )


def score(llr, bits):
    loss = np.logaddexp(0, -(1 - 2 * bits) * llr)
    # The independent sampling unit is a burst, including both bits and all its slots.
    burst_mean = loss.reshape(loss.shape[0], -1).mean(axis=1)
    return {
        "ber": float(np.mean((llr < 0) != bits)),
        "bit_nll_nat": float(burst_mean.mean()),
        "nll_burst_standard_error": float(burst_mean.std(ddof=1) / math.sqrt(len(burst_mean))),
    }


def binary_entropy(p):
    if p == 0:
        return 0.0
    return -p * math.log(p) - (1 - p) * math.log1p(-p)


def certificate(length, snr, max_step, predict=False):
    leverage = math.sqrt(1 + 3 * (length + 1) / (length - 1))
    angle = 0.99 * min((math.pi / 4 - max_step) / 2, math.pi / (4 * (1 + leverage)))
    count = length + 1 + int(predict)
    q = min(0.5, count * math.exp(-snr * math.sin(angle) ** 2))
    return {"angle_rad": angle, "hedge_error_probability": q, "hedged_nll_bound_nat": binary_entropy(q)}


def relock_experiment(snr, lengths, n_bursts, seed):
    rng = np.random.default_rng(seed)
    max_step = 0.12  # radians per slot
    phase = rng.uniform(-np.pi, np.pi, n_bursts)
    step = rng.uniform(-max_step, max_step, n_bursts)
    times = np.arange(max(lengths) + 2)  # pilot, fitting data, one fresh prediction
    symbols = rng.integers(0, 4, size=(n_bursts, len(times)))
    symbols[:, 0] = 0  # the receiver knows only this symbol
    true_angle = phase[:, None] + step[:, None] * times
    received = POINTS[symbols] * np.exp(1j * true_angle)
    received += complex_normal(rng, received.shape) / math.sqrt(snr)
    bits = GRAY[symbols]
    # A synthetic stale decoder makes an actual nearest-point decision and keeps its
    # old confidence. The fixed log odds calibrate the example's severity.
    stale = score(5.45 * np.sign(bit_llr(received[:, 1], snr)), bits[:, 1])
    rows = []
    for length in lengths:
        t = times[1 : length + 1]
        y = received[:, 1 : length + 1]
        quotient_angles = np.unwrap(np.angle(y**4), axis=1) / 4
        centered_t = t - t.mean()
        slope = (quotient_angles * centered_t).sum(axis=1) / (centered_t**2).sum()
        intercept = quotient_angles.mean(axis=1) - slope * t.mean()
        candidates = intercept[:, None] + np.arange(4) * (np.pi / 2)
        # Pilot p=1 at time zero selects the maximum real inner product.
        branch = (received[:, :1] * np.exp(-1j * candidates)).real.argmax(axis=1)
        absolute_angle = candidates[np.arange(n_bursts), branch]
        equalized = y * np.exp(-1j * (absolute_angle[:, None] + slope[:, None] * t))
        next_t = length + 1
        fresh = received[:, next_t] * np.exp(-1j * (absolute_angle + slope * next_t))
        raw_llr = bit_llr(equalized, snr)
        clipped = np.clip(raw_llr, -7.0, 7.0)
        # Independently rotate all four representatives and integrate their bit posteriors.
        # The estimate of the quotient uses only the data, with no pilot in these odds.
        quotient_y = y * np.exp(-1j * (intercept[:, None] + slope[:, None] * t))
        blind_one = sum(np.exp(-np.logaddexp(0, bit_llr(quotient_y * root, snr)))
                        for root in POINTS) / 4
        truth = bits[:, 1 : length + 1]
        blind_loss = -np.log(np.where(truth == 1, blind_one, 1 - blind_one))
        cert = certificate(length, snr, max_step)
        hedge = cert["hedge_error_probability"]
        cert["observed_hedged_bit_nll_nat"] = score(
            np.sign(raw_llr) * (math.log1p(-hedge) - math.log(hedge)), truth
        )["bit_nll_nat"]
        rows.append({
            "data_symbols": length,
            "blind_bit_nll_nat": float(blind_loss.mean()),
            "blind_max_abs_probability_error_from_half": float(np.abs(blind_one - 0.5).max()),
            "pilot_phase_circular_rmse_rad": float(np.sqrt(np.mean(wrap(absolute_angle - phase)**2))),
            "cfo_rmse_rad_per_slot": float(np.sqrt(np.mean((slope - step)**2))),
            "absolute_phase_outside_correct_quadrant": float(np.mean(np.abs(wrap(absolute_angle - phase)) >= np.pi / 4)),
            "in_window_clipped_awgn": score(clipped, truth),
            "next_slot_clipped_awgn": score(np.clip(bit_llr(fresh, snr), -7, 7), bits[:, next_t]),
            "in_window_known_state_awgn": score(bit_llr(y * np.exp(-1j * true_angle[:, 1 : length + 1]), snr), truth),
            "in_window_hard_hedge_certificate": cert,
            "next_slot_hard_hedge_certificate": certificate(length, snr, max_step, predict=True),
        })
    return {
        "seed": seed, "independent_bursts": n_bursts, "symbol_snr_linear": snr,
        "max_abs_cfo_rad_per_slot": max_step, "stale_hard_bit_abs_llr": 5.45,
        "relock_soft_abs_llr_cap": 7, "stale_first_data_slot": stale, "rows": rows,
    }


def lifetime_constants(b, delta, alpha, threshold):
    require(isinstance(b, (int, np.integer)) and b >= 0
            and 0 < delta < 1 and alpha > 0 and 0 < threshold < 1,
            "Invalid calibration size, risk budget, gain scale or correlation threshold")
    if b == 0:
        return math.inf, math.inf, math.inf
    eta = min(delta, delta / (alpha * (1 + threshold)))
    x = math.log(3 / eta)
    d = math.sqrt(2 * x / b)
    h = d + x / b
    margin_factor = h * (1 + (1 + h) / (1 - d)) if d < 1 else math.inf
    return d, h, margin_factor


def lifetime_gate(mean_old_energy, coherent_score, b, delta, alpha, threshold):
    """Route from mean |U|² and mean Re(conj(U)V) after phase alignment."""
    d, h, _ = lifetime_constants(b, delta, alpha, threshold)
    energy, gamma = np.broadcast_arrays(mean_old_energy, coherent_score)
    if d >= 1:
        return np.zeros_like(gamma, dtype=bool)
    valid = np.isfinite(energy) & (energy >= 0) & np.isfinite(gamma)
    upper_v = energy / (1 - d)
    return valid & (gamma > threshold + upper_v * h)


def exact_statistics(rng, trials, b, v, rho):
    """Exact joint sampling of the old energy and coherent score, per THEOREM 2.

    Conditional on U, V = (rho/v)U + sqrt(v-rho²/v)Z for independent CN(0,1) Z.
    The scalar real residual inner product has variance (v-rho²/v) E_U/(2B).
    """
    old_energy = (v / b) * rng.gamma(shape=b, size=trials)
    score_mean = (rho / v) * old_energy
    score_sd = np.sqrt((v - rho**2 / v) * old_energy / (2 * b))
    return old_energy, score_mean + score_sd * rng.standard_normal(trials)


def binomial_upper(observed, n, log_budget):
    """One-sided Bernoulli KL-Chernoff inversion with failure <= exp(-log_budget)."""
    if observed == 1:
        return 1.0
    low, high = observed, 1.0
    for _ in range(50):
        mid = (low + high) / 2
        kl = (1 - observed) * (math.log1p(-observed) - math.log1p(-mid))
        if observed:
            kl += observed * math.log(observed / mid)
        if n * kl > log_budget:
            high = mid
        else:
            low = mid
    return high


def lifetime_experiment():
    seed, n, b = 94301, 32768, 1024
    rng = np.random.default_rng(seed)
    threshold, alpha, delta = 0.25, 1.5, 0.025
    _, _, margin_factor = lifetime_constants(b, delta, alpha, threshold)
    rhos = [-1.0] + [i / 20 for i in range(-10, 21)]
    variances = [1.15, 1.5, 2.0]
    mc_log_budget = math.log(len(rhos) * len(variances) / 0.01)
    rows = []
    for v in variances:
        for rho in rhos:
            energy, gamma = exact_statistics(rng, n, b, v, rho)
            selected = lifetime_gate(energy, gamma, b, delta, alpha, threshold)
            activation = float(selected.mean())
            gain = alpha * (rho - threshold)
            row = {
                "total_variance": v, "rho": rho, "mean_coherent_score": float(gamma.mean()),
                "activation_probability": activation, "unconditional_cache_gain": gain,
                "gate_gain": activation * gain, "active_margin": v * margin_factor,
            }
            if rho <= threshold:
                row["mc_upper_expected_loss"] = -gain * binomial_upper(activation, n, mc_log_budget)
            if rho >= threshold + v * margin_factor:
                row["mc_lower_activation"] = 1 - binomial_upper(1 - activation, n, mc_log_budget)
            rows.append(row)
    return {
        "seed": seed, "independent_trials_per_grid_point": n, "B_cal": b,
        "rho_star": threshold, "alpha": alpha, "delta": delta,
        "eta": min(delta, delta / (alpha * (1 + threshold))),
        "joint_mc_confidence_across_grid": 0.99, "rows": rows,
    }


def empirical_auc(positive, negative):
    ordered = np.sort(negative)
    below = np.searchsorted(ordered, positive, side="left")
    at_most = np.searchsorted(ordered, positive, side="right")
    return float(np.mean((below + at_most) / (2 * len(negative))))


def population_auc(b, v, rho, order):
    """Gil-Pelaez inversion of the exact contrast characteristic function."""
    nodes, weights = np.polynomial.legendre.leggauss(order)
    s = (nodes + 1) / 2
    t = s / ((1 - s) * v * math.sqrt(b))
    log_phi = -b * (np.log1p(-1j * (v + rho) * t) + np.log1p(1j * (v - rho) * t)
                    + np.log1p((v * t)**2))
    # Under this substitution dt/t = ds/[s(1-s)].
    integral = np.dot(weights, np.exp(log_phi).imag / (2 * s * (1 - s)))
    return float(0.5 + integral / np.pi)


def auc_experiment():
    seed, n, v, rho = 94302, 16384, 1.5, 0.7
    rng = np.random.default_rng(seed)
    budgets = [1, 4, 16, 64, 256]
    rows = []
    for b in budgets:
        samples = []
        for correlation in [0.0, rho]:
            energies, cross = [], []
            for start in range(0, n, 512):
                shape = (min(512, n - start), b)
                # Directly generate both observed frames of every pair, independent across b.
                u = math.sqrt(v) * complex_normal(rng, shape)
                w = complex_normal(rng, shape)
                current = (correlation / v) * u + math.sqrt(v - correlation**2 / v) * w
                energies.append(np.mean(np.abs(u)**2, axis=1))
                cross.append(np.mean((u.conj() * current).real, axis=1))
            energies = np.concatenate(energies)
            cross = np.concatenate(cross)
            # Cross-check the moments behind the sufficient-statistic sampler.
            theory_variance = (v * v + correlation**2) / (2 * b)
            require(abs(cross.mean() - correlation) < 6 * math.sqrt(theory_variance / n),
                    "Direct complex samples failed coherent mean check")
            require(abs(cross.var() / theory_variance - 1) < 0.10,
                    "Direct complex samples failed coherent variance check")
            standardized = (cross - (correlation / v) * energies) / np.sqrt(
                (v - correlation**2 / v) * energies / (2 * b)
            )
            require(abs(standardized.mean()) < 6 / math.sqrt(n)
                    and abs(standardized.var() - 1) < 0.08
                    and abs(np.corrcoef(standardized, energies)[0, 1]) < 0.045,
                    "Direct paired coordinates disagree with the conditional score sampler")
            samples.append((energies, cross))
        null, fresh = samples
        exact = population_auc(b, v, rho, 128)
        fine = population_auc(b, v, rho, 192)
        require(abs(exact - fine) < 1e-10, "Population AUC quadrature failed to converge")
        rows.append({
            "B_cal": b, "single_frame_energy_auc": empirical_auc(fresh[0], null[0]),
            "coherent_auc": empirical_auc(fresh[1], null[1]),
            "population_coherent_auc_quadrature": fine,
        })
    return {"seed": seed, "independent_trials_per_class": n, "total_variance": v, "rho_fresh": rho,
            "rho_null": 0, "population_single_frame_energy_auc": 0.5, "rows": rows}


def validate(result):
    relock = result["relock"]
    require(abs(relock["stale_first_data_slot"]["bit_nll_nat"] - 2.73) < 0.055,
            "Synthetic stale branch missed its declared severity range")
    for experiment in (relock, result["relock_high_snr"]):
        for row in experiment["rows"]:
            require(row["blind_max_abs_probability_error_from_half"] < 2e-14
                    and abs(row["blind_bit_nll_nat"] - math.log(2)) < 2e-14,
                    "Quadrant marginalization failed the bit floor")
    first, last = relock["rows"][0], relock["rows"][-1]
    for field in ["in_window_clipped_awgn", "next_slot_clipped_awgn"]:
        require(last[field]["bit_nll_nat"] < 0.08
                and last[field]["bit_nll_nat"] < first[field]["bit_nll_nat"],
                "Pilot-assisted recovery criterion failed")
    require(last["cfo_rmse_rad_per_slot"] < first["cfo_rmse_rad_per_slot"]
            and last["pilot_phase_circular_rmse_rad"] < first["pilot_phase_circular_rmse_rad"],
            "Physical-state estimation did not improve")
    cert = result["relock_high_snr"]["rows"][-1]["in_window_hard_hedge_certificate"]
    require(cert["hedged_nll_bound_nat"] < 0.08
            and cert["observed_hedged_bit_nll_nat"] < cert["hedged_nll_bound_nat"],
            "High-SNR certificate missed its target")
    lifetime = result["lifetime"]
    delta = lifetime["delta"]
    b, alpha, threshold = lifetime["B_cal"], lifetime["alpha"], lifetime["rho_star"]
    for short_block in [0, 1]:
        require(not np.any(lifetime_gate([1, 1], [-1, 1], short_block, delta, alpha, threshold)),
                "Insufficient calibration must fall back even at perfect observed coherence")
    endpoint_rng = np.random.default_rng(94304)
    for rho in [-1, 1]:
        energy, gamma = exact_statistics(endpoint_rng, 256, b, 1.0, rho)
        require(np.array_equal(gamma, rho * energy), "Noiseless endpoint score identity failed")
        selected = lifetime_gate(energy, gamma, b, delta, alpha, threshold)
        require(np.all(selected == (rho > 0)), "Signed noiseless endpoint routing check failed")
    d, h, _ = lifetime_constants(b, delta, alpha, threshold)
    tie = threshold + (1 / (1 - d)) * h
    require(not lifetime_gate(1, tie, b, delta, alpha, threshold),
            "The gate must fall back at exact threshold equality")
    for v in {r["total_variance"] for r in lifetime["rows"]}:
        rows = [r for r in lifetime["rows"] if r["total_variance"] == v]
        stale = [r for r in rows if "mc_upper_expected_loss" in r]
        active = [r for r in rows if "mc_lower_activation" in r]
        require(stale and max(r["mc_upper_expected_loss"] for r in stale) <= delta,
                "Expired-grid joint MC envelope exceeds loss budget")
        require(active and min(r["mc_lower_activation"] for r in active) >= 1 - delta,
                "Active-grid joint MC envelope misses capture budget")
        require(any(r["rho"] > threshold and 0.05 < r["activation_probability"] < 0.95
                    for r in rows), "The sampled transition region is empty")
    auc = result["auc"]["rows"]
    require(all(abs(r["single_frame_energy_auc"] - 0.5) < 0.015 for r in auc),
            "Single-frame energy departed from chance outside tolerance")
    require(all(abs(r["coherent_auc"] - r["population_coherent_auc_quadrature"]) < 0.012 for r in auc)
            and auc[-1]["coherent_auc"] > 0.99, "Coherent AUC check failed")


def compare(actual, expected, key="results"):
    if isinstance(actual, dict):
        require(isinstance(expected, dict) and actual.keys() == expected.keys(), f"Key mismatch at {key}")
        for name in actual:
            compare(actual[name], expected[name], f"{key}.{name}")
    elif isinstance(actual, list):
        require(isinstance(expected, list) and len(actual) == len(expected), f"Length mismatch at {key}")
        for index, (left, right) in enumerate(zip(actual, expected)):
            compare(left, right, f"{key}[{index}]")
    elif isinstance(actual, float):
        require(isinstance(expected, (int, float)) and math.isclose(actual, expected, rel_tol=1e-9, abs_tol=1e-10),
                f"Numeric mismatch at {key}")
    else:
        require(actual == expected, f"Value mismatch at {key}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="regenerate in memory and compare against results.json")
    args = parser.parse_args()
    result = {
        "protocol": "P3 deterministic CPU v1",
        "signal_model": "Synthetic equalized post-FFT QPSK carrier with a slotwise phase ramp. "
                        "435 MHz is the motivating recording's RF center. No recording is replayed.",
        "conflict_reference": {"historical_burst_tti_inclusive": [655, 665],
                               "historical_uncalibrated_nll_nat": 2.7289,
                               "synthetic_balanced_stale_population_nll_nat": float(np.logaddexp(0, -5.45) + 5.45 / 2)},
        "relock": relock_experiment(20.0, range(2, 9), 32768, 94300),
        "relock_high_snr": relock_experiment(128.0, [8], 16384, 94303),
        "lifetime": lifetime_experiment(),
        "auc": auc_experiment(),
    }
    validate(result)
    if args.check:
        compare(result, json.loads(SNAPSHOT.read_text(encoding="utf-8")))
        print("PASS: scientific checks and deterministic snapshot agree.")
    else:
        SNAPSHOT.write_bytes((json.dumps(result, indent=2, allow_nan=False) + "\n").encode("utf-8"))
        print("PASS: scientific checks complete; wrote results.json.")


if __name__ == "__main__":
    main()
