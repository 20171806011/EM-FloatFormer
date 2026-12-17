"""Numerical checks for the observation-to-operator model. Requires NumPy.

Run `python verify_physics.py` to print JSON. Use --output to also write it.
np.fft.fft uses the unnormalized forward transform. Norms used for the
minimax and Gaussian checks refer to vectors of frequency-domain samples.
"""

import argparse
import json
from pathlib import Path

import numpy as np


SEED = 20261202
N = 64
TOL = 1e-11


def complex_normal(rng, shape):
    """Circular complex normal draws with E|z|^2 = 1."""
    return (rng.standard_normal(shape) + 1j * rng.standard_normal(shape)) / np.sqrt(2)


def circular_propagate(impulse_response, waveform):
    """Time-domain reference on the last axis, independent of frequency inference."""
    result = np.zeros_like(waveform, dtype=np.complex128)
    for delay, gain in enumerate(impulse_response):
        if gain != 0:
            result += gain * np.roll(waveform, delay, axis=-1)
    return result


def gradient_write(pilot_spectrum, received_spectrum):
    """One Euclidean gradient step from zero on half the squared residual."""
    return pilot_spectrum.conj() * received_spectrum


def apply_weights(weights, waveform):
    """Use a diagonal spectral layer on one time record or a batch."""
    return np.fft.ifft(weights * np.fft.fft(waveform, axis=-1), axis=-1)


def ls_weights(pilots, responses):
    """Minimum-norm fit to a stack of pilot-response spectra."""
    d = np.sum(abs(pilots) ** 2, axis=0)
    b = np.sum(pilots.conj() * responses, axis=0)
    return np.divide(b, d, out=np.zeros_like(b), where=d > 0)


def frequency_observation(impulse_response, pilot_spectrum):
    record = circular_propagate(impulse_response, np.fft.ifft(pilot_spectrum))
    return np.fft.fft(record)


def relative_error(actual, expected):
    return float(np.linalg.norm(actual - expected) / np.linalg.norm(expected))


def check_gradient_and_prediction(rng):
    p = np.exp(2j * np.pi * rng.random(N))
    h = np.zeros(N, complex)
    h[[0, 4, 11]] = [0.8 + 0.2j, 0.35 - 0.1j, -0.12 + 0.17j]
    y = frequency_observation(h, p)
    weights = gradient_write(p, y)

    def loss(w):
        return 0.5 * np.linalg.norm(p * w - y) ** 2

    # The symmetric difference with step 1 is exact for this quadratic in
    # real arithmetic. Check independent real and imaginary directions.
    finite_diff = []
    for e in np.eye(N, dtype=complex):
        real_part = (loss(e) - loss(-e)) / 2
        imag_part = (loss(1j * e) - loss(-1j * e)) / 2
        finite_diff.append(real_part + 1j * imag_part)
    grad_error = float(np.max(abs(weights + np.asarray(finite_diff))))
    assert grad_error < TOL

    probes = complex_normal(rng, (128, N))
    predicted = apply_weights(weights, probes)
    expected = circular_propagate(h, probes)
    prediction_error = relative_error(predicted, expected)
    assert prediction_error < TOL
    return {
        "unseen_complex_probes": len(probes),
        "gradient_check_max_coordinate_error": grad_error,
        "held_out_time_prediction_relative_l2": prediction_error,
    }


def check_missing_and_late(rng):
    p = np.exp(2j * np.pi * rng.random(N))
    k = 13
    p[k] = 0
    h0 = complex_normal(rng, N)
    h1 = h0.copy()
    h0[k] = -1
    h1[k] = 1
    channel0, channel1 = np.fft.ifft(h0), np.fft.ifft(h1)
    y0 = frequency_observation(channel0, p)
    y1 = frequency_observation(channel1, p)
    old_distance = float(np.linalg.norm(y0 - y1))
    assert old_distance < TOL

    # Old-null query is exactly outside the measured support.
    q = np.zeros(N, complex)
    q[k] = 1
    time0 = circular_propagate(channel0, np.fft.ifft(q))
    time1 = circular_propagate(channel1, np.fft.ifft(q))
    distance = float(np.linalg.norm(np.fft.fft(time1 - time0)))
    assert abs(distance - 2) < TOL

    # All queries restricted to the observed band are identifiable.
    band_q = complex_normal(rng, (24, N))
    band_q[:, k] = 0
    band_time = np.fft.ifft(band_q, axis=-1)
    predicted = apply_weights(ls_weights(p[None, :], y0[None, :]), band_time)
    band_error = relative_error(predicted, circular_propagate(channel0, band_time))
    assert band_error < TOL

    # Add one pilot on exactly the missing bin. The fixed host can use b/d
    # on newly observed support, without changing how queries are answered.
    late = q.copy()
    late[k] = 2j
    pilots = np.stack([p, late])
    late_errors = []
    for channel, old in [(channel0, y0), (channel1, y1)]:
        responses = np.stack([old, frequency_observation(channel, late)])
        recovered = ls_weights(pilots, responses)
        late_errors.append(relative_error(apply_weights(recovered, np.fft.ifft(q)),
                                          circular_propagate(channel, np.fft.ifft(q))))
    assert max(late_errors) < TOL
    return {
        "unmeasured_bin": k,
        "old_spectra_l2_distance": old_distance,
        "different_oracle_targets_l2_distance": distance,
        "noiseless_two_worlds_minimax_error_lower_bound": 1.0,
        "observed_band_prediction_relative_l2": band_error,
        "after_targeted_pilot_worst_two_world_relative_l2": max(late_errors),
    }


def check_bounded_noise(rng):
    p = np.linspace(0.25, 1.5, N) * np.exp(2j * np.pi * rng.random(N))
    q = complex_normal(rng, N)
    eta = 0.2
    k = int(np.argmax(abs(q / p)))
    radius = float(eta * abs(q[k] / p[k]))
    noise = complex_normal(rng, (400, N))
    noise *= eta / np.linalg.norm(noise, axis=1, keepdims=True)
    random_max = float(np.linalg.norm(q * noise / p, axis=1).max())
    assert random_max <= radius + TOL

    # Exact worst-case lower witness: both channels have the same noisy
    # observation. The two oracle answers differ by exactly twice the radius.
    h = np.zeros(N, complex)
    h[k] = eta / p[k]
    joint0 = frequency_observation(np.fft.ifft(-h), p)
    joint1 = frequency_observation(np.fft.ifft(h), p)
    e0 = np.zeros(N, complex)
    e0[k] = eta
    np.testing.assert_allclose(joint0 + e0, joint1 - e0, atol=TOL, rtol=0)
    targets = [np.fft.fft(circular_propagate(np.fft.ifft(sign * h), np.fft.ifft(q)))
               for sign in (-1, 1)]
    witness_radius = float(np.linalg.norm(targets[1] - targets[0]) / 2)
    np.testing.assert_allclose(witness_radius, radius, atol=TOL, rtol=0)
    return {
        "spectral_noise_l2_budget": eta,
        "maximizing_bin": k,
        "upper_bound_and_exact_minimax_radius": radius,
        "two_worlds_half_distance": witness_radius,
        "random_boundary_noises": len(noise),
        "largest_random_query_error": random_max,
    }


def check_gaussian_risk(rng):
    # Independent complex noise on each frequency: E|n_k|^2 = sigma^2.
    p = np.linspace(0.4, 2.0, N) * np.exp(2j * np.pi * rng.random(N))
    q = complex_normal(rng, N)
    sigma = 0.15
    trials = 8192
    h = complex_normal(rng, N)
    clean_y = frequency_observation(np.fft.ifft(h), p)
    noise = sigma * complex_normal(rng, (trials, N))
    outputs = q * (clean_y + noise) / p
    ref = np.fft.fft(circular_propagate(np.fft.ifft(h), np.fft.ifft(q)))
    measured = float(np.mean(np.sum(abs(outputs - ref) ** 2, axis=1)))
    per_bin = sigma ** 2 * abs(q / p) ** 2
    theory = float(per_bin.sum())
    se = float(np.linalg.norm(per_bin) / np.sqrt(trials))
    z = (measured - theory) / se
    assert abs(z) < 6
    return {
        "draws": trials,
        "complex_noise_rms_per_bin": sigma,
        "analytic_spectral_squared_error": theory,
        "observed_mean_spectral_squared_error": measured,
        "standard_error_from_exact_variance": se,
        "standardized_difference": z,
    }


def check_design_and_rank():
    s = np.array([1.0, 2.0])
    budget = 5.0
    optimum = budget * s ** 2 / np.sum(s ** 2)
    uniform = np.full(2, budget / 2)

    def risk(d):
        return float(np.max(s / np.sqrt(d)))

    grid = np.linspace(0.001, 4.999, 4999)
    sampled = np.maximum(s[0] / np.sqrt(grid), s[1] / np.sqrt(budget - grid))
    np.testing.assert_allclose(optimum, [1, 4], atol=TOL)
    np.testing.assert_allclose(grid[np.argmin(sampled)], optimum[0], atol=TOL)
    assert risk(optimum) < risk(uniform)

    c = 1.75
    r = 4
    delta = (c - 1) * np.eye(N)
    best_rank_r = np.zeros((N, N))
    best_rank_r[:r, :r] = delta[:r, :r]
    assert np.linalg.matrix_rank(delta) == N
    assert np.linalg.matrix_rank(best_rank_r) == r
    error_op = float(np.linalg.norm(delta - best_rank_r, ord=2))
    assert error_op == abs(c - 1)
    return {
        "query_envelope": s.tolist(),
        "pilot_energy_budget": budget,
        "optimal_bin_energies": optimum.tolist(),
        "optimal_unit_noise_radius": risk(optimum),
        "white_unit_noise_radius": risk(uniform),
        "scalar_gain": c,
        "exact_additive_patch_rank_from_identity": int(np.linalg.matrix_rank(delta)),
        "tested_truncated_rank": r,
        "best_rank_r_operator_error": error_op,
        "scalar_gate_parameter_count": 1,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    streams = [np.random.default_rng(s) for s in np.random.SeedSequence(SEED).spawn(4)]
    results = {
        "seed": SEED,
        "bins": N,
        "dtype": "complex128",
        "gradient": check_gradient_and_prediction(streams[0]),
        "masked": check_missing_and_late(streams[1]),
        "bounded_noise": check_bounded_noise(streams[2]),
        "gaussian_noise": check_gaussian_risk(streams[3]),
        "design_and_rank": check_design_and_rank(),
    }
    rendered = json.dumps(results, indent=2, allow_nan=False)
    if args.output:
        args.output.write_text(rendered + "\n", encoding="utf-8")
    print(rendered)


if __name__ == "__main__":
    main()
