"""Deterministic CPU verification of the finite experiments in THEORY.md.

Run python -B verify.py --check to compare a new calculation to results.json.
"""

import argparse
from itertools import product
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr


TAU = 0.055
SIGMA = 0.04
MESSAGE_COUNTS = (1, 2, 8)
GRIDS = ((128, 96), (256, 192))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def phase_checks():
    angles = -np.pi + (np.arange(512) + 0.5) * (2 * np.pi / 512)
    true = np.exp(1j * angles)
    phase_sd = 0.18
    nodes, weights = np.polynomial.hermite.hermgauss(32)
    noise = np.sqrt(2) * phase_sd * nodes
    weights /= np.sqrt(np.pi)
    observed = true[:, None] * np.exp(1j * noise)
    chart_out = np.exp(1j * np.angle(observed))
    attenuation = np.exp(-phase_sd**2 / 2)

    def noise_mse(output):
        return np.sum(weights * np.abs(output - true[:, None]) ** 2, axis=1).mean()

    chart_risk = noise_mse(chart_out)
    intrinsic_risk = noise_mse(observed)
    bayes_risk = noise_mse(attenuation * chart_out)
    require(np.max(np.abs(chart_out - observed)) < 1e-14, "phasor reconstruction")
    require(abs(chart_risk - intrinsic_risk) < 1e-14, "representation-dependent phase risk")
    require(abs(intrinsic_risk - 2 * (1 - attenuation)) < 1e-13, "Gaussian phasor identity")
    require(abs(bayes_risk - (1 - attenuation**2)) < 1e-13, "Gaussian posterior mean")

    # Exactly 8 of 512 equally spaced angles cross the cut under this rotation.
    rotation = 2 * np.pi * 8 / angles.size
    moved = true * np.exp(1j * rotation)
    scalar_steps = np.angle(moved) - np.angle(true)
    crossed = np.abs(scalar_steps) > np.pi
    step_mse = np.mean((scalar_steps - rotation) ** 2)
    raw_step_mse = np.mean(scalar_steps**2)
    chord_mse = np.mean(np.abs(moved - true)**2)
    require(crossed.sum() == 8, "principal-argument cut count")
    require(abs(step_mse - 2 * np.pi * rotation) < 1e-12, "principal-argument step error")
    require(abs(raw_step_mse - rotation * (2 * np.pi - rotation)) < 1e-12, "raw scalar rotation")
    require(abs(chord_mse - 4 * np.sin(rotation / 2)**2) < 1e-14, "quadrature chord")
    require(np.max(np.abs(moved - np.exp(1j * np.angle(moved)))) < 1e-14, "noiseless cut")

    z = np.array([1.2, 2.0, 0.7, 1.3]) * np.exp(1j * np.array([0.11, 0.53, 1.9, -2.6]))
    local_turn = np.array([0, 0.19, 0, 0])
    delta_t, lag = 1 / 8000, 3
    relative = z / z[0]
    gram = np.outer(z, z.conj()) / np.vdot(z, z).real
    angles_rad = np.angle(z[1] * z[0].conj())
    initial_hz = angles_rad / (2 * np.pi * lag * delta_t)
    gauge_errors = []
    hz_errors = []
    for gain, global_turn, dilation in ((0.5, 1.37, 2), (3.75, -2.9, 0.25)):
        rotated = gain * np.exp(1j * global_turn) * z
        local = np.exp(1j * local_turn) * rotated
        transformed_gram = np.outer(rotated, rotated.conj()) / np.vdot(rotated, rotated).real
        gauge_errors.extend((
            np.max(np.abs(transformed_gram - gram)),
            np.max(np.abs(rotated / rotated[0] - relative)),
            np.max(np.abs(local / local[0] - np.exp(1j * (local_turn - local_turn[0])) * relative)),
            np.max(np.abs(np.abs(local)**2 - gain**2 * np.abs(z)**2)),
            np.max(np.abs(z[0] * relative - z)),
        ))
        # Local phase adds 0.19 rad to this lag, within its alias interval.
        lag_time = lag * dilation * delta_t
        new_hz = np.angle(rotated[1] * rotated[0].conj()) / (2 * np.pi * lag_time)
        local_hz = np.angle(local[1] * local[0].conj()) / (2 * np.pi * lag_time)
        hz_errors.extend((abs(new_hz - initial_hz / dilation),
                          abs(local_hz - new_hz - local_turn[1] / (2 * np.pi * lag_time))))
        require(abs(lag_time - dilation * lag * delta_t) < 1e-15, "clock delay")
    require(max(gauge_errors) < 1e-12 and max(hz_errors) < 1e-11, "group covariance")
    return {
        "gaussian_phase_sd_rad": phase_sd,
        "phase_prior_midpoints": angles.size,
        "gauss_hermite_nodes": nodes.size,
        "chart_exp_phasor_mse": chart_risk,
        "intrinsic_observed_phasor_mse": intrinsic_risk,
        "bayes_phasor_mse": bayes_risk,
        "rotation_rad": rotation,
        "cut_crossing_fraction": crossed.mean(),
        "principal_angle_increment_mse_rad2": step_mse,
        "mean_squared_raw_angle_difference_rad2": raw_step_mse,
        "mean_squared_rotation_chord": chord_mse,
        "noiseless_chart_phasor_mse": np.mean(np.abs(np.exp(1j * np.angle(moved)) - moved)**2),
        "baseband_frequency_hz": initial_hz,
        "sample_lag_seconds": lag * delta_t,
        "max_gauge_residual": max(gauge_errors),
        "max_frequency_residual_hz": max(hz_errors),
    }


def gaussian_bins(means, sd, interior_edges):
    """Column k is P(bin k | state), including both unbounded tail bins."""
    edges = np.concatenate(([-np.inf], interior_edges, [np.inf]))
    z = (edges[None, :] - means[:, None]) / sd
    left, right = z[:, :-1], z[:, 1:]
    mass = np.where(left > 0, ndtr(-left) - ndtr(-right), ndtr(right) - ndtr(left))
    require(mass.min() >= 0 and np.allclose(mass.sum(axis=1), 1, atol=2e-14, rtol=0),
            "conditional probability normalization")
    return mass


def cell_risk(x, state_message_mass, likelihood, check_pairs=False):
    """Unconditional contribution of one message and its selected action."""
    weights = state_message_mass[:, None] * likelihood
    mass = weights.sum(axis=0)
    mask = mass > 0
    weights, mass = weights[:, mask], mass[mask]
    moment = (x[:, None] * weights).sum(axis=0)
    mean = moment / mass
    mse = np.sum(weights * (x[:, None] - mean)**2)
    variance_form = np.sum((x[:, None]**2 * weights).sum(axis=0) - moment * mean)
    require(abs(mse - variance_form) < 2e-14, "posterior second-moment identity")
    if check_pairs:
        # Directly sum unordered pairs, using normalized weights to avoid underflow.
        pair_risk = 0.0
        for row in range(1, len(x)):
            pair_risk += np.sum(
                (weights[row] / mass) * weights[:row] * (x[row] - x[:row, None])**2
            )
        require(abs(mse - pair_risk) < 2e-14, "posterior independent-copy identity")
    return mse


def initial_models(x):
    return {
        "bi_lipschitz": (x, (0, 1)),
        "cosine_four_branches": (np.cos(4 * np.pi * x), (-1, 1)),
        "two_clipping_plateaus": (np.clip(x, 0.25, 0.75), (0.25, 0.75)),
        "modulo_four_branches": (np.mod(4 * x, 1), (0, 1)),
    }


def followup_bins(means, extent, resolution):
    # The output discretization has resolution interior bins + two tails.
    lo, hi = extent
    edges = np.linspace(lo - 8 * SIGMA, hi + 8 * SIGMA, resolution + 1)
    return gaussian_bins(means, SIGMA, edges)


def risks_for_grid(n_state, n_obs):
    x = (np.arange(n_state) + 0.5) / n_state
    prior = np.full(n_state, 1 / n_state)
    identity = followup_bins(x, (0, 1), n_obs)
    # A constant-mean Gaussian is independent of X; one bin is sufficient.
    constant = np.ones((n_state, 1))
    output = {}
    for model, (value, extent) in initial_models(x).items():
        repeat = followup_bins(value, extent, n_obs)
        model_rows = {}
        for n_msg in MESSAGE_COUNTS:
            thresholds = np.linspace(*extent, n_msg + 1)[1:-1]
            encoded = gaussian_bins(value, TAU, thresholds) * prior[:, None]
            row = {}
            for action, likelihood in (("constant", constant), ("repeat_quotient", repeat),
                                       ("identity", identity)):
                row[action] = sum(cell_risk(x, w, likelihood) for w in encoded.T)
            require(row["constant"] + 1e-13 >= max(row["identity"], row["repeat_quotient"]),
                    "free follow-up cannot hurt")
            require(row["identity"] < 0.002, "identity follow-up localization")
            if model == "bi_lipschitz":
                require(abs(row["identity"] - row["repeat_quotient"]) < 1e-14,
                        "same Gaussian experiment")
            model_rows[str(n_msg)] = row
        for action in ("constant", "repeat_quotient", "identity"):
            sequence = [model_rows[str(n)][action] for n in MESSAGE_COUNTS]
            require(max(np.diff(sequence)) < 1e-13, "nested threshold refinement")
        require(abs(model_rows["1"]["constant"] - (1 - n_state**-2) / 12) < 1e-14,
                "no-information uniform grid variance")
        if model == "cosine_four_branches":
            require(abs(model_rows["8"]["repeat_quotient"] - (1 - n_state**-2) / 12) < 1e-13,
                    "reflection symmetry keeps the posterior mean at 1/2")
        elif model == "modulo_four_branches":
            # X = (J+u)/4; J uniform on {0,1,2,3} independent of u.
            require(model_rows["8"]["repeat_quotient"] >= 5/64 - 1e-13,
                    "uniform modulo branch variance")
        elif model == "two_clipping_plateaus":
            # Two invisible length-1/4 intervals, using their exact grid variances.
            grid_plateau_floor = 2 * 0.25 * (0.25**2 - n_state**-2) / 12
            require(model_rows["8"]["repeat_quotient"] >= grid_plateau_floor - 1e-13,
                    "clipping-plateau floor")
        output[model] = model_rows
    return output


def shared_action_check():
    # An explicit fixed encoder. Minimize the two-action risk per message,
    # then independently enumerate every action tuple for this encoder.
    x = (np.arange(32) + 0.5) / 32
    encoded = gaussian_bins(x, TAU, [0.5]) / x.size
    means = (np.minimum(x, 0.5), np.maximum(x - 0.5, 0))
    likelihoods = [followup_bins(mu, (0, 0.5), 64) for mu in means]
    costs = np.array([[cell_risk(x, w, a, check_pairs=True) for a in likelihoods]
                      for w in encoded.T])
    selected = costs.argmin(axis=1).tolist()
    best_adaptive = costs.min(axis=1).sum()
    best_fixed = costs.sum(axis=0).min()
    enumerated = min(costs[0, i] + costs[1, j] for i in range(2) for j in range(2))
    require(abs(best_adaptive - enumerated) < 1e-14 and selected == [0, 1]
            and best_adaptive < 0.25 * best_fixed, "shared-action minimization")
    return {"state_midpoints": x.size, "interior_followup_bins": 64,
            "followup_means": ["min(x,0.5)", "max(x-0.5,0)"],
            "selected_action_per_message": selected, "cell_action_costs": costs.tolist(),
            "best_fixed_action_mse": best_fixed, "best_message_action_mse": best_adaptive}


def exhaustive_binary_codes():
    """Finite design check: enumerate every binary code up to message relabeling."""
    x = (np.arange(32) + 0.5) / 32
    action_means = (np.minimum(x, 0.5), np.maximum(x - 0.5, 0), x)
    actions = [followup_bins(mu, extent, 32)
               for mu, extent in zip(action_means, ((0, 0.5), (0, 0.5), (0, 1)))]
    result = {}
    for model, (value, extent) in initial_models(x).items():
        gaussian_symbols = gaussian_bins(value, TAU, np.linspace(*extent, 7)[1:-1]) / len(x)
        full_symbol_risk = sum(min(cell_risk(x, w, a) for a in actions)
                               for w in gaussian_symbols.T)
        threshold_risk = None
        policies = []
        for remaining_bits in product(range(2), repeat=5):
            code = (0,) + remaining_bits
            code_cells = np.asarray(code)
            costs = []
            for label in range(2):
                mass = gaussian_symbols[:, code_cells == label].sum(axis=1)
                costs.append([cell_risk(x, mass, a) for a in actions])
            risk = sum(min(row) for row in costs)
            if code == (0, 0, 0, 1, 1, 1):
                threshold_risk = risk
            policies.append((risk, code, costs))
        best_risk = min(row[0] for row in policies)
        # Break numerical ties lexicographically, including reflected codes.
        _, code, costs = next(row for row in policies if row[0] <= best_risk + 1e-13)
        chosen_actions = [next(i for i, c in enumerate(row) if c <= min(row) + 1e-13)
                          for row in costs]
        require(full_symbol_risk - 1e-14 <= best_risk <= threshold_risk + 1e-14,
                "full-symbol and feasible-threshold design bounds")
        result[model] = {"best_binary_risk": best_risk,
                         "encoder_by_increasing_symbol": list(code),
                         "selected_action_per_message": chosen_actions,
                         "middle_threshold_risk": threshold_risk,
                         "full_six_symbol_risk": full_symbol_risk}
    require(result["bi_lipschitz"]["best_binary_risk"]
            < result["bi_lipschitz"]["middle_threshold_risk"] - 1e-5,
            "non-threshold encoding with informative follow-up")
    return {"state_midpoints": x.size, "interior_followup_bins": 32,
            "initial_observation_symbols": 6, "binary_codes_up_to_label_exchange": 32,
            "followup_means": ["min(x,0.5)", "max(x-0.5,0)", "x"],
            "risks": result}


def rotated_return_risk(c, sd):
    """Continuous-prior Bayes risk from Y=frac(X+c)+sd*Z and one message."""
    def normal_mass(left, right):
        if left > 0:
            return ndtr(-left) - ndtr(-right)
        return ndtr(right) - ndtr(left)

    def squared_mean_density(y):
        # U=frac(X+c) is uniform and X=U-c+1{U<c} almost surely.
        left, cut, right = -y / sd, (c - y) / sd, (1 - y) / sd
        density = normal_mass(left, right)
        correction = sd * (math.exp(-left**2 / 2) - math.exp(-right**2 / 2)) / math.sqrt(2 * np.pi)
        first_moment = (y - c) * density + correction + normal_mass(left, cut)
        return first_moment**2 / density

    # Outside these limits, the omitted integral is at most 2*Phi(-10)
    # since 0 <= E[X|Y] <= 1 and U ranges in [0,1].
    square, estimated_error = quad(squared_mean_density, -10 * sd, 1 + 10 * sd,
                                   points=[0, c, 1], epsabs=2e-13, epsrel=2e-13)
    require(estimated_error < 2e-12, "swapped-channel quadrature precision")
    return 1/3 - square


def identical_distance_swap():
    rows = []
    for s in (1/8, 1/16, 1/32):
        c = s**3
        states = np.unique(np.r_[np.linspace(0, 1, 65), 1-2*c, 1-c, 1-c/2])
        small_shift = np.mod(states + c, 1)
        half_shift = np.mod(states + 0.5, 1)
        def distances(initial, future):
            return (np.subtract.outer(initial, initial) / s)**2 + (np.subtract.outer(future, future) / s)**2
        require(np.array_equal(distances(small_shift, half_shift), distances(half_shift, small_shift)),
                "swapping equally noisy raw coordinates preserves all tested pair distances")
        hard = rotated_return_risk(0.5, s)
        easy = rotated_return_risk(c, s)
        hard_lower = (9/16) * ndtr(-1) * s
        easy_upper = s**2 + c
        require(hard >= hard_lower - 2e-12 and easy <= easy_upper + 2e-12 and easy_upper <= 2*s**2,
                "swapped raw channels have different integrated risks")
        rows.append({"sigma_equals_tau": s, "small_shift": c, "tested_state_count": len(states),
                     "half_shift_followup_mse": hard, "half_shift_lower_bound": hard_lower,
                     "small_shift_followup_mse": easy, "small_shift_upper_bound": easy_upper,
                     "risk_ratio": hard / easy})
    require(all(b["risk_ratio"] > a["risk_ratio"] for a, b in zip(rows, rows[1:])),
            "risk ratio increases on the tested noise scales")
    return {"prior": "continuous uniform on [0,1]", "target": "x", "message_count": 1,
            "method": "analytic posterior first moment, adaptive 1-D continuous-output integration",
            "omitted_tail_bound": 2 * ndtr(-10), "rows": rows}


def calculate():
    coarse, fine = [risks_for_grid(*grid) for grid in GRIDS]
    differences = {
        model: max(abs(fine[model][n][a] - coarse[model][n][a])
                   for n in fine[model] for a in fine[model][n])
        for model in fine
    }
    require(max(differences.values()) < 5e-5, "grid refinement exceeded declared tolerance")
    return {
        "phase": phase_checks(),
        "m5": {
            "quantity": "achieved Bayes MSE of the posterior mean for a fixed threshold encoder",
            "prior_and_target": "uniform midpoint grid on [0,1], T(x)=x",
            "initial_means": {"bi_lipschitz": "x", "cosine_four_branches": "cos(4*pi*x)",
                              "two_clipping_plateaus": "clip(x,0.25,0.75)",
                              "modulo_four_branches": "frac(4*x)"},
            "tau": TAU, "sigma": SIGMA, "message_counts": list(MESSAGE_COUNTS),
            "message_thresholds": "equal spacing in the range of the initial mean; two open tails",
            "followup_means": {"constant": "0", "repeat_quotient": "psi(x)", "identity": "x"},
            "grids_states_and_interior_followup_bins": [list(g) for g in GRIDS],
            "followup_edges": "uniform on [min_mean-8*sigma,max_mean+8*sigma], plus two tails",
            "fine_grid_risks": fine, "max_abs_change_on_refinement_by_model": differences,
            "adaptive_two_action_example": shared_action_check(),
            "finite_binary_encoder_search": exhaustive_binary_codes(),
            "identical_distance_swap": identical_distance_swap(),
        },
    }


def canonicalize(obj):
    if isinstance(obj, dict):
        return {k: canonicalize(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [canonicalize(v) for v in obj]
    if isinstance(obj, (float, np.floating)):
        require(math.isfinite(obj), "non-finite result")
        return float(format(obj, ".12g"))
    return obj


def compare(expected, actual, key="results"):
    if isinstance(actual, dict):
        require(isinstance(expected, dict) and expected.keys() == actual.keys(), key)
        for name in actual:
            compare(expected[name], actual[name], f"{key}.{name}")
    elif isinstance(actual, list):
        require(isinstance(expected, list) and len(expected) == len(actual), key)
        for index, (saved, new) in enumerate(zip(expected, actual)):
            compare(saved, new, f"{key}[{index}]")
    elif isinstance(actual, float):
        require(isinstance(expected, (int, float))
                and math.isclose(expected, actual, rel_tol=5e-10, abs_tol=2e-12), key)
    else:
        require(expected == actual, key)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="recompute and compare without writing")
    mode.add_argument("--write-results", action="store_true", help="regenerate results.json")
    args = parser.parse_args()
    actual = canonicalize(calculate())
    target = Path(__file__).with_name("results.json")
    if args.check:
        compare(json.loads(target.read_text(encoding="utf-8")), actual)
        print("PASS: phase identities, four channel models, risk identities, shared actions, reference values")
    else:
        target.write_text(json.dumps(actual, indent=2, ensure_ascii=False, allow_nan=False) + "\n",
                          encoding="utf-8", newline="\n")
        print("Wrote results.json")


if __name__ == "__main__":
    main()
