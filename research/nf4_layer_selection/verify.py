"""Run the CPU witnesses. Use --check for a read-only comparison with results.json."""

import argparse
import json
import math
import os
from pathlib import Path

# Small linear solves run faster on one thread and have less reduction variability.
for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np


READ_VARIANCE = 0.5
E = np.array([1.0, 0.0])
P_E = np.outer(E, E)
IDENTITY = np.eye(2)


def targets(sign):
    return np.array([1.0, sign]) / math.sqrt(2)


def operations(site, sign, flag, angle, cycles):
    """List maps in temporal order. The final projector is common to both sites."""
    if site == "late":
        return [P_E]
    u = targets(sign)
    k = np.array([math.cos(flag * angle), math.sin(flag * angle)])
    return [np.outer(u, u), P_E] + [np.outer(k, k), P_E] * cycles + [P_E]


def read_row(site, sign, flag, angle, cycles):
    product = IDENTITY
    for matrix in operations(site, sign, flag, angle, cycles):
        product = matrix @ product
    return E @ product


def matrix_gain(site, variance, angle, cycles):
    gains = []
    for sign in (-1, 1):
        for flag in (0, 1):
            cross = IDENTITY
            second = IDENTITY
            for j, matrix in enumerate(operations(site, sign, flag, angle, cycles)):
                cross = matrix @ cross
                second = matrix @ second @ matrix.T
                if site == "early" and j == 0:
                    second *= 1 + variance
            cov = E @ cross @ targets(sign)
            gains.append(cov**2 / (E @ second @ E + READ_VARIANCE))
    return float(np.mean(gains))


def early_gain(variance, q):
    offset = 2 * READ_VARIANCE
    return 0.5 * (1 / (1 + variance + offset) + q / ((1 + variance) * q + offset))


def critical_variance(q):
    # Rationalized root of 1/y + 1/(y+2N(1/q-1)) = 1/(1+N), y=1+v+2N.
    n = READ_VARIANCE
    if q == 0:
        return -n
    x = n * (1 / q - 1)
    return -n + (1 + n) ** 2 / (math.hypot(x, 1 + n) + x)


def phase_diagram():
    cycles = 3
    variances = (0.0, 0.25, 0.5, 0.75, 1.0, 1.25)
    rows = []
    max_error = 0.0
    late = 1 / (2 * (1 + READ_VARIANCE))
    for degrees in (0, 5, 15, 30, 45):
        angle = math.radians(degrees)
        q = math.cos(angle) ** (4 * cycles)
        boundary = critical_variance(q)
        assert math.isclose(early_gain(boundary, q), late, abs_tol=1e-12)
        gains, winners = [], []
        for variance in variances:
            early_matrix = matrix_gain("early", variance, angle, cycles)
            late_matrix = matrix_gain("late", variance, angle, cycles)
            max_error = max(max_error, abs(early_matrix - early_gain(variance, q)),
                            abs(late_matrix - late))
            label = "tie" if abs(early_matrix - late_matrix) < 1e-12 else (
                "early" if early_matrix > late_matrix else "late")
            predicted = "tie" if abs(variance - boundary) < 1e-12 else (
                "early" if variance < boundary else "late")
            assert label == predicted
            gains.append(early_matrix)
            winners.append(label)
        rows.append(dict(angle_degrees=degrees, squared_gain=q, critical_v=boundary,
                         early_gains=gains, winners=winners))
    qcrit = 2 * READ_VARIANCE**2 / (1 + 2 * READ_VARIANCE + 2 * READ_VARIANCE**2)
    first_late = math.floor(math.log(qcrit) / (4 * math.log(math.cos(math.pi / 6)))) + 1
    assert first_late == 3 and max_error < 1e-12
    assert matrix_gain("early", 0, math.pi / 6, first_late - 1) > late
    assert matrix_gain("early", 0, math.pi / 6, first_late) < late
    return dict(read_variance=READ_VARIANCE, cycles=cycles, v_grid=variances, rows=rows,
                late_gain=late, q_critical_at_v_zero=qcrit,
                critical_angle_degrees=math.degrees(math.acos(qcrit ** (1 / (4 * cycles)))),
                first_strictly_late_cycle_at_30_degrees_v_zero=first_late,
                matrix_formula_check="absolute error < 1e-12")


def token_probs(history, displacement):
    base = 0.15 + 0.25 * sum(2 * bit - 1 for bit in history)
    p = 1 / (1 + math.exp(-base - displacement))
    return np.array([1 - p, p])


def joint_kl(displacement, length=3):
    """Enumerate binary histories under the reference law; no token sampling."""
    def visit(history, probability):
        step = len(history)
        if step == length:
            return 0.0
        reference = token_probs(history, 0.0)
        adapted = token_probs(history, displacement * 0.8**step)
        contribution = probability * (reference @ np.log(reference / adapted))
        for bit, p in enumerate(reference):
            contribution += visit(history + (bit,), probability * p)
        return contribution

    return visit((), 1.0)


def cross_validated_channel_risks(angle, cycles):
    # Two independent folds, common words, latent vectors and read noise across pairs.
    rng = np.random.Generator(np.random.PCG64(45200))
    size = 16384
    folds = []
    sites = ("early", "late")
    for _ in range(2):
        x = rng.standard_normal((size, 2))
        words = rng.integers(4, size=size)
        noise = math.sqrt(READ_VARIANCE) * rng.standard_normal(size)
        ys = {site: np.empty(size) for site in sites}
        t = np.empty(size)
        for word in range(4):
            sign, flag = 2 * (word // 2) - 1, word % 2
            mask = words == word
            t[mask] = x[mask] @ targets(sign)
            for site in sites:
                row = read_row(site, sign, flag, angle, cycles)
                ys[site][mask] = x[mask] @ row + noise[mask]
        folds.append((words, t, ys))
    risks = {}
    for site in sites:
        errors = []
        for fit_index, eval_index in ((0, 1), (1, 0)):
            words, t, ys = folds[fit_index]
            eval_words, eval_t, eval_ys = folds[eval_index]
            z = np.empty(4)
            for word in range(4):
                mask = words == word
                y = ys[site][mask]
                z[word] = (y @ t[mask]) / (y @ y)
            errors.append(float(np.mean((eval_t - z[eval_words] * eval_ys[site]) ** 2)))
        risks[site] = dict(twofold_risk=np.mean(errors),
                           optimal_linear_risk=1 - matrix_gain(site, 0, angle, cycles))
    assert risks["early"]["twofold_risk"] > risks["late"]["twofold_risk"]
    return dict(seed=45200, fold_size=size, sites=risks)


def prefix_gate():
    angle, cycles = math.pi / 6, 6
    adapters = {"identity": IDENTITY, "zero": np.zeros((2, 2)),
                "quarter_turn": np.array([[0.0, -1.0], [1.0, 0.0]])}
    report = {}
    for site in ("early", "late"):
        text_kl, reference_drift, rounding_drift = {}, [], []
        for name, adapter in adapters.items():
            kls = []
            for sign in (-1, 1):
                for flag in (0, 1):
                    row = read_row(site, sign, flag, angle, cycles)
                    pristine = read_row(site, sign, flag, 0.0, cycles)
                    # Nonzero dummy payload on text deliberately exercises the zero gate.
                    text_write = 0.0 * (adapter @ np.array([1.0, 2.0]))
                    kls.append(joint_kl(float(row @ text_write)))
                    if name == "identity":
                        # E[xx^T]=I at the prefix. No further writes at question tokens.
                        # E of mean squared displacement of the three binary log-odds.
                        mean_decay_sq = np.mean([0.8 ** (2 * j) for j in range(3)])
                        reference_drift.append(mean_decay_sq * np.linalg.norm(row @ adapter) ** 2)
                        rounding_drift.append(mean_decay_sq * np.linalg.norm((row - pristine) @ adapter) ** 2)
            text_kl[name] = max(kls)
            assert text_kl[name] == 0.0
        report[site] = dict(pure_text_sequence_kl_max_over_words=text_kl,
                            prefix_disabled_to_identity_logodds_mse=np.mean(reference_drift),
                            full_precision_to_rounded_identity_logodds_mse=np.mean(rounding_drift))
    assert 0 < report["early"]["prefix_disabled_to_identity_logodds_mse"] < report["late"]["prefix_disabled_to_identity_logodds_mse"]
    assert report["early"]["full_precision_to_rounded_identity_logodds_mse"] > 0
    assert report["late"]["full_precision_to_rounded_identity_logodds_mse"] == 0
    return dict(angle_degrees=30, cycles=cycles, text_length=3, question_length=3,
                question_state_decay=0.8, sites=report,
                cross_validation=cross_validated_channel_risks(angle, cycles))


PAIRS = ((0, 1), (1, 4), (2, 4), (3, 4))
WIDTHS = (64, 512, 2048)
N_FIT, N_EVAL = 8, 56
AMPLITUDE, RIDGE, ALPHA = 0.2, 0.25, 0.05


def choose_plugin(scores):
    """Break numerical ties in the fixed PAIRS order; an interpolating null scores 1."""
    return next(i for i, score in enumerate(scores) if max(scores) - score <= 1e-10)


def projection_inflation():
    """Conditional trace law at three widths, using shared independent label draws."""
    n, draws, seed, tolerance = 128, 1024, 81300, 0.01
    rng = np.random.Generator(np.random.PCG64(seed))
    labels = rng.choice([-1.0, 1.0], size=(n, draws))
    rows = []
    for pair, p in zip(PAIRS[1:], WIDTHS):
        features = rng.standard_normal((n, p))
        rank = min(n, p)
        basis, upper = np.linalg.qr(features, mode="reduced")
        assert np.linalg.matrix_rank(upper[:, :rank]) == rank
        trace = float(np.sum(basis**2))
        projected = basis.T @ labels
        empirical_gain = float(np.mean(np.sum(projected**2, axis=0) / n))
        assert abs(trace - rank) < 1e-10 and abs(empirical_gain - rank / n) < tolerance
        rows.append(dict(pair=pair, p=p, rank=rank, projection_trace=trace,
                         expected_gain=rank / n, empirical_mean_gain=empirical_gain))
    return dict(seed=seed, n_dev=n, shared_rademacher_label_draws=draws,
                fixed_gaussian_designs=len(WIDTHS), absolute_tolerance=tolerance, rows=rows)


def selection_trial(seed):
    """Fit rank-one adapters using the equivalent ridge problem in beta.

    For beta != 0 take the adapter row B=beta.T/||beta|| and scalar decoder
    z=||beta||. This realizes every beta, obeys ||B||<=1 and minimizes the
    decoder penalty for that beta. At beta=0 use B=z=0.
    """
    rng = np.random.Generator(np.random.PCG64(seed))
    n = N_FIT + N_EVAL
    # One target per example is shared by all four candidate pairs. Each null
    # source has its own independent feature matrix and has zero population gain.
    target = rng.choice([-1.0, 1.0], size=n)
    e = rng.choice([-1.0, 1.0], size=n)
    clean = target * (1 + AMPLITUDE * e)
    x, t = clean[:N_FIT], target[:N_FIT]
    k = (x @ t) / (x @ x + N_FIT * RIDGE)
    f = k * clean[N_FIT:]
    clean_opt = 1 / (1 + AMPLITUDE**2)
    log_tail = math.log(2 * len(PAIRS) / ALPHA)
    rows = [dict(pair=PAIRS[0], site="signal", p=1, oracle_gain=clean_opt,
                 plugin_gain=(clean @ target) ** 2 / (n * (clean @ clean)),
                 split_gain=np.mean(2 * target[N_FIT:] * f - f**2),
                 conditional_gain=2 * k - (1 + AMPLITUDE**2) * k**2,
                 epsilon=abs(2 * AMPLITUDE * k * (1 - k)) * math.sqrt(2 * log_tail / N_EVAL),
                 coefficient_norm=abs(k))]
    for pair, p in zip(PAIRS[1:], WIDTHS):
        features = rng.standard_normal((n, p))
        # Full-fold minimum-norm fit: X.T=QR, hence X Q R^{-T}t=t.
        basis, upper = np.linalg.qr(features.T, mode="reduced")
        beta_in = basis @ np.linalg.solve(upper.T, target)
        fitted = features @ beta_in
        plugin = np.mean(2 * target * fitted - fitted**2)
        assert np.max(np.abs(fitted - target)) < 1e-7 and abs(plugin - 1) < 1e-10
        train = features[:N_FIT]
        beta = train.T @ np.linalg.solve(train @ train.T + N_FIT * RIDGE * np.eye(N_FIT), t)
        f = features[N_FIT:] @ beta
        u = float(np.linalg.norm(beta))
        # Conditional centered null score has sub-gamma parameters
        # variance factor 2u^4+4u^2, scale 2u^2 (see THEORY.md).
        epsilon = (2 * math.sqrt((u**4 + 2 * u**2) * log_tail / N_EVAL)
                   + 2 * u**2 * log_tail / N_EVAL)
        rows.append(dict(pair=pair, site="noise", p=p, oracle_gain=0.0, plugin_gain=plugin,
                         split_gain=np.mean(2 * target[N_FIT:] * f - f**2),
                         conditional_gain=-u**2, epsilon=epsilon, coefficient_norm=u))

    plug = choose_plugin([row["plugin_gain"] for row in rows])
    split = int(np.argmax([row["split_gain"] for row in rows]))
    epsilon = max(row["epsilon"] for row in rows)
    max_error = max(abs(row["split_gain"] - row["conditional_gain"]) for row in rows)
    gap = clean_opt - rows[0]["conditional_gain"]
    regret = clean_opt - rows[split]["oracle_gain"]
    return dict(seed=seed, candidates=rows, plugin_choice=PAIRS[plug], split_choice=PAIRS[split],
                plugin_oracle_regret=clean_opt - rows[plug]["oracle_gain"],
                split_oracle_regret=regret, uniform_epsilon=epsilon,
                max_abs_split_to_conditional_error=max_error, clean_fit_gap=gap,
                oracle_regret_upper_bound=2 * epsilon + gap,
                all_site_confidence_events=all(abs(row["split_gain"] - row["conditional_gain"])
                                               <= row["epsilon"] for row in rows))


def spurious_selection():
    first_seed = 39100
    trials = [selection_trial(seed) for seed in range(first_seed, first_seed + 24)]
    primary = trials[0]
    plugin_noise = sum(row["plugin_choice"] != PAIRS[0] for row in trials)
    split_signal = sum(row["split_choice"] == PAIRS[0] for row in trials)
    assert plugin_noise == len(trials) and split_signal == len(trials)
    assert primary["all_site_confidence_events"]
    assert primary["split_oracle_regret"] <= primary["oracle_regret_upper_bound"]
    assert primary["oracle_regret_upper_bound"] < primary["plugin_oracle_regret"]
    return dict(n_dev=N_FIT + N_EVAL, n_fit=N_FIT, n_eval=N_EVAL, ridge_lambda=RIDGE,
                alpha=ALPHA, signal_amplitude=AMPLITUDE, target_variance=1.0,
                true_optimal_pair=PAIRS[0], null_widths=WIDTHS,
                plugin_tie_rule="first pair within 1e-10 of maximum",
                split_tie_rule="first maximizer", seed_start=first_seed,
                trials=len(trials), plugin_selected_noise_count=plugin_noise,
                split_selected_signal_count=split_signal,
                simultaneous_site_bound_count=sum(r["all_site_confidence_events"] for r in trials),
                first_trial=primary)


def rounded(value):
    if isinstance(value, dict):
        return {key: rounded(val) for key, val in value.items()}
    if isinstance(value, (list, tuple)):
        return [rounded(val) for val in value]
    if isinstance(value, (float, np.floating)):
        return round(float(value), 9)
    if isinstance(value, np.bool_):
        return bool(value)
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="recompute and check without writing")
    args = parser.parse_args()
    results = rounded(dict(phase=phase_diagram(), prefix_gate=prefix_gate(),
                           projection_inflation=projection_inflation(),
                           split_selection=spurious_selection()))
    path = Path(__file__).with_name("results.json")
    if args.check:
        if json.loads(path.read_text(encoding="utf-8")) != results:
            raise SystemExit("Verification failed: results differ from results.json")
        print("PASS: all witnesses match results.json (9 decimal places)")
    else:
        path.write_text(json.dumps(results, indent=2, allow_nan=False) + "\n", encoding="utf-8")
        print("Wrote results.json")


if __name__ == "__main__":
    main()
