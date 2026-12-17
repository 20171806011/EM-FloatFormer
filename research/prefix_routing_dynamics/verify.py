"""Reproduce the prefix-routing witnesses on CPU with NumPy.

Run python verify.py from any directory to write results.json; use --check
to compare a fresh run to the committed results without writing.
"""
import argparse
import itertools
import json
import math
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np


def step(state, key, value=0.0, alpha=1.0, beta=1.0):
    """Rowwise Gated-DeltaNet update with normalized key."""
    assert np.isclose(key @ key, 1)
    projected = state @ key
    return alpha * state + beta * (np.asarray(value) - alpha * projected)[..., None] * key


def projector(key):
    return np.eye(len(key)) - np.outer(key, key)


def bernoulli_kl(logit_p, logit_q):
    p = 1 / (1 + math.exp(-logit_p))
    return float(p * (logit_p - logit_q)
                 + np.logaddexp(0, logit_q) - np.logaddexp(0, logit_p))


def erasure():
    sigma = 0.1
    angles = (math.atan2(3, 4), math.atan2(4, 3))
    e1, e2 = np.eye(2)
    keys = [np.array([-math.sin(a), math.cos(a)]) for a in angles]
    commutators = [np.linalg.norm(projector(k) @ projector(e2)
                                   - projector(e2) @ projector(k), 2) for k in keys]
    rows = []
    for cycles in (1, 2, 4, 8, 16, 32):
        snrs, all_logits = [], []
        # Shallow feature 1 injects eta into the token's angle coordinate.
        # The prefix-only arm masks all post-prefix and pure-text positions.
        for injection, mask in ((0, 1), (1, 1), (1, 0)):
            angle = angles[0] + injection * mask * (angles[1] - angles[0])
            key = np.array([-math.sin(angle), math.cos(angle)])
            state = step(np.zeros(2), e1, 1.0)
            for _ in range(cycles):
                state = step(step(state, key), e2)
            gain = state @ e1
            assert math.isclose(gain, math.cos(angle) ** (2 * cycles), rel_tol=1e-12)
            snrs.append((gain / sigma) ** 2)
            text_state = np.zeros(2)
            logits = []
            for _ in range(cycles):
                for k, v, query in ((e1, 0, 0 * e1), (e2, 0, 0 * e1), (key, 1, e1)):
                    text_state = step(text_state, k, v)
                    logits.append(float(text_state @ query))
            all_logits.append(logits)
        kl = sum(bernoulli_kl(p, q) for p, q in zip(all_logits[0], all_logits[1]))
        gated = sum(bernoulli_kl(p, q) for p, q in zip(all_logits[0], all_logits[2]))
        exact = cycles * bernoulli_kl(-math.sin(angles[0]), -math.sin(angles[1]))
        assert snrs[1] < snrs[0] and math.isclose(kl, exact, rel_tol=1e-10)
        assert gated == 0.0 and snrs[2] == snrs[0]
        rows.append(dict(cycles=cycles, physical_question_steps=2 * cycles,
                         text_steps=3 * cycles, base_snr=snrs[0], ungated_snr=snrs[1],
                         text_joint_kl_nat=kl, prefix_only_text_kl_nat=gated,
                         prefix_only_snr=snrs[2]))
    return dict(angle_rad=angles, key_commutator_spectral_norm=commutators,
                read_noise_std=sigma, curves=rows)


def prefix_ledger(n):
    dimension = 2 * n + 1
    indexes = np.repeat(np.arange(n), 2)
    signs = np.tile([-1, 1], n)
    ledger = np.zeros((2 * n, dimension))
    for row, (index, sign) in enumerate(zip(indexes, signs)):
        key = np.zeros(dimension)
        key[2 * index:2 * index + 2] = [1 / math.sqrt(5), -2 / math.sqrt(5)]
        ledger[row] = step(ledger[row], key, sign * math.sqrt(5))
    return ledger, indexes, signs


def fit_scalar(features, labels):
    flat = np.ravel(features)
    denominator = flat @ flat
    if denominator == 0:
        return 0.0
    return float(flat @ np.ravel(labels) / denominator)


def static_panel(n):
    state, indexes, signs = prefix_ledger(n)
    axes = np.eye(state.shape[1])
    observed, replay, truth, held_out = [], [], [], []
    for j in range(n):
        answers = step(state, axes[-1]) @ axes[2 * j]
        summary_answers = signs * (indexes == j)
        for row, index in enumerate(indexes):
            observed.append(answers[row])
            replay.append(summary_answers[row])
            truth.append(summary_answers[row])
            held_out.append((index + j) % 3 == 0)
    truth = np.array(truth)
    test = np.array(held_out)
    result = {}
    for method, raw in [('prefix', observed), ('terminal', replay)]:
        raw = np.array(raw)
        gain = fit_scalar(raw[~test], truth[~test])
        error = np.max(np.abs(gain * raw[test] - truth[test]))
        result[method] = dict(fitted_gain=gain, max_test_error=float(error),
                              test_accuracy=float(np.mean(np.rint(gain * raw[test]) == truth[test])))
        assert error < 1e-12
    return dict(n=n, train_cases=int(sum(~test)), test_cases=int(sum(test)),
                target="ternary signed coordinate s*1[i=j]", methods=result)


def empirical_bayes_accuracy(keys, labels):
    fibers = defaultdict(Counter)
    for key, label in zip(keys, labels):
        fibers[key][int(label)] += 1
    return sum(max(counts.values()) for counts in fibers.values()) / len(labels)


def order_panel(n=6):
    initial, indexes, signs = prefix_ledger(n)
    basis = np.eye(initial.shape[1])
    query = basis[:-1:2].sum(axis=0)
    raw, targets, test_flags, shallow, partial, replay = [], [], [], [], [], []
    for word in itertools.product((0, 1), repeat=n):
        state = initial.copy()
        for j, bit in enumerate(word):
            a = basis[2 * j + 1]
            b = (basis[2 * j] - a) / math.sqrt(2)
            first, second = (b, a) if bit else (a, b)
            state = step(step(state, first), second)
        outputs = step(state, basis[-1]) @ query
        for row, (index, sign) in enumerate(zip(indexes, signs)):
            label = sign * (1 - 2 * word[index])
            assert np.isclose(outputs[row], 0.5 * label)
            targets.append(label)
            test_flags.append(sum(word) % 2 == 1)
            shallow.append((index, sign))
            partial.append((index, sign, *word[:2]))
            raw.append(outputs[row])
            replay.append(sign * (1 - 2 * word[index]))
    labels = np.array(targets)
    test = np.array(test_flags)
    only_test = lambda seq: [v for v, flag in zip(seq, test_flags) if flag]
    methods = {}
    # One scalar per model. By linearity the prefix coefficient acts on the
    # value write. Terminal gets the entire physical prefix statistic (i,s).
    for name, vector in [('prefix', raw), ('terminal', [s for _, s in shallow]),
                         ('terminal_full_question_control', replay)]:
        vector = np.array(vector)
        gain = fit_scalar(vector[~test], labels[~test])
        accuracy = float(np.mean(np.where(gain * vector[test] >= 0, 1, -1) == labels[test]))
        methods[name] = dict(fitted_gain=gain, test_accuracy=accuracy)
    blind_oracle = empirical_bayes_accuracy(only_test(shallow), labels[test])
    partial_oracle = empirical_bayes_accuracy(only_test(partial), labels[test])
    assert methods['prefix']['test_accuracy'] == methods['terminal_full_question_control']['test_accuracy'] == 1
    assert methods['terminal']['test_accuracy'] == blind_oracle == 0.5
    assert np.isclose(partial_oracle, 0.5 + 1 / n)
    return dict(n=n, state_coordinates=2 * n + 1, test_split="odd Hamming parity of complete word",
                train_words=2 ** (n - 1), test_words=2 ** (n - 1), train_cases=int(sum(~test)),
                test_cases=int(sum(test)), fitted_parameters_per_method=1, methods=methods,
                terminal_test_oracle_accuracy=blind_oracle,
                terminal_test_oracle_with_first_two_word_bits=partial_oracle,
                query_steps=2 * n + 1, block_commutator_spectral_norm=0.5)


def sample_panel(n=4):
    """Exact expected risks, summing all training-channel histories of length m."""
    ledger, indexes, signs = prefix_ledger(n)
    basis = np.eye(ledger.shape[1])
    for j in range(n):
        a = basis[2 * j + 1]
        b = (basis[2 * j] - a) / math.sqrt(2)
        row = ledger[(indexes == j) & (signs == 1)][0]
        for code, common_sign in itertools.product((0, 1), (-1, 1)):
            labels = []
            for mask in (0, 1):
                word = code ^ mask
                first, second = (b, a) if word else (a, b)
                gain = step(step(row, first), second) @ basis[2 * j]
                labels.append(int(common_sign * np.sign(gain)))
                assert labels[-1] == common_sign * (1 - 2 * word)
            assert sum(labels) == 0
    curve = []
    for m in range(7):
        missed = sum(n - len(set(history)) for history in itertools.product(range(n), repeat=m))
        terminal_risk = missed / (2 * n ** (m + 1))
        assert math.isclose(terminal_risk, 0.5 * (1 - 1 / n) ** m)
        curve.append(dict(labels=m, prefix_error=0.5 if m == 0 else 0.0,
                          terminal_error=terminal_risk))
    return dict(channels=n, risk="uniform prior and independent uniform train/test channels",
                terminal_observation="channel and order bit XOR fixed unknown channel mask",
                prefix_observation="order-sensitive routed state", curves=curve)


def sphere_slab(d, x):
    """J_d(x) = I_{min(1,x²)}(1/2,(d-2)/2), for a tangent sphere in R^(d-1)."""
    assert d >= 3 and x >= 0
    if x >= 1:
        return 1.0
    # I_y(a,b+1)-I_y(a,b) = y^a (1-y)^b / [b B(a,b)].
    # Start at the circle or two-sphere, then advance by two dimensions.
    survival = (1 - x) * (1 + x)
    if d % 2:
        value = 2 * math.asin(x) / math.pi
        increment = 2 * x * math.sqrt(survival) / math.pi
        base = 3
    else:
        value = x
        increment = x * survival / 2
        base = 4
    for dimension in range(base, d, 2):
        value += increment
        increment *= survival * (dimension - 1) / dimension
    return min(1.0, value)


def check_frequency(count, trials, probability):
    # A fixed-seed six-standard-error diagnostic, with one count of slack.
    if probability in (0, 1):
        assert count == trials * probability
        return
    assert abs(count - trials * probability) <= 1 + 6 * math.sqrt(
        trials * probability * (1 - probability)), (count, trials, probability)


def spherical_drift():
    trials, seed = 131072, 8101
    rng = np.random.Generator(np.random.PCG64(seed))
    rows = []
    for name, d, c, psi in (
        ("circle_clipped_endpoint", 3, -0.4, math.pi / 6),
        ("orthogonal", 16, 0.0, math.pi / 4),
        ("small_c_valley", 64, 0.02 / 8, math.pi / 4),
        ("near_valley_boundary", 262144, 0.999999 / 512, math.pi / 2),
    ):
        s = math.sqrt(1 - c*c)
        t = math.tan(psi / 2)
        r = abs(c) / s
        exact = (sphere_slab(d, r*t) + sphere_slab(d, r/t)) / 2
        # The other d-2 independent Gaussian coordinates enter the normalized
        # direction only through their squared norm. No beta-CDF sampler here.
        first = rng.standard_normal(trials)
        coordinate = first / np.sqrt(first**2 + rng.chisquare(d - 2, trials))
        drift = (math.cos(psi)*c + math.sin(psi)*s*coordinate)**2 - c*c
        count = int(np.count_nonzero(drift < 0))
        check_frequency(count, trials, exact)
        mean = math.sin(psi)**2 * (1 - d*c*c) / (d - 1)
        assert abs(drift.mean() - mean) <= 6 * drift.std(ddof=1) / math.sqrt(trials)
        rows.append(dict(case=name, d=d, c=c, psi=psi, expected_drift=mean,
                         sampled_mean_drift=float(drift.mean()), exact_improvement=exact,
                         improves=count, sampled_improvement=count/trials))
    limit = math.erf(1 / math.sqrt(2))
    assert rows[2]["exact_improvement"] < 0.03
    assert rows[3]["expected_drift"] > 0 and abs(rows[3]["exact_improvement"] - limit) < 2e-6
    return dict(seed=seed, trials_per_case=trials, gaussian_boundary_limit=limit, cases=rows)


def fresh_transport():
    """A3 on a fixed alternating, noncommuting suffix with fresh tangent draws."""
    d, trials, seed = 12, 4096, 8301
    psi, beta = math.pi / 4, 0.8
    rho = beta * (2 - beta)
    q = min(math.cos(psi)**2, math.sin(psi)**2 / (d-1))
    rng = np.random.Generator(np.random.PCG64(seed))
    e, a, b = np.eye(d)[:3]
    keys = (0.4*e + math.sqrt(0.84)*a, 0.25*e + math.sqrt(0.9375)*b)
    baseline = e.copy()
    states = np.tile(e, (trials, 1))
    perturbed_product = np.ones(trials)
    baseline_product, h_sum, variance = 1.0, 0.0, 0.0
    rows = []
    for token in range(1, 97):
        key = keys[(token-1) % 2]
        overlap = baseline @ key
        b_t = overlap**2 / (baseline @ baseline)
        factor = 1 - rho*b_t
        baseline_product *= factor
        baseline -= beta*overlap*key
        weight = rho / factor
        h_sum += weight*(q-b_t)
        variance += (weight*q)**2

        normals = rng.standard_normal((trials, d))
        normals -= np.einsum("ij,j->i", normals, key)[:, None]*key
        tangents = normals / np.linalg.norm(normals, axis=1)[:, None]
        rotated = math.cos(psi)*key + math.sin(psi)*tangents
        projections = np.einsum("ij,ij->i", states, rotated)
        incoming_energy = np.einsum("ij,ij->i", states, states)
        perturbed_product *= 1 - rho*projections**2/incoming_energy
        states -= beta*projections[:, None]*rotated

        if token in (8, 32, 96):
            r0 = float(baseline @ baseline)
            measured = np.einsum("ij,ij->i", states, states)
            assert math.isclose(r0, baseline_product, rel_tol=1e-13)
            np.testing.assert_allclose(measured, perturbed_product, rtol=1e-12, atol=0)
            assert h_sum > 0
            bound = math.exp(-h_sum**2 / (6*variance))
            count = int(np.count_nonzero(measured >= r0))
            assert count/trials <= bound + 6*math.sqrt(bound*(1-bound)/trials) + 1/trials
            rows.append(dict(tokens=token, baseline_retention=r0,
                             median_retention_ratio=float(np.median(measured/r0)),
                             matched_or_beat_baseline=count, observed_rate=count/trials,
                             H=float(h_sum), V=float(variance), upper_bound=bound))
    return dict(d=d, beta=beta, alpha=1, psi=psi, q=q, seed=seed, trials=trials,
                key_e_components=[0.4, 0.25], cases=rows)


def write_gain(z):
    return (1 + z / (1 + z*z)) / 2


def gradient_step():
    kappa, eta, noise_variance = 4.0, 0.0025, 0.25
    e, e2, e3 = np.eye(3)
    f = (e2 + e3) / math.sqrt(2)

    def rotated_key(z):
        return (f + kappa*z*e) / np.sqrt(1 + (kappa*z)**2)

    def amplitude(z, blocks, gated):
        suffix_key = rotated_key(0 if gated else z)
        block = projector(suffix_key) @ projector(e2) @ projector(e3)
        return write_gain(z) * (e @ np.linalg.matrix_power(block, blocks) @ e)

    def metrics(amp):
        return dict(amplitude=float(amp), snr=float(amp**2/noise_variance),
                    mse=float((1-amp)**2 + noise_variance))

    z = eta/2
    baseline = metrics(0.5)
    h = z / (1 + z*z)
    threshold = math.log1p(h) / math.log1p((kappa*z)**2)
    rows, losing = [], []
    for m in range(1, 65):
        gradients = {}
        updated = {}
        # Differentiate the full ordered path at zero by complex step. Both
        # the baseline objective and the resulting update are checked per arm.
        delta = 1e-20
        for name, gated_arm in (("ungated", False), ("gated", True)):
            assert metrics(amplitude(0, m, gated_arm)) == baseline
            loss = (1-amplitude(1j*delta, m, gated_arm))**2 + noise_variance
            gradients[name] = float(loss.imag / delta)
            next_z = -eta * gradients[name]
            assert next_z == z
            updated[name] = metrics(amplitude(next_z, m, gated_arm))
        ungated, gated = updated["ungated"], updated["gated"]
        exact = write_gain(z) / (1 + (kappa*z)**2)**m
        assert math.isclose(ungated["amplitude"], exact, rel_tol=3e-14)
        assert gated["amplitude"] == write_gain(z)
        assert (ungated["snr"] < baseline["snr"]) == (m > threshold)
        assert (ungated["mse"] > baseline["mse"]) == (m > threshold)
        assert gated["snr"] > baseline["snr"] and gated["mse"] < baseline["mse"]
        if m > threshold:
            losing.append(m)
        if m in (1, 49, 50, 64):
            rows.append(dict(blocks=m, suffix_tokens=3*m, gated=gated, ungated=ungated))
    assert min(losing) == math.floor(threshold) + 1 == 50

    # Reuse the actual clean-text state and query clock on both paths.
    text_tokens = 3*64 + 2
    kl = {}
    for name, text_z in (("ungated", z), ("gated", 0)):
        state, total = np.zeros(3), 0.0
        for token in range(1, text_tokens+1):
            state = step(state, rotated_key(text_z), value=1.0)
            logit = state @ e if token % 3 == 0 else 0.0
            total += bernoulli_kl(0, logit)
        kl[name] = total
    y = kappa*z / math.sqrt(1 + (kappa*z)**2)
    per_cycle = math.log1p(2 * math.sinh(y/4)**2)
    assert math.isclose(kl["ungated"], (text_tokens//3)*per_cycle, rel_tol=1e-10)
    assert kl["gated"] == 0
    return dict(learning_rate=eta, kappa=kappa, noise_variance=noise_variance,
                initial_mse_gradient=gradients, z1=z, baseline=baseline,
                checked_block_range_inclusive=[1, 64],
                strict_threshold_blocks=threshold, first_loss_blocks=min(losing), cases=rows,
                clean_text_tokens=text_tokens, clean_kl_nat=kl, ungated_kl_per_cycle=per_cycle)


def tied_direction():
    """Equation (4): sample one whole tangent vector per trial, shared over all blocks."""
    d, trials, seed = 64, 65536, 8401
    z, kappa = 0.0025/2, 4.0
    q = (kappa*z)**2 / (1 + (kappa*z)**2)
    h = z / (1 + z*z)
    rng = np.random.Generator(np.random.PCG64(seed))
    # Rotate coordinates so f is the last basis vector and e is the first.
    # Generate the actual tangent vectors in batches; only e·xi enters the read.
    key_e = np.empty(trials)
    for batch in range(0, trials, 2048):
        output_batch = key_e[batch:batch+2048]
        directions = rng.standard_normal((output_batch.size, d-1))
        directions /= np.linalg.norm(directions, axis=1)[:, None]
        output_batch[:] = kappa*z * directions[:, 0] / math.sqrt(1 + (kappa*z)**2)
    # e' P(k) followed by the reset to e has coordinate 1 - (e·k)^2.
    block_gain = 1 - key_e**2
    rows = []
    for m in (49, 512, 4096, 32768, 262144):
        threshold = -math.expm1(-math.log1p(h)/m) / q
        exact_escape = sphere_slab(d, math.sqrt(threshold))
        sampled = write_gain(z) * block_gain**m
        escape = int(np.count_nonzero(sampled >= 0.5))
        check_frequency(escape, trials, exact_escape)
        rows.append(dict(blocks=m, suffix_tokens=d*m, squared_coordinate_cutoff=threshold,
                         exact_escape=exact_escape, exact_collapse=1-exact_escape,
                         sampled_escapes=escape, sampled_collapse=(trials-escape)/trials))
    return dict(d=d, trials=trials, seed=seed, z1=z, kappa=kappa, q=q, cases=rows)


def compare_results(actual, saved, path):
    if isinstance(actual, dict):
        if not isinstance(saved, dict) or actual.keys() != saved.keys():
            raise ValueError(f"Different result keys at {path}")
        for key, value in actual.items():
            compare_results(value, saved[key], f"{path}.{key}")
    elif isinstance(actual, (tuple, list)):
        if not isinstance(saved, list) or len(actual) != len(saved):
            raise ValueError(f"Different result length at {path}")
        for index, value in enumerate(actual):
            compare_results(value, saved[index], f"{path}[{index}]")
    elif isinstance(actual, (float, np.floating)) and isinstance(saved, (float, int)):
        if not math.isclose(actual, saved, rel_tol=1e-10, abs_tol=3e-15):
            raise ValueError(f"{path}: computed {actual}, saved {saved}")
    elif actual != saved:
        raise ValueError(f"{path}: computed {actual}, saved {saved}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with the saved JSON")
    args = parser.parse_args()
    output = dict(erasure=erasure(), static=static_panel(6), order=order_panel(), samples=sample_panel(),
                  spherical_drift=spherical_drift(), fresh_transport=fresh_transport(),
                  gradient_step=gradient_step(), tied_direction=tied_direction())
    destination = Path(__file__).with_name("results.json")
    if args.check:
        compare_results(output, json.loads(destination.read_text(encoding="utf-8")), "results")
        print("All prefix-routing witnesses match results.json.")
    else:
        report = json.dumps(output, indent=2, allow_nan=False)
        destination.write_text(report + "\n", encoding="utf-8")
        print(report)
