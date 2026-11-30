"""CPU witnesses for DYNAMICS.md and SEPARATION.md. NumPy only.

Run python verify.py from any directory. Each row of the memory batches a
separate example. Numerical answers are checked against closed forms.
"""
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


if __name__ == "__main__":
    output = dict(erasure=erasure(), static=static_panel(6), order=order_panel(), samples=sample_panel())
    destination = Path(__file__).with_name("results.json")
    destination.write_text(json.dumps(output, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(json.dumps(output, indent=2))
