#!/usr/bin/env python3
"""Exact waveform-space audit of all one-bit encoders; Python standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

SIGNS = (-1, 1)
TONE = ((1, 0), (0, 1), (-1, 0), (0, -1))
KINDS = ("constant", "U", "V", "coherent", "singleton")
TASKS = ("U_sign", "V_sign", "coherent_high")


def samples(a, b):
    return tuple(a + b * x if j == 0 else b * y
                 for x, y in TONE for j in range(2))


def population():
    for u, v, e1, e2, e3, e4 in product(SIGNS, repeat=6):
        visible = samples(u, v)
        masked = samples(3 * u + e1, v + e2)
        cross = samples(u + e3, 3 * v + e4)
        # Held instrument: independently scored noiseless equal-gain combiner.
        # Recover each sign from a diagnostic channel of this instrument, never
        # from a label given to the encoder or its pretraining head.
        combiner_iq = samples(u, v)
        u_read = sum(combiner_iq[::2]) // 4
        v_read = sum(a * c + b * d for (a, b), (c, d) in zip(
            zip(combiner_iq[::2], combiner_iq[1::2]), TONE)) // 4
        tasks = (u_read > 0, v_read > 0,
                 combiner_iq[0] ** 2 + combiner_iq[1] ** 2 > 0)
        yield visible, masked, cross, tasks


def prediction_mean(rows, idx):
    return tuple(F(sum(values), len(rows)) for values in zip(*(r[idx] for r in rows)))


def train_frozen(rows, encoder):
    groups = defaultdict(list)
    for row in rows:
        groups[encoder[row[0]]].append(row)
    means = {b: [prediction_mean(part, i) for i in (1, 2)]
             for b, part in groups.items()}
    majorities = {b: [n * 2 > len(part) for n in map(sum, zip(*(r[3] for r in part)))]
                  for b, part in groups.items()}
    return means, majorities


def exact_baselines(rows, encoder):
    # Each stream has the same exact 64-atom law. Reverse traversal is a
    # bookkeeping stress check, not an empirical second-session claim.
    means, optimum_heads = train_frozen(rows, encoder)
    mse = [F(0), F(0)]
    hits = [0, 0, 0]
    for visible, masked, cross, truth in reversed(rows):
        label = encoder[visible]
        for i, actual in enumerate((masked, cross)):
            mse[i] += sum((a - m) ** 2 for a, m in zip(actual, means[label][i]))
        for i, value in enumerate(truth):
            hits[i] += optimum_heads[label][i] == value
    return tuple(x / (4 * len(rows)) for x in mse), tuple(F(n, len(rows)) for n in hits)


def canon_kind(bits, ref):
    if not any(bits) or all(bits):
        return "constant"
    if sum(bits) in (1, 3):
        return "singleton"
    for kind, values in ref.items():
        if bits == values or bits == tuple(not x for x in values):
            return kind
    raise AssertionError(bits)


def main():
    rows = list(population())
    assert len(rows) == 64
    inputs = sorted(set(r[0] for r in rows))
    multiplicity = Counter(r[0] for r in rows)
    assert len(inputs) == 4 and set(multiplicity.values()) == {16}
    diagnostic = {visible: truth for visible, _, _, truth in rows}
    ref = {name: tuple(diagnostic[v][i] for v in inputs)
           for i, name in enumerate(("U", "V", "coherent"))}
    oracle = {"constant": ((F(12), F(12)), (F(1, 2),) * 3),
              "U": ((F(3), F(11)), (F(1), F(1, 2), F(1, 2))),
              "V": ((F(11), F(3)), (F(1, 2), F(1), F(1, 2))),
              "coherent": ((F(12), F(12)), (F(1, 2), F(1, 2), F(1))),
              "singleton": ((F(26, 3), F(26, 3)), (F(3, 4),) * 3)}
    exact_counts, entries = Counter(), []
    for bits in product((False, True), repeat=4):
        kind = canon_kind(bits, ref)
        metric = exact_baselines(rows, dict(zip(inputs, bits)))
        assert metric == oracle[kind], (bits, kind, metric)
        exact_counts[kind] += 1
        entries.append((kind, *metric))
    assert exact_counts == Counter({"constant": 2, "U": 2, "V": 2,
                                    "coherent": 2, "singleton": 8})
    # Weighted objectives are rescored directly from 16 frozen waveform fits.
    for j in range(101):
        lam = F(j, 100)
        values = [(lam * loss[0] + (1 - lam) * loss[1], kind)
                  for kind, loss, _ in entries]
        best = min(x for x, _ in values)
        winners = {kind for value, kind in values if value == best}
        expect = {"U"} if 2*j > 100 else {"V"} if 2*j < 100 else {"U", "V"}
        assert winners == expect and best == 12 - max(1 + 8 * lam, 9 - 8 * lam)
    assert max(min(acc) for _, _, acc in entries) == F(3, 4)
    assert exact_baselines(rows, dict(zip(inputs, range(4)))) == ((F(2), F(2)), (F(1),)*3)
    print(f"waveform population: {len(rows)} equiprobable atoms; {len(inputs)} unique inputs; metadata absent")
    print("encoder_class | labeled_encoders | masked_MSE | cross_MSE | U_acc V_acc coherent_acc")
    for name in KINDS:
        loss, acc = oracle[name]
        print(" | ".join([name, str(exact_counts[name]), *map(str, loss),
                          " ".join(map(str, acc))]))
    print("exact mixtures checked: 101; all optimal maps discard coherent label")
    print("best deterministic one-bit worst task accuracy: 3/4")
    print("two-bit readout control: MSE 2, 2; all three held tasks 1")
    print("all checks passed; NO model calls, RF recordings, or empirical claims")


if __name__ == "__main__":
    main()
