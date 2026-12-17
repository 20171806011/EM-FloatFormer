"""Exact finite checks for shared one-bit routing. Run with python3 check_routing.py."""

import json
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, product


def signs(m):
    return list(product((-1, 1), repeat=m))


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def gain_by_two_codewords(rows):
    """Max E[max(a.D,b.D)] by enumerating all unordered decoder pairs."""
    vectors = signs(len(rows[0][1]))
    scores = [[dot(v, d) for _, d in rows] for v in vectors]
    return max(
        sum(p * max(x, y) for (p, _), x, y in zip(rows, first, second))
        for first, second in combinations_with_replacement(scores, 2)
    )


def gain_by_subset(rows):
    """Independent signed-subset formula; zero marks agreement of the decoders."""
    m = len(rows[0][1])
    means = [sum(p * d[j] for p, d in rows) for j in range(m)]
    return max(
        sum(abs(mu) for mu, sj in zip(means, s) if sj == 0)
        + sum(p * abs(dot(s, d)) for p, d in rows)
        for s in product((-1, 0, 1), repeat=m)
    )


def check_codebooks():
    checked = 0
    equal_weight = {}
    for m in range(1, 5):
        for weights in ([1] * m, list(range(1, m + 1))):
            configs = signs(m)
            rows = [
                (F(1, 2**m), tuple(w * x for w, x in zip(weights, state)))
                for state in configs
            ]
            expected = sum(abs(dot(weights, x)) for x in configs) * F(1, 2**m)
            assert gain_by_two_codewords(rows) == gain_by_subset(rows) == expected
            if weights == [1] * m:
                equal_weight[str(m)] = str(expected / m)
            checked += 1

    # Correlation, nonzero marginal means and rows with zero advantages.
    rows = [
        (F(4, 9), (6, 1, 2, 0)),
        (F(3, 9), (5, -1, -2, 1)),
        (F(2, 9), (4, -1, 2, -1)),
    ]
    biased = gain_by_two_codewords(rows)
    assert biased == gain_by_subset(rows)
    # Blindly retaining every coordinate in the antisymmetric pair loses value.
    antipodal = max(sum(p * abs(dot(v, d)) for p, d in rows) for v in signs(4))
    assert biased > antipodal
    return {"instances": checked + 1, "equal_weight_ratio": equal_weight,
            "biased_optimum": str(biased), "biased_antipodal": str(antipodal)}


def old_observation_table(use_reference):
    """Integer masses proportional to P(X=x,S_j=s), aggregated for each j."""
    m = 3
    table = defaultdict(lambda: [defaultdict(int) for _ in range(m)])
    for state, h, noise, n0 in product(signs(m), (-1, 1), signs(m), (-1, 1)):
        # S_j and H uniform. P(N_j=-1)=1/8, P(N_0=-1)=1/10.
        multiplicity = 7**noise.count(1) * (9 if n0 == 1 else 1)
        x = tuple(h * sj * nj for sj, nj in zip(state, noise))
        if use_reference:
            x = (h * n0,) + x
        for j, sj in enumerate(state):
            table[x][j][sj] += multiplicity
    return table


def posterior_scores(table):
    """For each x,j,a, integrate the joint law of fair Y and its noisy read Z."""
    action_scores = {}
    total = sum(sum(by_j[0].values()) for by_j in table.values())
    for x, by_j in table.items():
        by_action = []
        for state_mass in by_j:
            correct = {}
            for action in (-1, 1):
                joint = defaultdict(int)
                for sj, count in state_mass.items():
                    errors = 1 if action == sj else 5  # BSC 1/10 or 1/2
                    for y in (-1, 1):
                        joint[y, y] += count * (10 - errors)
                        joint[y, -y] += count * errors
                # The same decision Y=Z is optimal before and after pooling x.
                for z in (-1, 1):
                    assert joint[z, z] >= joint[-z, z]
                correct[action] = F(
                    sum(max(joint[y, z] for y in (-1, 1)) for z in (-1, 1)),
                    total * 2 * 10 * len(by_j),  # uniform question index
                )
            by_action.append(correct)
        action_scores[x] = by_action
    return action_scores


def reference_accuracies(use_reference):
    scores = posterior_scores(old_observation_table(use_reference))
    m = len(next(iter(scores.values())))
    # Independently allow every question-to-action map for each bit value.
    maps = [[sum(per_j[j][a] for j, a in enumerate(actions))
             for per_j in scores.values()] for actions in signs(m)]
    blind = max(map(sum, maps))
    one = max(sum(max(a, b) for a, b in zip(first, second))
              for first, second in combinations_with_replacement(maps, 2))
    full = sum(max(by_action.values()) for per_j in scores.values()
               for by_action in per_j)
    return blind, one, full


def check_erased_coordinates():
    """Two independent directions, each revealed with probability 1/2."""
    counts = defaultdict(lambda: [defaultdict(int), defaultdict(int)])
    for state, keep in product(signs(2), product((0, 1), repeat=2)):
        obs = tuple(s * k for s, k in zip(state, keep))
        for j, s in enumerate(state):
            counts[obs][j][s] += 1
    observations = sorted(counts)
    assert len(observations) == 9

    def success(encoding):
        cells = defaultdict(int)
        for obs, bit in zip(observations, encoding):
            for j, by_sign in enumerate(counts[obs]):
                for s, count in by_sign.items():
                    cells[bit, j, s] += count
        hits = sum(max(cells[b, j, s] for s in (-1, 1))
                   for b, j in product((0, 1), range(2)))
        return F(hits, 16 * 2)  # 16 equally likely cases, two possible questions

    optimal = max(success(f) for f in product((0, 1), repeat=len(observations)))
    first_only = success([int(obs[0] > 0) for obs in observations])
    assert (optimal, first_only) == (F(11, 16), F(5, 8))
    return {"encoders": 2**len(observations), "best": str(optimal),
            "first_only": str(first_only)}


def check_pairs():
    # Each pair is (choice when S=+, choice when S=-). Both policies always switch.
    reports = {}
    for label, pairs in {"aligned": [(1, -1)], "reversed": [(-1, 1)]}.items():
        both_right = sum(a == 1 and b == -1 for a, b in pairs)
        both_wrong = sum(a == -1 and b == 1 for a, b in pairs)
        switch = F(sum(a != b for a, b in pairs), len(pairs))
        hit = F(sum(int(a == 1) + int(b == -1) for a, b in pairs), 2 * len(pairs))
        accuracy = F(1, 2) + F(2, 5) * hit
        increment = accuracy - F(7, 10)
        assert increment == F(2, 5) * F(both_right - both_wrong, 2 * len(pairs))
        assert switch == F(both_right + both_wrong, len(pairs))
        reports[label] = {"switch": str(switch), "accuracy_gain": str(increment)}
    return reports


def main():
    codebooks = check_codebooks()
    no_ref = reference_accuracies(False)
    with_ref = reference_accuracies(True)
    assert no_ref == (F(7, 10),) * 3
    assert with_ref == (F(7, 10), F(19, 25), F(41, 50))
    print(json.dumps({
        "codebook_checks": codebooks,
        "accuracy_order": ["blind", "one_bit", "full"],
        "without_pilot": list(map(str, no_ref)),
        "with_pilot": list(map(str, with_ref)),
        "erasure_routing_hits": check_erased_coordinates(),
        "paired_control": check_pairs(),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
