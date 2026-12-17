"""Offline six-template example. The certificate reads no future-batch labels."""
import argparse
from functools import lru_cache
import itertools
import json
from pathlib import Path


def solve(edges, weights):
    """Return extrema and number of complete one-to-one assignments, or None."""
    n = len(edges)

    @lru_cache(None)
    def visit(used):
        row = used.bit_count()
        if row == n:
            return 0, 0, 1
        lows, highs, total = [], [], 0
        for t in edges[row]:
            if used & (1 << t):
                continue
            rest = visit(used | (1 << t))
            if rest is None:
                continue
            low, high, count = rest
            gain = weights[row][t]
            lows.append(low + gain)
            highs.append(high + gain)
            total += count
        return (min(lows), max(highs), total) if total else None

    return visit(0)


def check_permutations(edges, weights):
    """Separate exhaustive checker: direct sum on each complete assignment."""
    scores = [sum(weights[i][t] for i, t in enumerate(p))
              for p in itertools.permutations(range(len(edges)))
              if all(t in edges[i] for i, t in enumerate(p))]
    return (min(scores), max(scores), len(scores)) if scores else None


def example():
    pilot = [-6, -4, -1, 1, 4, 6]
    old_read = list(pilot)
    # The scalar is a specified quantized in-band pilot statistic. The two
    # actions acquire equal-sized windows. This synthetic roster is training data.
    old_bit = [int(h > 0) for h in old_read]
    library = [[1, 0] if t < 0 else [0, 1] for t in pilot]
    # Training selected action 0 (tie by a fixed convention).
    weights = [[u[active] - u[0] for u in library] for active in old_bit]
    results = []
    for eta in (0, 2, 4, 5, 12):
        # A positive old bit is possible iff pilot[t] + eta > 0. For a
        # zero bit, pilot[t] - eta <= 0 suffices. Only the retained bit enters.
        edges = [[t for t, signature in enumerate(pilot)
                  if (signature + eta > 0 if bit else signature - eta <= 0)]
                 for bit in old_bit]
        # Choose an old-information-only reference: sort the template IDs by
        # expected bit, and align them with the corresponding observed slots.
        # In this ordered example it is the identity and feasible at all radii.
        assert all(i in candidates for i, candidates in enumerate(edges))
        counts = [sum(old_bit[t] == bit and
                      any(old_bit[i] != bit and t in row for i, row in enumerate(edges))
                      for t in range(len(pilot))) for bit in (0, 1)]
        result = solve(edges, weights)
        assert result == check_permutations(edges, weights)
        low, high, count = result
        results.append(dict(radius=eta, observable_exchange_cap=min(counts),
                            low=low, high=high, matchings=count))
    # Admissible individual edges alone do not imply a feasible batch.
    assert solve([[0], [0]], [[1, 2], [3, 4]]) is None
    return dict(retained_old_bits=old_bit, library_pilot=pilot, utilities=library,
                frozen_fixed=0, gain_denominator=len(old_read), checks=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = json.dumps(example(), indent=2) + "\n"
    if args.check:
        if result != Path(__file__).with_name("assignment_demo.json").read_text():
            raise SystemExit("assignment demo differs")
        print("old-pilot assignment bounds and independent permutation counts agree")
    else:
        print(result, end="")
