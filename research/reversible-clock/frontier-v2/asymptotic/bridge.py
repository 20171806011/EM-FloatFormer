"""Construct, replay and price a b-ary clean line bridge using exact arithmetic."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json


def levels_for(n, b):
    if n < 1 or b < 2:
        raise ValueError("require n>=1 and b>=2")
    depth, capacity = 0, 1
    while capacity < n:
        depth += 1
        capacity *= b
    return depth


def parts(n, k, b):
    capacity = b ** (k - 1)
    full, rem = divmod(n, capacity)
    return (capacity,) * full + ((rem,) if rem else ())


def moves(n, b, k):
    """Yield one-based node indices. Each clean bridge word is a palindrome."""
    if k < levels_for(n, b):
        raise ValueError("n does not fit this depth")
    # Redundant outer levels with one child have identical words.
    k = levels_for(n, b)
    stack = [(0, n, k)]
    while stack:
        start, size, depth = stack.pop()
        if size == 1:
            yield start + 1
            continue
        children = []
        position = start
        for count in parts(size, depth, b):
            children.append((position, count, depth - 1))
            position += count
        # The inverse of a child is the same toggle word, run on its other endpoint.
        word = children + children[-2::-1]
        stack.extend(reversed(word))


@lru_cache(maxsize=None)
def histogram(n, b, k):
    """Exact relative midpoint-occupancy counts without expanding the move sequence."""
    minimum = levels_for(n, b)
    if k < minimum:
        raise ValueError("n does not fit this depth")
    if n == 1:
        return (1,)
    sizes = parts(n, minimum, b)
    counts = Counter()
    for j, size in enumerate(sizes):
        child = histogram(size, b, minimum - 1)
        for h, count in enumerate(child):
            counts[h + j] += count
            if j < len(sizes) - 1:
                counts[h + j + 1] += count
    return tuple(counts[h] for h in range(max(counts) + 1))


def replay(n, path):
    """Independent simulator for the predecessor rule and the clean endpoint."""
    state, counts, occupied = 0, Counter(), 0
    for node in path:
        if not 1 <= node <= n:
            raise ValueError("node outside range")
        if node > 1 and not state & (1 << (node - 2)):
            raise ValueError(f"missing predecessor for toggle {node}")
        mask = 1 << (node - 1)
        after = occupied + (-1 if state & mask else 1)
        counts[min(after, occupied)] += 1
        state ^= mask
        occupied = after
    if state != 1 << (n - 1):
        raise ValueError("unclean endpoint")
    return tuple(counts[h] for h in range(max(counts) + 1))


def feasible_clock(counts, deadline):
    """Output (time, energy) as rational multiples of the specified square roots."""
    if deadline <= 0:
        raise ValueError("deadline must be positive")
    L = sum(counts)
    total = sum(Fraction(2*h + 1, 2) * count for h, count in enumerate(counts))
    mean = total/L
    # The minimizer among common clocks. Both branch tests are rational.
    if deadline**2 * mean <= L**2:
        return {"time": str(deadline), "energy": str(L*L/deadline + mean*deadline)}
    return {"time": f"{L} / sqrt({mean})", "energy": f"{2*L} * sqrt({mean})"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--deadline", type=Fraction, default=Fraction(12))
    parser.add_argument("--replay", action="store_true", help="check every physical toggle")
    args = parser.parse_args()
    k = levels_for(args.n, args.b)
    counts = histogram(args.n, args.b, k)
    if args.replay and counts != replay(args.n, moves(args.n, args.b, k)):
        raise RuntimeError("histogram/replay mismatch")
    print(json.dumps({"n": args.n, "arity": args.b, "levels": k, "steps": sum(counts),
                      "peak": len(counts), "midpoint_counts_from_half": counts,
                      "uniform_clock": feasible_clock(counts, args.deadline),
                      "replayed": args.replay}, indent=2))
