"""Exact checks. Run: python3 research/dec02_m6_math/check_thresholds.py

The search considers a fresh threshold for each clock and live state. State
contents are arbitrary subsets of the ordered test points; neither contiguity
nor an order on state names is assumed. Each branch with at least two points
must continue, since all required labels differ. A singleton can always halt:
deleting it from all subsequent trajectories can only ease identification.
Empty branches impose no constraint. All set partitions of the continuing
branches into at most H states are enumerated, up to state renaming. Final
states must be monochromatic. These reductions preserve feasibility in both
directions. A single state has at most 2^remaining binary transcripts,
including padding after a halt. At depth one any pair is separable by one
threshold with two terminal outputs. The DP never uses the claimed joint bound.

The separate table compiler tests the constructive bound, including boundary
ties on entire ADC bins and permuted label sets. Only Python integers are used.
"""
from functools import lru_cache
from itertools import combinations, permutations, product


@lru_cache(None)
def threshold_splits(mask):
    """Every possible split on members of this state, omitting solved sides."""
    prefix = 0
    suffix = mask
    splits = set()
    while True:
        splits.add(tuple(part for part in (prefix, suffix) if part.bit_count() > 1))
        if not suffix:
            return tuple(sorted(splits))
        first = suffix & -suffix
        prefix |= first
        suffix ^= first


def state_partitions(parts, width):
    """Merge the pieces into arbitrary groups, canonically naming each group."""
    groups = []

    def extend(i):
        if i == len(parts):
            yield tuple(sorted(groups))
            return
        part = parts[i]
        for j in range(len(groups)):
            groups[j] |= part
            yield from extend(i + 1)
            groups[j] ^= part
        if len(groups) < width:
            groups.append(part)
            yield from extend(i + 1)
            groups.pop()

    yield from extend(0)


@lru_cache(None)
def possible(layer, width, remaining):
    if any(mask.bit_count() > (1 << remaining) for mask in layer):
        return False
    if remaining <= 1 or not layer:
        return True
    for chosen in product(*(threshold_splits(mask) for mask in layer)):
        pieces = tuple(part for split in chosen for part in split)
        for next_layer in state_partitions(pieces, width):
            if possible(next_layer, width, remaining - 1):
                return True
    return False


def capacity(s, rounds):
    levels = min(s, rounds)
    return (1 << levels) * (1 + rounds - levels)


def check_frontiers():
    # Values above the first infeasible size are excluded by restriction of
    # any candidate decoder to a subset. Check every smaller size explicitly.
    for s, rounds in product(range(3), range(5)):
        width = 1 << s
        limit = capacity(s, rounds)
        outcomes = [possible(((1 << n) - 1,), width, rounds)
                    for n in range(1, limit + 2)]
        assert outcomes == [True] * limit + [False], (s, rounds, outcomes)
        print(f"DP H={width} T={rounds}: 1..{limit} feasible, {limit + 1} infeasible")
        possible.cache_clear()


def compile_reader(upper, labels, s, rounds):
    """upper[i] is the inclusive high ADC code of bin i, starting at code 0."""
    levels = min(s, rounds)
    blocks = 1 << levels
    block_len = 1 + rounds - levels
    n = len(upper)
    assert n == len(labels) and 0 < n <= blocks * block_len
    assert upper[0] >= 0 and all(a < b for a, b in zip(upper, upper[1:]))
    # Pad empty trailing bins with the last real boundary and label. They are
    # unreachable; this also keeps threshold constants in the ADC word.
    def index(i):
        return min(i, n - 1)

    layers = []
    for level in range(levels):
        stride = (blocks >> (level + 1)) * block_len
        row = []
        for state in range(1 << level):
            last_left = (2 * state + 1) * stride - 1
            row.append((upper[index(last_left)],
                        ("next", 2 * state), ("next", 2 * state + 1)))
        layers.append(row)
    for offset in range(block_len - 1):
        row = []
        for state in range(blocks):
            i = index(state * block_len + offset)
            row.append((upper[i], ("emit", labels[i]), ("next", state)))
        layers.append(row)
    final = [labels[index((block + 1) * block_len - 1)] for block in range(blocks)]
    assert len(layers) == rounds and max(map(len, [*layers, final])) <= 1 << s
    return layers, final


def run_reader(reader, held):
    layers, final = reader
    state = 0
    for layer in layers:
        cut, left, right = layer[state]
        action, value = left if held <= cut else right
        if action == "emit":
            return value
        state = value
    return final[state]


def check_table_cases():
    cases = 0
    trials = 0
    for s, rounds in product(range(5), range(8)):
        for n in range(1, capacity(s, rounds) + 1):
            # Variable-width adjacent bins; every code and every endpoint.
            upper = []
            last = -1
            for i in range(n):
                last += 1 + (i * 7 % 5)
                upper.append(last)
            labels = tuple(1000 - 3 * i for i in range(n))
            labelings = permutations(labels) if n <= 4 else (labels, labels[::2] + labels[1::2])
            for targets in labelings:
                table = compile_reader(upper, targets, s, rounds)
                cases += 1
                low = 0
                for high, expected in zip(upper, targets):
                    for adc in range(low, high + 1):
                        actual = run_reader(table, adc)
                        assert actual == expected, (s, rounds, n, adc, expected, actual)
                        trials += 1
                    low = high + 1
    print(f"Construction s=0..4 T=0..7, all 1<=N<=capacity: {cases} tables, "
          f"{trials} integer ADC/label checks")


def minimum_rectangle_cover(d, k):
    """Every allowed rectangle extends to one with exactly k members per axis."""
    axes = tuple(combinations(range(d), k))
    boxes = tuple(product(axes, repeat=2))
    masks = [sum(1 << (i * d + j) for i in a for j in b) for a, b in boxes]

    @lru_cache(None)
    def solve(uncovered):
        if not uncovered:
            return ()
        # Every cover has a first chosen rectangle containing this cell.
        pivot = uncovered & -uncovered
        choices = ((idx,) + solve(uncovered & ~mask)
                   for idx, mask in enumerate(masks) if pivot & mask)
        return min(choices, key=len)

    solution = solve((1 << (d * d)) - 1)
    return [boxes[i] for i in solution]


def check_two_queries(d, boxes, k):
    """Publish one message per source point. Reveal the query only afterwards."""
    messages = {}
    decoders = []
    # s=0,T=k-1 realizes capacity k for every integer k in these tests.
    for message, (axis0, axis1) in enumerate(boxes):
        for point in product(axis0, axis1):
            messages.setdefault(point, message)
        decoders.append([compile_reader(axis, axis, 0, k - 1)
                         for axis in (axis0, axis1)])
    for point in product(range(d), repeat=2):
        frozen = messages[point]
        for t in (0, 1):
            held = point[t]
            assert run_reader(decoders[frozen][t], held) == point[t]


def check_cache_cover():
    # These expected cardinalities are regression checks; the solver uses none
    # of them, nor the analytic lower/upper bounds.
    expected = {2: (4, 1), 3: (9, 3, 1), 4: (16, 4, 3, 1)}
    for d, answers in expected.items():
        for k, answer in enumerate(answers, start=1):
            optimum = minimum_rectangle_cover(d, k)
            check_two_queries(d, optimum, k)
            blocks = [tuple(range(i, min(d, i + k))) for i in range(0, d, k)]
            block_pairs = list(product(blocks, repeat=2))
            check_two_queries(d, block_pairs, k)
            area_lower = (d * d + k * k - 1) // (k * k)
            assert area_lower <= len(optimum) == answer <= len(block_pairs)
            print(f"Cache D={d} K={k}: min_messages={len(optimum)}, "
                  f"area_lower={area_lower}, consecutive_block_pairs={len(block_pairs)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: checks require assertions")
    check_frontiers()
    check_table_cases()
    check_cache_cover()
