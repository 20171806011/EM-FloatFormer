"""Exact exhaustive synthetic audit; Python 3.10+, standard library only."""
from fractions import Fraction
from itertools import combinations, product


def partitions(xs):
    if not xs:
        yield ()
        return
    for p in partitions(xs[1:]):
        yield ((xs[0],),) + p
        for i in range(len(p)):
            yield p[:i] + ((xs[0],) + p[i],) + p[i + 1:]


def likelihood_counts(n, flip, keep):
    states = range(1 << n)
    weights = [
        flip ** e.bit_count() * keep ** (n - e.bit_count()) for e in states
    ]
    counts = {}
    for c, i, y in product(states, range(n), states):
        totals = [0, 0]
        for z in states:
            totals[(z >> i) & 1] += weights[y ^ c ^ z]
        assert sum(totals) == (flip + keep) ** n
        counts[c, i, y] = totals
    return counts


def audit(n, flip, keep):
    states = tuple(range(1 << n))
    counts = likelihood_counts(n, flip, keep)
    cell_cost = {}
    for size in range(1, len(states) + 1):
        for cell in combinations(states, size):
            # Best arbitrary decoder given the entire n-bit reading.
            best = sum(
                min(sum(counts[c, i, y][a] for c in cell) for a in (0, 1))
                for i, y in product(range(n), states)
            )
            distortion = sum(
                min(s := sum((c >> i) & 1 for c in cell), size - s)
                for i in range(n)
            )
            exact = Fraction(best, len(states) * (flip + keep) ** n)
            predicted = Fraction(size * n * flip + (keep - flip) * distortion,
                                 flip + keep)
            assert exact == predicted
            cell_cost[cell] = exact
    minima = [None] * (len(states) + 1)
    partition_count = 0
    for p in partitions(states):
        score = sum(cell_cost[cell] for cell in p) / (n * len(states))
        k = len(p)
        if minima[k] is None or score < minima[k]:
            minima[k] = score
        partition_count += 1
    records = []
    for b in range(n + 1):
        m = 1 << b
        # Independent optimal Hamming-codebook enumeration.
        ds = min(sum(min((x ^ c).bit_count() for c in book) for x in states)
                 for book in combinations(states, m))
        predicted = Fraction(flip, flip + keep) + (
            Fraction(keep - flip, flip + keep) * Fraction(ds, n * len(states))
        )
        actual = min(minima[1:m+1])
        assert actual == predicted
        records.append(str(actual))
    print(f"n={n} p={Fraction(flip,flip+keep)} cells={len(cell_cost)} "
          f"partitions={partition_count} optimum_b=0..{n}: {','.join(records)}")


if __name__ == "__main__":
    for n, (flip, keep) in product(range(1, 4), [(0, 1), (1, 9), (1, 3), (1, 1)]):
        audit(n, flip, keep)
