"""Finite checks for a unary autonomous one-flip output controller.

No use of the Lean kernel or of the Lean answers for the enumeration.
Python 3.10+, standard library, no inputs, write only JSON to stdout.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from json import dumps


def required(p):
    assert p >= 1
    return p if p == 1 or p % 2 == 0 else 2 * p


def physical_orbit(masks):
    """Evaluate one time-independent table from zero until first collision."""
    seen = {}
    z = 0
    while z not in seen:
        seen[z] = len(seen)
        z ^= masks[z]
    mu = seen[z]
    return mu, len(seen) - mu


def minimal(mu, period, labels):
    """Compare complete output tails by checking transient + one physical turn.

    For x[n+s]=x[n] beyond mu it suffices to test mu <= n < mu+period:
    both sides repeat with physical period there. Trying s=period always
    works starting at mu, and any earlier successful period gives an
    earlier pure repeating suffix of least period <= period.
    """
    assert len(labels) == mu + period
    values = labels + labels[mu:]
    for start in range(mu + 1):
        for step in range(1, period + 1):
            if all(values[n] == values[n + step]
                   for n in range(start, len(labels))):
                return start, step, labels[:start + step]
    raise AssertionError("finite physical orbit was not eventually periodic")


def blink(t, p):
    return (0,) * (t + p - 1) + (1,)


def all_tables(b):
    size = 1 << b
    masks = [0] + [1 << j for j in range(b)]
    counts = Counter(physical_orbit(tab) for tab in product(masks, repeat=size))
    assert sum(counts.values()) == (b + 1)**size
    # This comparison is after the unfiltered enumeration.
    assert set(counts) == {(m, c) for c in range(1, size + 1)
                           if c == 1 or c % 2 == 0 for m in range(size - c + 1)}
    seen = set()
    attempts = shorter = earlier = later_entry = 0
    for mu, period in counts:
        for labels in product((0, 1), repeat=mu + period):
            datum = minimal(mu, period, labels)
            t, p, _ = datum
            attempts += 1
            assert t <= mu and period % p == 0
            assert period >= required(p) and t + required(p) <= size
            shorter += p < period
            earlier += t < mu
            later_entry += t > mu
            seen.add(datum)
    # Independent inventory of all canonical binary descriptions using <=size
    # labels before write constraints. No powers-of-two padding in this loop.
    expected = set()
    for t in range(size):
        for p in range(1, size - t + 1):
            assert minimal(t, p, blink(t, p)) == (t, p, blink(t, p))
            for labels in product((0, 1), repeat=t + p):
                record = (t, p, labels)
                if minimal(*record) == record:
                    ok = t + required(p) <= size
                    assert (record in seen) == ok
                    if ok:
                        expected.add(record)
    assert expected == seen
    return dict(b=b, tables=sum(counts.values()), orbit_shapes=len(counts),
                tables_by_shape={f"{m},{c}": counts[m,c] for m,c in sorted(counts)},
                binary_label_assignments=attempts, distinct_output_words=len(seen),
                output_period_strictly_shorter=shorter,
                output_enters_earlier=earlier, output_enters_later=later_entry)


def edge(a, b):
    return (a ^ b).bit_count() == 1


def relabel(x, start, finish, a, b):
    """Translate then swap the differing coordinates, then translate back."""
    m, n = start ^ finish, a ^ b
    assert m.bit_count() == n.bit_count() == 1
    v = x ^ start
    if bool(v & m) != bool(v & n):
        v ^= m ^ n
    return v ^ a


@lru_cache(None)
def order(b, r):
    size = 1 << b
    assert 1 <= r <= size and (r == 1 or r % 2 == 0)
    if not b:
        return (0,)
    h = size // 2
    if r <= h or r == size:
        left = order(b-1, min(r, h))
        right = left[::-1]
    else:
        q = r - h
        assert 2 <= q < h and q % 2 == 0
        right = order(b-1, q)
        base = order(b-1, h)
        left = tuple(relabel(x, base[0], base[-1], right[q-1], right[0])
                     for x in base)
    return left + tuple(h+x for x in right)


def placements(b):
    size = 1 << b
    orders = tails = inspected = 0
    for r in [1] + list(range(2, size + 1, 2)):
        route = order(b, r)
        assert sorted(route) == list(range(size))
        assert all(edge(x, y) for x, y in zip(route, route[1:]))
        assert (route[0] ^ route[r-1]).bit_count() == (r != 1)
        orders += 1
        for t in range(size - r + 1):
            n = t + r
            key = route[n-1]
            codes = [v ^ key for v in route[n-1::-1]]
            assert codes[0] == 0 and len(set(codes)) == n
            # Total transition table, indexed by the old word alone.
            tab = [0] * size
            for x, y in zip(codes, codes[1:] + [codes[t]]):
                tab[x] = x ^ y
                assert tab[x].bit_count() <= 1
            assert physical_orbit(tab) == (t, r)
            tails += 1
            inspected += n
    return dict(b=b, orders=orders, attachments=tails, visited_vertices=inspected)


def controls():
    # Odd primitive output 001... has adjacent equal labels. If the
    # register is unchanged at step 0, autonomous determinism freezes it.
    labels = blink(0, 3)
    assert labels[0] == labels[1] != labels[2]
    assert minimal(0, 3, labels) == (0, 3, labels)
    assert minimal(0, 6, labels * 2) == (0, 3, labels)
    # A physical entrance may be later than the earliest output entrance.
    assert minimal(2, 2, (0, 1, 0, 1)) == (0, 2, (0, 1))
    return dict(repeating_labels="001", wrongful_freeze_at_0_first_error=2,
                fitting_six_cycle="001001", mu2_period2_labels="0101",
                mu2_period2_reduced=[0, 2], charges=[
                    dict(t=t, p=p, ordinary=(t+p-1).bit_length(),
                         writable=(t+required(p)-1).bit_length())
                    for t,p in [(0,1),(0,2),(0,3),(2,3),(4,1),(5,5),(6,6)]
                ])


def main():
    tables = [all_tables(b) for b in range(4)]
    routes = [placements(b) for b in range(10)]
    total = {key: sum(row[key] for row in items)
             for items, keys in [(tables, ["tables", "orbit_shapes",
                                    "binary_label_assignments", "distinct_output_words",
                                    "output_period_strictly_shorter",
                                    "output_enters_earlier", "output_enters_later"]),
                                 (routes, ["orders", "attachments", "visited_vertices"])]
             for key in keys}
    print(dumps(dict(all_tables=tables, constructed=routes, totals=total,
                     negative_controls=controls()), sort_keys=True, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be active")
    main()
