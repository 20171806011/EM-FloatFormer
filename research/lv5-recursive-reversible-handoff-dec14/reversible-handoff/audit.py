"""Exact online handoff oracle. Python standard library. No network, no floats."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import json


def require(condition):
    if not condition:
        raise AssertionError("integer check failed")


def rf(d, mode="return"):
    """Table indexed by old label and receipt, containing destination and colour."""
    n = 1 << d
    return tuple(tuple((a & ((n - 1) ^ x), {"return": a, "consume": 0, "copy": (a, x)}[mode])
                       for a in range(n)) for x in range(n))


def widths(g, m):
    incoming = defaultdict(int)
    for row, count in zip(g, m):
        for symbol in row:
            incoming[symbol] += count
    w = [0] * len(m)
    for (y, _), count in incoming.items():
        w[y] = max(w[y], count)
    return tuple(w)


def divide(w, e):
    return tuple((s + (1 << e) - 1) >> e for s in w)


def code_check(g, m, e):
    """Construct all rank packets, invert them and check actual reachability."""
    z = divide(widths(g, m), e)
    inputs = defaultdict(list)
    for p, row in enumerate(g):
        for a, key in enumerate(row):
            inputs[key].extend((p, old, a) for old in range(m[p]))
    outputs = set()
    used = set()
    for (q, colour), packets in inputs.items():
        for j, incoming in enumerate(packets):
            slot, trash = divmod(j, 1 << e)
            key = q, colour, slot, trash
            require(slot < z[q] and key not in outputs)
            require(inputs[q, colour][(slot << e) + trash] == incoming)
            outputs.add(key)
            used.add((q, slot))
    require(len(used) == sum(z) and len(outputs) == sum(m) * len(g[0]))
    return len(outputs)


def greedy(g, m, cap):
    w = widths(g, m)
    if sum(v > 0 for v in w) > cap:
        raise ValueError("capacity below support")
    for e in range(max(w).bit_length() + 1):
        u = divide(w, e)
        if sum(u) <= cap:
            return u, e
    raise AssertionError("missing feasible width")


def first_fit(g, m, z, b):
    """Separate assignment oracle: try every concrete slot, independent of rank.
    Slots for packets with the same destination and colour are interchangeable.
    Different such buckets have disjoint slots, so first-fit is exact.
    """
    seen = set()
    for p, row in enumerate(g):
        for _ in range(m[p]):
            for q, colour in row:
                for physical_slot in range(z[q] << b):
                    key = q, colour, physical_slot
                    if key not in seen:
                        seen.add(key)
                        break
                else:
                    return False
    return True


def audit_all():
    caps = (5, 4, 2, 3, 5, 2, 4, 5, 5, 3, 2, 5)
    states = [(x, y) for x in range(1, 5) for y in range(1, 6-x)]
    count = Counter()
    for cells in product(tuple(product(range(2), repeat=2)), repeat=4):
        if {x for x, _ in cells} != {0, 1}:
            continue
        g = (cells[:2], cells[2:])
        count["tables"] += 1
        # Up to 2*5=10 packets: four bits suffice for every feasible edge.
        # Charge only the smallest b per identical pair of state vectors.
        # Unused slots are allowed here: a relaxation of reachable-copy DP.
        edges = {}
        for m in states:
            for z in states:
                b = next(k for k in range(5) if first_fit(g, m, z, k))
                edges[m, z] = b
                count["vector_edges"] += 1
        gcur = (1, 1)
        paid = 0
        dp = {gcur: 0}
        for cap in caps:
            gn, e = greedy(g, gcur, cap)
            count["inverted_packets"] += code_check(g, gcur, e)
            gcur = gn
            paid += e
            dp = {z: min(old + edges[m, z] for m, old in dp.items())
                  for z in states if sum(z) <= cap}
            require(paid == min(dp.values()))
            count["prefix_optima"] += 1
            for z, total in dp.items():
                require(all(r <= s << (total - paid) for r, s in zip(gcur, z)))
                count["reserve_vectors"] += 1
    require(count["tables"] == 224 and count["prefix_optima"] == 2688)
    return {"capacities": caps, **dict(count)}


def cycle(d, cap, mode="return"):
    g, m = rf(d, mode), (1,) * (1 << d)
    seen, hist = {}, []
    while m not in seen:
        seen[m] = len(hist)
        nxt, e = greedy(g, m, cap)
        code_check(g, m, e)
        hist.append((m, e))
        m = nxt
    start = seen[m]
    recurrent = hist[start:]
    return {"d": d, "mode": mode, "cap": cap,
            "transient_widths": [e for _, e in hist[:start]],
            "cycle": recurrent,
            "rate": str(Fraction(sum(e for _, e in recurrent), len(recurrent)))}


def critical(d, steps=1024):
    # For positive t: floor(phi^t) is Lucas(t) minus one on even t.
    lucas = [2, 1]
    for _ in range(2, d*steps+1):
        lucas.append(lucas[-1] + lucas[-2])
    g, m = rf(d), (1,) * (1 << d)
    total = nonzero = longest = streak = run_paid = 0
    start = m
    for t in range(1, steps+1):
        n = d*t
        now = (lucas[n] - int(n % 2 == 0)).bit_length() - 1
        e, total = now - total, now
        w = widths(g, m)
        m = divide(w, e)
        residue = [(v << e)-u for v, u in zip(m, w)]
        require(all(0 <= r < (1 << e) for r in residue))
        if any(residue):
            nonzero += 1
            streak = run_paid = 0
            start = m
        else:
            run_paid += e
            streak += 1
            longest = max(longest, streak)
            require(all(v % (1 << run_paid) == 0 for v in start))
    return dict(d=d, steps=steps, charged=total, nonzero_rounds=nonzero,
                longest_exact_run=longest, end_copies=m,
                end_states=sum(m), end_width=(sum(m)-1).bit_length())


def cold_checks():
    rows = []
    for d in range(1, 5):
        g, m = rf(d), (1,) * (1 << d)
        f, prev = 1, 1
        for t in range(25):
            for p, v in enumerate(m):
                k = p.bit_count()
                require(v == f**(d-k) * prev**k)
            require(sum(m) == (f+prev)**d)
            if t in (0, 1, 4, 12, 24):
                rows.append([d, t, sum(m), (sum(m)-1).bit_length(), d*t])
            f, prev = f+prev, f
            m = widths(g, m)
    return rows


def main():
    cs = [cycle(1, c) for c in (2, 3, 4, 7, 8, 16, 32, 64)]
    cs += [cycle(2, c) for c in (4, 8, 16)] + [cycle(1, 2, "consume"),
                                              cycle(1, 3, "consume"), cycle(1, 2, "copy")]
    require([row["rate"] for row in cs] == ["1", "1", "1", "1", "3/4", "3/4",
                                            "5/7", "12/17", "2", "5/3", "3/2",
                                            "2", "1", "0"])
    # Limits on fixed-width port and retention counterexamples.
    x, y = (1, 1), (2, 1)
    require(greedy(rf(1), x, 3) == (y, 0))
    require(greedy(rf(1), y, 2) == (x, 2))
    require(divide(widths(rf(1), x), 1) == x)
    require(divide(widths(rf(1), y), 1) == y)
    result = {"small_universe": audit_all(), "cycles": cs,
              "cold_columns": ["d", "t", "states", "internal_bits", "returned_receipt_bits"],
              "cold": cold_checks(), "critical": [critical(1), critical(2)],
              "status": "PASS"}
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
