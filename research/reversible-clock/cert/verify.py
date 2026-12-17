#!/usr/bin/env python3
"""Rebuild and verify the 9-node midpoint-retention certificates with integer arithmetic."""
from collections import deque
from fractions import Fraction as Q
from heapq import heappop, heappush
from math import isqrt

N = 9
START = 0
SCALE = 10**12
CUTOFF = Q(70802, 1000)
SHORT = tuple(range(1, 10)) + tuple(range(8, 0, -1))
LONG = (1, 2, 1, *range(3, 10), *range(8, 2, -1), 1, 2, 1)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def graph(n=N):
    """Edges store neighbor, smaller endpoint cardinality k, 1-based toggle."""
    adj = []
    for s in range(1 << n):
        row = []
        for j in range(n):
            if j == 0 or s & (1 << (j - 1)):
                u = s ^ (1 << j)
                row.append((u, min(s.bit_count(), u.bit_count()), j + 1))
        adj.append(row)
    return adj


def sqrt_interval(x):
    """Two adjacent multiples of SCALE^-1 enclosing sqrt(x) (or one for an exact root)."""
    q = x * SCALE**2
    low = isqrt(q.numerator // q.denominator)
    high = low if low**2 == q else low + 1
    check(low**2 <= q <= high**2, "invalid square-root enclosure")
    return (low, high)


def path_histogram(adj, path):
    s = START
    hist = [0] * (len(adj).bit_length() - 1)
    peak = 0
    for j in path:
        moves = [(u, k) for u, k, label in adj[s] if label == j]
        check(len(moves) == 1, "illegal toggle")
        s, k = moves[0]
        hist[k] += 1
        peak = max(peak, s.bit_count())
    check(s == len(adj)//2, "unclean end state")
    return hist, peak


def totals(hist, multiplier=Q(0)):
    """Intervals for sum 2 sqrt(m+lambda) and sum 1/sqrt(m+lambda)."""
    energy = [0, 0]
    time = [0, 0]
    for k, count in enumerate(hist):
        shifted = Q(2*k + 1, 2) + multiplier
        for target, radicand in ((energy, 4*shifted), (time, 1/shifted)):
            lo, hi = sqrt_interval(radicand)
            target[0] += count * lo
            target[1] += count * hi
    return tuple(Q(v, SCALE) for v in energy), tuple(Q(v, SCALE) for v in time)


def hop_count(adj):
    dist = {START: 0}
    ways = {START: 1}
    queue = deque([START])
    while queue:
        s = queue.popleft()
        for u, _, _ in adj[s]:
            if u not in dist:
                dist[u] = dist[s] + 1
                ways[u] = 0
                queue.append(u)
            if dist[u] == dist[s] + 1:
                ways[u] += ways[s]
    return dist[len(adj)//2], ways[len(adj)//2]


def integer_potential(adj, weights):
    goal = len(adj)//2
    dist = {goal: 0}
    queue = [(0, goal)]
    while queue:
        value, s = heappop(queue)
        if value != dist[s]:
            continue
        for u, k, _ in adj[s]:
            trial = value + weights[k]
            if u not in dist or trial < dist[u]:
                dist[u] = trial
                heappush(queue, (trial, u))
    check(len(dist) == len(adj) and dist[goal] == 0, "incomplete potential")
    for s, row in enumerate(adj):
        for u, k, _ in row:
            check(dist[s] <= weights[k] + dist[u], "invalid Bellman inequality")
    return dist


def candidate_walks(adj, cutoff=CUTOFF):
    """Every schedule of energy at most cutoff has an enumerated first-goal prefix."""
    n = len(adj).bit_length() - 1
    goal = 1 << (n - 1)
    weights = [sqrt_interval(Q(4*k + 2))[0] for k in range(n)]
    check(min(weights) > 0, "nonpositive search increments")
    potential = integer_potential(adj, weights)
    bound = cutoff * SCALE
    check(bound.denominator == 1, "cutoff encoding")
    stack = [(START, 0, ())]
    completions = []
    expanded = 0
    while stack:
        s, value, path = stack.pop()
        if value + potential[s] > bound:
            continue
        expanded += 1
        if s == goal:
            completions.append(path)
            continue
        for u, k, j in adj[s]:
            stack.append((u, value + weights[k], (*path, j)))
    return completions, expanded


def decimals(interval):
    """Outward rounding to six decimal places, integer arithmetic only."""
    lo, hi = interval
    den = 10**6
    def label(z):
        return f"{z//den}.{z%den:06d}"
    return "[" + label((lo * den).__floor__()) + ", " + label((hi * den).__ceil__()) + "]"


def verify():
    adj = graph()
    hops, number = hop_count(adj)
    check((hops, number) == (17, 1), "minimum-hop multiplicity changed")
    found, expanded = candidate_walks(adj)
    check(sorted(found) == sorted([SHORT, LONG]), "unexpected low-energy candidate")
    print(f"N={N}  M={N}  states={len(adj)}  directed_edges={sum(map(len, adj))}")
    print(f"minimum_hops={hops}  number_of_minimum_hop_paths={number}")
    print(f"cutoff={CUTOFF}  surviving_prefixes_including_endpoints={expanded}  completed_walks={len(found)}")
    hist_a, peak_a = path_histogram(adj, SHORT)
    hist_b, peak_b = path_histogram(adj, LONG)
    ea, ta = totals(hist_a)
    eb, tb = totals(hist_b)
    for path, peak, hist, energy, time in ((SHORT, peak_a, hist_a, ea, ta),
                                         (LONG, peak_b, hist_b, eb, tb)):
        print(f"{len(path)} toggles {list(path)}")
        print(f"  peak={peak}  counts(k=0..8)={hist}  E0={decimals(energy)}  T0={decimals(time)}")
    check((peak_a, peak_b) == (9, 8), "unexpected peak occupancy")
    check(max(ta[1], tb[1]) < 12 and eb[1] < ea[0] < ea[1] < CUTOFF, "D=12 certificate failed")
    print("D=12 global minimizer: 19 toggles; feasible at its unconstrained optimal clock.")
    lower_b = totals(hist_b, Q(1, 2))[0][0] - 5
    check(ta[1] < 10 and lower_b > ea[1], "D=10 certificate failed")
    print(f"D=10 global minimizer: 17 toggles; 19-toggle lower bound at lambda=1/2 lies in {decimals((lower_b,lower_b))}.")
    split = Q(1, 8)
    # Each fixed set of unconstrained times supplies an affine upper bound on the dual.
    check(tb[0] > 10 and ta[1] < 10, "slope signs")
    upper = max(eb[1] + split*(tb[1]-10), ea[1] + split*(ta[1]-10))
    check(upper < Q(7073, 100) < ea[0], "dual gap certificate failed")
    print(f"D=10 common-price dual upper certificate in {decimals((upper,upper))}; primal in {decimals(ea)}.")
    # At D >= T_A(0), A is feasible below the same cutoff used by the walk enumeration.
    # H_B(lambda) = g_B(lambda) - lambda*T_B(lambda) is increasing for lambda>0.
    lam_lo, lam_hi = Q(63955863, 10**8), Q(63955865, 10**8)
    gb_lo, tb_lo = totals(hist_b, lam_lo)
    gb_hi, tb_hi = totals(hist_b, lam_hi)
    check(gb_lo[1] - lam_lo*tb_lo[0] < ea[0], "lower price bracket")
    check(gb_hi[0] - lam_hi*tb_hi[1] > ea[1], "upper price bracket")
    cross = tb_hi[0], tb_lo[1]
    check(ta[1] < cross[0] < cross[1] < tb[0], "crossover bracket")
    print(f"For D >= T_17(0), the sole crossover is D* in {decimals(cross)}.")


if __name__ == "__main__":
    verify()
