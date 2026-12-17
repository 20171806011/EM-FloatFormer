#!/usr/bin/env python3
"""Global maximum of the D=10 common-price dual on the nine-node line."""
from fractions import Fraction as Q
from heapq import heappop, heappush

from verify import LONG, SHORT, SCALE, check, graph, path_histogram, sqrt_interval, totals


def enclosure(bounds):
    """Nine displayed decimals, rounded outwards using rational arithmetic."""
    unit = 10**9
    lo, hi = bounds
    def fmt(value):
        return f"{value//unit}.{value%unit:09d}"
    return "[" + fmt((lo*unit).__floor__()) + ", " + fmt((hi*unit).__ceil__()) + "]"


def distances(adj, weights, origin):
    dist = {origin: 0}
    queue = [(0, origin)]
    while queue:
        value, v = heappop(queue)
        if value != dist[v]:
            continue
        for u, k, _ in adj[v]:
            proposal = value + weights[k]
            if u not in dist or proposal < dist[u]:
                dist[u] = proposal
                heappush(queue, (proposal, u))
    check(len(dist) == len(adj) and dist[origin] == 0, "invalid potential domain")
    for v, row in enumerate(adj):
        for u, k, _ in row:
            check(dist[u] <= dist[v] + weights[k], "Bellman inequality")
    return dist


def price_search(adj, price, witness, expected):
    """Enclose every possibly optimal prefix across the entire price interval."""
    lo, hi = price
    hist, _ = path_histogram(adj, witness)
    cutoff = totals(hist, hi)[0][1] * SCALE
    check(cutoff.denominator == 1, "cutoff scale")
    weights = [sqrt_interval(Q(4*k + 2) + 4*lo)[0] for k in range(9)]
    goal = len(adj)//2
    forward = distances(adj, weights, 0)
    backward = distances(adj, weights, goal)
    edges = [[] for _ in adj]
    excess = []
    for s, row in enumerate(adj):
        for u, k, j in row:
            bound = forward[s] + weights[k] + backward[u]
            if bound <= cutoff:
                edges[s].append((u, k, j))
            else:
                excess.append(Q(bound - cutoff, SCALE))
    walks = []
    stack = [(0, (), 0)]
    while stack:
        s, path, value = stack.pop()
        if value + backward[s] > cutoff:
            continue
        if s == goal:
            walks.append(path)
            continue
        for u, k, j in edges[s]:
            stack.append((u, (*path, j), value + weights[k]))
    check(sorted(walks) == sorted(expected), "unexpected competing walks")
    edge_count = sum(map(len, edges))
    min_excess = min(excess)
    print(f"  retained directed edges={edge_count}; surviving walks={len(walks)}; minimum excluded edge excess over cutoff in {enclosure((min_excess, min_excess))}")
    return edge_count


def verify_dual():
    adj = graph()
    ha, _ = path_histogram(adj, SHORT)
    hb, _ = path_histogram(adj, LONG)
    # x* = (-25 + sqrt(688))/6 is the positive zero of 12x^2+100x-21.
    rlo, rhi = sqrt_interval(Q(688))
    lo, hi = (Q(rlo,SCALE)-25)/6, (Q(rhi,SCALE)-25)/6
    check(Q(204959016,10**9) < lo < hi < Q(204959017,10**9), "price enclosure")
    check(12*lo**2 + 100*lo < 21 < 12*hi**2 + 100*hi, "quadratic root")
    print("lambda=0 bidirectional edge certificate")
    check(price_search(adj, (Q(0),Q(0)), LONG, [LONG]) == 19, "free price edge union")
    print(f"lambda*=(-25+sqrt(688))/6 in {enclosure((lo,hi))}")
    check(price_search(adj, (lo,hi), SHORT, [SHORT,LONG]) == 32, "crossing edge union")

    ga_lo, ta_lo = totals(ha, lo)
    ga_hi, ta_hi = totals(ha, hi)
    _, tb_lo = totals(hb, lo)
    _, tb_hi = totals(hb, hi)
    check(ta_lo[1] < 10 < tb_hi[0], "left/right dual slopes")
    print(f"  T_A(lambda*) in {enclosure((ta_hi[0], ta_lo[1]))}; T_B(lambda*) in {enclosure((tb_hi[0], tb_lo[1]))}")
    dual = ga_lo[0]-10*hi, ga_hi[1]-10*lo
    ea, _ = totals(ha)
    gap = ea[0]-dual[1], ea[1]-dual[0]
    check(0 < gap[0] <= gap[1], "strict gap")
    print(f"D=10 attained common-price dual maximum in {enclosure(dual)}; primal minus dual in {enclosure(gap)}")


if __name__ == "__main__":
    verify_dual()
