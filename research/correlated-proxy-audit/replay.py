#!/usr/bin/env python3
"""Exact integer stress tests; the flow oracles do not use the threshold theorem."""
from collections import deque
from fractions import Fraction
from math import comb
import json


def scan(n, w, q):
    """Compute all n+2 center choices from conditional count weights."""
    assert n % 2 and 0 <= w <= n and 0 < q < 1
    t, k = (n+1)//2, n//2-w
    flip, den = q.numerator, q.denominator
    pos, neg = [0]*(n+1), [0]*(n+1)
    wings = total = 0
    for j in range(n+1):
        for a in range(j+1):
            for d in range(n-j+1):
                weight = (comb(n, j)*comb(j, a)*comb(n-j, d)
                          * (den-flip)**(a+d)*flip**(n-a-d))
                total += weight
                positive = n-j+a-d >= t
                if a <= k and d <= k:
                    (pos if positive else neg)[j] += weight
                elif (a <= k and positive) or (d <= k and not positive):
                    wings += weight
    assert total == (2*den)**n
    assert pos == neg[::-1]
    values = [wings+sum(neg)]
    for plus, minus in zip(pos, neg):
        values.append(values[-1]+plus-minus)
    assert values == values[::-1]
    return values, total


class Network:
    def __init__(self, size):
        self.edges = [[] for _ in range(size)]
        self.s, self.t = size-2, size-1

    def add(self, u, v, cap):
        forward, reverse = [v, cap, None], [u, 0, None]
        forward[2], reverse[2] = reverse, forward
        self.edges[u].append(forward)
        self.edges[v].append(reverse)

    def mincut(self, limit):
        """Dinic with integer capacities. Return flow and reachable source side."""
        s, t = self.s, self.t
        value = 0
        while True:
            level = [-1]*len(self.edges)
            level[s] = 0
            queue = deque([s])
            while queue:
                u = queue.popleft()
                for v, cap, _ in self.edges[u]:
                    if cap and level[v] < 0:
                        level[v] = level[u]+1
                        queue.append(v)
            if level[t] == -1:
                return value, [d >= 0 for d in level]
            cursor = [0]*len(self.edges)

            def push(u, upper):
                if u == t:
                    return upper
                while cursor[u] < len(self.edges[u]):
                    edge = self.edges[u][cursor[u]]
                    v, cap, rev = edge
                    if cap and level[v] == level[u]+1:
                        amount = push(v, min(upper, cap))
                        if amount:
                            edge[1] -= amount
                            rev[1] += amount
                            return amount
                    cursor[u] += 1
                return 0

            while (amount := push(s, limit)):
                value += amount


def packet_graph(n):
    """All actual packets, edges turn one 0 bit into a 1."""
    mask = (1 << n)-1
    for z in range(4**n):
        x, y = z & mask, z >> n
        edges = [z | (1 << i) for i in range(2*n) if not z & (1 << i)]
        yield x.bit_count(), (x ^ y).bit_count(), 1, edges


def type_graph(n):
    """All permutation orbits: 11, 10, 01, 00. Edges turn one 0 into 1."""
    nodes = [(a, b, c, n-a-b-c) for a in range(n+1)
             for b in range(n-a+1) for c in range(n-a-b+1)]
    assert len(nodes) == comb(n+3, 3)
    index = {node: i for i, node in enumerate(nodes)}
    for a, b, c, d in nodes:
        edges = []
        if d:
            edges.extend([index[a, b+1, c, d-1], index[a, b, c+1, d-1]])
        if b:
            edges.append(index[a+1, b-1, c, d])
        if c:
            edges.append(index[a+1, b, c-1, d])
        yield a+b, b+c, comb(n, a)*comb(n-a, b)*comb(n-a-b, c), edges


def oracle(n, w, q, graph):
    """Source side = output 1. Pay for correct answers, so subtract mincut."""
    rows = list(graph(n))
    flip, den = q.numerator, q.denominator
    total = (2*den)**n
    net = Network(len(rows)+2)
    weights = []
    for i, (size_x, distance, copies, children) in enumerate(rows):
        weight = copies*(den-flip)**(n-distance)*flip**distance
        weights.append(weight)
        if 2*size_x > n:
            net.add(i, net.t, weight)
            if distance <= w:
                net.add(net.s, i, total+1)
        else:
            net.add(net.s, i, weight)
            if distance <= w:
                net.add(i, net.t, total+1)
        for j in children:
            net.add(i, j, total+1)
    assert sum(weights) == total
    cost, one = net.mincut(total+1)
    wrong = 0
    for i, (size_x, distance, _, children) in enumerate(rows):
        assert not one[i] or all(one[j] for j in children)
        if one[i] != (2*size_x > n):
            assert distance > w
            wrong += weights[i]
    assert cost+wrong == total
    return wrong


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    checks = {"full_packet_min_cuts": 0, "orbit_min_cuts": 0}
    examples = []
    for n in (1, 3, 5, 7, 9, 13):
        for q in map(Fraction, ("1/10", "1/4", "2/5", "1/2")):
            for w in range(n//2+2):
                scores, _ = scan(n, w, q)
                assert max(scores) == oracle(n, w, q, type_graph)
                checks["orbit_min_cuts"] += 1
                if n <= 5:
                    assert max(scores) == oracle(n, w, q, packet_graph)
                    checks["full_packet_min_cuts"] += 1

    for n, w, q_str in [(13, 0, "1/4"), (19, 1, "2/5"), (25, 1, "1/4"),
                        (25, 4, "1/4"), (63, 1, "1/10")]:
        q = Fraction(q_str)
        scores, total = scan(n, w, q)
        optimum, majority = max(scores), scores[(n+1)//2]
        assert optimum == oracle(n, w, q, type_graph)
        checks["orbit_min_cuts"] += 1
        if w == 4:
            assert optimum == majority
        else:
            assert optimum > max(majority, scores[0])
        examples.append({
            "n": n, "width": w, "q": str(q), "orbit_vertices": comb(n+3, 3),
            "optimal_center_thresholds": [r for r, s in enumerate(scores) if s == optimum],
            "worst_risk": str(Fraction(optimum, total)),
            "majority_center": str(Fraction(majority, total)),
            "constant_center": str(Fraction(scores[0], total)),
            "strict_gain_over_best_of_those_two": str(Fraction(
                optimum-max(majority, scores[0]), total))})
    print(json.dumps({"checks": checks, "examples": examples}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
