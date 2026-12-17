#!/usr/bin/env python3
"""Exact free-clock and D=12 certificates at N=3,...,13; M=N."""
from fractions import Fraction as Q
from verify import SCALE, candidate_walks, check, decimals, graph, hop_count, path_histogram, totals


def deadline_energy(hist, deadline):
    free_e, free_t = totals(hist)
    if free_t[1] <= deadline:
        return free_e
    check(free_t[0] > deadline, "ambiguous free time")
    lo, hi = Q(0), Q(1)
    while totals(hist, hi)[1][1] > deadline:
        hi *= 2
    # Retain a feasible upper price. Only the final verified inequalities
    # certify the answer; bisection is a convenience for finding the price.
    for _ in range(35):
        mid = (lo + hi) / 2
        if totals(hist, mid)[1][1] <= deadline:
            hi = mid
        else:
            lo = mid
    g, t = totals(hist, hi)
    check(t[1] <= deadline, "unverified clock feasibility")
    lower = g[0] - hi*deadline
    upper = g[1] - hi*t[0]
    check(lower <= upper, "invalid fixed-path interval")
    return lower, upper


def sweep():
    print("N | shortest hops | optimal hops | peak | global free-clock E | shortest free-clock E minus global | optimal free-clock T | D=12 at free clock")
    deadline_rows = []
    for n in range(3, 14):
        adj = graph(n)
        a = tuple(range(1, n+1)) + tuple(range(n-1, 0, -1))
        b = (1, 2, 1, *range(3, n+1), *range(n-1, 2, -1), 1, 2, 1)
        check(hop_count(adj) == (len(a), 1), "shortest path count")
        hist_a, _ = path_histogram(adj, a)
        ea, _ = totals(hist_a)
        # This a priori candidate is only a source of an upper bound.
        # All walks with lower energy must survive the complete integer search.
        proposal = a if n < 9 else b
        hist, peak = path_histogram(adj, proposal)
        energy, time = totals(hist)
        walks, _ = candidate_walks(adj, energy[1])
        check(walks == [proposal], "zero-price uniqueness check")
        if hist == hist_a:
            gap = (Q(0), Q(0))
        else:
            gap = (ea[0] - energy[1], ea[1] - energy[0])
            check(gap[0] > 0, "strict separation")
        if time[1] <= 12:
            status = "attains global minimum"
        else:
            check(time[0] > 12, "inconclusive deadline interval")
            status = "infeasible at free clock"
        print(f"{n:2d} | {len(a):2d} | {len(proposal):2d} | {peak:2d} | {decimals(energy)} | {decimals(gap)} | {decimals(time)} | {status}")
        if time[0] > 12:
            incumbent = deadline_energy(hist, Q(12))
            cutoff = Q((SCALE*incumbent[1]).__ceil__(), SCALE)
            contenders, _ = candidate_walks(adj, cutoff)
            check(proposal in contenders, "missing incumbent")
            for competitor in contenders:
                if competitor != proposal:
                    other, _ = path_histogram(adj, competitor)
                    check(deadline_energy(other, Q(12))[0] > incumbent[1], "unresolved competitor")
            short_deadline = deadline_energy(hist_a, Q(12))
            gap12 = (short_deadline[0] - incumbent[1], short_deadline[1] - incumbent[0])
            check(gap12[0] > 0, "shortest path separation at D=12")
            deadline_rows.append((n, len(proposal), len(contenders), incumbent, gap12))
    print("Binding D=12 | optimal hops | surviving candidates | global E(12) | shortest E(12) minus global E(12)")
    for n, hops, count, energy, gap in deadline_rows:
        print(f"{n:2d} | {hops:2d} | {count} | {decimals(energy)} | {decimals(gap)}")


if __name__ == "__main__":
    sweep()
