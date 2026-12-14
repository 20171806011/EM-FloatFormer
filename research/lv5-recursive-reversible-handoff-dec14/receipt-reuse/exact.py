"""Standalone finite checks; Python 3.10+, no dependencies or hidden inputs."""
import itertools as it
import json
from math import comb


def bits(x, e):
    return tuple((x >> i) & 1 for i in e)


def scalar_fibers():
    # Exhaust every possible four-point tight fiber on the five-cycle.
    edges = [(i, (i + 1) % 5) for i in range(5)]
    proj = [[bits(x, e) for x in range(32)] for e in edges]
    def readable(S):
        return all(len({p[x] for x in S}) <= 2 for p in proj)
    good = [S for S in it.combinations(range(32), 4) if readable(S)]
    assert not any(readable(S) for S in it.combinations(range(32), 5))
    possible = [{(x, y) for S in good if len({p[x] for x in S}) == 1
                 for x in S for y in S} for p in proj]
    # A successor responding to this edge must preserve all words of each
    # reply class. If the pair is constant, staying in the same cell works.
    def survives(S):
        for p, allowed in zip(proj, possible):
            classes = {p[x] for x in S}
            if len(classes) == 1:
                continue
            for a in classes:
                u = [x for x in S if p[x] == a]
                if len(u) != 2 or tuple(u) not in allowed:
                    return False
        return True
    assert good and not any(survives(S) for S in good)
    # No unbalanced varied split was silently excluded.
    assert all(sum(p[x] == p[S[0]] for x in S) in (2, 4)
               for S in good for p in proj)
    return dict(tight_candidates=comb(32,4), tight_readable=len(good),
                size5_candidates=comb(32,5), size5_readable=0, tight_survivors_H2=0)


def ladder(k):
    vs = range(2*k)
    active = {frozenset((i, j)) for i, j in it.combinations(vs, 2)
              if i//2 == j//2 or j-i == 2}
    all_requests = {frozenset((i,j)) for i,j in it.combinations(vs,2)} - active
    attacks = [{e for e in all_requests if i in e} for i in vs]
    counts = []
    while active:
        counts.append(len(active))
        adj = [set() for _ in vs]
        for u, v in active:
            adj[u].add(v)
            adj[v].add(u)
        def defend(I):
            for i in I:
                v, = I - {i}
                if any(not (adj[v] - e) for e in attacks[i]):
                    return False
            return True
        active = {I for I in active if defend(I)}
    counts.append(0)
    assert counts == [3*(k-2*t)-2 for t in range((k+1)//2)] + [0]
    return counts


def channels():
    # All 2^7 causal strategies for one given source with three replies.
    possible = set()
    for tree in range(1 << 7):
        admissible = 0
        for word in range(8):
            i, misses = 0, 0
            for step in range(3):
                y = (word >> step) & 1
                misses += y ^ ((tree >> i) & 1)
                i = 2*i + 1 + y
            if misses <= 1:
                admissible |= 1 << word
        assert admissible.bit_count() == 4
        possible.add(admissible)
    disjoint = [(a,b) for a,b in it.combinations(sorted(possible),2) if not a & b]
    assert disjoint and all(a | b == 255 for a,b in disjoint)
    return dict(causal_trees=128, distinct_spheres=len(possible),
                disjoint_sphere_pairs=len(disjoint), alphabet=8, sphere_mass=4)


def rot(x, k):
    return x[k:] + x[:k]


def cost(x,y):
    return sum(max(b-a,0) for a,b in zip(x,y))


def thresholds(B):
    return (5*B+1)//2, (25*B+7)//8, (10*B+2)//3


def schedules(B):
    l1,l2,l3 = thresholds(B)
    h,l = (B+1)//2, B//2
    root1 = (h,l,h,l,h)
    leaf = (B,B,0,0,0)
    b = (B+2)//3
    steady = (B,B,b,B-b,b)
    d = [(i+1)*l2//5 - i*l2//5 for i in range(5)]
    root2 = tuple(d[i] for i in [0,3,1,4,2]) if B > 1 else steady
    u = (B+7)//8
    mid = (B,B,u,B-u,u)
    tests = [(root1,leaf,l1),(root2,mid,l2),(mid,leaf,l2),(steady,steady,l3)]
    for x,y,M in tests:
        assert max(sum(x),sum(y)) <= M and y[:2] == (B,B)
        assert all(0 <= a <= B for a in x+y)
        assert max(cost(rot(x,i),y) for i in range(5)) <= B
    return [list(row[:2]) for row in tests]


def packet_dp(B):
    # Independent all-integer stock viability. Orient the requested edge as
    # the first two cells. No assumed shape or symmetry of the start stock.
    radix = B+1
    N = radix**5
    all_x = list(it.product(range(radix),repeat=5))
    lookup = {x:i for i,x in enumerate(all_x)}
    rots = [tuple(lookup[rot(x,k)] for k in range(5)) for x in all_x]
    totals = list(map(sum,all_x))
    limits = thresholds(B)
    out = {}
    for M in sorted(set(limits) | {v-1 for v in limits}):
        alive = [v <= M for v in totals]
        counts = []
        for _ in range(3):
            # min_y positive-part cost to reach any viable successor y;
            # exact separable forward/backward min transform on each axis.
            dist = [5*B+1]*N
            for i in range(N-radix**3,N):
                if alive[i]:
                    dist[i] = 0
            for h in range(5):
                step = radix**h
                for i in range(step,N):
                    if i//step % radix and dist[i-step] < dist[i]:
                        dist[i] = dist[i-step]
                for i in range(N-step-1,-1,-1):
                    if i//step % radix < B and dist[i+step]+1 < dist[i]:
                        dist[i] = dist[i+step]+1
            alive = [v <= M and all(dist[j] <= B for j in ids)
                     for v, ids in zip(totals,rots)]
            counts.append(sum(alive))
        assert [bool(c) for c in counts] == [v <= M for v in limits]
        out[M] = counts
    return dict(minima=limits, root_counts_by_capacity=out)


def main():
    if not __debug__:
        raise RuntimeError("Use standard Python, not -O")
    result = dict(channel=channels(), five_cycle=scalar_fibers(),
                  ladders={k:ladder(k) for k in range(2,41)},
                  c5_integer={B:packet_dp(B) for B in range(1,9)},
                  c5_schedules={B:schedules(B) for B in range(1,9)})
    for B in range(9,4097):
        schedules(B)
    result["c5_controller_widths_checked"] = 4096
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
