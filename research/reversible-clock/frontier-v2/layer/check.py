"""Arbitrary-endpoint top-layer recurrence against independent complete-state baselines."""
from fractions import Fraction as Q
from functools import lru_cache
from heapq import heappop, heappush
from math import isqrt, lcm

# Finite kernels in these tests are far below this sentinel: a simple path has
# <32 edges in fixed-price tests; a budget of 8 ticks affords at most 8 edges.
INF = 10**30


def check(flag, reason):
    if not flag:
        raise AssertionError(reason)


class Algebra:
    """Scalar min-plus (budget zero index), or budget curves for half-unit ticks."""
    def __init__(self, ticks=None, price=Q(0)):
        self.ticks = ticks
        self.price = price
        self.last = ticks or 0
        self.zero = (0,)*(self.last+1)
        self.infinity = (INF,)*(self.last+1)
        self.scale = 10**6 if ticks is None else 4*lcm(*range(1,ticks+1))

    @lru_cache(None)
    def raw(self, k):
        if self.ticks is None:
            rhs = (Q(4*k+2)+4*self.price)*self.scale**2
            lo = isqrt(rhs.numerator//rhs.denominator)
            check(lo**2 <= rhs < (lo+1)**2, "square-root enclosure")
            return (lo,)
        # Exact physical durations i/2 and normalized per-step energy.
        costs = [(Q(2,i)+Q((2*k+1)*i,4))*self.scale for i in range(1,self.ticks+1)]
        check(all(v.denominator == 1 for v in costs), "integer tick costs")
        return (INF,*(v.numerator for v in costs))

    @lru_cache(None)
    def edge(self,k):
        raw = self.raw(k)
        return tuple(min(raw[:i+1]) for i in range(len(raw)))

    def plus(self,a,b):
        return tuple(min(x,y) for x,y in zip(a,b))

    def times(self,a,b):
        if self.ticks is None:
            return (min(INF,a[0]+b[0]),)
        if a[-1] == INF or b[-1] == INF:
            return self.infinity
        return tuple(min(INF,min(a[i]+b[d-i] for i in range(d+1))) for d in range(self.last+1))


def layered(n, held, cap, alg):
    @lru_cache(None)
    def solve(level,r):
        if level == 0:
            return [[alg.zero if r <= cap else alg.infinity]]
        low,high = solve(level-1,r), solve(level-1,r+1)
        size = 1<<(level-1)
        portals = [(z,alg.edge(r+z.bit_count())) for z in range(size)
                   if (level == 1 or z & (size//2)) and r+z.bit_count()+1 <= cap]

        def across(left,right):
            result = [[alg.infinity]*size for _ in range(size)]
            for a in range(size):
                for z,flip in portals:
                    first = alg.times(left[a][z],flip)
                    if first[-1] == INF:
                        continue
                    for b in range(size):
                        if right[z][b][-1] != INF:
                            value = alg.times(first,right[z][b])
                            result[a][b] = alg.plus(value,result[a][b])
            return result

        rise = across(low,high)
        fall = list(zip(*rise))
        excursion = across(fall,high)
        stay = [[alg.plus(high[a][b],excursion[a][b]) for b in range(size)] for a in range(size)]
        return [list(low[a])+rise[a] for a in range(size)] + [list(fall[a])+stay[a] for a in range(size)]
    return solve(n,held)


def complete_graph(n,held,cap,alg):
    size = 1<<n
    adj = [[] for _ in range(size)]
    for s in range(size):
        if s.bit_count()+held > cap:
            continue
        for j in range(n):
            u = s^(1<<j)
            if (j == 0 or s & (1<<(j-1))) and u.bit_count()+held <= cap:
                k = held + min(s.bit_count(),u.bit_count())
                adj[s].append((u,k))
    rows = []
    for origin in range(size):
        if origin.bit_count()+held > cap:
            rows.append([alg.infinity]*size)
        elif alg.ticks is None:
            dist = [INF]*size
            dist[origin] = 0
            heap = [(0,origin)]
            while heap:
                val,s = heappop(heap)
                if val != dist[s]:
                    continue
                for u,k in adj[s]:
                    candidate = val+alg.raw(k)[0]
                    if candidate < dist[u]:
                        dist[u] = candidate
                        heappush(heap,(candidate,u))
            rows.append([(v,) for v in dist])
        else:
            by_time = [[INF]*size for _ in range(alg.ticks+1)]
            by_time[0][origin] = 0
            for d in range(1,alg.ticks+1):
                current = by_time[d-1].copy()
                for i in range(1,d+1):
                    for s,val in enumerate(by_time[d-i]):
                        if val == INF:
                            continue
                        for u,k in adj[s]:
                            current[u] = min(current[u],val+alg.raw(k)[i])
                by_time[d] = current
            rows.append(list(zip(*by_time)))
    return rows


def verify():
    scalar = budget_entries = 0
    for n in range(1,6):
        for held in (0,1):
            for cap in range(0,n+held+1):
                for price in (Q(0),Q(3,2)):
                    alg = Algebra(price=price)
                    check(layered(n,held,cap,alg) == complete_graph(n,held,cap,alg), "priced matrix")
                    scalar += (1<<n)**2
                alg = Algebra(ticks=8)
                result = layered(n,held,cap,alg)
                check(result == complete_graph(n,held,cap,alg), "budget matrix")
                budget_entries += (1<<n)**2*9
    alg = Algebra(ticks=8)
    unrestricted = layered(5,0,4,alg)[24][29][8]
    permanent = layered(4,1,4,alg)[8][13][8]
    check((Q(unrestricted,alg.scale),Q(permanent,alg.scale)) == (Q(39,2),Q(59,2)), "strict excursion")
    state,energy = 24,Q(0)
    witness = [(5,2),(1,2),(2,1),(3,1),(2,1),(5,1)]
    for j,ticks in witness:
        check(j == 1 or state & (1<<(j-2)), "witness prerequisite")
        neighbor = state^(1<<(j-1))
        check(neighbor.bit_count() <= 4, "witness cap")
        k = min(state.bit_count(),neighbor.bit_count())
        energy += Q(2,ticks)+Q((2*k+1)*ticks,4)
        state = neighbor
    check(state == 29 and energy == Q(39,2) and sum(i for _,i in witness) == 8,
          "continuous excursion witness")
    price0 = Algebra()
    lower = complete_graph(4,1,4,price0)[8][13][0]
    check(Q(lower,price0.scale)>Q(39,2), "continuous keep-on lower bound")
    print(f"fixed-price ordered endpoint instances={scalar}; tick-budget ordered endpoint entries={budget_entries}")
    print(f"N=5 cap=4 endpoints=24,29 D=4 (8 half-ticks): best=39/2, never remove node 5=59/2")
    print(f"continuous-time always-on lower bound at price zero: {lower}/{price0.scale} > 39/2")


if __name__ == "__main__":
    verify()
