"""A second implementation, using bits, hidden signs and raw likelihoods.

No call to the support-family solver. Enumeration here is a finite audit.
The lower proof for all real actions uses the radius inequality in EIGHT.md.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
import json


@dataclass(frozen=True)
class K:
    """Rational coefficients of 1 and sqrt(5)."""
    u: F = F(0)
    v: F = F(0)

    def __add__(self, other):
        o = other if isinstance(other, K) else K(other)
        return K(self.u + o.u, self.v + o.v)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.u, -self.v)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        o = other if isinstance(other, K) else K(other)
        return K(self.u*o.u + 5*self.v*o.v, self.u*o.v + self.v*o.u)

    __rmul__ = __mul__

    def rational(self):
        assert self.v == 0
        return self.u

    def positive(self):
        if self.u >= 0 and self.v >= 0:
            return self.u + self.v > 0
        if self.u <= 0 and self.v <= 0:
            return False
        d = self.u*self.u - 5*self.v*self.v
        return d > 0 if self.u > 0 else d < 0


WINDOWS = tuple(product((0, 1), repeat=3))
R = F(1, 2)
P = (F(3, 5), F(4, 5))


def plant(w):
    older, middle, _ = w
    # Stereographic parameter on the rescaled physical history.
    t = F(middle - (1-older)*(1-middle), 2)
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))


def next_window(w, b):
    return w[1:] + (b,)


def reachable(table, first=0):
    seen = set()
    stack = [((0, 0, 0), first)]
    while stack:
        w, m = stack.pop()
        if (w, m) not in seen:
            seen.add((w,m))
            stack.extend((next_window(w,b),table[2*m+b]) for b in (0,1))
    return seen


def far(w, v):
    return sum((x-y)**2 for x, y in zip(plant(w), plant(v))) / 32


RAD = {(w,v): far(w,v) for w in WINDOWS for v in WINDOWS}


def graph_cost(table):
    cells = [[] for _ in range(len(table)//2)]
    for w,m in reachable(table):
        cells[m].append(w)
    return max(RAD[w,v] for cell in cells for w in cell for v in cell)


def audit_tables():
    return {str(m): {str(e):num for e,num in sorted(Counter(
            graph_cost(t) for t in product(range(m), repeat=2*m)).items())}
            for m in range(1,5)}


def coloring(depth):
    # Prefix-free isolated compression. Each future word can receive its own decoder.
    def conflict(w, v):
        stack = [(w,v,0)]
        worst = F(0)
        while stack:
            a,b,n = stack.pop()
            worst = max(worst,RAD[a,b])
            if n < depth:
                stack.extend((next_window(a,z),next_window(b,z),n+1) for z in [0,1])
        return worst
    pairs = {(w,v):conflict(w,v) for w in WINDOWS for v in WINDOWS}

    def fit(used, idx, limit, e):
        if idx == len(WINDOWS):
            return True
        w = WINDOWS[idx]
        for cell in used:
            if all(pairs[w,v] <= e for v in cell):
                cell.append(w)
                if fit(used,idx+1,limit,e):
                    return True
                cell.pop()
        return len(used)<limit and fit(used+[[w]],idx+1,limit,e)

    return {str(e):next(m for m in range(1,9) if fit([],0,m,e))
            for e in sorted(set(RAD.values()))}


def realization(cap, classes):
    if cap == 0:
        assert len(classes) == 1
        return tuple(K(t) for t in next(iter(classes))), K(F(1))
    if cap == F(1,40):
        assert len({v for _,v in classes if v != 0}) <= 1
        s = -1 if any(y<0 for _,y in classes) else 1
        return (K(v=F(2,5)),K(v=F(s,5))), K(v=F(2,5))
    assert cap == F(2,25)
    return (K(F(1)), K()), K(F(3,5))


@lru_cache(None)
def evaluate(w, command, gain):
    assert sum(a*a for a in command).rational() == 1
    u = plant(w)
    truth = list(product((-1,1), repeat=2))
    total = K()
    evidence = K()
    for t in truth:
        for z in (-1,1):
            weight = (1 + sum(a*b for a,b in zip(command,u))*z*R*
                      sum(x*y for x,y in zip(t,P))) * F(1,2)
            assert weight.positive() and (K(1)-weight).positive()
            if z == 1:
                evidence += weight * F(1,4)
            # After z only its sign survives. The response table is shared by all names.
            for j in (0,1):
                error = gain*z*R*P[j] - t[j]
                total += weight*error*error*F(1,8)
    assert evidence.rational() == F(1,2)
    return total.rational()


def audit_reach(record):
    cap = F(record[0])
    data = record[1]
    cells = data["cells"]
    table = tuple(c for row in data["step"] for c in row)
    assert len(table) == 2*len(cells)
    seen = reachable(table,data["start"])
    assert {w for w,_ in seen} == set(WINDOWS)
    observed = []
    gains = set()
    for w,m in sorted(seen):
        assert WINDOWS.index(w) in cells[m]
        command, gain = realization(cap,{plant(WINDOWS[i]) for i in cells[m]})
        gains.add(gain)
        observed.append(evaluate(w,command,gain))
    assert len(gains) == 1
    assert max(observed) == F(7,8) + cap
    return {"reachable_pairs":len(seen), "worst_raw_risk":str(max(observed)),
            "squared_response_multiplier":str((gain*gain).rational())}


def independent():
    exact_profiles = set()
    for w in WINDOWS:
        exact_profiles.add((plant(w),plant(next_window(w,0))))
        assert evaluate(w,tuple(K(t) for t in plant(w)),K(1)) == F(7,8)
        assert evaluate(w,tuple(K(t) for t in plant(w)),K(0)) == 1
    assert len(exact_profiles) == 6
    hist = audit_tables()
    assert list(map(lambda m:min(map(F,hist[str(m)])),range(1,5))) == [F(2,25)]*3 + [F(1,40)]
    assert sum(sum(v.values()) for v in hist.values()) == 1+16+729+65536
    return {"oracle_tables":hist, "immediate":coloring(0), "one_cut":coloring(3),
            "exact_profiles":len(exact_profiles), "one_post_raw_risk":"1"}


if __name__ == "__main__":
    print(json.dumps(independent(), indent=2, sort_keys=True))
