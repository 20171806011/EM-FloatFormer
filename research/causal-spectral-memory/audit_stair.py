"""Finite exact oracle for the first pulse of the same smooth system.

All actions used in the upper bound are rational unit vectors.  A separate
interval-cover dynamic program computes the best time-homogeneous width
without using the triangular identity in the written argument.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json

T = 8
ETA = F(1,4**8)
LATER = F(1,4**1024)
LAMBDA = F(1,32)
Q = (F(3,5),F(4,5))


def antichains(t, d):
    """All inclusion-minimal-by-containment interval families covering 0..t."""
    def extend(chain, left, right):
        if right == t:
            yield chain
            return
        for a in range(left+1,right+2):
            for b in range(max(a,right+1), min(t,a+d)+1):
                yield from extend(chain+((a,b),),a,b)
    return extend((),-1,-1)


def flag(a,b):
    return 1 << ((T+1)*a+b)


@lru_cache(None)
def mask(a,b):
    return sum(flag(x,y) for x in range(a,b+1) for y in range(x,b+1))


def dynamic(d):
    options = None
    nr = []
    for t in reversed(range(T+1)):
        rows = []
        for cells in antichains(t,d):
            ok = 0
            need = 0
            for a,b in cells:
                ok |= mask(a,b)
                need |= flag(a,b) | flag(a+1,b+1)
            if options is None:
                cost, suffix = 1, ()   # the distinct overflow name
            else:
                cost, _, suffix = next(item for item in options if not need & ~item[1])
            rows.append((cost+len(cells),ok,(cells,)+suffix))
        options = sorted(rows)
        nr.append(len(options))
    assert len(options)==1
    cost,_,path = options[0]
    assert cost==1+sum(map(len,path))
    for c1,c2 in zip(path,path[1:]):
        for l,r in c1:
            for bit in (0,1):
                assert any(a<=l+bit<=r+bit<=b for a,b in c2)
    return cost, list(reversed(nr)), list(map(len,path))


def vector(f):
    u = f/2
    return ((1-u*u)/(1+u*u),2*u/(1+u*u))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


@lru_cache(None)
def raw(f,h):
    ref = vector(f)
    cmd = vector(h)
    assert dot(cmd,cmd)==1
    risk = F()
    for t in product((-1,1),repeat=2):
        for z in (-1,1):
            prob = (1+z*dot(cmd,ref)*dot(t,Q)/4)/2
            assert 0<prob<1
            risk += prob*sum((z*q/4-u)**2 for q,u in zip(Q,t))/8
    return risk-F(31,32)


def pulse(n):
    return ETA*(1+F(n,T))


def check():
    out = []
    for d in range(T):
        e = LAMBDA*(ETA*(2*d+1)/(4*T))**2
        for x,y in product(range(T+1),repeat=2):
            f,g = pulse(x),pulse(y)
            sharp_lower = LAMBDA*sum((a-b)**2 for a,b in zip(vector(f),vector(g)))/4
            assert (sharp_lower<=e)==(abs(x-y)<=d)
            if abs(x-y)<=d:
                assert raw(f,(f+g)/2) <= e
        # All future pulses fit in the same neutral response and are
        # strictly incompatible with the first pulse at every checked level.
        assert LAMBDA*(2*LATER)**2 < e
        assert LAMBDA*((ETA-2*LATER)/(1+ETA**2))**2/4 > e
        reached = {0:{(0,0)}}
        for t in range(T):
            reached[t+1] = {(c+(t>=d)*bit, truth+bit)
                            for c,truth in reached[t] for bit in (0,1)}
        sizes = []
        for t,pairs in reached.items():
            current = sorted({c for c,x in pairs})
            assert current == list(range(max(0,t-d)+1))
            sizes.append(len(current))
            for c,x in pairs:
                assert 0 <= x-c <= d
                if t==T:
                    assert raw(pulse(x),pulse(c+F(d,2)))<=e
        answer = dynamic(d)
        best = 1 + sum(sizes)
        assert best==answer[0]==T+2+(T-d)*(T-d+1)//2
        per_age = [min(len(a) for a in antichains(t,d)) for t in range(T+1)]
        assert per_age==[(t+d+1)//(d+1) for t in range(T+1)]
        out.append({"D":d, "budget":str(e),
                    "terminal_handoff_stream":[1+per_age[-1],1+sum(per_age),best],
                    "cover_family_counts":answer[1], "optimal_dp_layers":answer[2],
                    "explicit_layers":sizes})
    return out


if __name__=="__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
