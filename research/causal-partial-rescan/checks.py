"""Checks on all small physical actions and integer prefix prices."""
from itertools import product
from functools import cache
from math import comb
from collections import Counter
import json
from physical import literal, minimum, subs, masks


def prices(k,s,p,h):
    n = k-p
    demand = tapes = 0
    needs = []
    for i in range(p+1):
        if i <= s:
            demand += comb(p,i)*comb(n,s-i)
        if i <= h:
            tapes += comb(p,i)
        needs.append((demand+tapes-1)//tapes)
    assert demand == comb(k,s)
    return needs


def formula(k,s,p,r,l,b):
    u = max(0,s-l)
    if r < u or l < min(p,s):
        return None
    return max(prices(k,s,p,min(r-u,b)))


def finite_hall(family,s,p,r,l,b):
    """All actual subfamilies; not a test of only total size."""
    u = max(0,s-l)
    if r < u or any((x >> p).bit_count() < u for x in family):
        return None
    h = min(r-u,b)
    caps = [{t for t in subs(x & ((1 << p)-1)) if t.bit_count() <= h}
            for x in family]
    result = 0
    for y in range(1,1 << len(family)):
        shadow = set().union(*(a for j,a in enumerate(caps) if y >> j & 1))
        result = max(result,(y.bit_count()+len(shadow)-1)//len(shadow))
    return result


@cache
def literal_value(groups):
    return minimum(dict(enumerate(groups)))


def grid():
    regions = impossible = restricted = families = 0
    strict_middle = narrow = full = 0
    for k in range(7):
        for s in range(k+1):
            worlds = masks(k,s)
            if k <= 4:
                families += (1 << len(worlds))-1
            for p in range(k+1):
                for r,l,b in product(range(s+2), repeat=3):
                    actual = literal(k,s,p,r,l,b)
                    keys = tuple(tuple(sorted(actual[B])) for B in worlds)
                    value = literal_value(keys)
                    expected = formula(k,s,p,r,l,b)
                    assert value == expected, (k,s,p,r,l,b,value,expected)
                    regions += 1
                    impossible += value is None
                    if value is not None:
                        h = min(r-max(0,s-l),b)
                        row = prices(k,s,p,h)
                        strict_middle += value > max(row[0],row[-1])
                        if h == 0 or p == 0:
                            assert value == len(worlds)
                            narrow += 1
                        if p == k:
                            cap = sum(comb(k,t) for t in range(min(s,h)+1))
                            assert value == (len(worlds)+cap-1)//cap
                            full += 1
                    if k <= 4 and max(r,l,b) <= s:
                        for y in range(1,1 << len(worlds)):
                            X = [x for j,x in enumerate(worlds) if y >> j & 1]
                            tag = tuple(entry for j,entry in enumerate(keys) if y >> j & 1)
                            assert literal_value(tag) == finite_hall(X,s,p,r,l,b)
                            restricted += 1
    return dict(full_parameters=regions, impossible=impossible,
                restricted_parameters=restricted, distinct_nonempty_supports=families,
                distinct_matching_problems=literal_value.cache_info().currsize,
                strict_middle=strict_middle, zero_signal_check=narrow, all_scan_check=full)


def expansion():
    cases = pairs = 0
    for k in range(5):
        for s in range(k+1):
            worlds = masks(k,s)
            for p in range(k+1):
                mask = (1 << p)-1
                W = Counter((x & mask).bit_count() for x in worlds)
                for y in range(1,1 << len(worlds)):
                    Y = [x & mask for j,x in enumerate(worlds) if y >> j & 1]
                    mass = Counter(x.bit_count() for x in Y)
                    shadow = set(t for x in Y for t in subs(x))
                    coverage = Counter(t.bit_count() for t in shadow)
                    cases += 1
                    for i in range(p+1):
                        for t in range(i+1):
                            assert mass[i]*comb(p,t) <= W[i]*coverage[t]
                            pairs += 1
    return dict(family_splits=cases,incidence_inequalities=pairs)


def wide_banks():
    samples = []
    for m in range(1,257):
        p = 3*m*m
        c = 1
        worlds = tapes = 0
        row = []
        for i in range(m+1):
            worlds += c*comb(m,i)
            tapes += c
            row.append((worlds+tapes-1)//tapes)
            c = c*(p-i)//(i+1)
        central = comb(m,m//2)
        peak = max(row)
        assert worlds == comb(p+m,m)
        assert row[0] == 1 and row[-1] <= 2
        assert m*central <= (m+1)*row[m//2]
        assert m*(2**m) <= (m+1)**2*row[m//2]
        assert peak <= central
        if m in (4,10,20,50,100,256):
            samples.append(dict(m=m,p=p,first=row[0],last=row[-1],
                                center=row[m//2],peak=peak,central_binomial=central,
                                bits=(peak-1).bit_length()))
    return dict(cases=256,samples=samples)


if __name__ == '__main__':
    result = dict(actions=grid(), expansion=expansion(), wide_banks=wide_banks(),
                  small=prices(6,3,2,2),large=prices(31,8,22,8))
    print(json.dumps(result,sort_keys=True,indent=2))
