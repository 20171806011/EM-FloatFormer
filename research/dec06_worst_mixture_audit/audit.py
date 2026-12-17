#!/usr/bin/env python3
"""Exact small-channel stress audit. Rows are nonnegative integer counts."""
from fractions import Fraction as F
from itertools import combinations
import json
import random


def solve(a, b):
    """Solve a square rational system or return None if singular."""
    aug = [[F(x) for x in row] + [F(v)] for row, v in zip(a, b)]
    n = len(aug)
    for j in range(n):
        pivot = next((i for i in range(j, n) if aug[i][j]), None)
        if pivot is None:
            return None
        aug[j], aug[pivot] = aug[pivot], aug[j]
        aug[j] = [x / aug[j][j] for x in aug[j]]
        for i in range(n):
            if i != j and aug[i][j]:
                f = aug[i][j]
                aug[i] = [x - f*y for x, y in zip(aug[i], aug[j])]
    return tuple(row[-1] for row in aug)


def rank(rows):
    basis = {}
    for row in map(list, rows):
        for j, v in sorted(basis.items()):
            row = [x-row[j]*y for x,y in zip(row, v)]
        p = next((j for j,x in enumerate(row) if x), None)
        if p is not None:
            basis[p] = [x/row[p] for x in row]
    return len(basis)


def prepare(counts, signs, groups):
    n = len(counts)
    assert n and len(signs) == n and set(signs) <= {1,-1}
    ys = len(groups)
    assert ys and all(len(r) == ys and min(r) >= 0 and sum(r) > 0 for r in counts)
    raw = tuple(tuple(F(sign*row[y], sum(row)) for sign, row in zip(signs, counts))
                for y in range(ys))
    bins = [tuple(y for y,g in enumerate(groups) if g == f) for f in sorted(set(groups))]
    # Even a mixed-label bin may be omitted if its symbols never disagree:
    # we only exploit the two easy sufficient criteria here.
    active = []
    for ids in bins:
        if len(ids) == 1:
            continue
        balance = tuple(sum(raw[y][i] for y in ids) for i in range(n))
        if any(x > 0 for x in balance) and any(x < 0 for x in balance):
            active.append((ids,balance))
    return raw, tuple(bins), active


def full_gap(raw, bins, p):
    d = [sum(x*q for x,q in zip(row,p)) for row in raw]
    return (sum(map(abs,d)) - sum(abs(sum(d[y] for y in ids)) for ids in bins))/2


def audit(counts, signs, groups, cap=None):
    raw, bins, active = prepare(counts, signs, groups)
    n = len(signs)
    ties = [row for _, row in active]
    r = rank(ties)
    cap = n if cap is None else cap
    if cap < 1:
        raise ValueError("support cap must be positive")
    best = None
    evaluated = 0
    for s in range(1, min(n, cap, r+1)+1):
        for support in combinations(range(n), s):
            for chosen in combinations(ties, s-1):
                a = [[1]*s] + [[row[i] for i in support] for row in chosen]
                q = solve(a, [1]+[0]*(s-1))
                if q is None or min(q) <= 0:
                    continue
                p = [F(0)]*n
                for i,w in zip(support,q):
                    p[i] = w
                loss = full_gap(raw,bins,p)
                if best is None or loss > best[0]:
                    best = (loss, p)
                evaluated += 1
    return best, r, evaluated


def canary(k):
    counts = [[0]*(2*k) for _ in range(k+1)]
    for j in range(k):
        counts[j][2*j] = 1
        counts[k][2*j+1] = 1
    return counts, [-1]*k+[1], [j//2 for j in range(2*k)]


def compositions(d, n):
    if n == 1:
        yield (d,)
    else:
        for k in range(d+1):
            for tail in compositions(d-k,n-1):
                yield (k,)+tail


def check():
    rng = random.Random(113032)
    checked = grid_witnesses = 0
    for _ in range(120):
        n, y = rng.randrange(2,6), rng.randrange(2,8)
        counts = [[rng.randrange(0,8) for _ in range(y)] for _ in range(n)]
        for row in counts:
            if sum(row) == 0:
                row[0] = 1
        signs = [1,-1]+[rng.choice((-1,1)) for _ in range(n-2)]
        bins = [rng.randrange(3) for _ in range(y)]
        raw, groups, _ = prepare(counts,signs,bins)
        (v,p),r,_ = audit(counts,signs,bins)
        assert sum(p) == 1 and min(p) >= 0 and sum(w>0 for w in p) <= r+1
        assert v == full_gap(raw,groups,p)
        for a in compositions(8,n):
            q = [F(x,8) for x in a]
            assert full_gap(raw,groups,q) <= v
            grid_witnesses += 1
        checked += 1

    support_cases = 0
    for k in range(1,8):
        for s in range(1,k+2):
            (v,_),r,_ = audit(*canary(k),cap=s)
            m = min(k,s-1)
            assert r == k and v == F(m,k+m)
            support_cases += 1
    # Independent evaluation of attained large examples, not exponential enumeration.
    large_witnesses = {}
    k = 32
    raw, bins, _ = prepare(*canary(k))
    for s in (2,3,5,9,17,33):
        m = s-1
        p = [F(1,k+m)]*m+[F(0)]*(k-m)+[F(k,k+m)]
        assert sum(p) == 1 and full_gap(raw,bins,p) == F(m,k+m)
        large_witnesses[str(s)] = str(F(m,k+m))
    print(json.dumps(dict(random_channels=checked,
                      grid_priors_checked=grid_witnesses, exact_small_canary_caps=support_cases,
                      large_canary_witnesses=large_witnesses),indent=2))


if __name__ == "__main__":
    check()
