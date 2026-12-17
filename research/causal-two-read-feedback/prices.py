"""Discrete incidences and one-sided dual bounds by rational square tests."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from typing import NamedTuple


def upper_root(x, k):
    """Return the dyadic upper bracket for sqrt(x), by integer arithmetic."""
    assert isinstance(x, (int, Q)) and x >= 0
    n = 1 << k
    a = isqrt(x.numerator*n*n//x.denominator)
    hi = Q(a if Q(a*a, n*n) == x else a+1, n)
    assert x <= hi**2 and (hi == 0 or (hi-1/Q(n))**2 < x)
    return hi


def partitions(n, cap):
    """Restricted growth strings. Exactly one representative per equality pattern."""
    if n == 0:
        yield ()
        return
    for p in partitions(n-1, cap):
        for j in range(min(cap, max(p, default=-1)+2)):
            yield (*p, j)


class Wiring(NamedTuple):
    route: tuple        # [m][sign] -> j
    save: tuple         # [j][Y] -> l
    roles: tuple        # [j] -> sign
    label: tuple        # [l] -> (sign,Y)
    half: bool = False  # L=3, only the active branch is optimized


def assert_valid(t):
    if t.half:
        assert t.label == ((1, 0),) and set(t.save) == {(0, 0)}
        assert set(t.roles) == {1} and all(a == b for a, b in t.route)
        return
    assert {j for pair in t.route for j in pair} == set(range(len(t.roles)))
    assert {v for pair in t.save for v in pair} == set(range(len(t.label)))
    for pair in t.route:
        for r, j in enumerate(pair):
            assert t.roles[j] == r
            for y, l in enumerate(t.save[j]):
                assert t.label[l] == (r, y)


def layouts(m, k, l):
    """List possible *incidence partitions*, without commands, replies, or updates."""
    assert m >= 1 and k >= 2 and l >= 3
    if l == 3:
        for p in partitions(m, k-1):
            n = max(p)+1
            yield Wiring(tuple((j, j) for j in p), ((0, 0),)*n,
                         (1,)*n, ((1, 0),), True)
        return
    for a, b in product(partitions(m, k-1), repeat=2):
        lo, hi = 1+max(a), 1+max(b)
        if lo+hi > k:
            continue
        roles = (0,)*lo+(1,)*hi
        route = tuple((i, j+lo) for i, j in zip(a, b, strict=True))
        sets = [tuple(partitions(n, l-3)) for n in (lo, lo, hi, hi)]
        for parts in product(*sets):
            if sum(max(p)+1 for p in parts) > l:
                continue
            label = []
            mapping = {}
            for q, p in enumerate(parts):
                r, y = divmod(q, 2)
                for j, c in enumerate(p):
                    mapping[j+lo*r, y] = len(label)+c
                label.extend([(r, y)]*(max(p)+1))
            save = tuple((mapping[j, 0], mapping[j, 1]) for j in range(len(roles)))
            yield Wiring(route, save, roles, tuple(label))


def dual(w, lifts, rows, mesh, bits=152, conditional=False):
    """Lower endpoint for a price, rounding each norm upwards including zero mass."""
    assert_valid(mesh)
    assert sum(w) == 1 and min(w) >= 0
    m, n = len(mesh.roles), len(mesh.label)
    d = len(lifts[0])
    mass = [Q()]*m
    money = [[Q()]*d for _ in range(m)]
    base = Q()
    for weight, lift, row in zip(w, lifts, rows, strict=True):
        base += weight*sum(c*c for c in lift)
        for j in mesh.route[row]:
            mass[j] += weight*Q(1, 2)
            for i, x in enumerate(lift):
                money[j][i] += weight*Q(1, 2)*x
    a = [Q()]*n
    b = [Q()]*n
    for j, labels in enumerate(mesh.save):
        a0 = mass[j] if conditional and mass[j] else Q(1)
        v = a0*upper_root(sum((x/a0)**2 for x in money[j]), bits)
        for l in labels:
            a[l] += mass[j]/2
            b[l] += v/2
    assert all(x > 0 or x == y == 0 for x, y in zip(a, b, strict=True))
    gain = sum((y*y/x for x, y in zip(a, b, strict=True) if x), Q())
    return base-(gain/2 if mesh.half else gain)


def lower_decimal(x, digits):
    return Q((x*10**digits)//1, 10**digits)


def upper_decimal(x, digits):
    return -lower_decimal(-x, digits)
