"""Independent exact checks of the early-clock bootstrap. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import floor
from functools import lru_cache
import json


def add(x, y): return x[0]+y[0], x[1]+y[1]
def sub(x, y): return x[0]-y[0], x[1]-y[1]
def sq(x): return x[0]**2+x[1]**2
def cell(x): return floor(x[0]), floor(x[1])
def scale(x, k): return x[0]*k, x[1]*k
def spin(a, b): return a[0]*b[0]-a[1]*b[1], a[1]*b[0]+a[0]*b[1]


@lru_cache(None)
def backward(d):
    a, b, den = 1, 0, 1
    for _ in range(d):
        a, b, den = 3*a+4*b, -4*a+3*b, den*5
    assert a*a+b*b == den*den
    return F(a, den), F(b, den)


def sumset(A, B): return {add(a, b) for a in A for b in B}
def diffset(A, B): return {sub(a, b) for a in A for b in B}


def small_sets():
    base = list(product(range(-1, 2), range(2)))
    sets = [{x for i, x in enumerate(base) if b & (1 << i)}
            for b in range(1, 1 << len(base))]
    checked, tight = 0, 0
    for U, V in product(sets, repeat=2):
        if len(U) > len(V):
            continue
        k, n = len(sumset(U, V)), len(U)
        d, e = diffset(V, V), diffset(sumset(V, V), V)
        lhs = len(diffset(U, d))
        assert lhs*len(V) <= k*len(e)
        assert len(e)*n**2 <= k**3
        assert lhs*n**3 <= k**4
        checked += 1
        tight += int(lhs*n**3 == k**4)
    return {"comparisons": checked, "tight": tight}


def y(word):
    v = (0, 0)
    for i, x in enumerate(word, 1):
        v = add(v, scale(backward(i), x))
    return v


def concat():
    # Use actual plant words; omit only the common 1/T.
    A = list(product([0, F(1, 2), 1], repeat=3))
    B = list(product([0, F(1, 3), 1], repeat=2))
    C = [(), (1,), (1, 0), (0, 1, F(1, 7), 0)]
    checked = 0
    for a, b, c in product(A, B, C):
        v = add(y(a), spin(backward(len(a)), y(c)))
        v = add(v, spin(backward(len(a)+len(c)), y(b)))
        w = a+c+b
        assert v == y(w)
        z = (0, 0)
        for u in w:
            z = add(spin((F(3, 5), F(4, 5)), z), (u, 0))
        assert v == spin(backward(len(w)), z)
        checked += 1
    return checked


def floor_cap():
    pts = [(F(x, 7), F(y, 7)) for x in range(-17, 18) for y in range(-17, 18)
           if -7 <= x+y <= 7]
    out = {floor(x)+floor(y) for x, y in pts}
    # Products give true sum diameter ≤2 sqrt(2).
    assert len(out) <= 5
    assert len({z % 5 for z in out}) == len(out)
    return {"true_pairs": len(pts)**2, "grid_sums": len(out)**2}


def records(top):
    best = F(2)
    seq = []
    for d in range(1, top+1):
        val = abs(backward(d)[1])
        if val < best:
            best = val
            seq.append(d)
    return seq


def angular_case(q):
    t = 2*q
    p = backward(0)
    d = min(range(1, q), key=lambda l: sq(sub(p, backward(l))))
    r = backward(d)
    lam2 = sq(sub(p, r))
    assert lam2*t*t > 4
    # Grid units = epsilon. Synthetic separated sets, not controller claims.
    B = {(F(1, 2)+(2*t+1)*i, F(-1, 3)+(2*t+1)*j)
         for i in range(-2, 2) for j in range(-2, 2)}
    C = {(x+F(1, 7), y-F(1, 5)) for x, y in B}
    assert all(sq(z) <= t**3 for z in B | C)
    for pts in [B, C]:
        assert all(sq(sub(x, y)) > 4*t*t for x, y in product(pts, repeat=2) if x != y)
    U = set(map(cell, B))
    V = {cell(spin(P, c)) for P, c in product([p, r], C)}
    assert len(B) == len(U) == len(C) <= len(V)
    # Largest square patch of this sample whose Euclidean diameter fits.
    z = min(C)
    C0 = {c for c in C if 32*lam2*max(map(abs, sub(c, z)))**2 <= t*t}
    # Test the exact patch diameter separately.
    assert all(lam2*sq(sub(c, d0))*16 <= t*t for c, d0 in product(C0, repeat=2))
    images = {sub(b, sub(cell(spin(r, c)), cell(spin(p, c))))
              for b, c in product(U, C0)}
    assert len(images) == len(U)*len(C0)
    assert images <= diffset(U, diffset(V, V))
    assert len(C0)*len(U)**4 <= len(sumset(U, V))**4
    return {"T": t, "closest_nonzero_return_below_q": d, "patch": len(C0),
            "image": len(images), "mixed_sumset": len(sumset(U, V))}


def failed_without_separation():
    t = 88
    u = F(1, 32*t)
    small = ((1-u*u)/(1+u*u), 2*u/(1+u*u))
    p = (1, 0)
    a, b = (F(1, 2), F(1, 2)), (F(1, 2)+2*t+1, F(1, 2))
    assert sq(small) == 1
    assert 0 < sq(sub(p, small))*t*t < 4
    assert sq(sub(a, b)) > 4*t*t
    assert sub(cell(a), cell(spin(small, a))) == sub(cell(b), cell(spin(small, b)))
    return True


def constants():
    block_cost = F(1, 64)
    for j in range(201):
        h = F(1, 2**(j+9))
        r = 2**(748+40*j)
        assert r*h**35 > 2**418
        assert h**5*r > 2**28
        block_cost += F(12, 2**(j+8))
        assert block_cost < F(7, 64)
    assert 2**820 // (2**45*2**22*20) >= 2**748
    assert 62+54+14 == 130 and 130+72*4 == 418
    return 201


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    rec = records(400)
    assert rec == [1, 3, 7, 10, 17, 44, 61, 166, 393]
    print(json.dumps({"mixed_growth": small_sets(),
                      "word_decompositions": concat(),
                      "cell_floor_test": floor_cap(),
                      "record_patch_tests": [angular_case(q) for q in rec if q >= 44],
                      "drop_angular_gap_collision": failed_without_separation(),
                      "growth_stages_checked": constants()}, sort_keys=True, indent=2))
