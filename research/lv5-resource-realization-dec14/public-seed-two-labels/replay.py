#!/usr/bin/env python3
"""Exact analytic bracket and finite primal/dual certificates (no float)."""

from fractions import Fraction as Q
from itertools import combinations
import json

ZERO, HALF, ONE = Q(0), Q(1, 2), Q(1)


def pos(x):
    return max(ZERO, x)


def atanh_partial(x, count):
    return sum((x ** (2*j+1) / (2*j+1) for j in range(count)), ZERO)


def log_bounds_ratio(y, count):
    """Return lower and upper of log(y) for rational y>=1 via atanh."""
    x = (y-1)/(y+1)
    low = 2*atanh_partial(x, count)
    tail = 2*x**(2*count+1)/((2*count+1)*(1-x*x))
    return low, low+tail


def display_bounds(lo, hi, places=15):
    scale = 10**places
    il = (lo*scale).__floor__()
    ih = (hi*scale).__ceil__()
    def fixed(i):
        left, right = divmod(i, scale)
        return f"{left}.{right:0{places}d}"
    return [fixed(il), fixed(ih)]


def analytic():
    den = 10**24
    rootlo = Q(1414213562373095048801688, den)
    roothi = rootlo+Q(1, den)
    assert rootlo*rootlo < 2 < roothi*roothi
    loglo, loghi = log_bounds_ratio(Q(2), 26)
    lo, hi = loglo/2+2*rootlo-3, loghi/2+2*roothi-3
    assert hi-lo < Q(1, 10**23)
    assert Q(7, 320) < lo/8
    return lo, hi


def rounded(x):
    den = 10**15
    return Q((x*den).__floor__(), den)


def check_law(law):
    assert sum(w for _, w in law) == 1
    assert all(ZERO <= t <= ONE and w > 0 for t, w in law)


def F(cuts, z):
    return z*z-4*sum((w*t*pos(z-t) for t, w in cuts), ZERO)


def peak(cuts):
    check_law(cuts)
    return max(F(cuts, z) for z in {ZERO, ONE} | {t for t, _ in cuts})


def primal(n, b):
    assert HALF < b < ONE
    pp = (1-b)/(2*b)
    right = []
    for j in range(n):
        u, v = HALF+(b-HALF)*Q(j,n), HALF+(b-HALF)*Q(j+1,n)
        loglo, _ = log_bounds_ratio(v/u, 3)
        mass = rounded(loglo/2)
        t = rounded((v-u)/(2*mass))
        assert u < t < v
        right.append((t, mass))
    right.append((b, rounded(pp)))
    q = 1-2*sum(w for _,w in right)
    law = right+[(1-t,w) for t,w in right]+[(HALF,q)]
    return peak(law)


def max_G(law):
    """Exact maximization on all breakpoint intervals in [1/2,1]."""
    m = sum(w*z for z,w in law)
    knots = sorted({HALF, ONE} | {z for z,_ in law})
    vals = []
    for u,v in zip(knots, knots[1:]):
        s = sum(w for z,w in law if z >= v)
        p = sum(w*z for z,w in law if z >= v)
        star = (2-m+p)/(2*(1+s))
        x = min(v,max(u,star))
        val = m-1+(2-m+p)*x-(1+s)*x*x
        direct = sum(w*((1-x)*pos(z-1+x)+x*pos(z-x)) for z,w in law)
        assert val == direct
        vals.append(val)
    return max(vals)


def dual(n,b):
    norm = 2-1/(2*b*b)
    law = []
    for j in range(n):
        u, v = HALF+(b-HALF)*Q(j,n), HALF+(b-HALF)*Q(j+1,n)
        weight = (1/u**2-1/v**2)/(2*norm)
        centroid = 2*u*v/(u+v)
        assert u < centroid < v
        law.append((rounded(centroid),rounded(weight)))
    z0, w0 = law[0]
    law[0] = (z0, w0 + 1-sum(w for _,w in law))
    check_law(law)
    return sum(w*z*z for z,w in law)-2*max_G(law)


def exact_original_objectives(cuts):
    check_law(cuts)
    law=[]
    for t,w in cuts:
        if t > 0:
            law.append((t/2,w*t))
        if t < 1:
            law.append(((1+t)/2,w*(1-t)))
    check_law(law)
    def J(x):
        return (1-x)**2/2-sum(w*pos(t-x) for t,w in law)
    knots = sorted((x,J(x)) for x in {ZERO, ONE} | {t for t,_ in law})
    assert min(v for _,v in knots) == 0
    hh = max(v for _,v in knots)
    vals = [v/max(x,1-x) for x,v in knots]
    for (a,p),(b,q) in combinations(knots,2):
        if a < HALF < b:
            vals.append(2*((b-HALF)*p+(HALF-a)*q)/(b-a))
    dd = max(vals)
    assert hh <= dd <= 2*hh
    return hh,dd


def run():
    lo,hi = analytic()
    b = Q(7071067811865475, 10**16)
    finite=[]
    # These are independent available rational strategies and adversarial test
    # distributions, not numerical grids or assertions of finite-list optimality.
    for n in (4,8,16,24,32,48,64):
        l,h = dual(n,b),primal(n,b)
        assert l < lo < hi < h
        finite.append({"primal_policies":2*n+3,"dual_thresholds":n,
                       "H_over_L_interval":display_bounds(l/8,h/8,15)})
    sym=exact_original_objectives([(Q(2,5),HALF),(Q(3,5),HALF)])
    asym=exact_original_objectives([(Q(21,50),Q(11,20)),(Q(31,50),Q(9,20))])
    fixed=exact_original_objectives([(HALF,ONE)])
    assert sym==(Q(1,40),Q(1,20))
    assert asym[0]==Q(499,20000)<sym[0]
    assert fixed==(Q(1,32),Q(1,16))
    assert dual(64,b)/8 > Q(21873,10**6)
    assert primal(64,b)/8 < Q(21877,10**6)
    data={"analytic_H_over_L_interval":display_bounds(lo/8,hi/8,19),
          "analytic_D_over_L_interval":display_bounds(lo/4,hi/4,19),
          "7/320_is_below_optimum":True, "finite_primal_dual_certificates":finite,
          "fixed_cut_H_D":[str(x) for x in fixed],
          "symmetric_two_policy_H_D":[str(x) for x in sym],
          "asymmetric_two_policy_H_D":[str(x) for x in asym],
          "method":"rational arithmetic only", "status":"PASS"}
    print(json.dumps(data,indent=2,sort_keys=True))


if __name__ == "__main__":
    run()
