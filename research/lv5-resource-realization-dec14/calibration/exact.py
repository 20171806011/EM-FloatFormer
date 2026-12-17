"""Exact offline polynomial and calibration witness checks (no floats)."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import comb, factorial
import json


@dataclass(frozen=True)
class R:
    """Q(sqrt(3)), exact signs from rational squares."""
    a: Q = Q(0)
    b: Q = Q(0)

    def __add__(self, y):
        y = r(y)
        return R(self.a+y.a, self.b+y.b)
    __radd__ = __add__

    def __neg__(self):
        return R(-self.a, -self.b)

    def __sub__(self, y):
        return self + -r(y)

    def __mul__(self, y):
        y = r(y)
        return R(self.a*y.a+3*self.b*y.b, self.a*y.b+self.b*y.a)
    __rmul__ = __mul__

    def __truediv__(self, y):
        y = r(y)
        det = y.a*y.a-3*y.b*y.b
        assert det
        return self * R(y.a/det, -y.b/det)

    def sign(self):
        if self.a >= 0 and self.b >= 0:
            return int(self.a != 0 or self.b != 0)
        if self.a <= 0 and self.b <= 0:
            return -int(self.a != 0 or self.b != 0)
        d = self.a*self.a - 3*self.b*self.b
        assert d != 0
        return (1 if self.a > 0 else -1)*(1 if d > 0 else -1)

    def __str__(self):
        return str(self.a) if not self.b else f"({self.a})+({self.b})sqrt(3)"


def r(x):
    return x if isinstance(x, R) else R(Q(x))


zero, one = (R(), R()), (r(1), R())


def scale(x, c):
    return x[0]*c, x[1]*c


def cadd(x, y):
    return x[0]+y[0], x[1]+y[1]


def cmul(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def conj(x):
    return x[0], -x[1]


def dot(x, y):
    return x[0]*y[0]+x[1]*y[1]


def cpower(x, n):
    if n < 0:
        return cpower(conj(x), -n)
    out = one
    for _ in range(n):
        out = cmul(out, x)
    return out


def root(M, i):
    assert M in (3, 4, 6, 12)
    if M == 4:
        x = (R(), r(1))
    else:
        x = cpower((R(Q(0), Q(1, 2)), r(Q(1, 2))), 12//M)
    return cpower(x, i % M)


def add(P, QP):
    out = dict(P)
    for j,y in QP.items():
        out[j] = cadd(out.get(j, zero), y)
    return out


def times(P, QP):
    out = {}
    for j,x in P.items():
        for k,y in QP.items():
            out[j+k] = cadd(out.get(j+k, zero), cmul(x,y))
    return out


def scaled(P, c):
    return {j: scale(x, c) for j,x in P.items()}


def real(P):
    assert all(x == conj(P.get(-j, zero)) for j,x in P.items())
    return {j: x for j,x in sorted(P.items()) if x != zero}


def evaluate(P, phi):
    out = zero
    for j,x in P.items():
        out = cadd(out, cmul(x, cpower(phi, j)))
    assert out[1] == R()
    return out[0]


def calibration(M, n, xi):
    """Probability polynomials for the complete finite exported histogram."""
    histograms = {}
    for h in combinations_with_replacement(range(M), n):
        counts = [h.count(i) for i in range(M)]
        mult = factorial(n)
        for a in counts:
            mult //= factorial(a)
        law = {0: scale(one, Q(mult, M**n))}
        for i in h:
            axis = root(M, i)
            law = times(law, {0: one, -1: scale(axis, xi/2), 1: scale(conj(axis), xi/2)})
        histograms[h] = real(law)
    assert len(histograms) == comb(n+M-1, M-1)
    total = {}
    for p in histograms.values():
        total = add(total, p)
    assert real(total) == {0: one}
    return histograms


def projection(v):
    return {-1:scale(v, Q(1,2)), 1:scale(conj(v), Q(1,2))}


def direction_2(j, k, M):
    if j == k:
        return root(M, j)
    if 2*(k-j) == M:
        return zero
    assert 12 % (2*M) == 0
    a = root(2*M, j+k)
    return a if 2*(k-j) < M else scale(a, -1)


def merit(s):
    return 1+s-s*s+s*s*s/4


def derivative(s):
    return 1-2*s+3*s*s/4


def witness(xi):
    M = 6
    laws = calibration(M,2,xi)
    masses, norms = [R()]*4, [None]*4
    for (j,k), law in laws.items():
        v = direction_2(j,k,M)
        p = law[0][0]
        mag = dot(v, law.get(-1, zero))/p
        assert mag.sign() >= 0
        assert scale(v, mag*p) == law.get(-1, zero)
        d = min((k-j)%M,(j-k)%M)
        masses[d] += p
        assert norms[d] is None or norms[d] == mag
        norms[d] = mag
    assert masses == [r(Q(3,16)), r(Q(17,48)), r(Q(5,16)), r(Q(7,48))]
    assert norms == [r(Q(4,9)), R(Q(0),Q(4,17)), r(Q(4,15)), R()]
    s_hi, s_lo, budget = Q(1,25), Q(9,425), r(Q(3,400))
    price_hi = norms[0]*derivative(s_hi)
    price_lo = norms[1]*derivative(s_lo)
    assert all((price_hi - w).sign() > 0 for w in norms[1:])
    assert (price_lo - Q(1,3)).sign() > 0
    vals = []
    for mode in ("full", "direction"):
        pay, reads = {}, {}
        for (j,k), law in laws.items():
            d = min((k-j)%M,(j-k)%M)
            s = s_hi if mode == "full" and d == 0 else s_lo if mode == "direction" and d == 1 else Q(0)
            v = direction_2(j,k,M)
            pay = add(pay, scaled(times(law, projection(v)), merit(s)))
            reads = add(reads, scaled(law, s))
        assert real(reads) == {0: (budget,R())}
        h = real(pay)
        assert set(h) == {0} and h[0][1] == R()
        vals.append(h[0][0])
    full, coarse = vals
    diff = full-coarse
    assert full == R(Q(2,12)+Q(2401,750000),Q(1,12))
    assert coarse == R(Q(2,12),merit(s_lo)/12)
    assert diff.sign() > 0
    return dict(histograms=len(laws), budgets=[str(budget)]*2, posterior_norms=norms,
                scores_without_common_factor=vals, strict_gap=diff)


def alias(xi):
    laws = calibration(3,2,xi)
    pay, best_at_anchor = {}, {}
    for (j,k),law in laws.items():
        v = direction_2(j,k,3)
        assert scale(v,dot(v,law[-1]))==law[-1]
        assert (dot(v,law[-1])).sign() > 0
        pay = add(pay,times(law,projection(v)))
        # Bayes conditional direction under the discrete worst-phase prior.
        vec = zero
        for i in range(3):
            root_i = root(3,i)
            vec = cadd(vec,scale(root_i,evaluate(law,root_i)/3))
        assert scale(v,dot(v,vec))==vec and dot(v,vec).sign()>0
        best_at_anchor[(j,k)] = dot(v,vec)
    assert real(pay) == {0: (r(2*xi/3), R()), -3: (r(-xi*xi/24),R()), 3: (r(-xi*xi/24),R())}
    worst = r(2*xi/3 - xi*xi/12)
    assert all(evaluate(pay,root(3,i))==worst for i in range(3))
    assert sum(best_at_anchor.values(),R())==worst
    return dict(histograms=len(laws), bayes_uniform=pay[0][0], minimax=worst,
                alias_penalty=xi*xi/12)


def no_alias():
    checks = []
    for M in [3,4,6]:
        for n in range(1,M-1):
            laws = calibration(M,n,Q(1,2))
            pay = {}
            for law in laws.values():
                v = law.get(-1, zero)
                if v == zero:
                    continue
                # An equivariant finite controller, using a tied-direction
                # average as a rational torque for the test, not claiming
                # that it reaches the exact posterior angle at n>2.
                scores = [dot(v,root(M,j)) for j in range(M)]
                idxs = [i for i,s in enumerate(scores) if all((s-t).sign() >= 0 for t in scores)]
                axis = zero
                for i in idxs:
                    axis = cadd(axis,scale(root(M,i),Q(1,len(idxs))))
                pay = add(pay,times(law,projection(axis)))
            out = real(pay)
            assert all(j == 0 for j in out)
            if n == 1:
                assert out[0] == (r(Q(1,4)),R())
            checks.append([M,n,len(laws),str(out[0][0])])
    return checks


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    answer = dict(alias=alias(Q(1,2)), no_alias=no_alias(), confidence=witness(Q(1,2)))
    print(json.dumps(answer,sort_keys=True,indent=2,default=str))


if __name__=="__main__":
    main()
