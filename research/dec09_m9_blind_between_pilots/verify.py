"""Exact synthetic replay; no RF / measured residuals."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering

@total_ordering
@dataclass(frozen=True)
class Q:
    p: F = F(0)
    q: F = F(0)
    def __post_init__(self):
        object.__setattr__(self, "p", F(self.p))
        object.__setattr__(self, "q", F(self.q))
    @staticmethod
    def coerce(a): return a if isinstance(a, Q) else Q(a)
    def __add__(self, a):
        a = Q.coerce(a)
        return Q(self.p + a.p, self.q + a.q)
    __radd__ = __add__
    def __neg__(self): return Q(-self.p, -self.q)
    def __sub__(self, a): return self + -Q.coerce(a)
    def __rsub__(self, a): return Q.coerce(a) + -self
    def __mul__(self, a):
        a = Q.coerce(a)
        return Q(self.p*a.p + 2*self.q*a.q, self.p*a.q + self.q*a.p)
    __rmul__ = __mul__
    def __truediv__(self, a):
        a = Q.coerce(a)
        d = a.p*a.p - 2*a.q*a.q
        return self*Q(a.p/d, -a.q/d)
    def __rtruediv__(self, a): return Q.coerce(a)/self
    def __eq__(self, a):
        a = Q.coerce(a)
        return self.p == a.p and self.q == a.q
    def __lt__(self, a):
        v = self-Q.coerce(a)
        p,q = v.p,v.q
        if p <= 0 and q <= 0: return p != 0 or q != 0
        if p >= 0 and q >= 0: return False
        if p < 0: return p*p > 2*q*q
        return p*p < 2*q*q
    def __pow__(self, n):
        assert n == 2
        return self*self

def exact_piece(a, slope, chunks):
    """Integrate constant acceleration; analytic extrema, no grid evaluations."""
    total, values, y, s = Q(), [Q()], Q(), slope
    for length, acceleration in chunks:
        assert length >= 0 and -1 <= acceleration <= 1
        if acceleration:
            t = -s / acceleration
            if 0 < t < length:
                values.append(y+s*t+acceleration*t*t/2)
        y += s*length + acceleration*length*length/2
        s += acceleration*length
        total += length
        values.append(y)
    assert total == a and y == 0
    return s, max(values), min(values)

def main():
    rt = Q(0,1)
    h = rt-1
    crit = 1/(1+2*h)
    radius = (1-crit)**2/8
    assert crit == Q(F(1,7),F(2,7))
    assert Q(F(27,50)) < crit < Q(F(11,20))
    assert radius == Q(F(11,98), F(-3,49))
    half_sample = Q(F(1,2))
    cap = Q(F(1,36))
    assert radius < cap
    v0 = rt/2
    last = None
    total = 0
    for n in range(201):
        # Choose v on an exact field-valued grid and infer a, so no rounded sqrt.
        v = v0+(1-v0)*F(n,200)
        u = v**2-F(1,2)
        a = u/(u+h)
        b = 1-a
        s = h*a
        p = a*(1-v0)
        assert a <= crit and 2*s <= b
        incoming, lmax, lmin = exact_piece(a,Q(),[(p,-1),(a-p,1)])
        assert incoming == s
        assert -lmin == p**2 and lmax == 0
        d = b*(1-v)
        _, rmax, _ = exact_piece(b,incoming,[(d,1),(b-d,-1)])
        assert rmax == (s+d)**2 - s**2/2
        assert rmax >= p**2 and rmax >= radius
        if last is not None: assert rmax < last
        last = rmax
        total += 1
    assert last == radius
    last = None
    for n in range(201):
        a = crit+(1-crit)*F(n,201)
        b = 1-a
        assert b > 0
        s = b/2
        l = (a+s)/2
        p = a-l/2-a*a/(4*l)
        assert p == a/(1+a)-(1+a)/8
        out, lmax, _ = exact_piece(a,Q(),[(p,1),(l,-1),(a-p-l,1)])
        assert out == -s and lmax == p**2
        _, _, rmin = exact_piece(b,out,[(b,1)])
        assert -rmin == b**2/8 and lmax >= -rmin
        assert lmax >= radius
        if last is not None: assert lmax > last
        last = lmax
        total += 1
    # Completely rational adverse trajectory at midpoint. Left cubic derivative
    # w'(a)=1/8 and w'' ranges [-1/2,1] on [0,1/2].
    a = b = half_sample
    s = a*a/2
    assert s == F(1,8) and -a == F(-1,2) and 2*a == 1
    d = Q(F(1,16))
    _, witness, _ = exact_piece(b,s,[(d,1),(b-d,F(-47,49))])
    assert witness == F(169,6016) and witness > cap
    # A rational pilot gives a strictly positive write guard with only broad sqrt bounds.
    a = Q(F(11,20)); b = 1-a
    left_upper = (F(3,10)*a)**2
    right_upper = b**2/8
    assert F(7,5) < rt and max(left_upper,right_upper) < cap
    guard = cap-max(left_upper,right_upper)
    assert guard == F(199,360000)
    print("Exact Q(sqrt(2)) joined extremizer and monotone profile checks:", total)
    print("Optimal frequency fraction: (1+2*sqrt(2))/7")
    print("Optimal normalized blind dip: (11-6*sqrt(2))/98")
    print("Rational flat transcript: c/M=1/36; midpoint admits dip 169/6016")
    print("Rational x=11/20 certifies lower residual =", guard.p, "* M")
    print("Scope: synthetic C^{1,1} residuals, exact anchors and paid coherent scalar")

if __name__ == "__main__":
    main()
