"""Paired raw calibration: exact CPU certificates, no private or physical input."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Keep asserts enabled")


def floor(x):
    return x.numerator // x.denominator


def lift(x):
    return x if isinstance(x, I) else I(F(x), F(x))


def fixed(v, n):
    sign = "-" if v < 0 else ""
    digits = str(abs(v)).rjust(n + 1, "0")
    return sign + digits[:-n] + "." + digits[-n:]


@dataclass(frozen=True)
class I:
    lo: F
    hi: F

    def __post_init__(self):
        assert isinstance(self.lo, F) and isinstance(self.hi, F) and self.lo <= self.hi

    def __add__(self, y):
        y = lift(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = lift(y)
        z = [a * b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(z), max(z))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = lift(y)
        assert y.lo > 0
        return self * I(1 / y.hi, 1 / y.lo)

    def grid(self, n=18):
        d = 10**n
        return floor(d*self.lo), -floor(-d*self.hi), d

    def out(self, n=14):
        lo, hi, _ = self.grid(n)
        return "[" + fixed(lo, n) + ", " + fixed(hi, n) + "]"

    def short(self):
        return self.out(42) if self.hi < F(1, 10**10) else self.out(12)


def log_unit(x):
    """ln(x), 1 <= x <= 2. Positive atanh series with geometric remainder."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    m = 36
    lo = sum(2*z**j / j for j in range(1, 2*m, 2))
    return I(lo, lo + 2*z**(2*m+1) / ((2*m+1)*(1-z*z)))


def log2(x):
    k = 0
    assert isinstance(x, F) and x > 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    l, h, d = (log_unit(x) / log_unit(F(2)) + k).grid(22)
    return I(F(l, d), F(h, d))


P, Q, R = F(2, 9), F(8, 39), F(2, 7)
b, c, d = 1-2*P, 1-2*Q, 1-2*R
s = F(9, 14)
T = 1-Q-c*P*s
assert T == F(194, 273)
B, C, L, M, N = [log2(x) for x in (2*(1-T), T/(1-T), (1-P)/P, (1-Q)/Q, (1-R)/R)]
assert (5*M-7*C).lo > 0 and (L-c*C).lo > 0
d0 = B+C*T
margin = d0-F(2, 25)
Umax = b*c*M+d*N
inner = Umax+C*c*P
static = Umax+C*c*(P+b)
matched = c*M+d*N+C*c*b
dynamic = b*L+c*M+d*N
redesign = s*static+(1-s)*inner
assert 0 < margin.lo < margin.hi < Umax.lo < inner.lo < redesign.lo < static.lo
assert static.hi < matched.lo and matched.hi < dynamic.lo


def cdf_int(n, p, den, k):
    """Unreduced numerator at denominator den**n; no approximate CDF."""
    if k < 0:
        return 0
    if k >= n or p == 0:
        return den**n
    if p == den:
        return 0
    assert 0 < p < den
    term = total = (den-p)**n
    for j in range(1, k+1):
        term, rem = divmod(term*(n+1-j)*p, j*(den-p))
        assert rem == 0
        total += term
    return total


def cdf(n, prob, k):
    l, h, den = prob.grid()
    return I(F(cdf_int(n, h, den, k), den**n), F(cdf_int(n, l, den, k), den**n))


def cutoff(n, prob):
    # Find k s.t. Bin(n,p) CDF crosses .05 between k and k+1.
    lo, hi = -1, n
    l, h, den = prob.grid()
    total = den**n
    while lo+1 < hi:
        mid = (lo+hi)//2
        if 20*cdf_int(n, l, den, mid) <= total:
            lo = mid
        else:
            hi = mid
    assert 20*cdf_int(n, h, den, hi) > total
    return lo


def min_clean(p):
    n = 1
    l, h, den = p.grid()
    while 20*(den-l)**n > den**n:
        n += 1
    assert 20*(den-h)**(n-1) > den**(n-1)
    return n


def certify_design(name, cap, k_expected):
    p = margin / cap
    assert 0 < 2*p.lo < 2*p.hi < min(s, 1-s)
    k = cutoff(2048, p)
    assert k == k_expected, (name, k)
    assert k+1 <= 2*p.lo*(1024-k-1)
    a, b1 = cdf(2048, p, k), cdf(2048, p, k+1)
    assert 20*a.hi <= 1 < 20*b1.lo
    print(name)
    print("  cap", cap.out(), "theta", p.out())
    print("  k", k, "A_k", a.short(), "A_(k+1)", b1.short())
    print("  A_0", cdf(2048, p, 0).short())
    print("  clean_min_iid", min_clean(p), "single_bin_1024_cut", cutoff(1024, p))
    return k, a


def point(t, af, aw, uf, uw, f, w, e):
    penalty = b*L*(af-aw)+c*M*(uf-uw)+d*N*(f-w)
    return penalty+C*c*(b*t*aw+(1-2*t*e)*uw)


def collapse(t, a, u, v, f, w):
    p = P+b*a
    penalty = b*c*M*(1-2*a)*(v-u)+d*N*(f-w)
    return penalty+C*c*(b*t*a+(1-p)*u+p*(1-2*t)*v)


def verify_scores():
    z = F(1, 10**19)
    for t, a, u, v, f, w in product((0, 1), repeat=6):
        val = collapse(t, a, u, v, f, w)
        assert (val-(static if t else inner)).hi < z
        integrated = lift(0)
        for e in (0, 1):
            p = P+b*a
            jd = point(t, a, a, v if not e else u, u if not e else v, f, w, e)
            correction = (e-p)*c*(-2*M*(v-u)+C*((1-2*t)*v-u))
            q = jd-val-correction
            assert -z < q.lo <= 0 <= q.hi < z
            integrated += (p if e else 1-p)*jd
        q = integrated-val
        assert -z < q.lo <= 0 <= q.hi < z
    for t, af, aw, uf, uw, f, w, e in product((0, 1), repeat=8):
        val = point(t, af, aw, uf, uw, f, w, e)
        assert (val-(matched if af == aw else dynamic)).hi < z
    # Chronological expectation check: adversarial pre-dither errors can
    # depend on every PREVIOUS issued mismatch, separately in both arms.
    # The log-odds weights are symbolic, recorded as (C,L,M,N).
    for t, af, aw, mask_u, mask_f in product((0, 1), (0, 1), (0, 1), range(4), range(4)):
        sums = [F(0)]*4
        for h1, h2, h3 in product((0, 1), repeat=3):
            wt = (P if h1 else 1-P)*(Q if h2 else 1-Q)*(R if h3 else 1-R)
            ef, ew = af ^ h1, aw ^ h1
            uf, uw = (mask_u >> ef) & 1, (mask_u >> ew) & 1
            gf, gw = uf ^ h2, uw ^ h2
            f, w = (mask_f >> gf) & 1, (mask_f >> gw) & 1
            z_w = 1-((t*ew) ^ gw)
            coeffs = (z_w-(1-Q-c*P*t)+c*(b*t*aw+(1-2*t*ew)*uw),
                      ew-ef+b*(af-aw), gw-gf+c*(uf-uw),
                      (w ^ h3)-(f ^ h3)+d*(f-w))
            sums = [r+wt*h for r, h in zip(sums, coeffs)]
        assert sums == [0]*4
    print("static 64/64; dynamic 256/256; chronological exact coefficient identities 128/128 x 8 tapes")


def severity_upper(nmax, k, bins):
    """Upper-severity Poisson-binomial DP: lower bound on conditional CDF.

    bins = iterable of (count, upper-bounded J/cap interval). Must
    include all units. No independent random bits are actually drawn.
    """
    row = [1]+[0]*k
    denom = 1
    size = 0
    if type(k) is not int or type(nmax) is not int or not 0 <= k < nmax:
        raise ValueError("invalid cut")
    for count, y in bins:
        if type(count) is not int or count < 0:
            raise ValueError("invalid multiplicity")
        size += count
        if size > nmax:
            raise ValueError("excess units")
        p = max(F(0), min(F(1), y.hi))
        if p == 0:
            continue
        a, d1 = p.numerator, p.denominator
        for _ in range(count):
            row = [v*(d1-a) + (row[i-1]*a if i else 0) for i, v in enumerate(row)]
            denom *= d1
    if size != nmax:
        raise ValueError("missing units")
    return F(sum(row), denom)


def main():
    verify_scores()
    for key, value in (("B", B), ("C", C), ("L", L), ("M", M), ("N", N),
                       ("d0", d0), ("margin", margin)):
        print(key, value.out(18))
    print("two equal physical bins of 1024 independent paired units, alpha=1/20")
    k, ak = certify_design("static", static, 46)
    certify_design("matched_first", matched, 38)
    certify_design("dynamic", dynamic, 28)
    certify_design("static_penalty_only_not_total", Umax, 73)
    certify_design("new_design_only_envelope_sampling", redesign, 51)
    print("new_design_only_outer_probability", (s*static/redesign).out())
    print("static null all-clean probability lower witness:")
    p = margin / static
    print("  unrelated_2047:1", (1-2*p).out(), "missing_bin", 1)
    print("  one_common_panel_latent_at_least", (1-p/s).out())
    print("  after_selecting_all_clean_under_null", 1)
    print("static severity method k", k, "threshold 20*A_k", (20*ak).short())
    for count in (130, 131):
        y = d*N/static
        l = severity_upper(2048, k, [(count, y), (2048-count, lift(0))])
        u = severity_upper(2048, k, [(count, lift(y.lo)), (2048-count, lift(0))])
        phi = I(l, u)
        assert (phi.lo > 20*ak.hi if count == 130 else phi.hi < 20*ak.lo)
        print("  F3-only count", count, "Phi", phi.short(), "certificate", l > 20*ak.hi)
    assert severity_upper(2048, k, [(k, lift(1)), (2048-k, lift(0))]) == 1
    assert severity_upper(2048, k, [(k+1, lift(1)), (2047-k, lift(0))]) == 0
    for bad in [[(2047, lift(0))], [(2049, lift(0))], [(2049, lift(0)), (-1, lift(0))]]:
        try:
            severity_upper(2048, k, bad)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid denominator accepted")
    print("  severe 46 pass, 47 fail; 3/3 denominator fault controls rejected")
    print("U=0 outer first flips, mean D", (d0-C*c*b*s).out())
    print("F-only arm-specific second, actual U", (M*c).out(),
          "invalid static shortcut E[U_s]", (M*c*b*b).out())
    print("F3-only stationary contamination required to hit .08", (margin/(d*N)).out())
    print("same-fault F3/W3 both fail: D unchanged, per-arm mean gain down", (d*N).out())
    print("companion synthetic tally checks only (m-2j)*N/16384:")
    for m, j, expected in [(4045, 1178, 1689), (2487, 715, 1057)]:
        assert m-2*j == expected
        print("  raw", m, "overlap", j, "excess", m-2*j, "bits", (N*F(m-2*j, 16384)).out())
    print("PASS exact CPU design audit only; no acquisition, no gate changed")


if __name__ == "__main__":
    main()
