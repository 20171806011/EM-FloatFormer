"""Exact shared-affine endpoint certificate. No floating-point arithmetic or I/O."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil, floor


def rat(x):
    """Accept harmless exact Python numbers, not implicit rounded binary floats."""
    if type(x) not in (int, F):
        raise TypeError("use int or Fraction")
    return F(x)


@dataclass(frozen=True)
class Law:
    R: int
    G: F                  # gain lower bound
    V: F                  # gain width
    beta: F               # pedestal lower bound
    W: F                  # pedestal width
    eps: F                # absolute per-data-row radius
    zero: F               # absolute zero-anchor radius
    full: F               # absolute full-anchor radius

    def __post_init__(self):
        if type(self.R) is not int or self.R < 1:
            raise ValueError("invalid row size")
        for name in ("G", "V", "beta", "W", "eps", "zero", "full"):
            object.__setattr__(self, name, rat(getattr(self, name)))
        if (self.G <= 0 or self.V < 0 or self.W < 0
                or not 0 <= self.zero <= self.eps or not 0 <= self.full <= self.eps):
            raise ValueError("invalid positive gain, widths or anchor error hierarchy")

    def caps(self):
        a, b = min(self.W, 2*self.zero), 2*self.full
        return min(a, b+self.V), min(b, a+self.V)

    def price(self):
        c, d = self.caps()
        return 2*self.R*self.eps + (self.R-1)*max(c, d) + min(c, d)

    def diameter(self, start, nrows):
        """Sharp global span over data AND anchors. Requires two further full rows."""
        R, s = self.R, rat(start)
        if not (type(nrows) is int and 0 <= s and s//R + 3 <= nrows):
            raise ValueError("need two complete rows beyond the start row")
        c, d = self.caps()
        H = 2*self.eps
        if self.G <= H + min(c, d):
            return nrows*R-floor(s)-1
        def q(z):
            return floor((R*H+(R-z)*c+z*d)/(self.G+max(0, d-c)))
        q0 = floor(R*(H+c)/(self.G+max(0, c-d)))
        L = R-s % R
        return q0 + max(q(R), min(ceil(L)-1, q(L)))


def profile(p, start, end, nrows):
    """Fractions occupied by [start,end) in each row; end=start allowed internally."""
    s, e, R = rat(start), rat(end), p.R
    if type(nrows) is not int or not 0 <= s <= e <= nrows*R:
        raise ValueError("invalid record support")
    return tuple(F(max(0, min(e, (j+1)*R) - max(s, j*R)), R) for j in range(nrows))


def pair(p, x, y):
    """Overlap of complete observation sets, not feasibility at specific observations."""
    a, b = p.caps()
    def c(t):
        return (1-t)*a + t*b
    if len(x) != len(y) or not all(0 <= rat(u) <= rat(v) <= 1 for u, v in zip(x, y)):
        raise ValueError("ordered profiles required")
    return all(p.G*(v-u) <= 2*p.eps + min(c(u), c(v)) for u, v in zip(x, y))


def shared_input(p, x, y):
    """Return (data, zero reading, full reading) that both signatures can produce."""
    if not pair(p, x, y):
        raise ValueError("disjoint")
    c, d = p.caps()
    g = p.G+max(0, d-c)
    k = p.G+max(0, c-d)
    def mid(u, v):
        return p.beta + (c+g*u+k*v)/2
    return tuple(mid(u, v) for u, v in zip(x, y)), mid(0, 0), mid(1, 1)


def _strips(p, signature, data, a, h, skip=None):
    """A strip is lower ≤ b + x*g ≤ upper. Collapse parallel constraints."""
    table = {F(0): (p.beta, p.beta+p.W)}
    def merge(x, z, err):
        lo, hi = z-err, z+err
        if x in table:
            l, r = table[x]
            lo, hi = max(lo, l), min(hi, r)
        table[x] = lo, hi
    merge(F(0), rat(a), p.zero)
    merge(F(1), rat(h), p.full)
    for j, (x, z) in enumerate(zip(signature, data, strict=True)):
        if j != skip:
            merge(x, rat(z), p.eps)
    return [(x, l, r) for x, (l, r) in table.items()]


def _project(p, strips):
    """Exact elimination of b; return the closed gain interval, or None."""
    left, right = p.G, p.G+p.V
    for x, lo, _ in strips:
        for y, _, hi in strips:
            if x < y:
                right = min(right, (hi-lo)/(y-x))
            elif x > y:
                left = max(left, (hi-lo)/(y-x))
            elif lo > hi:
                return None
    return None if left > right else (left, right)


def witness(p, start, end, data, zero, full):
    """One exact (g,b) pair if this integer endpoint fits the whole observation."""
    if type(end) is not int or not rat(start) < end:
        raise ValueError("end must be a legal integer")
    strips = _strips(p, profile(p, start, end, len(data)), data, zero, full)
    bounds = _project(p, strips)
    if bounds is None:
        return None
    g = bounds[0]
    return g, max(lo-x*g for x, lo, _ in strips)


def _vertices(p, strips):
    """Independent 2-D vertex enumeration, including point and segment degeneracies."""
    if any(lo > hi for _, lo, hi in strips):
        return
    candidates = {p.G, p.G+p.V}
    for i, (x, a, b) in enumerate(strips):
        for y, c, d in strips[:i]:
            for u in (a, b):
                for v in (c, d):
                    g = (u-v)/(x-y)
                    if p.G <= g <= p.G+p.V:
                        candidates.add(g)
    for g in candidates:
        lo = max(l-x*g for x, l, _ in strips)
        hi = min(h-x*g for x, _, h in strips)
        if lo <= hi:
            yield g, lo
            yield g, hi


def intervals(p, start, data, zero, full):
    """Return all feasible integer endpoints as disjoint inclusive ranges.

    Empty = model, bound or input mismatch. A singleton is a conditional certificate.
    The entire feasible set need NOT be one interval.
    """
    R, s = p.R, rat(start)
    z = tuple(rat(u) for u in data)
    if not 0 <= s < len(z)*R:
        raise ValueError("start outside the capture")
    out = []
    for j in range(s//R, len(z)):
        a = max(s, j*R)
        fixed = profile(p, s, a, len(z))
        poly = list(_vertices(p, _strips(p, fixed, z, zero, full, skip=j)))
        if not poly:
            continue
        lo = max(floor(a)+1, ceil(a+R*min((z[j]-p.eps-b)/g for g, b in poly)))
        hi = min((j+1)*R, floor(a+R*max((z[j]+p.eps-b)/g for g, b in poly)))
        if lo > hi:
            continue
        if out and out[-1][1]+1 == lo:
            out[-1] = out[-1][0], hi
        else:
            out.append((lo, hi))
    return tuple(out)
