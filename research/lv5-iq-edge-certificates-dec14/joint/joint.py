"""One nonempty integer interval; exact rational box inversion and reliable side labels.

All coordinates here are sample ticks. Convert fractions of a row via boxes().
This is an ideal source code, not a receiver or a physical calibration.
"""
from fractions import Fraction
from math import ceil, floor


def boxes(B, z, eps):
    """Fractional observations and simultaneous error budget -> inclusive count bounds."""
    def rat(x):
        if type(x) not in (int, str, Fraction):
            raise TypeError("use exact Fractions, integer ticks or decimal strings, not floats")
        return Fraction(x)
    r = rat(eps)
    if B < 1 or r < 0 or not z:
        raise ValueError("invalid calibration or dimensions")
    return [(max(0, ceil(B*(rat(t)-r))), min(B, floor(B*(rat(t)+r)))) for t in z]


def profile(B, R, s, e):
    if not (0 <= s < e <= B*R):
        raise ValueError("a nonempty half-open interval is required")
    return [max(0, min(e, j+B) - max(s, j)) for j in range(0, B*R, B)]


def C(B, d):
    """Number of nonempty within-row intervals of length <= d for 0 <= d <= B."""
    return d*B - d*(d-1)//2


def summary(B, box):
    """(number of candidate pairs, start extrema, end extrema). O(R) arithmetic."""
    empty = (0, None, None)
    if not box or B < 1 or any(not (0 <= l <= u <= B) for l, u in box):
        return empty
    forced = [j for j, (l, u) in enumerate(box) if l > 0]
    if not forced:
        # dp = ways to choose start row < j, fill any intervening rows.
        count = dp = 0
        for _, u in box:
            count += C(B, u) + dp*u
            dp = u + (dp if u == B else 0)
        nz = [j for j, (_, u) in enumerate(box) if u > 0]
        if not nz:
            return empty
        lo, hi = B*nz[0], B*(nz[-1]+1)
        return count, (lo, hi-1), (lo+1, hi)

    i, k = forced[0], forced[-1]
    if any(box[j][1] < B for j in range(i+1, k)):
        return empty

    def reach(js):
        extra = 0
        for j in js:
            u = box[j][1]
            extra += u
            if u < B:
                break
        return extra

    a = reach(range(i-1, -1, -1))
    b = reach(range(k+1, len(box)))
    l, u = box[i]
    m, v = box[k]
    if i == k:
        size = C(B, u)-C(B, l-1) + (u-l+1)*(a+b) + (a*b if u == B else 0)
        return size, (i*B-a, (i+1)*B-l), (i*B+l, (i+1)*B+b)
    x0 = i*B-a if u == B else (i+1)*B-u
    x1 = (i+1)*B-l
    y0 = k*B+m
    y1 = (k+1)*B+b if v == B else k*B+v
    return (x1-x0+1)*(y1-y0+1), (x0, x1), (y0, y1)


def H(B, R, q):
    if not (B > 0 and R > 0 and 0 <= q <= B):
        raise ValueError("use q=min(B,floor(2*B*eps))")
    if q == 0:
        return B
    if q == B:
        return C(B*R, B*R)
    if R < 14:
        raise ValueError("the middle-regime palette here assumes R>=14")
    return R*C(B, q)+(R-1)*q*q


def palette(B, q):
    return B*(q+1)+4*(q+1)**2


def rank_short(B, length, offset):
    return C(B, length-1)+offset


def unrank_short(B, max_length, idx):
    # Find the first cumulative bin strictly above idx.
    lo, hi = 1, max_length
    while lo < hi:
        m = (lo+hi)//2
        if C(B, m) > idx:
            hi = m
        else:
            lo = m+1
    return lo, idx-C(B, lo-1)


def pack_high(B, R, q, in_left, tag):
    stride = C(B, q)+q*q
    return ((R-7)*stride if in_left else 0) + tag


def tag_multi(B, q, i, k, a, b):
    w = q+1
    return B*w + ((2*(i % 2) + k % 2)*w + a % w)*w + b % w


def encode(B, R, q, s, e):
    """One deterministic offline reliable label using true integer endpoints."""
    H(B, R, q)
    if not 0 <= s < e <= B*R:
        raise ValueError("invalid event")
    if q == 0:
        return e % B
    if q == B:
        return e*(e-1)//2 + s
    i, x = divmod(s, B)
    k = (e-1)//B
    base = i*(C(B, q)+q*q)
    if i == k:
        d = e-s
        if d <= q:
            return base+rank_short(B, d, x)
        return pack_high(B, R, q, i < 7, x*(q+1)+d % (q+1))
    a, b = B-x, e-k*B
    if k == i+1 and max(a, b) <= q:
        return base+C(B, q)+(a-1)*q+b-1
    h = i if a > q else i+1
    return pack_high(B, R, q, h < 7, tag_multi(B, q, i, k, a, b))


def decode(B, R, q, box, label):
    """Return unique compatible (s,e), or None. O(R+log B+log R) arithmetic."""
    if (not 0 <= label < H(B, R, q) or len(box) != R or
            any(not (0 <= l <= u <= B and u-l <= q) for l, u in box)):
        return None
    if q == B:
        # Invert triangular enumeration of all events (including end=N).
        from math import isqrt
        e = (1+isqrt(1+8*label))//2
        s = label-e*(e-1)//2
        return (s, e) if all(l <= a <= u for (l,u),a in
                             zip(box, profile(B,R,s,e))) else None

    forced = [j for j,(l,u) in enumerate(box) if l > 0]
    w = q+1
    ans = set()

    def add(s, e):
        if not 0 <= s < e <= B*R:
            return
        if encode(B,R,q,s,e) == label and all(
            l <= a <= u for (l,u),a in zip(box, profile(B,R,s,e))):
            ans.add((s,e))

    def lift(j, residue):
        # One candidate (possibly inadmissible, caught by add) in a width-q bin.
        start = max(1,box[j][0])
        return start + (residue-start) % w

    if q == 0:
        if forced:
            i, k = forced[0], forced[-1]
            if i == k:
                e = B*i+(label or B)
                add(e-box[i][0],e)
            else:
                add((i+1)*B-box[i][0], k*B+box[k][0])
    else:
        stride = C(B, q)+q*q
        i, t = divmod(label, stride)
        if t < C(B,q):
            d, x = unrank_short(B,q,t)
            add(i*B+x,i*B+x+d)
        else:
            a, b = divmod(t-C(B,q),q)
            add((i+1)*B-a-1,(i+1)*B+b+1)
        # Under q<B any high interval forces a row, and each outer optional
        # edge, if any, lies immediately next to an outer forced row.
        if forced:
            j, l = forced[0], forced[-1]
            for base in (0, (R-7)*stride):
                tag = label-base
                if not 0 <= tag < palette(B,q):
                    continue
                if tag < B*w:
                    if j == l:
                        x, res = divmod(tag, w)
                        add(j*B+x,j*B+x+lift(j,res))
                else:
                    rest, rb = divmod(tag-B*w,w)
                    par, ra = divmod(rest,w)
                    ip,kp = divmod(par,2)
                    i = j if j % 2 == ip else j-1
                    k = l if l % 2 == kp else l+1
                    if 0 <= i < k < R:
                        add((i+1)*B-lift(i,ra), k*B+lift(k,rb))
    if len(ans) > 1:
        raise ArithmeticError("side code collision")
    return next(iter(ans),None)


def transient_allowance(B, q):
    return B+5*q+5 if 0 < q < B else 0


def step(B,R,q,t,state,bit):
    """Time-dependent one-pass binary-source encoder. t samples already read.
    Source is promised to contain exactly one nonempty run. State starts at 0.
    Intermediate regime: supplied state at t=0 is ignored; H is 'not started'.
    """
    if q == 0:
        return (t+1) % B if bit else state
    if q == B:
        # N(N+1)/2-1 is free for 'not started' at any time t<N.
        none = H(B,R,q)-1
        if t == 0:
            state = none
        if not bit:
            return state
        s = t if state == none else state-t*(t-1)//2
        return t*(t+1)//2+s

    h = H(B,R,q)
    if t == 0:
        state = h
    if state < h:
        return state   # finished
    if state == h:
        if not bit:
            return h
        s = t
        state = h+1+t % B
    else:
        p = state-h-1
        k = (t-1)//B
        if p < B:
            s = k*B+p                # active within one row
        elif p < B+q:
            s = k*B-(p-B+1)         # active low, two rows
        else:
            bank, a = divmod(p-B-q,q+1)
            side, ip = divmod(bank,2)
            if bit and t+1 < B*R:
                return state         # remains high, first high row unchanged
            e = t+bit
            k = (e-1)//B
            tag = tag_multi(B,q,ip,k,a,e-k*B)
            return pack_high(B,R,q,bool(side),tag)
    if not bit or t+1 == B*R:
        return encode(B,R,q,s,t+bit)
    i, k = s//B, t//B
    if i == k:
        return h+1+s % B
    a, b = (i+1)*B-s, t+1-k*B
    if k == i+1 and max(a,b) <= q:
        return h+1+B+(a-1)
    first = i if a > q else i+1
    bank = 2*int(first < 7)+i % 2
    return h+1+B+q+bank*(q+1)+a % (q+1)
