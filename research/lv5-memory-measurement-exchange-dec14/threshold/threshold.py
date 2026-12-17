"""Finite exact ordered one-lie search and robust cyclic endpoint controllers.

The source runs on a single non-wrapping trace of N possible stop indices.
The cyclic wrap applies to the decoder's receipt, not to the unary stream.
Standard library only. No I/O on import. All positions are zero-based.
"""
from functools import cache


@cache
def cut(l, h, r, q):
    """One winning prefix length (zero-based cut), or None if impossible.

    Survivors in order: l spent, h unspent, r spent. h=0 is unrestricted
    ordinary binary search because every survivor has already spent its lie.
    A nonnegative return at q=0 indicates terminal success, not a new read.
    """
    n = l + h + r
    if n <= 1:
        return 0
    if (q + 1) * h + l + r > (1 << q):
        return None
    if h == 0:  # Volume test is sufficient for truthful binary search.
        return n // 2
    # Extremes are legal. Try the most volume-balanced cuts first.
    def splits():
        for k in range(n + 1):
            a, b, e = min(l, k), min(h, max(0, k-l)), max(0, k-l-h)
            yes = (a, b, e + h - b)
            no = (l - a + b, h - b, r - e)
            v = max(y[0] + q*y[1] + y[2] for y in (yes, no))
            if v <= (1 << (q-1)):
                yield (v, k, yes, no)
    for _, k, yes, no in sorted(splits()):
        if cut(*yes, q-1) is not None and cut(*no, q-1) is not None:
            return k
    return None


@cache
def capacity(q):
    """Maximum searchable clean rank count with q adaptive cuts and one lie."""
    if q < 0:
        raise ValueError("negative read budget")
    lo, hi = 1, (1 << q) // (q + 1) + 1
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if cut(0, mid, 0, q) is not None:
            lo = mid
        else:
            hi = mid
    return lo


def ceildiv(n, k):
    return (n + k - 1) // k


def min_labels(n, modes, cap=capacity):
    """Exact number of static labels. Modes: iterable of (width, offset, reads)."""
    if n < 1:
        raise ValueError("empty domain")
    limit = n
    for w, d, q in modes:
        if not 1 <= w <= n or min(d, q) < 0:
            raise ValueError("illegal mode")
        limit = min(limit, n*cap(q)//w, n//min(w, d+1))
    return ceildiv(n, limit)


def calendar(n, k):
    """Optimal static code with at most k labels, independent of the mode."""
    if n < 1 or k < 1:
        raise ValueError("empty domain or tag budget")
    a = ceildiv(n, k)
    return tuple((x * a % n)//a for x in range(n))


def clock(n, k):
    """Clockless lift: state is the emitted label. Uses at most k+n%k."""
    if n < 1 or k < 1:
        raise ValueError("empty domain or tag budget")
    mu = n % k
    s = 0
    out = []
    for _ in range(n):
        out.append(s)
        s = mu if s + 1 == mu + k else s + 1
    return tuple(out)


def reset(w):
    """Clockless, saturated family: w states and four tags."""
    return tuple((x % w) % 4 for x in range(2*w))


def initial(labels, a, w, d, q, tag):
    """Receipt-local coordinates and unused-lie flags."""
    n = len(labels)
    if not 1 <= w <= n or min(d, q) < 0:
        raise ValueError("illegal mode")
    positions = [i for i in range(w) if labels[(a+i) % n] == tag]
    if len(positions) > capacity(q):
        raise ValueError("population exceeds ordered capacity")
    if any(y - x <= d for x, y in zip(positions, positions[1:])):
        raise ValueError("two calibration spans overlap")
    return tuple((i, True) for i in positions)


def ask(state, w, d, q):
    """A physical integer threshold for the next comparison in local coordinates."""
    if not state or q <= 0:
        raise ValueError("unreachable history or no read left")
    fresh = [k for k, (_, u) in enumerate(state) if u]
    l = fresh[0] if fresh else len(state)
    h = len(fresh)
    if fresh and fresh[-1] - l + 1 != h:
        raise ValueError("noncontiguous clean block")
    k = cut(l, h, len(state) - l - h, q)
    if k is None:
        raise ValueError("unsearchable state")
    return state[k][0] if k < len(state) else w + d


def advance(state, d, t, bit):
    """Update after a comparison i+delta<t and an optional flip."""
    out = []
    for pos, fresh in state:
        if pos < t <= pos+d:
            raise ValueError("cut not robust")
        if (pos < t) == bit:
            out.append((pos, fresh))
        elif fresh:
            out.append((pos, False))
    return tuple(out)


def decode(labels, a, mode, tag, read):
    """Return global endpoint or None. read(t) supplies each observed bit."""
    w, d, q = mode
    state = initial(labels, a, w, d, q, tag)
    while q and state:
        t = ask(state, w, d, q)
        state = advance(state, d, t, bool(read(t)))
        q -= 1
    if not state:
        return None
    if len(state) != 1:
        raise ValueError("ambiguous endpoint")
    return (a + state[0][0]) % len(labels)


def quick(w):
    """Two stored bits, six working states; needs capacity c+1 for w=4c-1."""
    return tuple((k+1 if k<2 else k-2) for k in clock(2*w,4))


def three(w):
    """Transient tag 3, then a three-cycle. Guard the seam."""
    if 2*w % 3 == 2:
        raise ValueError("aliased seam")
    return tuple(3 if x==0 else (x-1)%3 for x in range(2*w))


def two_stored(w, q):
    """Minimum working bit count with two stored bits, or None if impossible."""
    if w < 7 or (w+1)%4:
        raise ValueError("not in the specified family")
    c, b = (w+1)//4, capacity(q)
    if b < c:
        return None
    if b == c:
        return (w-1).bit_length()
    if 2*w % 3 != 2 and w <= 3*b:
        return 2
    return 3
