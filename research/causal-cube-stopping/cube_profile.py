"""Integer-only implementations of three different finite computations.

No graph minimum, controller decision, or stopping DP is given to lex_bill.
Coordinates are in increasing order within a set. All intervals include
the empty and the full segment. The inputs here are nonnegative integers.
"""
from math import comb


def lex_last(t, j, s, layer):
    """Count occurrences of coordinate t in the first s lexicographic j-sets."""
    assert 0 <= j <= t and 0 <= s <= layer
    out = 0
    while s and j:
        if s == layer:
            return out + layer*j//t
        assert 0 < j < t
        block = layer*j//t  # j-sets containing the first coordinate
        if s < block:
            j -= 1
            layer = block
        else:
            out += block*(j-1)//(t-1)
            s -= block
            layer -= block
        t -= 1
    return out


def lex_bill(t, n):
    """Time O(t) integer operations, not O(t) bit operations."""
    assert t >= 0 and n >= 0
    if not t or not n:
        return 0
    s = n % (1 << t)
    if not s:
        return 0
    j, layer = 0, 1
    while s > layer:
        s -= layer
        layer = layer*(t-j)//(j+1)
        j += 1
    return layer*j//t + s - 2*lex_last(t,j,s,layer)


def scalar_tables(depth, limit):
    """Separate minimizations over all (unbounded-cube) integer splits."""
    C = [[0]*(limit+1)]
    J = [list(range(limit+1))]
    for _ in range(depth):
        p,q = C[-1],J[-1]
        C.append([min(max(abs(2*i-n),p[i]+p[n-i]) for i in range(n+1))
                  for n in range(limit+1)])
        J.append([min(max(q[i],n-i)+max(q[n-i],i) for i in range(n+1))
                  for n in range(limit+1)])
    return C,J


def segment(t,n):
    """Bitset of the recursive initial segment, without sorting subsets."""
    assert 0 <= n <= 1<<t
    if not n:
        return 0
    if n == 1<<t:
        return (1<<n)-1
    y = (n-lex_bill(t,n))//2
    return segment(t-1,n-y) | (segment(t-1,y) << (1<<(t-1)))


def word(t,n):
    """One word per equiprobable seed. Repetition of words is allowed."""
    assert t >= 1 and n >= 1
    def make(d,a,b):
        if not a+b:
            return []
        assert a>=b>=0 and lex_bill(d+1,a+b)<=a-b
        if not d:
            return [(1,)]*a + [(-1,)]*b
        y = (b-lex_bill(d,b))//2
        x = b-y
        return ([(1,)+w for w in make(d-1,a-x,x)] +
                [(-1,)+w for w in make(d-1,x,y)])
    b = (n-lex_bill(t,n))//2
    return make(t-1,n-b,b)


def root_bound(t,n,C):
    """No public launch: minimize the joint root/continuation lower bound, in 4n units."""
    p = C[t-1]
    return min(max(2*abs(2*i-n), p[i]+p[n-i]) for i in range(n+1))


def central_plain(t):
    """One missing bit, no public launch, both objectives, in 4n units."""
    assert t >= 1
    if t==1:
        return 2
    a = (t-2)//2
    return comb(2*a,a) << (t-1-2*a)

