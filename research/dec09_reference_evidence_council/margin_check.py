"""Independent direct enumeration; standard-library Python 3 only."""
from itertools import product
from math import comb


def observed(x, h):
    # Literally edit exactly one coordinate, then compare all modified scores.
    out = []
    for j in range(len(x)):
        for t in range(-h, h + 1):
            z = list(x)
            z[j] += t
            out.append(z.index(max(z)))    # first index wins ties
    return tuple(out)


def statistic(x, h):
    w = x.index(max(x))
    return w, tuple(min(h + 1, x[w] - x[i] + int(i > w))
                    for i in range(len(x)) if i != w)


def exact_count(m, B, h):
    a, b = min(B, h + 1), min(B + 1, h + 1)
    return sum(a ** w * b ** (m - 1 - w) for w in range(m))


def sparse_count(m, s, h):
    return m * sum(comb(m-1, k)*h**k for k in range(s+1))


def verify(m, B, h):
    by_s, by_r = {}, {}
    for x in product(range(B+1), repeat=m):
        r, s = observed(x, h), statistic(x, h)
        assert by_s.setdefault(s, r) == r
        assert by_r.setdefault(r, s) == s
    n = exact_count(m, B, h)
    assert len(by_s) == n == len(by_r)
    if h < B:
        assert n == m * (h+1)**(m-1)
        for s in range(m):
            assert sum(sum(a <= h for a in v) <= s for (_, v) in by_s) == sparse_count(m, s, h)
    else:
        assert n == (B+1)**m - B**m
    return (B+1)**m


if __name__ == '__main__':
    cases = [(m,B,h) for m in range(1,6) for B in range(5) for h in range(B+3)]
    nx = sum(verify(*c) for c in cases)
    print(f'PASS: {len(cases)} parameter triples; {nx} old-vector instances; both maps and exact range counts.')
    print('PASS: all unsaturated at-most-s restrictions, including ties, s=0 and s=m-1.')
    for h in (0,1,2,7,254,255,256):
        n = exact_count(32,255,h)
        print(f'm=32 B=255 h={h}: {(n-1).bit_length()} bits')
    for s in (0,1,2,31):
        n = sparse_count(32,s,1)
        print(f'm=32 B=255 h=1 at most {s} challengers: {(n-1).bit_length()} bits')
