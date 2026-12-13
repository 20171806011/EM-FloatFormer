"""Independent arithmetic checks for the terminal trade and the orbit rate."""
from bisect import bisect_left
from collections import Counter
from math import isqrt


def irrational_lags(n):
    """Exact for c = 1/sqrt(2). No decimal approximation to the orbit."""
    lags = []
    for i in range(n):
        j = 0
        for k in range(i):
            d = (1 << i)-(1 << k)
            m = isqrt((d*d)//2)
            while True:
                w = d << j
                if 2*((m << j)+1)**2 < w*w < 2*(((m+1) << j)-1)**2:
                    break
                j += 1
        lags.append(j)
    return lags


def ordered_lags(n):
    """Second method using certified circular order and the closest neighbour."""
    precision = 3*n+16
    modulus = 1 << precision
    past, lags = [], []
    for i in range(n):
        t = isqrt(1 << (2*(precision+i)-1)) % modulus
        pos = bisect_left(past, t)
        if i:
            d = min((t-past[pos-1]) % modulus, (past[pos % i]-t) % modulus)
            assert d > 1
            j = precision-d.bit_length()+1
            # The floor bracket of each point has diameter one.
            assert modulus >> j < d-1 and d+1 <= modulus >> (j-1)
        else:
            j = 0
        lags.append(j)
        past.insert(pos, t)
    return lags


def record_bill(lags, n):
    m = sum(max(n-i-g, 0) for i, g in enumerate(lags[:n]))
    assert m == sum(sum(i+g <= t for i, g in enumerate(lags[:n])) for t in range(n))
    return m


def parts(n, k, start=1):
    """All typed component length multisets with the prescribed two costs."""
    yield ()
    for j in range(start, min(n, k-1)+1):
        for tail in parts(n-j, k-j-1, j):
            yield (j,)+tail


def radical_signature(blocks):
    # Each block contributes sqrt((j^2 + parity)/2). Collect square-free terms.
    terms = Counter()
    for j in blocks:
        h = (j*j+j % 2)//2
        s = max(i for i in range(1, isqrt(h)+1) if h % (i*i) == 0)
        terms[h//(s*s)] += s
    return dict(terms)


def interval(sig):
    """Dyadic enclosures with common denominator 2^160, retained as integers."""
    lo = sum(v*isqrt(d << 320) for d, v in sig.items())
    return lo, lo+sum(sig.values())


def trade_test():
    candidates = 0
    for m in range(1, 11):
        for k in range(2, 2*m+4):
            r = min(max(k-m-1, 0), m-1)
            h = min(m-r, k-2*r-1)
            opt = radical_signature((1,)*r+(h,))
            assert h > 0
            attained = False
            for lengths in parts(m, k):
                candidates += 1
                sig = radical_signature(lengths)
                if sig == opt:
                    attained = True
                else:
                    assert interval(sig)[1] < interval(opt)[0]
            assert attained
    return candidates


def check_arithmetic():
    lag = irrational_lags(256)
    assert lag == ordered_lags(256)
    return {"pivot": "1/sqrt(2)", "lags_first_32": lag[:32],
            "weights_W": {str(n): record_bill(lag, n) for n in (8, 16, 32, 64, 128, 256)},
            "terminal_block_multisets": trade_test()}
