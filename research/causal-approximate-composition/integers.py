"""Exact width for the integer-odds symmetric family without a rank array.

Input b>=2 is an integer odds ratio. Setting tied=False charges only for the
two tails. Setting tied=True adds an equally priced central TV term. The
increment in risk units is divided by b+1+tied. All ranks are one based.
"""
from fractions import Fraction as F
from functools import cache

from profiles import pair, exact


def symmetric(b, tied):
    if type(b) is not int or b < 2 or type(tied) is not bool:
        raise ValueError("need integer b >= 2 and Boolean tied")
    masses = (b, 1, 1) if tied else (b, 1)
    p = tuple(F(x, sum(masses)) for x in masses)
    return pair(p, p[::-1])


def least_sum(m, b, g, a, c):
    """Sum the m cheapest terms of two geometric lists and a constant list."""
    left = right = total = 0
    while left+right < m and min(a, c) < g:
        if a <= c:
            total += a
            a *= b
            left += 1
        else:
            total += c
            c *= b
            right += 1
    middle = m-left-right
    return total+middle*g, (left, middle, right)


def maximize(n, m, b, tied, F0):
    """Available integer units F0. Optimize both tails, then each parity."""
    @cache
    def trial(UV):
        # a=1+U, c=b+V. Split as evenly as allowed by c>=b.
        a = min(1+UV, (b+1+UV)//2)
        c = b+1+UV-a
        g = F0-UV+1 if tied else n
        cost, split = least_sum(m, b, g, a, c)
        return cost, split, (g, a, c)

    if not tied:
        best = trial(F0)
    else:
        candidates = []
        for parity in (0, 1):
            if F0 < parity:
                continue
            lo, hi = 0, (F0-parity)//2
            while lo < hi:
                mid = (lo+hi)//2
                t = 2*mid+parity
                if trial(t)[0] < trial(t+2)[0]:
                    lo = mid+1
                else:
                    hi = mid
            candidates.append(trial(2*lo+parity))
        best = max(candidates)
    cost, split, limits = best
    return dict(width=m, reach=cost, terms=split, limits=limits, tests=trial.cache_info().currsize)


def solve(n, b, tied, e):
    symmetric(b, tied)
    e = exact(e)
    if type(n) is not int or n <= 0 or e < 0:
        raise ValueError("need n positive and e nonnegative")
    F0 = (e*n*(b+1+int(tied)))//1
    lo, hi = 0, n
    calls = tests = 0
    while lo+1 < hi:
        mid = (lo+hi)//2
        z = maximize(n, mid, b, tied, F0)
        calls += 1
        tests += z["tests"]
        if z["reach"] >= n:
            hi = mid
        else:
            lo = mid
    good = maximize(n, hi, b, tied, F0)
    bad = maximize(n, lo, b, tied, F0)
    assert bad["reach"] < n <= good["reach"]
    runs = list(compile_runs(n, b, *good["limits"]))
    assert sum(t for _, _, t in runs) == hi
    return dict(n=n, b=b, tied=tied, e=e, units=F0, names=hi, pass_at=good, fail_at=bad, runs=runs,
                probes=calls+2, tests=tests+good["tests"]+bad["tests"])


def compile_runs(n, b, g, a, c):
    """Sorted rank list, in blocks (start, stride, count) after the start."""
    if b < 2 or min(n, g, a) < 1 or c < b:
        raise ValueError("inconsistent integer limits")
    top = min(n-g, n+(c-b*g)//(b-1))
    h = 0
    while h < n:
        if h <= top and h+g <= b*h+a:
            size = 1+(top-h)//g
            yield h, g, size
            h += g*size
        else:
            nxt = min(n, b*h+a, ((b-1)*n+h+c)//b)
            assert h < nxt < h+g
            yield h, nxt-h, 1
            h = nxt


def realize(result):
    """Expand an answer from solve(). Materialize only for manageable n."""
    from ordered import encode
    from profiles import two, phi
    n, b, m = result["n"], result["b"], result["names"]
    g, a, c = result["pass_at"]["limits"]
    S = [h+j*v-1 for h, v, t in result["runs"] for j in range(1, t+1)]
    tests = {1: F(g-1, n), F(1, b): 1-F(1, b)+F(a-1, n*b), b: F(c-b, n)}
    q = (F(1, n),)*n
    code = encode(q, range(n), 0, caps=tests)
    B = symmetric(b, result["tied"])
    assert code["hit"] == S and code["names"] == m
    assert two((code["output"], q), B)-phi(B) <= result["e"]
    return code
