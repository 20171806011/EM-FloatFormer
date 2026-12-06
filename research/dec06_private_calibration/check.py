"""Exhaustive exact integer audits; stdlib Python 3.10+."""
from itertools import product


def simplex(n):
    k = (2*n-1)*(n+1)
    checks = 0
    for s in product((-1, 1), repeat=n):
        w0 = 2*n-1-sum(s)
        ws = [w0+(n+1)*x for x in s]
        assert min([w0]+ws) >= 0
        assert w0+sum(ws) == k
        for w, x in zip(ws, s):
            assert w-w0 == (n+1)*x
            checks += 1
    return checks


def hadamard(k):
    n = k-1
    vertices = [tuple(1 if (row & col).bit_count() % 2 == 0 else -1
                      for col in range(1, k)) for row in range(k)]
    checks = 0
    for s in product((-1, 1), repeat=n):
        w = [n+sum(x*y for x,y in zip(v,s)) for v in vertices]
        assert min(w) >= 0 and sum(w) == n*k
        for i in range(n):
            assert sum(wj*v[i] for wj,v in zip(w,vertices)) == k*s[i]
            checks += 1
    return checks


if __name__ == "__main__":
    print("Simplex coordinate checks, n=1..12:", sum(simplex(n) for n in range(1,13)))
    for k in (2,4,8,16):
        print("Hadamard order", k, "coordinate checks:", hadamard(k))
