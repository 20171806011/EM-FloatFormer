"""Standard-library finite checks for MARGINALS.md. No cloud data are read."""
from fractions import Fraction as F
from math import comb, prod, lcm, ceil
from itertools import combinations, product
from collections import Counter
import json


def common_list():
    n, d = 8, F(1, 4)
    book = [y for y in range(1 << n) if y.bit_count() % 2 == 0]
    policies = [{0: 3, 2: 10, 4: 3}, {1: 9, 3: 6, 5: 1}]
    den = lcm(*(16 * comb(n, t) for row in policies for t in row))
    triples = Counter()
    checks = 0
    for x in range(1 << n):
        policy = policies[x.bit_count() % 2]
        # Encoder lottery on a common deterministic list. e=x XOR y.
        row = [(x ^ y, policy[t] * (den // (16 * comb(n, t))))
               for y in book if (t := (x ^ y).bit_count()) in policy]
        assert sum(weight for _, weight in row) == den
        for i, j in combinations(range(n), 2):
            totals = [0] * 4
            for e, weight in row:
                totals[((e >> i) & 1) + 2 * ((e >> j) & 1)] += weight
            for ab in range(4):
                b = ab.bit_count()
                assert F(totals[ab], den) == d**b * (1 - d)**(2 - b)
                checks += 1
        triple = F(sum(weight for e, weight in row if e & 7 == 7), den)
        assert triple != d**3
        triples[str(triple)] += 1
    return dict(n=n, words=1 << n, labels=len(book), width=7,
                pair_pattern_tests=checks, triple_error_probability=dict(triples),
                iid_triple_error_probability=str(d**3))


def distance_hull():
    n = 48
    def expect(fun):
        return F(sum(comb(n, t)*3**(n - t)*fun(t) for t in range(n + 1)), 4**n)
    def lottery(nodes):
        row = {}
        for a in nodes:
            row[a] = expect(lambda t: prod(t-b for b in nodes if b != a)) / prod(
                a-b for b in nodes if b != a)
        assert min(row.values()) > 0 and sum(row.values()) == 1
        for j in range(len(nodes)):
            assert sum(p*comb(t, j) for t, p in row.items()) == F(comb(n, j), 4**j)
        return {str(a): str(p) for a, p in row.items()}
    # Forced moments of every candidate distance lottery have dual witnesses:
    f = lambda t: (t - 10)*(t - 15)**2
    g = lambda t: (t - 9)*(t - 14)*(t - 15)*(45 - t)
    assert min(f(t) for t in range(10, 49)) >= 0 and expect(f) < 0
    assert min(g(t) for t in range(9, 46)) >= 0 and expect(g) == -F(27, 8)
    return dict(n=n, crossover='1/4', k3=lottery([9,10,14,16]),
                k4=lottery([9,10,14,15,46]), k4_alternative=lottery([8,9,11,14,21]),
                impossible_D10_to_48_k3=str(expect(f)),
                impossible_D9_to_45_k4=str(expect(g)))


def mul(a, b):
    z = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i+j] += x*y
    return z


def binomial_z_moments(s, degree):
    # n=48s² and d=1/4 make the target mean 12s² and standard deviation 3s integral.
    n, mean, sd = 48*s*s, 12*s*s, 3*s
    raw, centered, stirling = [], [], [1]
    for j in range(degree + 1):
        if j:
            stirling = [0] + [stirling[i-1]+i*(stirling[i] if i < j else 0)
                              for i in range(1, j+1)]
        raw.append(sum(F(stirling[i]*prod(range(n-i+1, n+1)), 4**i)
                       for i in range(j+1)))
        centered.append(sum(comb(j,i)*mean**(j-i)*(-1)**i*raw[i]
                            for i in range(j+1)) / sd**j)
    assert centered[:4] == [1,0,1,-F(1,6*s)]
    return centered


def hermite_obstructions():
    roots = ['0', '1', '1.732050807569', '2.334414218339', '2.856970013873']
    h = [[1], [0,1]]
    for j in range(1, 5):
        p = [0] + h[j]
        for i, a in enumerate(h[j-1]):
            p[i] -= j*a
        h.append(p)
    out = []
    for s in [128, 256, 1024]:
        moments = binomial_z_moments(s, 9)
        for j, approx in enumerate(roots, 1):
            # Quotient by (z - a rational APPROXIMATION to the largest root).
            # Exact positivity for this rational polynomial is what gets checked.
            r = F(approx)
            t = [F(0)]*j
            t[-1] = F(1)
            for i in range(j-1,0,-1):
                t[i-1] = h[j][i]+r*t[i]
            threshold = r-F(4,s)
            p = mul([-threshold,1], mul(t,t))
            assert len(p) == 2*j
            e = sum(a*b for a,b in zip(p,moments))
            assert e > 0
            out.append(dict(n=48*s*s, minimum_moment_order=2*j-1,
                            largest_root_proxy=approx, forbidden_Z_cap=str(threshold),
                            positive_expectation=str(e)))
    return out


def pair_transfers():
    m = 2**20
    p = [F(1,2), F(1,4), F(1,4)]
    base = [int(m*pi) for pi in p]
    grid = [(a,b,-a-b) for a,b in product(range(-2,3),repeat=2)]
    masses = {}
    details = []
    for i, j in combinations(range(3),2):
        cov = F(sum(x[i]*x[j] for x in grid),len(grid))
        w = m*p[i]*p[j]+cov
        D = 1 if i == 0 else 0   # L_i-L_j for the uniform three-symbol reference
        u = int(F(m,64)*min(1,max(D,F(1,1024))))
        v = ceil(6*w/u)
        t = w/(u*v)
        assert t <= F(1,6)
        for shift, conditional in [(u,F(v,u+v)),(-v,F(u,u+v))]:
            z = [0]*3
            z[i], z[j] = -shift, shift
            masses[tuple(z)] = t*conditional
        details.append(dict(pair=[i,j],w=str(w),u=u,v=v,probability=str(t)))
    masses[(0,0,0)] = 1-sum(masses.values())
    assert masses[(0,0,0)] >= F(1,2)
    rows = Counter()
    for a,z in product(grid, masses):
        row = tuple(base[i]+a[i]+z[i] for i in range(3))
        assert min(row) >= 0 and sum(row) == m
        rows[row] += masses[z]/len(grid)
    assert sum(rows.values()) == 1
    for i in range(3):
        assert sum(t*x[i] for x,t in rows.items()) == m*p[i]
        for j in range(3):
            assert sum(t*x[i]*(x[j]-int(i==j)) for x,t in rows.items()) == m*(m-1)*p[i]*p[j]
    assert all(tuple(base[i]+a[i] for i in range(3)) in rows for a in grid)
    return dict(row_size=m, distinct_count_vectors=len(rows), transfers=details,
                central_mass=str(masses[(0,0,0)]), central_grid=len(grid), ordered_pairs=9)


if __name__ == '__main__':
    print(json.dumps(dict(common=common_list(), lattice=distance_hull(),
                          hermite=hermite_obstructions(), pair=pair_transfers()),
                     indent=2, sort_keys=True))
