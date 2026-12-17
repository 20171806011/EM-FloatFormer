"""Exact finite falsification checks, stdlib only. Run without -O."""
import json
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Do not disable assertions")


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def turn(b):
    x, y = b
    return ((3*x-4*y)/5, (4*x+3*y)/5)


def geometry():
    b = (F(1), F(0))
    count = 0
    for k in range(100):
        a = turn(b)
        assert det(a, b) == F(-4, 5)
        assert a[0]**2+a[1]**2 == 1
        T = 2*(k+1)
        for i, j in product(range(9), repeat=2):
            target = (F(9*i, 128*T), F(9*j, 128*T))
            w = tuple(T*z-F(9, 32) for z in target)
            u, v = F(1, 2)+F(5, 4)*det(b, w), F(1, 2)-F(5, 4)*det(a, w)
            assert 0 <= u <= 1 and 0 <= v <= 1
            for c in (0, 1):
                assert (a[c]*(u-F(1, 2))+b[c]*(v-F(1, 2))+F(9, 32))/T == target[c]
            count += 1
        b = a
    return count


def near(p, q, D):
    return max(abs(p[i]-q[i]) for i in range(2)) <= D


def table_sweep():
    # Binary T=3 special case, all signed prefix sums in units of 1/75.
    # D = 150*sigma, hence 2*epsilon=D/2 in integer tick units.
    displacements = ((-7, 24), (15, 20), (25, 0))
    tables = tuple(product(range(2), repeat=4))
    byD = {}
    for D in (1, 2, 4, 5, 6, 7, 8, 10, 12, 15, 18):
        counts = dict(total=0, post=0, pre=0, comp=0, mixed_only=0,
                      child_images=0, nontrivial_clusters=0)
        for f0, f1, f2 in product(product(range(2), repeat=2), tables, tables):
            counts['total'] += 1
            rows = [{0: {(0, 0)}}]
            transitions = (f0, f1, f2)
            for f, v in zip(transitions, displacements):
                new = {}
                for m, pts in rows[-1].items():
                    for u in (0, 1):
                        new.setdefault(f[2*m+u], set()).update(
                            (x+u*v[0], y+u*v[1]) for x, y in pts)
                rows.append(new)

            def ok(pts, q, a):
                return all(abs(x[a]-y[a]) > D or 2*abs(x[q]-y[q]) <= D
                           for x, y in product(pts, repeat=2))

            if not all(all(any(ok(pts, q, a) for a in (0, 1)) for q in (0, 1))
                       for pts in rows[-1].values()):
                continue
            counts['post'] += 1
            pre = {m: {a for a in (0, 1) if all(ok(pts, q, a) for q in (0, 1))}
                   for m, pts in rows[-1].items()}
            ispre = all(pre.values())
            iscomp = all(all(ok(pts, q, 1-q) for q in (0, 1))
                         for pts in rows[-1].values())
            counts['comp'] += iscomp
            counts['pre'] += ispre
            counts['mixed_only'] += ispre and not set.intersection(*pre.values())
            classes = []
            for t, row in enumerate(rows):
                tags = {}
                for m, pts in row.items():
                    k = m
                    for f in transitions[t:]:
                        k = f[2*k]
                    groups = {frozenset(y for y in pts if near(x, y, D)) for x in pts}
                    assert sum(map(len, groups)) == len(pts)
                    for G in groups:
                        counts['nontrivial_clusters'] += len(G) > 1
                        assert all(near(x, y, F(D, 2)) for x, y in product(G, repeat=2))
                        if ispre or iscomp:
                            for a in ({0, 1} if iscomp else pre[k]):
                                assert all(abs(x[a]-y[a]) > D
                                           for x in G for y in pts-G)
                        for x in G:
                            tags[m, x] = (m, G)
                classes.append(tags)
            for t, (f, v) in enumerate(zip(transitions, displacements)):
                for m, G in set(classes[t].values()):
                    for u in (0, 1):
                        h = f[2*m+u]
                        images = {classes[t+1][h, (x+u*v[0], y+u*v[1])] for x, y in G}
                        assert len(images) == 1
                        counts['child_images'] += 1
        byD[str(D)] = counts
    return byD


def mixed_control():
    # Second finite rotator, T=3. Alphabet amplitudes 3/4,1,1/4.
    # All quantities in units of 1/300; 2*sigma=50, 2*epsilon=25.
    vectors = ((-21, 72), (60, 80), (25, 0))
    cells = [[], []]
    for word in product(range(2), repeat=3):
        i, j, _ = word
        label = int(i == j)
        point = tuple(sum(v[k]*u for v, u in zip(vectors, word)) for k in (0, 1))
        cells[label].append(point)
    probes = [[a for a in (0, 1) if all(
        abs(x[a]-y[a]) > 50 or near(x, y, 25) for x, y in product(S, repeat=2))]
        for S in cells]
    assert probes == [[0], [1]]
    return dict(cells=cells, legal_axes=probes)


def arithmetic():
    tests = 0
    for T in (2, 4, 8, 32, 64, 126, 128, 130, 1024, 16384, 10**7):
        for j in range(4, 80):
            e, n = F(1, 2**j), T//2
            R = F(T, 2**20)/e
            if R <= 1:
                continue
            p = F(9, 16*T)
            if n < 64:
                assert (-(-R//1))*3*e <= p
            else:
                N, h, first = -((-8*R)//1), 17*e/(2*T), (n+63)//64
                assert h <= F(31, 32)*p and N*h <= first*p/32
                assert (n-first)*(1-(R/N)**2)*h > 4*e
            tests += 1
    return tests


def threshold():
    # Distances in the read axis 3,3,6; two other-coordinate gaps zero.
    pts = [(0, 0), (3, 0), (6, 0)]
    assert all(abs(x[0]-y[0]) > 4 or near(x, y, 3) for x, y in product(pts, repeat=2))
    assert near(pts[0], pts[1], 4) and near(pts[1], pts[2], 4)
    assert not near(pts[0], pts[2], 4)
    return "closed 2*sigma adjacency fails transitivity at epsilon/sigma=3/4"


if __name__ == "__main__":
    print(json.dumps(dict(pair_words=geometry(), traces=table_sweep(),
                          mixed=mixed_control(), peak_tests=arithmetic(), threshold=threshold()),
                     indent=2, sort_keys=True))
