"""Additional regression tests for rare branches and binary reconstruction.

This script imports the routines under test but computes each reference optimum by
another method. The named small programs are only used as a test oracle. No
large-scale solver uses these exponential checks.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

import binary_price
import engine
import oracle

if not __debug__:
    raise RuntimeError("Use ordinary Python. Assertions are required.")


def check_paths():
    rng = Random(73957)
    rare = Q(1, 1000003)

    def stage(n, m, t):
        obs = (0, 1)+(0,)*(n-2) if t % 3 == 0 else (0,)*n
        laws = ((1, 0), (0, 1), (1-rare, rare))
        menu = tuple(tuple(laws[:2] if i else laws for i in range(max(obs)+1))
                     for _ in range(2 if t % 4 == 0 else 1))

        def outcomes():
            q = (0, 1, rare, 1-rare, Q(1, 2), Q(1, 3), Q(1, 7), Q(47, 61))[rng.randrange(8)]
            return tuple(engine.Edge(p, rng.randrange(m), tuple(rng.randrange(5) for _ in range(3)),
                                     Q(rng.randrange(-2, 6), rng.randint(1, 9)), rng.randrange(29) > 0)
                         for p in (q, 1-q))

        world = tuple(tuple(tuple(outcomes() for _ in range(2)) for _ in obs) for _ in menu)
        return engine.Stage(m, obs, world, menu)

    count = bad = checks = 0
    for seed in range(24):
        chain = [stage(n, m, seed+t) for t, (n, m) in enumerate([(3, 2), (2, 3), (3, 2)])]
        unrolled = oracle.all_traces(chain)
        count += oracle.count_rules(chain)
        bad += sum(not all(row[0] for row in trace) for trace in unrolled)
        raw, _ = engine.compile_chain(chain)
        assert unrolled == set(raw)
        for balanced in (True, False):
            final, _ = engine.compile_chain(chain, prune=True, balanced=balanced)
            for table, program in final.items():
                assert table in unrolled
                assert oracle.trace(chain, program.choices()) == table
            assert all(any(engine.refines(t, a) for t in final) for a in raw)
            for hits in ((0,), (1, 2), (0, 2), (0, 1, 2)):
                assert engine.minima(final, hits) == oracle.direct_region(unrolled, hits)
                checks += 1
    assert (count, bad, checks) == (2268, 688, 192)
    return dict(models=24, rules=count, some_invalid=bad, frontier_checks=checks)


def exact_binary(k, c, writer):
    """No sorting, threshold selection, LP, or restriction to one random row.

    Enumerate the images of the vertices of the permitted decoder box. All
    randomized decoders map to the convex hull of these points. The image has
    dimension at most two since a composite binary channel has two free entries.
    Scaling deviations toward zero cannot increase maximal TV, so an optimum is
    on a boundary segment in the nonnegative (false alarm, miss) plane.
    A degenerate segment or point can itself be checked by a corner pair.
    """
    m = len(writer[0])
    caps = [max(row[d] for entry in c for pair in entry for row in pair) for d in (0, 1)]
    signs = list(product((-1, 1), repeat=len(k[0])))
    vertices = set()
    for rule in product((0, 1), repeat=m):
        forbidden = False
        for i, x, r, z in product(range(len(k)), range(len(k[0])), (0, 1), range(m)):
            if not k[i][x][r]*writer[r][z]:
                continue
            s = rule[z]
            if not k[i][x][s] or any(c[i][x][r][d]+b-c[i][x][s][d] > b for d, b in enumerate(caps)):
                forbidden = True
                break
        if forbidden:
            continue
        values = []
        for law in k:
            # Near each x the two signed deviations sum to zero. Pick either
            # component independently, thus covering all positive-part events.
            diff = [sum(row[r]*writer[r][z] for r in (0, 1) for z in range(m)
                        if rule[z] == 1) - row[1] for row in law]
            values.extend(sum(x*v for x, v in zip(diff, sig)) for sig in signs)
        vertices.add(tuple(values))
    if not vertices:
        return None, 0
    best = min(max(v) for v in vertices)
    for a, b in combinations(vertices, 2):
        if not best:
            break
        lines = set(zip(a, b))
        # A minimum on a segment is at an endpoint or an intersection of
        # envelope lines. A flat line can determine a whole minimizing interval.
        for (x, y), (p, q) in combinations(lines, 2):
            if (x-p)*(y-q) >= 0:
                continue
            t = Q(x-p, (x-p)+(q-y))
            if (1-t)*x+t*y < best:
                best = min(best, max((1-t)*f+t*g for f, g in lines))
    return best, len(vertices)


def check_binary():
    rng = Random(1304137)

    def simplex(n, zeros):
        v = [rng.randint(0 if zeros else 1, 8) for _ in range(n)]
        if not sum(v):
            v[-1] = 1
        return [Q(x, sum(v)) for x in v]

    # This example has a flat interval of minimizers. An oracle that requires
    # strictly rising and falling active lines at one point misses the optimum.
    plateau = [[[Q(1, 4), Q(1, 4)], [Q(1, 6), Q(1, 3)]],
               [[Q(2, 7), Q(5, 28)], [Q(1, 4), Q(2, 7)]]]
    plain = [[[(0, 0), (0, 0)]]*2]*2
    collapse = [[Q(1)], [Q(1)]]
    assert exact_binary(plateau, plain, collapse)[0] == Q(1, 12)
    assert binary_price.sweep(plateau, plain, collapse)["value"] == Q(1, 12)
    assert binary_price.probe_basis(plateau, plain, collapse)["value"] == Q(1, 12)
    counts = [0, 0, 0]
    probes = corners = 0
    for test in range(160):
        n, x, m = rng.randint(1, 2), rng.randint(1, 3), rng.randint(1, 4)
        kind = test % 10
        k = []
        for _ in range(n):
            p = simplex(2*x, kind == 9)
            k.append([p[2*a:2*a+2] for a in range(x)])
        writer = [simplex(m, True), simplex(m, True)]
        if kind == 0:
            writer[1] = list(writer[0])
        if kind == 1 and m > 1:
            writer = [simplex(m-1, True)+[0] for _ in (0, 1)]
        costs = {3: [(1, 0), (0, 1)], 4: [(1, 0), (1, 1)],
                 5: [(2, 1), (1, 1)]}.get(kind, [(0, 0), (0, 0)])
        c = [[[costs[r] if row[r] else (0, 0) for r in (0, 1)] for row in entry] for entry in k]
        optimum, vertices = exact_binary(k, c, writer)
        corners += vertices
        a = binary_price.sweep(k, c, writer)
        b = binary_price.probe_basis(k, c, writer, 0, Q(1, 2) if test % 2 else Q(1, 7919))
        assert optimum == a["value"] == b["value"]
        counts[0 if optimum is None else 1 if optimum == 0 else 2] += 1
        probes += b.get("test_count", 0)
    assert counts == [15, 22, 123] and probes == 2307
    return dict(models=160, infeasible=counts[0], zero=counts[1], positive=counts[2],
                distinct_vertex_images=corners, probes=probes, extra_plateau=Q(1, 12))


def run():
    return {"paths": check_paths(), "geometry": check_binary()}


if __name__ == "__main__":
    print(run())
