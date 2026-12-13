"""Independent rational certificate. No imports from the parent or Lean.
By default emit JSON. --mesh and --cells emit the two complete CSV tables.
"""
from bisect import bisect_right
from fractions import Fraction as F
from itertools import product
import csv
import io
import json
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

P = 2**27
X = F(53687091, P + 1)
Y = 1 - X
A, B = X.numerator, X.denominator
assert (A, B) == (17895697, 44739243)
mu, nu = F(1, 8192000000), F(1, 524288000000)
assert nu == mu / 64
floor = F(9, 320)
E0 = F(9, 64) * (F(1, 5) + nu**2 / 480)


def R(x):
    return 1000*x*(x-1)*(2*x-1)


T = (F(2, 5) - X) / (mu*R(X))
assert 0 < T < 1 and T == F(1639710608763329740800, 2149201593201463960069)


def warp(x):
    return x + mu*T*R(x)


assert (warp(X), warp(Y)) == (F(2, 5), F(3, 5))


def denominators(r):
    powers = [2**i for i in range(r)]
    pairs = list(product(powers, repeat=2))
    plus = {a+b for a, b in pairs}
    minus = {a-b for a, b in pairs if a>b}
    assert {2*a for a in powers} <= plus  # A zero event also has a sum denominator.
    return plus, minus


def mesh_certificate():
    plus, minus = denominators(27)
    ds = sorted(plus | minus)
    assert len(ds) == 679
    rows = [["d","sum","difference","q","r","floor_slack","ceil_slack","nearest_distance"]]
    gaps = {}
    for d in ds:
        q, r = divmod(A*d, B)
        low = 2**24*r - 372827*d
        high = 2**24*(B-r) - 372827*d
        g = min(abs(F(n, d)-X) for n in (q, q+1))
        assert low >= 0 and high >= 0
        assert g == F(min(r, B-r), B*d) and g > 2*nu
        rows.append([d, int(d in plus), int(d in minus), q, r, low, high, str(g)])
        gaps[d] = g
    best = min(gaps.values())
    closest = [d for d in ds if gaps[d] == best]
    assert closest == [50331648, 100663296]
    assert best == F(372827, 750599943487488) == abs(X - F(20132659, 50331648))
    # The next cohort really can collide: the new sum denominator hits X exactly.
    plus28, minus28 = denominators(28)
    assert {d for d in plus28 | minus28 if d % B == 0} == {P+1}
    assert P+1 in plus28 and P+1 not in minus28
    return rows, dict(positive_denominators=len(ds), sum_count=len(plus),
        difference_count=len(minus), overlap_count=len(plus & minus),
        shortest_distance=str(best), closest_denominators=closest,
        largest_radius=str(2*nu), ratio=str(best/(2*nu)),
        first_exact_denominator_at_28=P+1)


def cell_certificate():
    cycle = [X*2**i % 1 for i in range(54)]
    assert cycle[27] == Y and (2*cycle[-1]) % 1 == X
    assert len(set(cycle)) == 54 and 0 not in cycle
    assert cycle[27:] == [Y*2**i % 1 for i in range(27)]
    cuts = sorted(cycle)
    bounds = [F(0), *cuts, F(1)]
    slots = [F(j,5) for j in (-4,-2,2,4)]
    rows = [["label","left_closed","right_open","on_0","on_1","middle_if_z_minus","middle_if_z_plus"]]
    successors = []
    values = []
    for label, (lo, hi) in enumerate(zip(bounds, bounds[1:])):
        # Half-open cells; every finite history stays strictly below 1.
        row = []
        for bit in (0, 1):
            dst = bisect_right(cuts, (lo+bit)/2)
            assert bounds[dst] <= (lo+bit)/2 < (hi+bit)/2 <= bounds[dst+1]
            row.append(dst)
        successors.append(row)
        segment = bisect_right([X,Y], lo)
        assert hi <= (X, Y, 1)[segment]
        js = [segment + int(segment % 2 != p) for p in (0, 1)]
        assert set(js) == {segment, segment+1} and [j % 2 for j in js] == [0,1]
        rows.append([label, str(lo), str(hi), *row, *js])
        for edge in (lo, hi):
            w = warp(edge)
            point = 2*w - 1
            e = F(9, 64)*sum((point-slots[j])**2 for j in js)/2
            lam = F(1,2) + w/4
            centers = [F(1,2)+(1+slots[j])/8 for j in js]
            assert e == F(9,2)*sum((lam-c)**2 for c in centers)
            assert e <= floor
            values.append(e)
    reached = {0}
    while True:
        updated = reached | {dst for label in reached for dst in successors[label]}
        if updated == reached:
            break
        reached = updated
    assert reached == set(range(55)) and max(values) == floor
    assert values.count(floor) == 6 and floor < E0
    return rows, dict(nonzero_cuts=len(cuts), reachable_labels=len(reached),
        transitions=2*len(successors), closed_endpoint_checks=len(values),
        tight_endpoint_checks=values.count(floor), worst_cost=str(max(values)))


def outputs():
    mesh_rows, mesh = mesh_certificate()
    cell_rows, cells = cell_certificate()
    report = dict(x=str(X), y=str(Y), t=str(T), E0=str(E0), E0_minus_floor=str(E0-floor),
                  mesh=mesh, cells=cells)
    data = {"exact.json": json.dumps(report, indent=2, sort_keys=True)+"\n"}
    for name, rows in [("mesh.csv",mesh_rows), ("cells.csv",cell_rows)]:
        stream = io.StringIO()
        csv.writer(stream, lineterminator="\n").writerows(rows)
        data[name] = stream.getvalue()
    return {name: blob.encode("ascii") for name, blob in data.items()}


if __name__ == "__main__":
    options = {(): "exact.json", ("--mesh",): "mesh.csv", ("--cells",): "cells.csv"}
    key = tuple(sys.argv[1:])
    if key not in options:
        raise SystemExit("Usage: python3 -B exact.py [--mesh|--cells]")
    sys.stdout.buffer.write(outputs()[options[key]])
