"""Read certificates independently of the solver's linear systems."""
from fractions import Fraction as Q
from itertools import product
import hashlib
import json

from raw import SIGNS, direct
from window_solver import Certificate, fit, solve
from window_runtime import Runtime
from window_writer import OnlinePalette, Rad
from windows import exact_small, sorted_check, values_and_derivatives


def check_fit(w, x):
    """Use the opposite incident window and differentiate with moving gates."""
    assert len(w) == len(x)-2 and sum(w) == 1 and min(w) >= 0
    fees, deriv = zip(*values_and_derivatives(x))
    for col in zip(*deriv):
        assert sum(vi*gi for vi, gi in zip(w, col)) == 0
    lower = sum(c*vi for c, vi in zip(fees, w))
    assert 0 < lower <= max(fees)
    return lower, max(fees)


def certify(cert, depth):
    low, upper = check_fit(cert.weights, cert.vector)
    assert (low, upper) == (cert.lower, cert.maximum)
    assert upper-low <= Q(1, 2**(depth+2))
    palette = tuple(sorted(min(1, max(-1, v)) for v in cert.vector))
    latest = max(c for c, _ in values_and_derivatives(palette))
    assert low <= latest <= upper
    # Pinch using d = 1 in normalized units.
    L = len(palette)
    assert max(low, Q(16, 3*L**2)+Q(2, 3*(L-3)**2)) <= latest
    assert low <= Q(6, (L-3)**2)
    assert palette == cert.palette
    return latest


def row_fee(table, level, index, e, x):
    """Score the actual feedback branches, including both latent sign noises."""
    a = (Q(1), Q(0))
    b, reports, labels = {}, {}, set()
    start = (index//16)
    for z in SIGNS:
        mid = e, index, z
        b[z] = table.probe(mid)
        assert b[z][0]**2+b[z][1]**2 == 1 and b[z][1]*e*z > 0
        for y in SIGNS:
            final = table.save(mid, y)
            assert start <= final < start+4
            labels.add(final)
            ans = tuple(32*table.answer(final, q) for q in (0, 1))
            assert ans[0] == 8*z and ans[1]*y > 0
            assert all((c*table.scale).denominator == 1 and abs(c) <= 25 for c in ans)
            reports[z, y] = ans
    assert len(labels) == 4
    fee = direct(x, e, a, b, reports)[2]
    assert fee >= 0
    # d^2 = 13 - 4*sqrt(10). Test the analytic upper bound without floats.
    assert (level-Rad(fee, 0)).sign() >= 0
    return fee


def check_table(cert, depth, split):
    table = OnlinePalette(cert.palette, depth, split)
    count, mid, last = table.widths()
    copies = 2 if split else 1
    assert last == len(cert.vector)
    assert count <= copies*(16*(last-3)*(depth+6)+1)
    assert mid == copies*32*(last-3)
    assert table.scale == 2**(depth+14)
    reader = Runtime(json.loads(json.dumps(table.program())))
    assert reader.name == table.start()
    labels = table.labels
    assert labels[0] == 0 and labels[-1] < 1 and table.start() == (1, 0)
    bounds = labels+(Q(1),)
    # Each half-open cell must stay in a single successor cell for every input.
    transitions = 0
    for i, (l, u) in enumerate(zip(bounds, bounds[1:])):
        assert l < u
        j = table.bucket[i]
        assert table.cuts[j] <= l < u <= table.cuts[j+1]
        for bit, tag in product((0, 1), SIGNS):
            for old in SIGNS if split else (1,):
                pre = (old, i)
                e, t = table.advance(pre, bit, tag)
                assert table.first(pre) == (1, 0)
                reader.name = pre
                reader.push(bit, tag)
                assert reader.name == (e, t)
                for z in SIGNS:
                    reader.name = pre
                    assert reader.first() == table.first(pre)
                    reader.receive_first(z)
                    assert reader.name == table.hand(pre, z) == (old, j, z)
                assert e == (tag if split else 1)
                assert bounds[t] <= (l+bit)/2 < (u+bit)/2 <= bounds[t+1]
                transitions += 1
    limit = Rad(13*cert.lower+Q(1, 2**depth), -4*cert.lower)
    fees = []
    for j, (l, u) in enumerate(zip(table.cuts, table.cuts[1:])):
        assert 0 <= l <= u <= 1
        for x, e in product((l, u), SIGNS if split else (1,)):
            fees.append(row_fee(table, limit, j, e, x))
    for j, e, z, y in product(range(len(table.codes)), SIGNS if split else (1,), SIGNS, SIGNS):
        mid = e, j, z
        reader.name = mid
        assert reader.second() == table.probe(mid)
        reader.receive_second(y)
        assert reader.name == table.save(mid, y)
        assert reader.answer("U") == table.answer(reader.name, 0)
        assert reader.answer("V") == table.answer(reader.name, 1)
    peak = max(fees)
    assert (Rad(peak, 0)-Rad(13*cert.lower, -4*cert.lower)).sign() >= 0
    return dict(split=split, widths=table.widths(), transitions=transitions,
                raw_endpoints=len(fees), peak=peak, table_hash=table_digest(table))


def table_digest(t):
    data = [t.split, t.scale, t.transition, t.bucket, t.codes,
            [(a, str(b)) for a, b in t.responses]]
    return hashlib.sha256(json.dumps(data, separators=(',', ':')).encode()).hexdigest()


def check_guaranteed_step(L, depth):
    """Run the unaccelerated rational update and verify the certified increase."""
    den = 2*(L-3)
    p = fit(tuple(Q(1 if j in (0, L-3) else 2, den) for j in range(L-2)))
    tol = Q(1, 2**(depth+2))
    step = tol/(4096*L**5)
    for _ in range(3):
        d, hi = check_fit(p.weights, p.V)
        assert hi > d+tol
        j = p.fees.index(hi)
        p = fit(tuple(w*(1-step)+int(i == j)*step for i, w in enumerate(p.weights)))
        new, _ = check_fit(p.weights, p.V)
        assert new >= d+step*tol/2
    return 3


def proof_record(L, depth, mode):
    cert = solve(L, depth)
    value = certify(cert, depth)
    rec = dict(L=L, depth=depth, steps=cert.steps, safe=cert.safe_steps,
               lower=cert.lower, upper=value, raw_upper=cert.maximum,
               weights=cert.weights, vector=cert.vector)
    if mode is not None:
        rec["online"] = check_table(cert, depth, mode)
    return rec


def check_windows():
    cases = [(4, 6, False), (5, 6, True), (6, 9, False), (7, 18, True),
             (8, 42, False), (9, 8, True), (11, 7, True), (13, 6, True),
             (16, 9, None), (24, 15, None)]
    return dict(cubic=exact_small(), exchanges=sorted_check(),
                safe_steps=sum(check_guaranteed_step(L, 7) for L in (5, 7, 10, 13)),
                certificates=[proof_record(*case) for case in cases])


def check_saved():
    """Check all recorded brackets and deployments without calling solve or fit."""
    from pathlib import Path
    data = json.loads((Path(__file__).parent/"records"/"exact.json").read_text())
    points = data["late_windows"]["certificates"]
    for record in points:
        cert = Certificate(tuple(map(Q, record["weights"])), tuple(map(Q, record["vector"])),
                           Q(record["lower"]), Q(record["raw_upper"]), 0, 0)
        n = record["depth"]
        assert record["L"] == len(cert.vector)
        assert certify(cert, n) == Q(record["upper"])
        if "online" in record:
            item = record["online"]
            check = check_table(cert, n, item["split"])
            assert check["table_hash"] == item["table_hash"]
            assert list(check["widths"]) == item["widths"] and check["peak"] == Q(item["peak"])
            assert check["transitions"] == item["transitions"]
            assert check["raw_endpoints"] == item["raw_endpoints"]
    print("PASS saved certificates", len(points))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_saved()
