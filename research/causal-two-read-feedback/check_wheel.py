"""Bound representatives by algebra, then exercise the integer deployment."""
from fractions import Fraction as Q
from itertools import product

from raw import Frame, SIGNS, circle, dot, norm2
from wheel import Wheel, Pre, Mid, Last, decode, demonstrate


def verify_update(w):
    """Check the image of every half-open real orthotope, including its two sides."""
    shape = tuple(1 << i for i in w.depths)+(w.n, w.down_n)
    names = set()
    transitions = 0
    for coord in product(*(range(n) for n in shape)):
        for e in SIGNS if w.split else (1,):
            pre = Pre(e, coord[:-2], coord[-2], coord[-1])
            names.add(pre)
            for bits in product((0, 1), repeat=w.r+4):
                nxt = w.advance(pre, "".join(map(str, bits)))
                assert nxt.method == (2*bits[-1]-1 if w.split else 1)
                for i, j in enumerate(nxt.delay+(nxt.up, nxt.down)):
                    src = (i+1) % (w.r+1) if i <= w.r else i
                    m = shape[src]
                    l = coord[src]+m*bits[i]
                    # Compare the interval [l/2m,(l+1)/2m) to the destination bin.
                    assert 2*m*j <= shape[i]*l and shape[i]*(l+1) <= 2*m*(j+1)
                transitions += 1
    assert len(names) == w.widths()[0]
    return transitions


def verify_commands(k):
    w = Wheel(0, k, True)
    n, q = w.n, w.q
    threshold = 1-Q(2, q*q)
    leaves = set()
    for i in range(n):
        name = Pre(1, (i,), 0, 0)
        a = decode(w.first(name), k)
        y = Q(2*i+1, 4*n)
        assert norm2(a) == 1 and a[0] > 0 and 0 <= a[1] <= y
        assert (threshold-y*a[1])**2 <= (1-y*y)*a[0]**2
    for e, z, i, j in product(SIGNS, SIGNS, range(n), range(n)):
        tag = Mid(e, z, i, j)
        b = decode(w.second(tag), k)
        assert norm2(b) == 1
        target = 4+Q(2*i+1, 2*n), z*e*(2+Q(2*j+1, 2*n))
        projection = dot(b, target)
        assert projection > 0 and projection**2 >= threshold**2*norm2(target)
        for y in SIGNS:
            l = w.save(tag, y)
            leaves.add(l)
            assert l[:2] == (z, y)
            assert 0 <= l.bin < n and w.reply(l, "U") == Q(z, 4)
            radius = 32*y*w.reply(l, "V")
            assert (radius-Q(1, n))**2 <= norm2(target) < (radius+Q(1, n))**2
    assert all(isinstance(l, Last) for l in leaves)
    return {"bits": k, "first_rows": n, "second_rows": 4*n*n,
            "reachable_final": len(leaves), "allocated_final": 4*n}


def run_analytic(k, e, tangent, u, w):
    machine = Wheel(0, k, True)
    v = circle(tangent)
    p = 2*v[1]
    assert 0 <= p < 1
    n = machine.n
    name = Pre(e, (int(n*p),), int(n*u), int(n*w))
    field = Frame(v, (0, 4+u, 0), (8, 0, e*(2+w)), (0, e, 0))
    a = decode(machine.first(name), k)
    b, reports = {}, {}
    for z in SIGNS:
        tag = machine.hand(name, z)
        b[z] = decode(machine.second(tag), k)
        for y in SIGNS:
            l = machine.save(tag, y)
            reports[z, y] = tuple(32*machine.reply(l, q) for q in ("U", "V"))
    assert b[1] != b[-1]
    risk, ref, fee, _, _ = field.run(a, b, reports, Q(1, 8))
    assert ref == 1-Q((4+u)**2+64+(2+w)**2, 2048)
    assert 0 <= fee <= Q(23, n*n)
    penalty = field.fixed(v, (1, 0), Q(1, 8))[2]
    assert penalty == (2+w)**2
    if k >= 2:
        assert risk < ref+penalty/2048
    return fee*n*n


def check_wheel():
    updates = [(r, k, split, verify_update(Wheel(r, k, split)))
               for r, k, split in ((0, 2, False), (1, 2, True), (3, 1, True))]
    commands = [verify_commands(k) for k in range(6)]
    cases = [(k, e, t, u, w) for k, e, t in product((0, 1, 2, 4, 10), SIGNS,
             (Q(0), Q(1, 5), Q(1, 4))) for u, w in ((Q(0), Q(0)), (Q(4, 5), Q(3, 7)))]
    fees = [run_analytic(*args) for args in cases]
    witness = demonstrate(2, 4, True, ["010110", "101001", "110010"], 1, -1, "V")
    assert witness["answer"] == "-79/512"
    return {"orthotope_edges_by_r_k_mode": updates, "all_directions": commands,
            "analytic_state_cases": len(cases),
            "peak_fee_times_4_to_k_on_these_cases": max(fees),
            "uniform_lean_bound": 23, "trace": witness}
