#!/usr/bin/env python3
"""Exact synthetic checks. No waveform, package, or network access required."""

from fractions import Fraction as F
from itertools import product
import json

# Edge (receiver, environment, lower, upper); z_de = p(d) - p(e).
def interval(nodes, constraints, rx, env):
    d = {(u, u): F(0) for u in nodes}

    def tighten(u, v, w):
        if (u, v) not in d or w < d[u, v]:
            d[u, v] = F(w)

    for u, v, lo, hi in constraints:
        tighten(v, u, hi)
        tighten(u, v, -lo)
    for k, u, v in product(nodes, repeat=3):
        if (u, k) in d and (k, v) in d:
            tighten(u, v, d[u, k] + d[k, v])
    if any(d[u, u] < 0 for u in nodes):
        return "inconsistent"
    if (env, rx) not in d:
        return "unidentified"
    return -d[rx, env], d[env, rx]


def report_reject(bounds, y, eta):
    lo, hi = bounds
    return y + eta < lo or hi < y - eta


def guaranteed_reject(bounds, true_value, eta):
    lo, hi = bounds
    return true_value + 2 * eta < lo or hi < true_value - 2 * eta


def edge(x, y, obs, eta):
    obs, eta = F(obs), F(eta)
    return x, y, obs - eta, obs + eta


def c(x, y=0):
    return F(x), F(y)


def mul(z, w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def sq(z):
    return mul(z, z)


def amp2(z):
    return z[0]**2+z[1]**2


def div(z, w):
    w2 = amp2(w)
    assert w2 > 0
    return mul(z, (w[0]/w2, -w[1]/w2))


def powc(z, k):
    out = c(1)
    for _ in range(k):
        out = mul(out, z)
    return out


def multitrace(h, h2):
    return tuple(mul(z, w) for z, w in zip(h, h2, strict=True))


def gauge(h, g, step):
    assert amp2(g) > 0 and amp2(step) == 1
    return tuple(mul(mul(g, powc(step, k)), z) for k, z in enumerate(h))


def signature(h):
    assert all(amp2(z) > 0 for z in h) and len(h) >= 2
    out = [c(amp2(h[1])/amp2(h[0]))]
    out.extend(div(mul(h[k-1], h[k+1]), sq(h[k])) for k in range(1, len(h)-1))
    return tuple(out)


def bound_string(pair):
    if isinstance(pair, str):
        return pair
    return [str(a) for a in pair]


def exhaustive_integer():
    nodes = ("A", "B", "X", "Y")
    pairs = (("A", "X"), ("A", "Y"), ("B", "X"))
    proposals = [(lo, hi) for lo in range(-1,2) for hi in range(lo,2)]
    fields = []
    for a, b, y in product(range(-3,4), repeat=3):
        s = (a, a-y, b)
        fields.append((s, b-y))
    checked = 0
    for limits in product(proposals, repeat=3):
        train = [(*pair, *bounds) for pair, bounds in zip(pairs, limits)]
        feasible = [t for s, t in fields if all(lo<=x<=hi for x, (lo,hi) in zip(s, limits))]
        assert feasible
        lo, hi = interval(nodes, train, "B", "Y")
        assert (min(feasible), max(feasible)) == (lo,hi)
        assert set(feasible) == set(range(int(lo), int(hi)+1))
        checked += 1
    # Every integer anchor report in the stated bounds includes all possible overlaps.
    ntests = 0
    for lo, hi, t, eta in product(range(-3,4),range(-3,4),range(-5,6),range(4)):
        if lo > hi:
            continue
        actual = [report_reject((lo,hi), y,eta) for y in range(t-eta,t+eta+1)]
        assert guaranteed_reject((lo,hi), t,eta) == all(actual)
        ntests += 1
    return checked, ntests


def main():
    nodes = ("A","B","X","Y")
    U, I = c(1), c(0,1)
    HA, HB, HX, HY = (U,U,U), (U,c(2),U), (U,U,U), (U,U,I)
    ax, ay = multitrace(HA,HX), multitrace(HA,HY)
    bx, by = multitrace(HB,HX), multitrace(HB,HY)
    sh, sg = multitrace(signature(ay),signature(bx)), signature(ax)
    pred = tuple(div(x,y) for x,y in zip(sh, sg, strict=True))
    assert pred == signature(by) == (c(4),c(0,F(1,4)))

    # Only the hidden BY changes by an actual flat 2x attenuation.
    hidden = gauge(by, c(F(1,2)), U)
    assert signature(hidden) == signature(by)
    for g, step in product((U,I,c(2,1),c(-1,-3)), (U,I,c(-1),c(0,-1),c(F(3,5),F(4,5)))):
        assert gauge(hidden, mul(c(2),g), step) == gauge(by,g,step)
        assert signature(gauge(hidden,g,step)) == signature(by)

    mag_edges = [edge(*e,0,F(1,16)) for e in (("A","X"),("A","Y"),("B","X"))]
    closure = interval(nodes,mag_edges,"B","Y")
    assert closure == (-F(3,16),F(3,16))
    e = F(1,16)
    assert not report_reject(closure,F(0),e)
    assert guaranteed_reject(closure,F(-1),e)
    assert report_reject(closure,F(-1),e)
    assert not guaranteed_reject(closure,F(-5,16),e)  # equality is overlap
    assert not report_reject(closure,F(-1,4),e)       # [−5/16,−3/16] touches
    assert interval(nodes,mag_edges[1:],"B","Y") == "unidentified"
    # Drop the middle A,X absolute anchor; a different separable model now fits all evidence.
    alt_hb, alt_hx = gauge(HB,c(F(1,2)),U), gauge(HX,c(2),U)
    assert multitrace(alt_hb,alt_hx) == bx
    assert gauge(multitrace(HA,alt_hx),c(F(1,2)),U) == ax
    assert multitrace(HA,HY) == ay
    assert multitrace(alt_hb,HY) == hidden
    # One coherent tone doesn't resolve a slope about that tone.
    slope_interaction = gauge(by, U, c(-1))
    assert slope_interaction[0] == by[0]
    assert slope_interaction[1] != by[1] and signature(slope_interaction)==signature(by)
    assert amp2(slope_interaction[1]) == amp2(by[1])

    # An independent low-uncertainty route narrows the feasible set; its center need not be 0.
    nn = ("A","B","C","D","X","Y","Z","W")
    left = [edge("A","X",0,F(1,8)),edge("B","X",0,F(1,8)),edge("B","Y",0,F(1,8))]
    mid = [edge("A","Z",0,F(1,20)),edge("C","Z",0,F(1,20)),edge("C","Y",F(3,20),F(1,20))]
    right = [edge("A","W",0,F(1,8)),edge("D","W",0,F(1,8)),edge("D","Y",F(1,2),F(1,8))]
    leftband = interval(nn,left,"A","Y")
    midband = interval(nn,mid,"A","Y")
    rightband = interval(nn,right,"A","Y")
    tight = interval(nn,left+mid+right,"A","Y")
    assert leftband == (-F(3,8),F(3,8))
    assert midband == (F(0),F(3,10))
    assert rightband == (F(1,8),F(7,8))
    assert tight == (F(1,8),F(3,10))
    assert interval(nn,left+mid+right+[edge("A","Y",0,0)],"A","Y") == "inconsistent"

    check1, check2 = exhaustive_integer()
    print(json.dumps({
        "scope":"synthetic exact arithmetic, not recorded generalization",
        "shape_train_path":"B-X-A-Y",
        "shape_squared_first_ratio":"4",
        "shape_second_ratio":"i/4",
        "flat_held_interaction_gauge_aliases_checked":20,
        "single_complex_anchor_allows_delay_alias_at_next_bin":True,
        "frozen_abs_fit_log2_interval":bound_string(closure),
        "held_anchor_error_log2":"1/16",
        "uncalibrated_held_physical_ambiguity_amplitude":"1 vs 1/2",
        "half_gain_held_truth_guaranteed_rejected":True,
        "unchanged_unit_gain_control_rejected":False,
        "held_report_at_exact_boundary_accepted":True,
        "drop_middle_chain_absolute_edge_result":"unidentified",
        "multiple_route_bounds_log2":[bound_string(x) for x in (leftband,midband,rightband,tight)],
        "integer_rectangle_box_instances_bruteforced":check1,
        "all_report_rejection_instances_bruteforced":check2,
    },indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
