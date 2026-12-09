#!/usr/bin/env python3
"""Synthetic exact Q17 mixture checks. No inputs/packages, network or capture."""

from fractions import Fraction as F
from itertools import combinations, product
import json


def c(r, j=0):
    return F(r), F(j)


def add(z, w):
    return z[0]+w[0], z[1]+w[1]


def sub(z, w):
    return z[0]-w[0], z[1]-w[1]


def mult(z, w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def scale(t, z):
    return t*z[0], t*z[1]


def amp_sq(z):
    return z[0]**2+z[1]**2


def view(b, ab):
    return add(ab[0], mult(b,ab[1]))


def unit_at(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def possible_optimal_annuli(lo_gain, hi_gain, eta):
    """Exact predicate 2*lo_gain - sqrt(2)*hi_gain > 2*eta."""
    left = 2*lo_gain-2*eta
    return left > 0 and left**2 > 2*hi_gain**2


def main():
    one, imag, zero = c(1), c(0,1), c(0)
    x0 = (one,one)
    states = {
        "persistent":(one,imag),
        "swapped":(imag,one),
        "B_absent":(c(1,1),zero),
    }
    half, quarter = c(-1), imag
    gain = {"persistent":one,"swapped":c(-1),"B_absent":c(0,-1)}
    assert all(amp_sq(gain[k])==1 for k in states)
    assert view(half,x0)==zero
    assert {view(one,ab) for ab in states.values()} == {c(1,1)}
    difference = {k:view(half,x) for k,x in states.items()}
    assert difference == {"persistent":c(1,-1),"swapped":c(-1,1),"B_absent":c(1,1)}
    assert len(set(difference.values()))==3
    assert {amp_sq(x) for x in difference.values()}=={F(2)}
    assert {mult(gain[k],x) for k,x in difference.items()}=={c(1,-1)}

    # A three-valued, physically A-bound tag is enough. A binary flag is not.
    assert len({x[0] for x in states.values()})==3
    assert sum(states[k][1] == zero for k in states)==1
    binary_maps = list(product((0,1),repeat=3))
    assert all(len(set(f)) < 3 for f in binary_maps)

    # Smooth coefficient crossfades of the exact same underlying analytic shape.
    n_history = 0
    for n, key, u in product(range(65),states,(c(1),c(0,1),c(-2,3),c(0))):
        t = F(n,64)
        s = 3*t*t-2*t*t*t
        x = tuple(add(scale(1-s,o),scale(s,x)) for o,x in zip(x0,states[key]))
        assert mult(view(one,x),u) == mult(c(2-s,s),u)
        assert mult(mult(gain[key], view(half,x)),u) == mult(c(s,-s),u)
        # One additional non-null same-gauge reference, normalized r=1, reports g.
        ref = mult(gain[key],one)
        ref_inverse = (ref[0],-ref[1])
        assert mult(ref_inverse,mult(gain[key],view(half,x)))==view(half,x)
        n_history += 1

    b_grid = [unit_at(F(n,23)) for n in range(-200,201)] + [half]
    for b in b_grid:
        assert amp_sq(b)==1
        p, s, d = (view(b,x) for x in states.values())
        exact_distances = sorted(amp_sq(sub(a,z)) for a,z in combinations((p,s,d),2))
        delta_sq = amp_sq(sub(one,b))
        assert exact_distances == [delta_sq,delta_sq,2*delta_sq]
        assert delta_sq<=4
        expected_phase_blind = (2-2*b[1], 2+2*b[1], 2)
        assert (amp_sq(p),amp_sq(s),amp_sq(d)) == expected_phase_blind
        lo, mid, hi = sorted(expected_phase_blind)
        assert 0 <= lo <= mid == 2 <= hi <= 4  # upper radius gap maximized at hi=4
    assert amp_sq(sub(one,half))==4

    quad = {k:view(quarter,x) for k,x in states.items()}
    assert quad == {"persistent":c(0),"swapped":c(0,2),"B_absent":c(1,1)}
    assert quad["swapped"]==mult(c(1,1),quad["B_absent"])
    assert possible_optimal_annuli(F(1),F(1),F(1,4))
    assert not possible_optimal_annuli(F(1),F(1),F(1,3))
    assert possible_optimal_annuli(F(1),F(7,5),F(0))
    assert not possible_optimal_annuli(F(1),F(3,2),F(0))

    print(json.dumps({
        "scope":"exact synthetic fixture, not an RF acquisition or model evaluation",
        "states":list(states),
        "full_history_two_view_alias_cases":n_history,
        "half_turn_common_power":"2",
        "half_turn_unknown_unit_phase_all_states_alias":True,
        "half_turn_calibrated_max_adversarial_noise_strict":"1",
        "quarter_turn_distinct_powers":{k:str(amp_sq(v)) for k,v in quad.items()},
        "quarter_turn_unknown_unit_phase_max_adversarial_noise_strict":"1-1/sqrt(2)",
        "quarter_turn_unknown_gain_can_alias_swapped_and_B_absent":True,
        "unit_steering_phase_cases":len(b_grid),
        "binary_tag_maps_exhausted":len(binary_maps),
        "report_examples": {
            "unit_gain_eta_1/4":"separable",
            "unit_gain_eta_1/3":"not guaranteed",
            "gain_ratio_7/5_no_noise":"separable",
            "gain_ratio_3/2_no_noise":"not guaranteed",
        },
    },indent=2,sort_keys=True))


if __name__=="__main__":
    main()
