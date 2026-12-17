#!/usr/bin/env python3
"""Exact fixed-design collision audits for bounded synchronous offsets."""
from fractions import Fraction as F
from itertools import product, combinations
import json
import random


def support(n):
    return list(product((-1,1),repeat=n))


def collides(design,x,y):
    """Each shot is (B, [(block, signed amplitude, local radius),...]).
    block=None is a known baseline. B=None is an unbounded shot bias."""
    for B,rows in design:
        low,high=(-B,B) if B is not None else (None,None)
        for block,v,eta in rows:
            r=0 if block is None else F((x[block]-y[block])*v,2)
            lo,hi=r-eta,r+eta
            low=lo if low is None else max(low,lo)
            high=hi if high is None else min(high,hi)
        if low is not None and high is not None and low>high:
            return False
    return True


def identifiable(n,design):
    return not any(collides(design,x,y) for x,y in combinations(support(n),2))


def uniform_pred(t,eta,B=None):
    return (min(t)>eta+(eta if B is None else min(B,eta)) and
            ((B is not None and max(t)>eta+B) or max(t)-min(t)>2*eta))


def heterogeneous_pred(t,etas,B=None):
    if any(a<=e for a,e in zip(t,etas)):
        return False
    # Any collision has one common orientation. For a nonempty set of flips,
    # the smallest feasible shift is the largest flipped band's left bound.
    for u in [a-e for a,e in zip(t,etas)]:
        if (B is None or u<=B) and all(u<=e or abs(a-u)<=e for a,e in zip(t,etas)):
            return False
    return True


def main():
    uniform=0
    for n in (2,3):
        for t in product(range(7),repeat=n):
            for B in (0,1,2,3,None):
                for eta in (0,1,2):
                    shots=[(B,[(i,v,eta) for i,v in enumerate(t)])]
                    assert identifiable(n,shots)==uniform_pred(t,eta,B)
                    uniform+=1
    rng=random.Random(271828)
    hetero=0
    for _ in range(192):
        n=rng.choice([2,3,4])
        t=tuple(rng.randrange(10) for _ in range(n))
        eps=tuple(rng.randrange(5) for _ in range(n))
        B=rng.choice([0,1,3,5,None])
        shots=[(B,[(i,v,eps[i]) for i,v in enumerate(t)])]
        assert identifiable(n,shots)==heterogeneous_pred(t,eps,B)
        hetero+=1
    t=(5,6,20);eps=(1,3,10)
    design=[(None,[(i,v,eps[i]) for i,v in enumerate(t)])]
    local=[collides(design,x,y) for x,y in combinations(support(3),2)
           if sum(a!=b for a,b in zip(x,y))==1]
    assert not any(local)
    assert collides(design,(1,1,1),(-1,-1,1))

    eta=4
    amin=2*eta+1
    amax=amin+2*eta+1
    one=min(a+b for a,b in product(range(amax+2),repeat=2)
           if identifiable(2,[(None,[(0,a,eta),(1,b,eta)])]))
    assert one==6*eta+3
    two=min(a+b for a,b in product(range(amax+2),repeat=2)
           if identifiable(2,[(None,[(0,a,eta),(1,0,eta)]),
                              (None,[(0,0,eta),(1,b,eta)])]))
    assert two==4*eta+2
    dual=min(a+b for a,b in product(range(amax+2),repeat=2)
           if identifiable(2,[(None,[(0,a,eta),(0,-a,eta),(1,b,eta)])]))
    assert dual==3*eta+2
    perfect_ref=min(a+b for a,b in product(range(amax+2),repeat=2)
           if identifiable(2,[(None,[(0,a,eta),(1,b,eta),(None,0,0)])]))
    assert perfect_ref==2*eta+2
    return dict(uniform_panels_exact=uniform,heterogeneous_panels_exact=hetero,
                hetero_all_single_flips_separate_but_joint_alias=True,
                integer_tick_minimum_energy_at_eta_4={
                    'one_shot_two_outputs':one,'two_shots_two_outputs_each':two,
                    'one_shot_one_duplex_block_three_outputs':dual,
                    'one_shot_two_outputs_plus_noiseless_reference':perfect_ref})


if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
