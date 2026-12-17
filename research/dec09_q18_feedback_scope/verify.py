#!/usr/bin/env python3
"""Executable synthetic fixture for signed feedback scope (exact arithmetic only)."""

from fractions import Fraction as F
from itertools import combinations, product
import json

OLD = ("A", "old", 1)
DIAG = ("A", "new", -1)
B_NEW_PLUS = ("B", "new", 1)
CASES = tuple(product(("A", "B"), ("old", "new"), (-1, 0, 1)))


def residual(theta, probe):
    e, d, t = theta
    device, epoch, k = probe
    return (e if (device, epoch)==("A","old") else 0) + (d if device=="A" else 0) + k*t


def inhibit(theta, on, before):
    return tuple(phi-residual(theta,(on[0],on[1],k)) for k,phi in zip((-1,0,1),before,strict=True))


def curvature(triple):
    lo, mid, hi = triple
    return lo-2*mid+hi


def invert(u,v,w,k,j):
    t=w/j
    d=v-k*t
    e=u-v+(k-1)*t
    return e,d,t


def compatible_band_integer(y, eta0, eta1):
    positive = {x+n for x in range(y-eta0,y+eta0+1) for n in range(-eta1,eta1+1)}
    negative = {-x+n for x in range(y-eta0,y+eta0+1) for n in range(-eta1,eta1+1)}
    zero = set(range(-eta1,eta1+1))
    return positive,negative,zero


def main():
    D=F(1,8)
    worlds={"episode":(D,0,0), "receiver_A":(0,D,0), "shared":(0,0,D)}
    assert {residual(w, OLD) for w in worlds.values()}=={D}
    scores = {p:{name: str(residual(theta,p)) for name,theta in worlds.items()}
              for p in CASES}
    unique=sorted(p for p,values in scores.items() if len(set(values.values()))==3)
    assert unique==[DIAG]
    assert [residual(worlds[name],DIAG) for name in worlds] == [0,D,-D]
    assert [residual(worlds[name],B_NEW_PLUS) for name in worlds] == [0,0,D]
    for n in range(-48,49):
        a=F(n,96)
        m=all(abs(residual(theta,DIAG)-a)<=abs(residual(theta,DIAG))
              for theta in worlds.values())
        assert m==(a==0)

    checkpoints=[]
    theta_lattice=0
    for e,d,t,k,j in product(range(-4,5),range(-4,5),range(-4,5),(-1,0,1),(-1,1)):
        theta=tuple(F(x,32) for x in (e,d,t))
        y=residual(theta,OLD)
        v=residual(theta,("A","new",k))
        w=residual(theta,("B","new",j))
        assert invert(y,v,w,k,j)==theta
        theta_lattice+=1
    for k in (-1,0,1):
        amp=[0,0,0]
        # Common error, all affine extrema occur at cube vertices.
        for errors in product((F(-1),F(1)),repeat=3):
            coordinates=invert(*errors,k,1)
            amp=[max(abs(z),a) for a,z in zip(amp,coordinates,strict=True)]
        assert amp==[2+abs(k-1),1+abs(k),1]
        checkpoints.append([k,*map(int,amp)])

    # Same two positive original/zero diagnostic answers, opposite B prediction.
    s=F(1,32)
    two_worlds = ((D-2*s,s,s),(D+2*s,-s,-s))
    assert {residual(w,OLD) for w in two_worlds}=={D}
    assert {residual(w,DIAG) for w in two_worlds}=={0}
    assert [residual(w,B_NEW_PLUS) for w in two_worlds]==[s,-s]

    bounds_checked=0
    for y,n0,n1 in product(range(10),range(10),range(7)):
        if n0>y:
            continue
        targets=compatible_band_integer(y,n0,n1)
        disjoint=all(not a.intersection(b) for a,b in combinations(targets,2))
        assert disjoint==(y>n0+2*n1)
        bounds_checked+=1

    phase_true=(F(1,16),-F(1,16),F(1,8))
    c=curvature(phase_true)
    controls=0
    for name,reality in worlds.items():
        for source,epoch in product(("A","B"),("old","new")):
            raw=inhibit(tuple(-x for x in reality),(source,epoch),phase_true)
            assert curvature(raw)==c
            assert inhibit(reality,(source,epoch),raw)==phase_true
            for patch in worlds.values():
                assert curvature(inhibit(patch,(source,epoch),raw))==c
                controls+=1
    # A host which only patches the training high tone leaks into curvature.
    wrong_single_tone=(phase_true[0],phase_true[1],phase_true[2]-D)
    assert curvature(wrong_single_tone)==c-D
    raw_shared_Anew=inhibit((0,0,-D),("A","new"),phase_true)
    wrong_legal=inhibit((0,D,0),("A","new"),raw_shared_Anew)
    assert wrong_legal!=phase_true and curvature(wrong_legal)==c

    print(json.dumps({
        "scope":"synthetic phase feedback; neither an RF acquisition nor a model-weight experiment",
        "initial_feedback":"1/8 radian",
        "declared_probe_count":len(CASES),
        "unique_three_way_single_cause_probe":list(unique[0]),
        "unique_probe_truth_bands_centers":{
            n:str(residual(t,DIAG)) for n,t in worlds.items()
        },
        "all_single_cause_centers":{
            f"{d}/{e}/{k}":scores[(d,e,k)] for d,e,k in CASES
        },
        "opposite_B_shared_targets_after_same_A_feedback":[str(residual(w,B_NEW_PLUS)) for w in two_worlds],
        "uniform_safe_updates_finite_grid_checked":97,
        "sparse_noisy_bands_checked":bounds_checked,
        "mixed_exact_inverse_checks":theta_lattice,
        "common_noise_amplifications_row_tone_k_then_episode_device_transfer":checkpoints,
        "curvature_control_nonzero":str(c),
        "curvature_control_family_checks":controls,
        "wrong_single_tone_patch_breaks_curvature":True,
        "wrong_scope_affine_patch_can_pass_curvature_but_fail_absolute_tasks":True,
    },indent=2,sort_keys=True))


if __name__=="__main__":
    main()
