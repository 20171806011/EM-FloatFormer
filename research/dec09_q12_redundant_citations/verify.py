#!/usr/bin/env python3
"""Exact two-window redundant evidence fixture; no model, waveform or dependency fetch."""
from fractions import Fraction as F
from itertools import combinations,product
import json

CASES=("base","drop_first","drop_second","drop_both")
BITS=((1,1),(0,1),(1,0),(0,0))
P=tuple((F(r),F(0)) for r in (1,1,-1,-1))
Q=tuple((F(r),F(0)) for r in (1,-1,1,-1))
I=(F(0),F(1))


def mul(z,w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def apply(g,word):
    return tuple(mul(g,x) for x in word)


def norm2(word):
    return sum(a*a+b*b for a,b in word)


def dist2(a,b):
    return norm2(tuple((r-x,s-y) for (r,s),(x,y) in zip(a,b,strict=True)))


def score2(seq):
    z=(sum(c[0]*e[0] for c,e in zip(P,seq,strict=True)),sum(c[0]*e[1] for c,e in zip(P,seq,strict=True)))
    return norm2((z,))/16


def has_mark(windows):
    return int(any(score2(w)>F(1,4) for w in windows))


def redundant(f):
    return f[0]==f[1]==f[2] and f[0]!=f[3]


def first_witness(bits,order):
    return next((j for j in order if bits[j]),None)


def fixture():
    z=apply(I,P)
    wave=[tuple(P if b else Q for b in bits) for bits in BITS]+[(z,z)]
    labels=list(map(has_mark,wave))
    assert labels==[1,1,1,0,1]
    base=[P,P]
    for case,w in enumerate(wave):
        wanted=tuple(x!=y for x,y in zip(base,w,strict=True))
        assert tuple(dist2(x,y) for x,y in zip(base,w,strict=True))==tuple(8 if changed else 0 for changed in wanted)
        assert all(norm2(x)==4 for x in w)
        assert all(sum(a for a,_ in x)==sum(b for _,b in x)==0 for x in w)
    # Fits all four targeted tests but merely senses whether all samples changed.
    def change_count_shortcut(w):
        return int(any(x==y for x,y in zip(base,w,strict=True)))
    assert list(map(change_count_shortcut,wave))==[1,1,1,0,0]
    return [
        {"case":case,"I_Q":tuple(tuple((int(a),int(b)) for a,b in x) for x in w),
         "exact_projected_energy_normalized":[str(score2(x)) for x in w],
         "expected_presence":y,"same_metadata":{"encoding":"synthetic_4iq_per_window",
             "shared_clock":True,"gain":"unit_magnitude","window_order":["first","second"]}}
        for case,w,y in zip((*CASES,"joint_phase_only_sham"),wave,labels,strict=True)]


def shared_gain_checks():
    # One shared receiver phase per whole family, including correlated old windows.
    phases=[(F(1)-t*t,F(2)*t,F(1)+t*t) for n in range(-16,17) for t in (F(n,7),)]
    g=[(a/n,b/n) for a,b,n in phases]+[(-F(1),F(0))]
    for z in g:
        assert norm2((z,))==1
        p,q,r=apply(z,P),apply(z,Q),apply(mul(z,I),P)
        assert norm2(p)==norm2(q)==norm2(r)==4
        assert dist2(p,q)==dist2(p,r)==8
        assert score2(p)==score2(r)==1 and score2(q)==0
        for a,b in BITS:
            assert has_mark((p if a else q,p if b else q))==int(bool(a or b))
    return len(g)


def minimality():
    oracle=(1,1,1,0)
    constant=(1,1,1,1)
    funcs=list(product((0,1),repeat=4))
    assert redundant(oracle) and not redundant(constant)
    assert oracle[:3]==constant[:3] and oracle[3]!=constant[3]
    probes=range(4)
    n=0
    for sz in range(4):
        for mask in combinations(probes,sz):
            admissible=[f for f in funcs if all(oracle[i]==f[i] for i in mask)]
            missing=next(i for i in probes if i not in mask)
            opposite=tuple(v if i!=missing else 1-v for i,v in enumerate(oracle))
            assert len(admissible)==2**(4-sz)
            assert oracle in admissible and opposite in admissible and not redundant(opposite)
            n+=1
    assert len({f for f in funcs if all(f[i]==oracle[i] for i in probes)})==1
    for b in BITS:
        a,c=first_witness(b,(0,1)),first_witness(b,(1,0))
        assert (a is not None)==(c is not None)
    assert first_witness(BITS[0],(0,1))==0 and first_witness(BITS[0],(1,0))==1
    return n,len(funcs)


if __name__=="__main__":
    n,f=minimality()
    print(json.dumps({"scope":"synthetic exact I/Q and Boolean attribution test, no model output",
                      "controlled_waveform_cases":fixture(),
                      "proper_observation_subsets_defeated":n,
                      "Boolean_readers_enumerated":f,
                      "shared_coherent_phase_settings":shared_gain_checks(),
                      "necessity_first_given_second_present":0,
                      "necessity_first_given_second_absent":1,
                      "different_operational_witness_paths_can_return_identical_answers":True},
                     indent=2,sort_keys=True))
