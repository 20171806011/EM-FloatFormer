"""Exact two-epoch frequency cache and calibrated-lineage frontier."""
import argparse
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json

OLD=list(product((200,220),repeat=2))
JOINT=list(product(OLD,OLD))
SHARED=[(u,v) for u,v in JOINT if v[0]-u[0]==v[1]-u[1]]

def partitions(n):
    cells=[]
    def rec(i):
        if i==n:
            yield {j:k for k,c in enumerate(cells) for j in c},len(cells)
            return
        for c in cells:
            c.append(i);yield from rec(i+1);c.pop()
        cells.append([i]);yield from rec(i+1);cells.pop()
    yield from rec(0)

def feasible(worlds, selector, encoding, soft):
    # Equal visible keys require equal physical deltas. If the symbol channel
    # is hard at the prescribed risk, distinguishability by that symbol is of
    # no use: a nonconstant delta has at least the binary minimax error.
    expected={}
    for u,v in worlds:
        for i in range(2):
            measured=v[selector(i)] if soft else None
            delta=v[i]-u[i]
            key=encoding[OLD.index(u)],i,measured
            if key in expected and expected[key]!=delta: return False
            expected[key]=delta
    return True

def best(worlds,selector,soft,part):
    return min((n for enc,n in part if feasible(worlds,selector,enc,soft)),default=None)

def cases():
    part=list(partitions(4))
    cases={
        "independent aligned, soft": best(JOINT,lambda i:i,True,part),
        "independent aligned, hard": best(JOINT,lambda i:i,False,part),
        "independent remote B, soft": best(JOINT,lambda i:1,True,part),
        "certified shared change remote B, soft": best(SHARED,lambda i:1,True,part),
        "certified shared change remote B, hard": best(SHARED,lambda i:1,False,part),
    }
    assert list(cases.values())==[4,None,None,2,None]
    assert not feasible(SHARED,lambda i:1,{k:u[0] for k,u in enumerate(OLD)},True)
    assert feasible(SHARED,lambda i:1,{k:u[1] for k,u in enumerate(OLD)},True)
    print(f'All {len(part)} old partitions checked: independent worlds {len(JOINT)}, shared-support worlds {len(SHARED)}.')
    for k,c in cases.items():print(k,"labels",c if c is not None else "impossible")

def clock():
    def rate(f,s,l):return F(f-l,s)
    one=[(rate(100,s,l),rate(v,s,l)) for s,l,v in ((1000,0,200),(1200,-20,220))]
    two=[rate(300,s,l) for s,l in ((1000,0),(1200,-20))]
    assert one[0]==one[1]==(F(1,10),F(1,5)) and two==[F(3,10),F(4,15)]
    for n in range(64):
        for a,b in zip(*one):assert (n*a)%1==(n*b)%1
    bw={}
    for fs,lo in ((1000,0),(1200,-20)):
        for v in (200,220):
            d=[rate(f,fs,lo) for f in (100,300,v)]
            mu=F(1,1000)
            assert d[0]+2*mu<d[2]<d[1]-2*mu
            edges=[(a-mu,a+mu) for a in d]
            vals=[100+200*(t-a)/(b-a) for a,b,t in product(*edges)]
            assert (min(vals),max(vals))==(v-2*fs*mu,v+2*fs*mu)
            assert (max(vals)<210 if v==200 else min(vals)>210)
            bw[fs,v]=[(str(min(vals))),str(max(vals))]
    print('One-ref alias: cycles (1/10,1/5) in both worlds; second reference 3/10 vs 4/15.')
    print('Exact bounded-clock intervals (Fs,true Hz):',bw)
    return bw

def tau(q,p):
    return sum((1 if 2*j>q else F(1,2) if 2*j==q else 0)*
               comb(q,j)*p**j*(1-p)**(q-j) for j in range(q+1))

def linked(p):
    archive=json.loads(p.read_text())
    assert len(archive["crossed_cases"])==24
    assert sum(c["status"]=="report" for c in archive["crossed_cases"])==2
    assert archive["single_reference_identical_receipt"]["reference_and_target_analytic_IQ_bytes_equal"]
    assert archive["single_reference_identical_receipt"]["with_second_reference_correct_answers_Hz"]==[0,20]
    for key in ("mismatched","stale"):
        assert archive["exact_frame_cannot_repair_wrong_source_or_epoch"][key]["two_compatible_requested_changes_Hz"]==[0,20]
    assert archive["new_value_interval_with_three_1_over_1000_cycle_errors_Hz"]==["1088/5","1112/5"]
    print("Joint cross-check: held_view's 24 crossed receipt cells, alias branch, stale/mismatch and exact high-tier interval agree.")

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--physical-json",type=Path)
    a=ap.parse_args()
    cases()
    clock()
    assert tau(6,F(1,4))>F(1,10)>=tau(7,F(1,4))
    assert F(1,8)+(1-2*F(1,8))*F(1,6)==F(1,4)
    print("Same 1/4 single-read marginal: q=7 iid error",tau(7,F(1,4)),"; persistent floor 1/8 > 1/10.")
    if a.physical_json:linked(a.physical_json)
