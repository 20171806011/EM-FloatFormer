#!/usr/bin/env python3
"""Exact finite ledger and design checks; not real RF ground truth."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import ceil, floor, comb
import json

def choose(n, k):
    return comb(n,k) if 0 <= k <= n else 0

def hidden(table, lo=None, hi=None, a=0, b=0):
    z,x,y,m = table
    return [u for u in range(a,m-b+1)
            if (lo is None or lo*x*y<=z*u) and (hi is None or z*u<=hi*x*y)]

def snap(table,lo,hi,a,b):
    z,x,y,m=table
    if z == 0:
        return list(range(a,m-b+1)) if lo*x*y == 0 else []
    l=max(a,ceil(lo*x*y/z))
    r=min(m-b,floor(hi*x*y/z))
    return list(range(l,r+1))

cases=0
for z,x,y,m in product(range(4),range(4),range(4),range(7)):
    for a,b in product(range(m+1),repeat=2):
        for lo,hi in [(F(0),F(5)),(F(1,2),F(3,2)),(F(1),F(3)),(F(1),F(1)),(F(3,5),F(7,3))]:
            assert hidden((z,x,y,m),lo,hi,a,b)==snap((z,x,y,m),lo,hi,a,b)
            cases+=1

def metrics(t1,t0,u1,u0):
    tp=sum(t1[:3])+u1
    fn=sum(t0[:3])+u0
    fp=sum(t1)-tp
    tn=sum(t0)-fn
    return {"TP":tp,"FN":fn,"FP":fp,"TN":tn,"natural_positives":tp+fn,
            "precision":str(F(tp,tp+fp)), "recall":str(F(tp,tp+fn)),
            "false_alerts_per_hour_T1":fp, "conditional_FPR":str(F(fp,fp+tn))}

t1,t0=(2,3,3,12),(2,4,4,70)
u1,u0=hidden(t1,F(1),F(3)),hidden(t0,F(1),F(3))
assert (u1,u0)==(list(range(5,13)),list(range(8,25)))
lo,hi=metrics(t1,t0,5,24),metrics(t1,t0,12,8)
low,high=metrics(t1,t0,5,16),metrics(t1,t0,12,9)
assert low["natural_positives"]==high["natural_positives"]==39
assert low["recall"]=="1/3" and high["recall"]=="20/39"
for a,b in product(u1,u0):
    got=metrics(t1,t0,a,b)
    for g in ["precision","recall"]:
        assert F(lo[g])<=F(got[g])<=F(hi[g])
    for g in ["false_alerts_per_hour_T1","conditional_FPR"]:
        assert F(hi[g])<=F(got[g])<=F(lo[g])
same_total=[(a,b) for a,b in product(u1,u0) if a+b==21]
assert same_total==[(a,21-a) for a in range(5,13)]

def numerator(m,u,n,h):
    return choose(u,h)*choose(m-u,n-h) if 0<=h<=n else 0

# Independently recover the pooled count by summing the actual two-stratum split,
# which is erased in the experiment, and compare all quotas and all support values.
@lru_cache(None)
def by_split(m1,m0,u1,u0,n,h):
    return sum(numerator(m1,u1,r,z)*numerator(m0,u0,n-r,h-z)
               for r in range(m1+1) for z in range(m1+1)
               if 0<=n-r<=m0 and 0<=h-z<=n-r)
pooled=0
for n in range(83):
    den=0
    for h in range(n+1):
        expected=numerator(82,21,n,h)
        assert expected==by_split(12,70,5,16,n,h)==by_split(12,70,12,9,n,h)
        den+=expected
        pooled+=1
    assert den==choose(82,n)

def drop(urn, arm, y):
    out=list(urn)
    p,n=out[arm]
    out[arm]=(p-y,n-(1-y))
    return tuple(out)

@lru_cache(None)
def min_type1_full_power(low,high,n):
    """Full-power rule must pass each terminal transcript in High's support."""
    if high is None:
        return F(0)
    if n==0:
        return F(1)
    candidates=[]
    for arm, (p,q) in enumerate(low):
        if not p+q:
            continue
        err=F(0)
        for y,n_y in ((1,p),(0,q)):
            if n_y:
                hp,hq=high[arm]
                live=(hp if y else hq)>0
                err+=F(n_y,p+q)*min_type1_full_power(drop(low,arm,y),
                           drop(high,arm,y) if live else None,n-1)
        candidates.append(err)
    return min(candidates+[F(1)])
sol=[min_type1_full_power(((5,7),(16,54)),((12,0),(9,61)),n) for n in range(5)]
assert sol[2]==F(5,33) and sol[3]==F(1,22)
for u in range(6):
    assert F(choose(u,3),choose(12,3))<=F(1,22)
out={
 "input":"constructed finite ledger, not observed natural RF",
 "interval_cases":cases,
 "boxes":{"alarm_hidden":[5,12],"quiet_hidden":[8,24],"total21_feasible":[list(x) for x in same_total]},
 "natural_metrics":{"worst_box_corner":lo,"best_box_corner":hi,"low_same_total":low,"high_same_total":high},
 "pooled_unlinked_hypergeom_counts_checked":pooled,
 "linked_independent_adaptive_full_power_minimum_false_pass_0_to_4_reads":[str(x) for x in sol],
 "two_world_linked_alpha5pct_minimal_reads":3,
 "example_unchanged_digital_control":{"hits":96,"n":96,"not_used_for_natural_metrics":True},
}
print(json.dumps(out,indent=2,sort_keys=True))
