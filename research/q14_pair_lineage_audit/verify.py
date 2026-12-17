#!/usr/bin/env python3
import json
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from decimal import Decimal, localcontext

sign = (1, -1)
states = list(product(sign,repeat=2))
a, b = F(3,5), F(1,5)
S, D = a+b, a-b
N = 70

def unit(n):
    n=F(n)
    assert n.denominator==1
    return n.numerator

def dec(x):
    with localcontext() as c:
        c.prec=30
        return format((Decimal(x.numerator)/Decimal(x.denominator)).quantize(Decimal("0.000000001")), "f")

def match(dest, available):
    """Bipartite perfect assignment, each destination forbids its own ID."""
    m={}
    def augment(z, seen):
        for k in available:
            if k==z or k in seen:
                continue
            seen.add(k)
            if k not in m or augment(m[k],seen):
                m[k]=z
                return True
        return False
    assert len(dest)==len(available)
    for z in dest:
        assert augment(z,set())
    return {d:k for k,d in m.items()}

def build(world, j, k, selective=False):
    """Balanced finite witness; a row's true receiver ID is its integer index."""
    A,B=(a,b) if world=="U" else (b,a)
    e=(D+k)/(1+D)
    true={}
    active={}
    want_plus={}
    expected=[]
    for q,(u,v) in enumerate(states):
        group=list(range(q*N,(q+1)*N))
        true_positive=unit(N*(1+A*u+j*B*v)/2)
        if u==j*v:
            selected=[]
            want_plus[q]=0
            common=true_positive
            flags_pos=0
        else:
            common=unit(N*(1-k*u)/2)
            if selective:
                assert k==0
                s_count=abs(true_positive-common)
                selected=group[:s_count]
                flags_pos=s_count if true_positive>common else 0
            else:
                s_count=unit(N*e)
                selected=group[:s_count]
                flags_pos=unit(true_positive*e)
                # These IDs were selected before the balanced true signs
                # are assigned; the four contingency counts certify e|X.
                if true_positive:
                    assert F(flags_pos,true_positive)==e
                if true_positive<N:
                    assert F(s_count-flags_pos,N-true_positive)==e
            want_plus[q]=common-(true_positive-flags_pos)
        others=group[len(selected):]
        for ix, g in enumerate(selected):
            true[g]=int(ix<flags_pos)
        for ix, g in enumerate(others):
            true[g]=int(ix<true_positive-flags_pos)
        assert sum(true[g] for g in group)==true_positive
        active[q]=selected
        expected.append(common)
    flagged={g for group in active.values() for g in group}
    posdest=[g for k1,gg in active.items() for g in gg[:want_plus[k1]]]
    negdest=[g for k1,gg in active.items() for g in gg[want_plus[k1]:]]
    assigned=match(posdest,sorted(g for g in flagged if true[g]==1))
    assigned.update(match(negdest,sorted(g for g in flagged if true[g]==0)))
    assigned.update((gg,gg) for gg in true if gg not in flagged)
    assert set(assigned)==set(assigned.values())==set(true)
    assert sum(key!=val for key,val in assigned.items())==len(flagged)
    actual=[sum(true[assigned[g]] for g in range(q*N,(q+1)*N))
            for q in range(4)]
    assert expected==actual and sum(actual)==sum(true.values())==2*N
    return actual,F(len(flagged),4*N)

finite=[]
for name,k,sel in [("blind_threshold",F(0),False),
                   ("strict_wrong_objectives",F(1,5),False),
                   ("outcome_selected_threshold",F(0),True)]:
    rs=[]
    for j in sign:
        v1,e1=build("U",j,k,sel)
        v2,e2=build("V",j,k,sel)
        assert v1==v2
        assert e1==e2==(D/4 if sel else (D+k)/(2*(1+D)))
        rs.append({"variant":j,"visible_positive_counts":v1,"wrong_row_fraction":str(e1)})
    finite.append({"case":name,"rows_per_world_per_variant":4*N,"fixtures":rs})

# Compute Brier independently from actual Bernoulli cell masses with the
# supplied hidden randomized channels. No use of Hadamard moments here.
def direct_brier(q, a1,b1):
    mass=defaultdict(F)
    for k1,(u,v) in enumerate(states):
        for J,c,y in product(sign,(0,1),(0,1)):
            post=(1+a1*u+J*b1*v)/2
            prob_c=q[k1] if c else 1-q[k1]
            prob_y=post if y else 1-post
            mass[J,c,y]+=F(1,8)*prob_c*prob_y
    total=F(0)
    for J,c in product(sign,(0,1)):
        p0,p1=mass[J,c,0],mass[J,c,1]
        p=p0+p1
        if p:
            total+=2*p0*p1/p
    return total

coeffs={"masked":(F(0),F(3,4)), "log_midpoint":(S/2,S/2),
        "log_strict":((S-F(1,5))/2,(S+F(1,5))/2),"true_U":(a,b),"true_V":(b,a)}
opts={}
grid=[F(i,4) for i in range(5)]
for key,(A,B) in coeffs.items():
    scores={q:direct_brier(q,A,B) for q in product(grid,repeat=4)}
    best=min(scores.values())
    minimizers=[q for q,v in scores.items() if v==best]
    wanted="U" if A>B else "V" if B>A else "both"
    U,V=[(1,1,0,0),(0,0,1,1)],[(1,0,1,0),(0,1,0,1)]
    assert set(minimizers)==set(U if wanted=="U" else V if wanted=="V" else U+V)
    opts[key]={"minimum":str(best),"optimal_bits":wanted,"encodings_checked":len(scores)}

# Cellwise allowed fraction and its witness: dense rational design audit
# independently of the algebraic inequality written in the report.
grid_checks=0
for d in [F(i,10) for i in range(1,10)]:
    p0,p1=(1+d)/2,(1-d)/2
    for e0,e1 in product((F(j,30) for j in range(31)),repeat=2):
        overlap=max((1-e0)*p0,(1-e1)*p1)<=min((1-e0)*p0+e0,(1-e1)*p1+e1)
        assert overlap==(e0+e1>=2*d/(1+d))
        grid_checks+=1

def risk(n,p):
    return sum(F(comb(n,k))*p**k*(1-p)**(n-k) *
               (1 if 2*k<n else F(1,2) if 2*k==n else 0) for k in range(n+1))

audits=[]
p=(1+D)/2
for n in [1,2,3,5,9,13]:
    x = risk(n,p)
    brute= F(1,2)*sum(min(p**sum(w)*(1-p)**(n-sum(w)),
                          (1-p)**sum(w)*p**(n-sum(w))) for w in product((0,1),repeat=n))
    assert x==brute and x>0
    audits.append({"independent_disagreement_reads":n,"minimax_error":str(x),"decimal":dec(x)})
out={"finite_permutation_witnesses":finite, "brier":opts,
     "interval_overlap_cell_checks":grid_checks,"audit":audits,
     "wrong_true_U_regret":str(direct_brier((1,0,1,0),a,b)-direct_brier((1,1,0,0),a,b)),
     "data":"synthetic rational fixtures, no receivers or trained models"}
print(json.dumps(out,indent=2,sort_keys=True))
