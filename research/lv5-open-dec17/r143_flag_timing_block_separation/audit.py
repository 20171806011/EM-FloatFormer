from itertools import product,combinations
from fractions import Fraction as F
from math import comb
import json

def dec(v):
    a=int(sum(v[:3])>=2); b=int(sum(v[3:6])>=2)
    return (a,a,a,b,b,b,v[6],0)
allbad=list(product((0,1),repeat=8))
bad=F(sum(sum(a!=b for a,b in zip(v,dec(v))) for v in allbad),8*len(allbad))
assert bad==F(1,4)
kappa=F(1,32)
def score(d): return kappa+(1-2*kappa)*d
assert score(0)==F(1,32) and score(bad)==F(17,64)
def evolve(a,b,G,mode):
    P=tuple(a[i]^b[i] for i in G)
    opp=(b if mode==0 else a)
    truth=(a if mode==0 else b)
    assert tuple(c^opp[i] for c,i in zip(P,G))==tuple(truth[i] for i in G)
    E=[i for i in range(16) if i not in G]
    data=tuple(truth[i] for i in E)
    body=dec(data)
    assert len(P)+3+3==14
    return sum(a!=z for a,z in zip(data,body))
# Exact exhaustive bad fibres and selected masks; all 2^8 possible good parity
# patterns are separately tested in both legitimate modes.
mask_checks=0; parity_checks=0
for G0 in ((0,1,2,3,4,5,6,7),(0,2,4,6,8,10,12,14),(8,9,10,11,12,13,14,15)):
    G=tuple(G0); E=[i for i in range(16) if i not in G]
    for mode in (0,1):
        for v in allbad:
            a=[0]*16; b=[0]*16
            for i,x in zip(E,v): (a if mode==0 else b)[i]=x
            assert evolve(a,b,G,mode)==sum(j!=k for j,k in zip(v,dec(v)))
            mask_checks+=1
        for v in allbad:
            a=[0]*16; b=[0]*16
            for i,x in zip(G,v): (a if mode==0 else b)[i]=x
            assert evolve(a,b,G,mode)==0
            parity_checks+=1
# Finite zero-good obstruction late at m2,k1. Independently form conflicts:
S=list(product(range(4),repeat=2))
def conflict(i,j):
    x,y=S[i]; a,b=S[j]
    for t in (0,1):
        for P,Q,U,V in ((x,a,y,b),(y,b,x,a)):
            if ((P^Q)>>t&1) and not ((U^V)>>t&1): return True
    return False
clique=[S.index((i,0)) for i in range(4)]
assert all(conflict(i,j) for i,j in combinations(clique,2))
assert all(not conflict(i,j) for i,j in combinations(range(len(S)),2)
           if (S[i][0]^S[i][1])==(S[j][0]^S[j][1]))

def lnsmall(x,L=24):
    z=(x-1)/(x+1)
    v=2*sum(z**(2*j+1)/F(2*j+1) for j in range(L))
    return v,v+2*z**(2*L+1)/((2*L+1)*(1-z*z))
l2lo,l2hi=lnsmall(F(2))
def lp(x):
    k=0
    while x<1: x*=2; k-=1
    a,b=lnsmall(x)
    return k+a/l2hi,k+b/l2lo
def r(p):
    a,b=lp(p); c,d=lp(1-p)
    return (1+p*a+(1-p)*c,1+p*b+(1-p)*d)
gg=r(F(1,16)); bb=r(F(1,4))
early=(gg[0]/2+bb[0],gg[1]/2+bb[1])
assert early[1]<gg[0]
assert early[1]-early[0]<F(1,10**16)
print(json.dumps({'mask_cardinality_n16_k8':comb(16,8),
  'exact_bad_code_error':str(bad),'score_errors_good_bad':[str(score(0)),str(score(bad))],
  'finite_early_archive_upper':14,'finite_late_archive_lower':16,
  'bad_branch_checks':mask_checks,'good_parity_checks':parity_checks,
  'small_late_clique_and_coloring':4,'small_early_one_selected_bit_archive':1,
  'interior_early_exact':round(float(sum(early)/2),10),
  'interior_late_lower':round(float(sum(gg)/2),10)},indent=2))
