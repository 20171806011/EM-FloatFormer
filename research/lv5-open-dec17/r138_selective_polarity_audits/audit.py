from fractions import Fraction as F
from math import ceil,erfc,exp,sqrt,pi,log2
from itertools import product
import json

def auditflags(L,K):
    m=sum(L)
    p=[]; off=0
    for n in L:
        p.append(range(off,off+n)); off+=n
    from itertools import combinations
    fixed=min(sum(F(sum(any(t[i] for i in g) for j,g in enumerate(p) if j not in selected),2**m)
                  for t in product((0,1),repeat=m)) for selected in combinations(range(len(L)),K))
    active=sum(F(max(0,sum(any(t[i] for i in g) for g in p)-K),2**m)
               for t in product((0,1),repeat=m))
    return F(3,2)+fixed/m,F(3,2)+active/m
assert auditflags([1,1],1)==(F(7,4),F(13,8))
assert auditflags([2,2],1)==(F(27,16),F(105,64))

qchecks=0
def packs(K,L):
    if not K:
        yield []
    else:
        for r in range(1,min(L,K)+1):
            for t in packs(K-r,L): yield [r]+t

for K in range(1,9):
    for L in range(1,5):
        best=F(1)
        for p in packs(K,L):
            weights=[0]
            for j in p: weights.append(weights[-1]+j)
            ok=sum(all(len(set(t[a:b]))==1 for a,b in zip(weights,weights[1:]))
                   for t in product((0,1),repeat=K))
            best=min(best,F(ok,2**K))
            assert F(ok,2**K)==F(1,2**(K-len(p)))
            qchecks+=1
        assert best==F(1,2**(K-ceil(K/L)))
def H(p): return -sum(t*log2(t) for t in (p,1-p) if t)
def quad(rho,n,rule):
    h=8/n; eh=egmin=0.
    for i in range(n if rule=='mid' else n+1):
        z=(i+.5 if rule=='mid' else i)*h
        w=h if rule=='mid' else h/3*(1 if i in (0,n) else (4 if i%2 else 2))
        phi=exp(-z*z/2)/sqrt(2*pi)
        hh=H(erfc(-rho*z/sqrt(2*(1-rho*rho)))/2)
        eh+=w*2*phi*hh
        egmin+=w*4*phi*erfc(z/sqrt(2))*(1-hh)
    return eh,egmin
vals=[]
for r in (.5,2**-.5,.9):
    p=quad(r,4096,'sim')
    v=quad(r,8192,'mid')
    assert max(abs(a-b) for a,b in zip(p,v))<1e-11
    base,mn=p
    fixed=1+base+(1-base)/2
    adaptive=1+base+mn/2
    assert adaptive<fixed<2.
    vals.append([round(r,9),round(fixed,9),round(adaptive,9)])
print(json.dumps({'flag_fixed_then_adaptive':[list(map(str,auditflags([i,i],1))) for i in (1,2)],
    'qualification_audits8_maxgroup3_false_certification':'1/32','qualification_allocation_checks':qchecks,
    'analog_two_singletons_K1_rho_fixed_adaptive':vals},indent=2))
