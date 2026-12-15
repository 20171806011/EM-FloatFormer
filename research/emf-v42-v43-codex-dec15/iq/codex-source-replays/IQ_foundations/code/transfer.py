#!/usr/bin/env python3
"""Finite integer checks of the block and one-sided perturbation theorems.
No external data. This is an illustrative 12-program hardware menu,
not the entire class of 2-label controllers in renewal.py.
"""
from fractions import Fraction as F
from itertools import product
import json
# y=2*x+m. Each program chooses independently on the two memory labels
# whether to read (truthful, price 1/8, possible flip d=1/8) or hold
# (guess m, lose 1/2 on mismatch and do not move). Nonreset writes
# read outcome if measured, otherwise holds. Reset rho=1/4 refreshes
# x uniformly and writes m'=0,1, or keeps the old label (code 2).
Y=range(4)
PROGRAMS=tuple(product((0,1),(0,1),(0,1,2)))
def row(d,y):
    x,m=divmod(y,2);r=d[2] if d[2]<2 else m
    k=[0]*4;k[r]=k[2+r]=4
    if d[m]:
        k[3*x]+=21;k[2-x]+=3;cost=4
    else:
        k[y]+=24;cost=16*(x!=m)
    assert sum(k)==32
    return cost,tuple(k)

def kernel(alt=False):
    # Physical alternative uses 1/128 hold-fault probability and
    # additional fee 1/256 for either fixed reset write, bounded by 1.
    den=4096 if alt else 32
    rows={}
    for d in PROGRAMS:
        a=[]
        for y in Y:
            c,k=row(d,y)
            if alt:
                c=c*128+16*(d[2]!=2)
                k=tuple(127*v+32*(j==y)for j,v in enumerate(k))
            assert sum(k)==den and 0<=c<=den
            a.append((c,k))
        rows[d]=tuple(a)
    return rows,den
A,DA=kernel();B,DB=kernel(True)

def eta(K,den):
    return F(max(sum(abs(i-j)for i,j in zip(k,l)) for _,k in K for _,l in K),2*den)
def backup(K,v,scale):
    return tuple(c*scale+sum(x*y for x,y in zip(k,v))for c,k in K)
def repl(d,v):
    return d[:2]+(int(v[1]+v[3]<v[0]+v[2]),)
def le(a,b):return all(x<=y for x,y in zip(a,b))

def audit(max_n=4):
    # On an arbitrary real v, the reset branch picks the label
    # minimizing v(0,m)+v(1,m); its common mass 1/4 is algebraic.
    checks=0
    for v in product(range(4),repeat=4):
        for d in PROGRAMS:
            e=repl(d,v)
            assert le(backup(A[e],v,1),backup(A[d],v,1))
            assert eta(A[e],DA)<=F(3,4)
            checks+=1
    # In B at v=0 no contracting program can dominate hold/hold/keep.
    hold=(0,0,2)
    assert eta(B[hold],DB)==1
    winners=[d for d in PROGRAMS if le([c for c,k in B[d]],[c for c,k in B[hold]])]
    assert winners==[hold]
    dc=max(abs(F(A[d][i][0],DA)-F(B[d][i][0],DB))for d in PROGRAMS for i in Y)
    dk=max(sum(abs(F(x,DA)-F(y,DB)) for x,y in zip(A[d][i][1],B[d][i][1]))/2
           for d in PROGRAMS for i in Y)
    assert dc==F(1,256) and dk<=F(1,128)
    rho=F(1,4);delta=dc+dk/rho
    prev=[((0,)*4,)*4]
    tests=[]
    for n in range(1,max_n+1):
        out=[];S=DA**n;R=DB**n; ns=DA**(n-1);rs=DB**(n-1)
        span=(1-(1-rho)**n)/rho
        largest=0
        for x,u,y,w in prev:
            for d in PROGRAMS:
                e=repl(d,u)
                a=backup(A[d],x,ns);b=backup(A[e],u,ns)
                c=backup(B[d],y,rs);f=backup(B[e],w,rs)
                assert le(b,a) and max(b)-min(b)<=span*S
                # Every B-policy is lower bounded by some contracting
                # A-policy and every such A-policy transfers to B.
                worst=max(max(i*(R//S)-j for i,j in zip(b,c)),
                          max(abs(i*(R//S)-j)for i,j in zip(b,f)))
                assert worst<=n*delta*R
                largest=max(largest,worst)
                out.append((a,b,c,f))
        l=min(min(a)for a,b,c,f in out)
        u=min(max(a)for a,b,c,f in out)
        assert u-l<=S*span
        assert l==min(min(b)for a,b,c,f in out)
        assert u==min(max(b)for a,b,c,f in out)
        tests.append(dict(n=n,program_words=len(out),lower=F(l,n*S),upper=F(u,n*S),
                          observed_gap=F(u-l,n*S),general_gap=span/n,
                          max_normalized_deviation=F(largest,n*R)))
        prev=out
    # Full relative perturbation guarantee uses one model only.
    # Marginally fair X' = X xor G with public G preserves knowledge
    # forever if initialized; without it error remains exactly 1/2.
    paths=[]
    for n in range(1,11):
        wrong=[0,0]
        for g in product((0,1),repeat=n):
            par=sum(g)%2
            for x in (0,1):
                wrong[0]+=(x^par)!=(x^par)
                wrong[1]+=(x^par)!=par
            for guess in (0,1):
                assert sum((x^par)!=guess for x in (0,1))==1
        assert wrong==[0,2**n];paths.append(2**(n+1))
    return dict(program_count=len(PROGRAMS),replacement_checks=checks,
        physical_noncontracting_counterexample=winners,one_step_cost_error=dc,tv=dk,
        horizon_independent_bound=delta,tests=tests,perfect_marginal_mixing_paths=paths,
        hidden_initialization_error='1/2',known_initialization_error='0')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(audit(),default=str,indent=2,sort_keys=True))
