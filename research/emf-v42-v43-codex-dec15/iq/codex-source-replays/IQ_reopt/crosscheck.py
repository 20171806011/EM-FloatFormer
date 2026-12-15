#!/usr/bin/env python3
"""Check the certificate with a bivariate derivative recurrence and reciprocity.
No import from verify.py and no numerical optimization.
"""
from functools import lru_cache
from pathlib import Path
from math import comb, lcm
from fractions import Fraction as F
import json
if not __debug__:raise RuntimeError('Assertions must be on')
n=192
D=json.loads(Path(__file__).with_name('certificate.json').read_text())
P=[(u,v)for u in range(n+1)for v in range(n+1-u)]
size={(u,v):comb(n,u)*comb(n-u,v)*(1<<u)for u,v in P}
modes={'before':0,'after':0,'mirror_before':1,'mirror_after':1,'old_filter_before':2}
Q={(3,0):3456,(2,1):2192,(1,2):232,(0,3):-1392,(4,0):54,(3,1):18,(2,2):-2,(1,3):6,(0,4):6,(1,0):655046,(0,1):224150}
T={(3,0):3,(2,1):2,(1,2):1}
C0=50288612
@lru_cache(maxsize=None)
def profile(idx):
    # g(x,y)=(1+2x+y)^(n-i-j)*(1-y)^i*(1-2x+y)^j.
    # ((1+y)^2 - 4x^2)g_x = (b(1+y) - 4(n-i)x)g.
    i,j=idx
    b,c=2*(n-i-2*j),n-2*i
    w={(0,0):1}
    for v in range(1,n+1):
        num=c*w[0,v-1]-(n-v+2)*w.get((0,v-2),0)
        assert num%v==0
        w[0,v]=num//v
    for u in range(1,n+1):
        for v in range(n+1-u):
            num=b*(w[u-1,v]+w.get((u-1,v-1),0))-4*(n-i-u+2)*w.get((u-2,v),0)
            assert num%u==0
            w[u,v]=num//u-2*w.get((u,v-1),0)-w.get((u,v-2),0)
    return w

def parse(key):
    if key in ('rho','cut'):return key
    return tuple(map(int,key.split(',')))
def scale(mapping):
    z=lcm(*(F(v).denominator for v in mapping.values()))
    return z,{parse(k):int(F(v)*z) for k,v in mapping.items()}
for case,mode in modes.items():
    rec=D['cases'][case]
    add=case.endswith('after')
    m,p=scale(rec['primal'])
    l,y=scale(rec['dual'])
    eligible=set(x for x in P if mode==0 or (x[0]%2==0 and
                           (mode==1 or x[0]>0 or x==(0,0))))
    assert set(p)<=eligible and sum(p.values())==m and p[0,0]*2048==m
    assert all(0<z*2048<=m*size[x]for x,z in p.items())
    A={q:sum(z*profile(x)[q]for x,z in p.items())for q in P}
    assert all(0<=v<=m*size[q] for q,v in A.items())
    assert sum(A.values())*2048==m*(4**n)
    assert all(A[q]==0 for q in P if sum(q)in(1,2))
    if mode:assert all(A[u,v]==A[u,n-u-v]for u,v in P)
    assert {parse(k)for k in rec['zero_shells']}=={q for q in P if not A[q]}
    assert all(F(A[parse(k)],m)==F(v)for k,v in rec['low_shells'].items())
    slack=F(sum(v*A[q]for q,v in Q.items()),m)-C0
    assert slack==F(rec['cut_slack']) and ((slack==0) if add else (slack<0))
    # Direct objective check via B times distance-two adjacency eigenvalues.
    cost=F(sum(z*A[q] for q,z in T.items()),m)
    coeff=0
    for (i,j),r in p.items():
        a=3*n-4*(i+j)
        b=2*(n-i-2*j)
        coeff+=r*b*((a*a-2*a-3*n)//2)
    assert cost==F(coeff,m)
    # For each shell q and frequency x, size[x]*lambda_q(x)=size[q]*lambda_x(q).
    # Use this identity to check dual columns by reversing the indices.
    assert ('cut' in y)==add
    assert all(z>0 for q,z in y.items()if q not in ('rho',) and (q=='cut' or sum(q)>2))
    val=(F(y['rho'],2048)+y[0,0]+y.get('cut',0)*C0)/l
    assert cost==val==F(rec['objective'])
    dual_pol={q:l*T.get(q,0)-y.get('cut',0)*Q.get(q,0)-y.get(q,0)
              for q in set(T)|set(Q)|set(y) if type(q)==tuple}
    # Multiplication by the shell size removes every division.
    residual={x:sum(w*size[q]*profile(q)[x]for q,w in dual_pol.items())-
                   (y['rho'] if x==(0,0) else 0)for x in eligible}
    assert min(residual.values())==0
    assert {x for x,v in residual.items() if v==0}==set(p)
    assert len(eligible)==rec['dual_columns'] and len(p)==rec['tight_columns']
    mingap=min(F(v,l*size[x])for x,v in residual.items()if v)
    assert mingap==F(rec['least_positive_reduced_cost'])
    print(case,'PASS',len(P),'shells',len(eligible),'dual columns; exact gap zero.')
print('PASS independent integer recurrence and reciprocal dual checks.')
