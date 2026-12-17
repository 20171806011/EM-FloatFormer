#!/usr/bin/env python3
"""Short, exact inequality for n=192 and a distance-two independent set.
The entries A[(u,v)] are ordered shell counts / |S|. See PROOF.zh.md.
"""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
if not __debug__:raise RuntimeError('Assertions required')
weights={(1,0):655046,(0,1):224150,
         (3,0):3456,(2,1):2192,(1,2):232,(0,3):-1392,
         (4,0):54,(3,1):18,(2,2):-2,(1,3):6,(0,4):6}
def slack(A,inverse_density):
    return sum(c*A[k] for k,c in weights.items())+36100*inverse_density-124221412

if __name__=='__main__':
    def load(name):return run_path(str(Path(__file__).with_name(name+'.py')))
    verify=load('verify')
    sparse=load('sparse')
    A=verify['A']
    n,h,r=192,190,44
    k=sparse['coefs'](n,h)
    corrections={(1,0):(2*r-4)*(n-1)-2*r*h,(0,1):2*r*(n-1-h),
                 (1,2):4*r-8,(0,3):6*r,(2,1):-6*r,(1,3):-12}
    assert set(weights)=={x for x in k if sum(x) not in (0,2)}
    assert all(c==k[x]-corrections.get(x,0)for x,c in weights.items())
    assert k[0,0]-2*h*sparse['total'](n,h)+n*r*r==-124221412
    data={x:A(*x)for x in weights}
    s=slack(data,2048)
    print('necessary slack >= 0; actual at pinned vector:',s)
    assert s==F(-1197764101961302607,8548237707529)
    m=slack(data,F(2048)+F(50,2048))
    assert m<-139236
    print('slack at upper bound on average inverse density:',m)
