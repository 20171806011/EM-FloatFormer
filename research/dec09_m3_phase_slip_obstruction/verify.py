#!/usr/bin/env python3
"""Exact arithmetic for the winding condition and its quantifier-safe average."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor

def threshold_bruteforce():
    ct=0
    for v0,steps in product(range(-3,4),product(range(-2,3),repeat=5)):
        seq=[v0]
        for d in steps: seq.append(seq[-1]+d)
        for h in range(min(seq),max(seq)+1):
            if seq[0]<h<=seq[-1]:
                j=next(i for i,x in enumerate(seq) if x>=h)
                assert 0<=seq[j]-h<=2
                ct+=1
            if seq[-1]<=h<seq[0]:
                j=next(i for i,x in enumerate(seq) if x<=h)
                assert 0<=h-seq[j]<=2
                ct+=1
    return ct

def winding(R,U,P):
    d=(U-R)/P
    lo,hi=sorted((R,U))
    assert hi-lo>4
    l=next(i for i in range(floor(lo)+1,ceil(hi)) if i)
    j=ceil((l-R)/d)
    assert 1<=j<=P and abs(R+j*d-l)<=abs(d) and l!=0
    return j,l

def physical_surrogate_checks():
    # F^{-1} is only replaced in this independent arithmetic replay
    # by a strongly concave rational curve S with comparable rates.
    S=lambda u:u/2-u*u/20
    Sd=lambda u:Q(1,2)-u/10
    checks=all_pairs=0
    for k,C,K,u0,go,drift,c_sig in product(range(26,30),(640,960),(3,4,7),
                (Q(1,5),Q(1,3)),(Q(1),Q(3,4)),
                (Q(-1,10),Q(0),Q(1,10)),(Q(-1),Q(0),Q(1))):
        P=2**k; sigma=Q(1,P*P); r=sigma*sigma; B=C*sigma; L=P*B
        a0=1-go
        U=[u0+j*L for j in range(K)]
        lam=go*Sd(U[K//2])
        c=[drift*L*i*(1+i%2) for i in range(K)]
        J=floor(Q(1,5)/B)
        sec=[S(v)-S(u) for u,v in zip(U,U[1:])]
        off=[(a0*d-(c[i+1]-c[i]))/(lam*B) for i,d in enumerate(sec)]
        end=[(d-(c[i+1]-c[i]))/(lam*B)-P for i,d in enumerate(sec)]
        k0=max(range(K-1),key=lambda i:abs(end[i]-off[i]))
        assert abs((end[0]-off[0])-(end[-1]-off[-1]))==go*(K-2)*L*L/(10*lam*B)
        assert abs(end[k0]-off[k0])>4
        j,q=winding(off[k0],end[k0],P)
        n=j+q
        assert abs(n)*2<=J and abs(c[k0+1]-c[k0])+sec[k0]<=lam*B*J/4
        a=a0+go*Q(j,P)
        eps=c_sig*r/16
        displacement=(c[k0+1]-c[k0])+lam*B*n-a*(S(U[k0+1]+eps)-S(U[k0]+eps))
        target=B*n-Q(j,P)*(U[k0+1]-U[k0])
        step=(go*sec[k0]/P-lam*B)
        assert abs(step)<=sigma/2 and abs(displacement)<=sigma
        assert target==B*q and abs(target)>=B
        length=J-abs(n)
        lo=max(0,-n); hi=min(J,J-n)
        assert hi-lo==length and 2*length>=J
        for i in (lo,hi-1):
            assert 0<=i<J and 0<=i+n<J
        assert K*P*B<2 and K>=3
        all_pairs+=length
        checks+=1
    return checks,all_pairs

def risk_aggregation():
    checks=0
    for nrows in range(1,8):
        for pos in product(range(4),repeat=nrows):
            rs=[sum(Q(i+1,nrows) for i,a in enumerate(pos) if a==q) for q in range(4)]
            assert max(rs)>=sum(Q(i+1,nrows) for i,a in enumerate(pos))/4
            checks+=1
    return checks

if __name__=='__main__':
    print(f'PASS {threshold_bruteforce():,} exact nonmonotone crossing witnesses')
    p,c=physical_surrogate_checks()
    print(f'PASS {p:,} rational curved-inverse panels (symbolically {c:,} legal vertical pairs)')
    print(f'PASS {risk_aggregation():,} fixed-uniform-query aggregation panels, no state-revealed choice')
