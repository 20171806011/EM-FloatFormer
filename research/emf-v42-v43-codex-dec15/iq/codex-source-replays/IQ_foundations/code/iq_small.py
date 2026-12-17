#!/usr/bin/env python3
"""Independent exhaustive check of the likelihood-overlap lemma on a toy
binary-symmetric channel with four bits grouped into two QPSK symbols.
Different channel and constants from the Gaussian theorem. All arithmetic
is integer, including downward rounding of square roots. No neural model.
"""
import json
from fractions import Fraction as F
from math import isqrt,comb

def audit():
    n=4;N=16;t=3;K=5
    # Independent bit flip probability 1/100, so c=E min(1,t*dP'/dP)
    # = (1+t)/100=1/25. S is the channel denominator.
    S=100**n;C=25
    assert F(1,C)==F(1+t,100)
    bits=tuple(1<<i for i in range(n))
    H=tuple(i^j for i in (1,2,3)for j in (4,8,12))
    D=len(H);points=range(N)
    rows=[[99**(n-(x^y).bit_count()) for y in points] for x in points]
    assert all(sum(row)==S for row in rows)
    negrows=[[sum(rows[x^u][z]for u in H)for z in points]for x in points]
    Bneighbors=[tuple(y^i for i in bits)for y in points]
    Hneighbors=[tuple(y^i for i in H)for y in points]
    # tabulate every subset sum of the 16-bit test patterns on each channel row
    sums=[]
    for row in rows:
        v=[0]
        for val in row:v.extend([x+val for x in v])
        sums.append(v)
    def inspect(enc,p0,p1):
        # q_self and q_other are in units 1/S. f<=sqrt(q_self), same units.
        q=[];q2=[]
        for x in points:
            a=sums[x][p0];b=sums[x][p1]
            if enc[x]:a,b=b,a
            q.append(a);q2.append(b)
        f=[isqrt(i*S) for i in q]
        e=[];lhs=0;rhs=0
        for y in points:
            # e_other is in units 1/(S*C), and e_self=0.
            vals=[f[x] for x in Bneighbors[y] if enc[y]!=enc[x]]
            u=sum(vals);pairs=(u*u-sum(i*i for i in vals))//2
            v=min(C*q2[y],u);e.append(v)
            lhs+=v*S*C
            rhs+=u*S*C-pairs-(C*C*t*(S-q[y])+comb(n,2)*S//t)*f[y]
        assert lhs>=rhs,'off-label mass inequality'
        # D*FA >= <f,H(f+e)> by symmetry and the AM-GM inequality.
        df=0;weighted=0
        for x in points:
            u=v=0
            for y in Hneighbors[x]:
                if enc[x]==enc[y]:u+=q[y];v+=C*f[y]
                else:u+=q2[y];v+=e[y]
            df+=u;weighted+=v*f[x]
        assert df*S*C>=weighted
        return df+K*(N*S-sum(q)),lhs-rhs,df*S*C-weighted
    # Exhaust every binary encoder. Its Bayes-optimal decoder for D*FA+K*miss
    # chooses independently for each of 2*16 label/observation pairs.
    enc=[0]*N
    advantage=[0]*N
    changed=[[K*rows[x][z]-negrows[x][z] for z in points]for x in points]
    gprev=0;best=10**100;nmin=0;first=None;lo=None
    for index in range(1<<N):
        g=index^(index>>1)
        if index:
            x=(g^gprev).bit_length()-1
            enc[x]^=1;sgn=2*enc[x]-1
            for z in points:advantage[z]+=sgn*changed[x][z]
        gprev=g
        p1=sum(1<<z for z in points if advantage[z]>=0)
        p0=sum(1<<z for z in points if (K-D)*S>=advantage[z])
        risk,slack1,slack2=inspect(enc,p0,p1)
        assert risk==K*N*S-sum(max(v,0)+max((K-D)*S-v,0) for v in advantage)
        if risk<best:best=risk;nmin=0;first=[g,p0,p1]
        if risk==best:nmin+=1
        lo=(slack1,slack2)if lo is None else (min(lo[0],slack1),min(lo[1],slack2))
    # Explicit failure if the source-side overlap correction is dropped.
    # Switch to distinct labels for each word and accept iff the hard observed
    # word equals that label, so no duplicate target labels can interfere.
    q=F(99,100)**4;r=F(99,100)**2;c=F(1,C)
    L=4*F(1,100)*F(99,100)**3
    naive=4*c*r-t*r*(1-q)
    assert naive>L and naive-comb(4,2)*r*c*c/t<=L
    return dict(scope='toy BSC(1/100), two four-level symbols, 16 clean words, 2 old labels',
                encoders=1<<N,possible_deterministic_tests_per_encoder=1<<(2*N),
                decoder='Bayes minimum of 9*FA + 5*miss, deterministic accept in ties',
                minimum_weighted_loss=str(F(best,N*S)),optimal_encoders=nmin,first_masks=first,
                all_checks='pass',lowest_integer_slack=list(lo),
                omitted_source_overlap_failure=dict(labels=16,actual_L=str(L),invalid_lower=str(naive),
                corrected_lower=str(naive-comb(4,2)*r*c*c/t)))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(audit(),indent=2,sort_keys=True))
