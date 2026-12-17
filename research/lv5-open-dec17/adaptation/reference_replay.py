#!/usr/bin/env python3
"""Conservative reference-risk intervals from a paid synthetic blind audit."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from random import Random
import json

M=32768
LIVE=65536
ROWS=((15,1,4),(2,12,6))
SHIFT=((14,1,5),(3,12,5))
H=Q(1,80)
ERR=Q(3,20)

def receipt(rng,row):
    k=rng.randrange(20)
    return 0 if k<row[0] else 1 if k<row[0]+row[1] else 2

def pilot(seed,transport):
    # Outcome range is predeclared as {1, rejection}, not selected by truth.
    r=Random(seed+30000)
    counts=[[[0]*3 for _ in (0,1)] for _ in (0,1)]
    slate=[(y,x) for y in (0,1) for x in (0,1)]
    for _ in range(M):
        r.shuffle(slate)
        for y,x in slate:
            counts[y][x][receipt(r,ROWS[x])]+=1
    C=[]
    for ctx in counts:
        P=[Q(z[1]+z[2],M) for z in ctx]
        # Four Hoeffding bands, each two-tailed. Known additive transport
        # radius summarily widens each pair of endpoints (in probability).
        C.append([(max(0,p-H-transport),min(1,p+H+transport)) for p in P])
    return C,counts

def ceil_sqrt(n):
    return isqrt(n-1)+1 if n else 0

@lru_cache(maxsize=None)
def radius_for_bucket(j):
    # Two strata, each two tails. This is 0.005 per tail. Calibration band
    # validity costs under 0.01 separately. Upper bound ln by log2.
    x=(200*(j+1)*(j+2)-1).bit_length()
    return ceil_sqrt(2*(1<<j)*x)+x

def invert(a0,b0,a1,b1,lo,hi):
    if a1<=a0 or b1<=b0:
        return Q(0),Q(1) # unsupported orientation; no point inference here
    L=max(Q(0),(lo-b0)/(b1-b0))
    U=min(Q(1),(hi-a0)/(a1-a0))
    if L>U:
        raise ValueError('calibration and production bands incompatible')
    return L,U

def replay(name,seed,fault):
    r=Random(seed)
    a=Random(seed+90000)
    auth_rate=64 if name=='clipping' else 2
    setup=4*M
    pre=auth_rate*(setup+(0 if name=='clipping' else 256))
    C,pilot_data=pilot(seed,Q(1,20) if name=='shifted' else Q(0))
    assert all(c[1][0]>c[0][1] for c in C)
    funded=[0,0]
    unsupported=[0,0]
    H2=[0,0]
    reference_count=[0,0,0]
    truth_errors=0
    first_pass=first_reject=None
    paid=0
    rows=SHIFT if name=='shifted' else ROWS
    L=Q(0);U=Q(1)
    for h in range(1,LIVE+1):
        t=pre+h
        y=h%2
        x=y^int(r.randrange(20)<fault) # latent truth frozen, not revealed
        truth_errors+=x!=y
        if auth_rate*(setup+paid+1)<=t:
            funded[y]+=1
            H2[y]+=1
            # Audit lottery happens after x and primary reply are fixed.
            if a.randrange(4)==0:
                paid+=1
                z=receipt(r,rows[x])
                reference_count[z]+=1
                H2[y]+=4*(2*int(z in (1,2))-1)
        else:
            unsupported[y]+=1
        assert auth_rate*(setup+paid)<=t
        lo=Q(0)
        hi=Q(sum(unsupported))
        for s in (0,1):
            n=funded[s]
            if n==0:
                continue
            radius=radius_for_bucket((n-1).bit_length())
            u=max(Q(0),Q(H2[s]-2*radius,2*n))
            v=min(Q(1),Q(H2[s]+2*radius,2*n))
            p,q=invert(*C[s][0],*C[s][1],u,v)
            a1,b1=(1-q,1-p) if s else (p,q)
            lo+=n*a1
            hi+=n*b1
        # Oracle-only observational check; it has no input into the gate.
        assert lo<=truth_errors<=hi,(name,h,lo,truth_errors,hi)
        L,U=lo/h,hi/h
        if first_pass is None and U<ERR: first_pass=h
        if first_reject is None and L>ERR: first_reject=h
    if name=='healthy': assert U<ERR
    if name=='bad': assert L>ERR
    if name in ('shifted','clipping'): assert L<ERR<U
    assert paid==sum(reference_count)
    return {'case':name,'seed':seed,'true_realized_risk':str(Q(truth_errors,LIVE)),
            'first_pass_production_tick':first_pass,'first_reject_production_tick':first_reject,
            'calibration_ticks_analytically_accounted':pre,'calibration_reads_paid':setup,
            'production_ticks':LIVE,'production_audit_reads_paid':paid,
            'auditor_replies_0_1_erasure':reference_count,
            'prefixes_made_unsupported_by_guard':sum(unsupported),
            'pilot_counts_by_primary_and_truth':pilot_data,
            'terminal_conservative_risk_interval':[str(L),str(U)],
            'terminal_interval_decimals':[float(L),float(U)]}

if __name__=='__main__':
    cases=(('healthy',1),('bad',5),('shifted',2),('clipping',1))
    out=[replay(name,82001+i,fault) for i,(name,fault) in enumerate(cases)]
    print(json.dumps(dict(rows=out,total_production_prefixes=LIVE*len(cases),
             total_calibration_reads=4*M*len(cases)),indent=2,sort_keys=True))
