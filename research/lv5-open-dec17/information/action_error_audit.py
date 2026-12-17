#!/usr/bin/env python3
"""Exact finite audits plus labelled asymptotic diagnostics for the single-reply model."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import ceil, comb, exp, floor, log, sqrt
import json
import random

def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def Knum(n,d,k):
    return sum((-1)**j*B(d,j)*B(n-d,k-j)
               for j in range(max(0,k-(n-d)), min(k,d)+1))

def K(n,d,k):
    return F(Knum(n,d,k), B(n,k))

def Krows(n,g):
    z0=B(n,g); yield z0
    if n == 0: return
    z1,rem=divmod((n-2*g)*z0,n)
    assert rem == 0
    yield z1
    for d in range(1,n):
        nxt,rem=divmod((n-2*g)*z1-d*z0,n-d)
        assert rem == 0
        z0,z1=z1,nxt
        yield nxt

def masks(n,g):
    return [sum(1<<i for i in s) for s in combinations(range(n),g)]

def wht(v):
    y=list(v); s=1
    while s<len(y):
        for left in range(0,len(y),2*s):
            for i in range(left,left+s):
                a,b=y[i],y[i+s]; y[i],y[i+s]=a+b,a-b
        s*=2
    return y

def exact_fourier(q):
    n,g=q*(q-1),q-1
    S=masks(n,g)
    def get(h):
        v=[0]*(1<<n)
        for index,a in zip(S,h): v[index]=a
        return wht(v)
    one=get([1]*len(S))
    assert one==[Knum(n,x.bit_count(),g) for x in range(1<<n)]
    def moments(v):
        return [sum(x**p for x in v) for p in [2,4,6]]
    target=moments(one)
    attained=[0]*3
    for h in product([-1,1],repeat=len(S)):
        r=moments(get(h))
        assert all(x<=y for x,y in zip(r,target))
        attained=[x+(y==z) for x,y,z in zip(attained,r,target)]
    rng=random.Random(1008)
    for _ in range(64):
        h=[rng.randint(-3,3) for j in S]   # denominators of 3
        r=moments(get(h))
        assert all(x<=y*3**p for x,y,p in zip(r,target,[2,4,6]))
    return {'q':q,'predicate_sign_tables_exhausted':2**len(S),
            'biased_fixed_tables':64, 'moment_max_numerators':target,
            'maximiser_counts':attained}

def symmetric_action(n,g,w1,u1,u0,j):
    w0=n-w1
    return (-1)**j * K(w1,u1,j)*K(w0,u0,g-j)

def small_address():
    # For w0=w1=3, certify by the three types s=0,1,2; choose the
    # support-count mixture dual which is 1/4, 1/2, 1/4.
    n,g,w=6,2,3
    mu=[F(1,4),F(1,2),F(1,4)]
    results={}
    for A,err in enumerate([F(1,2),F(1,2),F(1,3),F(0)]):
        values=[]
        for u1,u0 in product(range(4),repeat=2):
            if u1+u0>A: continue
            values.append(abs(sum(p*symmetric_action(n,g,w,u1,u0,j)
                                  for j,p in enumerate(mu))))
        assert max(values)==1-2*err
        if A in [0,1]:
            worst_bias=F(0)   # private independent fair answer
        elif A==3:
            worst_bias=F(1)   # exact smaller colour
        else:
            # Any unbalanced payload has smaller colour <=2. At balance
            # use either colour equally and delete one from it uniformly.
            biases=[(symmetric_action(n,g,w,2,0,j)+
                     symmetric_action(n,g,w,0,2,j))/2 for j in range(3)]
            assert biases == [F(1,3)]*3
            worst_bias=min(biases)
        assert worst_bias==1-2*err
        results[A]=str(err)
    assert K(2,1,1)==0
    return {'q3_exact_optimal_worst_error_by_address_cap':results,
            'q2_preagreed_membership_upload_bits':0,
            'q2_structural_action_size_and_new_reads':[1,1]}

def exact_read(q,eps):
    n,g=q*(q-1),q-1
    denom=B(n,g)
    delta=1-2*eps
    t=0
    while F(B(n-t-1,g),denom) >= delta:
        t+=1
    cover=F(B(n-t,g),denom)
    assert (1-cover)/2<=eps
    assert (1-F(B(n-t-1,g),denom))/2>eps
    # Finite certificate of r converse using only rationals: if difference
    # is positive, need (delta-cover)^2 <= 4*g/n.
    def compatible(t):
        dif=delta-F(B(n-t,g),denom)
        return dif<=0 or dif*dif<=F(4*g,n)
    lo,hi=0,n+1
    while hi-lo>1:
        md=(lo+hi)//2
        if compatible(md): lo=md
        else: hi=md
    return {'q':q,'save_achieved':t,'save_over_q':t/q,
            'achieved_epsilon':round(float((1-cover)/2),12),
            'max_save_not_ruled_out_by_fourier':lo}

def exact_skip_micro():
    n,g=6,2
    checks=0
    for x in range(1<<n):
        for S in masks(n,g):
            failures=0
            for skip in range(n):
                for fair_guess in [0,1]:
                    z=(x & ~(1<<skip)) | (fair_guess<<skip)
                    failures+=((x^z)&S).bit_count()%2
            assert failures==g
            checks+=1
    return {'true_payload_support_pairs':checks,'coins_per_pair':2*n,
            'exact_pointwise_epsilon':str(F(g,2*n))}

def address_controller(q,a):
    n,g=q*(q-1),q-1
    half=n//2
    A=half-a
    worst=F(1)
    case=None
    for s in range(a):      # s>=a: smaller colour is sent exactly
        w0,w1=half-s,half+s
        h0,h1=w0-A,w1-A
        u,v=F(h0,w0),F(h1,w1)
        p=v/(u+v)
        alpha=p*u
        assert alpha==(1-p)*v
        assert alpha<=F(a,n)
        for j in range(g+1):
            bias=p*K(w0,h0,g-j)+(1-p)*K(w1,h1,j)
            if bias < worst: worst,case=bias,[s,j]
    return {'q':q,'a':a,'action_size_cap':A,'worst_case_skew_ones':case,
            'worst_error_exact':str((1-worst)/2),
            'worst_error':round(float((1-worst)/2),12)}

def address_converse(q,a):
    n,g=q*(q-1),q-1
    vals=list(Krows(n,g))
    D=B(n,g)
    d=max(range(a,n//2+1),key=lambda j: abs(vals[j]))
    return F(abs(vals[d]),D),d

def explicit_hamming():
    q=16; n=q*(q-1); g=q-1; m=6
    L=(1<<m)-1; k=n//L
    free=[j for j in range(1,L+1) if j&(j-1)]
    rng=random.Random(3011)
    X=[0,(1<<n)-1] + [rng.getrandbits(n) for j in range(10)]
    tests=[(1<<g)-1] + [sum(1<<i for i in rng.sample(range(n),g)) for j in range(49)]
    def syndrome(z):
        d=0
        for j in range(1,L+1):
            if (z>>(j-1))&1: d^=j
        return d
    def pack(x,sigma):
        packet=sigma; tail=m
        for h in range(k):
            z=(x>>(h*L))&((1<<L)-1)
            loc=syndrome(z)^sigma
            if loc: z^=1<<(loc-1)
            assert syndrome(z)==sigma
            for j in free:
                packet|=((z>>(j-1))&1)<<tail
                tail+=1
        tailbits=n-k*L
        packet|=(x>>(k*L))<<tail
        return packet,tail+tailbits
    def unpack(pkt):
        sigma=pkt&((1<<m)-1)
        tail=m; result=0
        for h in range(k):
            z=0
            for j in free:
                z|=((pkt>>tail)&1)<<(j-1)
                tail+=1
            xors=syndrome(z)^sigma
            for b in range(m): z|=((xors>>b)&1)<<((1<<b)-1)
            assert syndrome(z)==sigma
            result|=z<<(h*L)
        return result|((pkt>>tail)<<(k*L))
    maxerrs=0; targeted=None
    for x in X:
        errs=[0]*len(tests)
        cols=[0]*n
        for sigma in range(1<<m):
            pkt,b=pack(x,sigma)
            assert b==n-(k-1)*m==228
            assert pkt.bit_length()<=b
            d=unpack(pkt)^x
            assert d.bit_count()<=k
            for j in range(n): cols[j]+=(d>>j)&1
            for j,S in enumerate(tests): errs[j]+=(d&S).bit_count()%2
        assert cols[:k*L]==[1]*(k*L) and cols[k*L:]==[0]*(n-k*L)
        assert max(errs)<=g
        if x==0: targeted=errs[0]
        maxerrs=max(maxerrs,max(errs))
    assert targeted==maxerrs==g
    return {'q':q,'m':m,'blocks':k,'bits':n-(k-1)*m,
            'uncharged_seed_wrong_count':n-k*m,
            'exhausted_seeds_per_payload':1<<m,'payloads':len(X),
            'supports_per_payload':len(tests),'max_observed_pointwise_error':str(F(maxerrs,1<<m))}

def moment_diagnostic(q,kappa=0.5):
    n,g=q*(q-1),q-1
    m=ceil((1+kappa)*q*log(q)/4)
    D=B(n,g); logD=log(D)
    xs=[]
    logchoose=0.0
    for d,z in enumerate(Krows(n,g)):
        if z: xs.append(logchoose+2*m*(log(abs(z))-logD))
        if d!=n: logchoose+=log(n-d)-log(d+1)
    high=max(xs)
    logZ=high+log(sum(exp(x-high) for x in xs))
    return {'q':q, 'even_moment_exponent':2*m,
            'log_weight_sum_normalized':round(logZ/(q*log(q)),12)}

def main():
    recurrence={}
    for q in [2,3,4,6]:
        n,g=q*(q-1),q-1
        assert list(Krows(n,g)) == [Knum(n,d,g) for d in range(n+1)]
        recurrence[q]=n+1
    rd=[exact_read(q,F(1,5)) for q in [32,64,128,256,512]]
    assert all(.49<=r['save_over_q']<=.52 for r in rd if r['q'] in [128,256])
    q=128
    addr=address_controller(q, floor(F(24,100)*q))
    assert F(addr['worst_error_exact'])<=F(1,5)
    bias,d=address_converse(q, floor(F(30,100)*q))
    assert bias < F(3,5)
    addr_min={'q':q,'proposed_saved_addresses':floor(F(30,100)*q),
              'best_possible_balanced_correlation_upper':round(float(bias),12),
              'maximising_folded_distance':d}
    mm=[moment_diagnostic(q) for q in [12,24,48,96,192]]
    assert mm[-1]['log_weight_sum_normalized']<0.1
    out={'recurrence_crosschecks':recurrence,'even_moment_tables':[exact_fourier(2),exact_fourier(3)],
         'small_address':small_address(),'exhaustive_micro_reads':exact_skip_micro(),
         'analytic_read_fixtures':rd,'analytic_address_upper_fixture':addr,
         'analytic_address_lower_fixture':addr_min,'paid_seed_codec':explicit_hamming(),
         'moment_finite_diagnostics':mm,'scope':'synthetic exact/analytical; no RF, no ML; error caps are pointwise'}
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__': main()

