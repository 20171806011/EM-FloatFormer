#!/usr/bin/env python3
"""A synthetic QPSK query frontier. All bounds use exact integer arithmetic.

Universal converse: old labelled state has at most M values, future branch
may use arbitrary measurable computation on up to R independent captures.
Simultaneous scoring uses independent reference noises and the SAME rule
on each fork, with no query index, feedback, or access to other forks.
Code certificates for the constructions are enumerated over every edit,
not over the 4**192 possible carrier words. See PROOFS.zh.md.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import comb
import json
from iq_bound import S,phi,exp100,lower,upper,uppermul,certified

N=192;D=9*comb(N,2);tau=F(1,100)
def Qhi(i):return F(S-phi(i)[0],S)
def Qlo(i):return F(S-phi(i)[1],S)
def show(q):
    return dict(exact=str(q),lower_decimal=str(q.numerator*10**9//q.denominator).rjust(10,'0')[:-9]+
                '.'+str(q.numerator*10**9//q.denominator).rjust(10,'0')[-9:])

def masks7():
    # Multiplication by x modulo x^7 + x + 1. The 127 nonzero
    # vectors form a single cycle, checked here by direct iteration.
    seq=[1]
    for _ in range(127):seq.append((seq[-1]<<1)^(131 if seq[-1]&64 else 0))
    assert seq[-1]==1 and set(seq[:-1])==set(range(1,128))
    return [(seq[i%127],seq[(i+23)%127])for i in range(N)]

def masks8():
    seq=[1]
    for _ in range(255):seq.append((seq[-1]<<1)^(285 if seq[-1]&128 else 0))
    assert seq[-1]==1 and set(seq[:-1])==set(range(1,256))
    return [(seq[i],seq[(i+65)%255]) for i in range(N)]

def masks10():
    # GF(4)=F2[w]/(w^2+w+1). 5 coordinates, stored in 10 bits.
    # Columns (1, base4 digits of i), with i=0..191.
    twice=(0,2,3,1)
    def times_w(x):return sum(twice[(x>>(2*j))&3]<<(2*j)for j in range(5))
    return [(256+i,times_w(256+i))for i in range(N)]

def edit_audit(cols,bits):
    triples=[(a,b,a^b)for a,b in cols]
    assert len(triples)==N and all(len(set(t))==3 and min(t)>0 and max(t)<2**bits for t in triples)
    cnt=Counter(x for t in triples for x in t)
    hist=Counter(a^b for i,j in combinations(range(N),2)for a,b in product(triples[i],triples[j]))
    assert sum(hist.values())==D
    assert hist[0]==sum(comb(c,2)for c in cnt.values())
    return dict(old_bits=bits,static_column_bits=2*bits*N,
                signatures_by_frequency=Counter(cnt.values()),collision_count=hist[0],
                max_multiplicity=max(hist.values()),edits=D)

def memory_certificate():
    # Probability a true word is accepted r >= .99. Hoffman/Rayleigh
    # gives FA >= ((574/M)*r^2-r)/573. Derivative positive in range.
    true=1-tau
    req=574*true**2/(573*tau+true)
    all_req=574*true
    assert 64<req<=128 and 512<all_req<=1024
    spec=min(((576-4*w)**2-2*(576-4*w)-576)//2 for w in range(N+1))
    assert spec==-288 and 1+D//(-spec)==574
    x7=edit_audit(masks7(),7);x10=edit_audit(masks10(),10)
    assert x7['collision_count']==1034 and x10['collision_count']==0
    assert x10['max_multiplicity']<=288
    # Six old captures per symbol, new allowed five or six repeats.
    # Integer arguments to Q mean hundredths. 2 sqrt(5)>4.47,
    # 2 sqrt(6)>4.89, so these are safe one-sided bounds.
    assert 447**2<20*10**4 and 489**2<24*10**4
    old=384*Qhi(489)
    err=old+384*Qhi(447)
    fa=err+F(x7['collision_count'],D)
    # Reject a new word unless all 384 marginal bit statistics are
    # confident by 0.5 noise standard deviations. The error pattern
    # distribution with this symmetric test is word-independent.
    simultaneous=old+384*Qhi(439)+288*384*Qhi(539)
    assert fa<tau and err<tau and simultaneous<tau
    # A failed bound. No claim this proves impossibility by itself.
    naive5=old+384*Qhi(397)+288*384*Qhi(497)
    assert naive5>tau
    return dict(marginal_lower_labels=str(req),simultaneous_lower_labels=str(all_req),
                spectral_min=spec,marginal_code=x7,simultaneous_code=x10,
                marginal_R5_upper_miss=show(err),marginal_R5_upper_FA=show(fa),
                simultaneous_R6_upper_failure=show(simultaneous),
                R5_simple_union_upper_too_loose=show(naive5))

def three_observation_bound():
    # 384 independent N(0,1) coordinates under true reference.
    # Two top coordinates from distinct symbols, sum >= 6.93, force
    # at least one two-adjacent-edit likelihood ratio >= 1 at R=3.
    m=384
    assert 693**2>48*100**2
    a={i:phi(i)for i in range(150,601)}
    w={i:(lower(x,m-1),upper(y,m-1))for i,(x,y)in a.items()}
    bins={i:max(0,w[i+1][0]-w[i][1])for i in range(150,600)}
    total=0;used=0
    for i in range(150,600):
        for j in range(max(150,693-i),i+1):
            if i!=j:
                p=m*max(0,a[i+1][0]-a[i][1])*bins[j]//S
            else:
                p=lower(a[i+1][0],m)-upper(a[i][1],m)-uppermul(m*(a[i+1][1]-a[i][0]),w[i][1])
            total+=max(0,p)*(m-2)//(m-1);used+=1
    assert total>S//50
    return F(total,S),used

def sensing_certificate():
    z=certified()
    assert F(z['lower_miss_if_false_admit_at_most_1_percent'])>F(251,1000)
    bad,used=three_observation_bound()
    # With conditional independent reference branches, P_success
    # <= exp(-sum of marginal failures) <= 1/(1+sum of failures).
    impossible=1/(1+bad)
    assert impossible<1-tau
    # Standardized score threshold 11/2, nearest alternate shift
    # sqrt(32 R). Allocate a union bound on the true side only for
    # marginal, and on BOTH sides for simultaneous success.
    old=384*Qhi(489)
    assert 1131**2<128*10**4
    miss=old+D*Qhi(550)
    fa=old+Qhi(250)
    joint=old+D*(Qhi(550)+Qhi(581))
    assert max(miss,fa,joint)<tau
    return dict(marginal_R1_miss_lower_at_FA1=z['lower_miss_if_false_admit_at_most_1_percent'],
        simultaneous_R3_max_test_event_lower=show(bad),used_bins=used,
        simultaneous_R3_success_upper=show(impossible),
        marginal_R2_upper_miss=show(miss),marginal_R2_upper_FA=show(fa),
        simultaneous_R4_upper_failure=show(joint),
        old_label_bits_for_upper=384)

def noisy_label_certificate():
    # Conditional on reference magnitudes, posterior label functions on
    # the sign cube. Apply the distance-two spectral bound to the accepted
    # sets in each layer of a posterior probability function.
    assert exp100(400)[1]*18<1000*S # e^-4 / 3 > .006
    v=F(994,1000)
    for w in range(N+1):
        a=576-4*w; lam=F(a*a-2*a-576,2*D)
        assert v**w<=F(47,100)+lam
    second=F(47,100)+2*tau
    area=4*(1-tau-second/F(3,2))**2
    req=574*area/(573*tau+1)
    assert 128<req<256
    # R=4: accept if the incoming checksum lies among candidates obtained
    # by allowing either value of every |Z| < .2 bit. Expected list size
    # is at most (1+Q(3.8))**384. Includes the fully hard-decoded pattern.
    d=edit_audit(masks7(),7)
    old=384*Qhi(489)
    miss=old+384*Qhi(420)
    # A clean hard reference produces the true checksum. On a hard error
    # one uses the largest nonzero multiplicity instead of 1034.
    hard_wrong=384*Qhi(400)
    extra=(1+Qhi(380))**384-1
    # Ceiling the positive list inflation to units of 1e-8 keeps the
    # rational certificate short. No list is truncated online.
    extra=F(-((-extra.numerator*10**8)//extra.denominator),10**8)
    first=d['collision_count'];other=d['max_multiplicity']
    fa=old+(first+(other-first)*hard_wrong+other*extra)/D
    assert miss<tau and fa<tau
    # With one more bit, three repetitions and threshold .63 suffice.
    d8=edit_audit(masks8(),8)
    assert (d8['collision_count'],d8['max_multiplicity'])==(387,652)
    assert 346**2<12*10**4
    first,other=387,652
    extra8=(1+Qhi(283))**384-1
    extra8=F(-((-extra8.numerator*10**8)//extra8.denominator),10**8)
    fa8=old+(first+(other-first)*384*Qhi(346)+other*extra8)/D
    miss8=old+384*Qhi(409)
    assert fa8<tau and miss8<tau
    # With a linear checksum the potentially exponential list can be
    # represented exactly as a span of at most seven binary columns.
    return dict(R2_memory_lower_labels=show(req),posterior_l2_upper=str(second),
                layer_norm_squared_lower=str(area),R4_seven_bit_upper_miss=show(miss),
                R4_seven_bit_upper_FA=show(fa),extra_list_upper=str(extra),
                R3_eight_bit_upper_FA=show(fa8),R3_eight_bit_upper_miss=show(miss8),
                R3_eight_bit_code=d8,extra_list_upper_R3=str(extra8))
    
def dual_certificate():
    # Hypercube Walsh eigenvalues of B, C, A=B+C (single bit,
    # opposite symbol, any one symbol) and H (any two symbols).
    coeff={}
    for w in range(N+1):
        for r in range(w,2*w+1):
            a=3*N-4*w;b=2*N-2*r;c=a-b
            t=(a*a-2*a-3*N)//2
            q=b*t+74*t+59*(b*b-2*c)+22*(b*c-b)
            coeff[w,r]=q
    least=min(v for k,v in coeff.items()if k!=(0,0))
    assert least==-21548 and coeff[0,0]-least==85893356
    # At each clean word y a distance-two independent code can cover
    # at most two Gray neighbors. Vertices of edit pairs are (position,
    # change). For a fixed y, independent pairs form disjoint stars
    # with <=3 edges. Check all masks of the local 3 by 3 incidence graph.
    largest=0;valid=0
    for mask in range(1<<9):
        es=[divmod(i,3)for i in range(9)if mask>>i&1]
        if any(a!=c and b!=d for (a,b),(c,d) in combinations(es,2)):continue
        valid+=1;largest=max(largest,len(es))
        if es:assert len({x for x,y in es})==1 or len({y for x,y in es})==1
    assert largest==3
    bound=3*3*N//4
    assert bound==432
    # At success .99, retaining roots whose conditional simultaneous
    # success exceeds 1/2 preserves weight >=.98.
    p=F(98,100)
    coefficient=21548+59*384+432
    assert 2*85893356*p/1024>coefficient
    inc=85893356*p*p/1024-coefficient*p
    assert inc>36815
    # Single-bit alternative LR for R=5 = exp(sqrt(80) Z - 40).
    # Above 3.80, 432 LR >=1. Below 3.79, 432 LR <=1.
    # sqrt(80) in (8.944,8.945) gives conservative exponent tests.
    assert 8944**2<80*1000**2<8945**2
    assert 8944*380>=3398000 and 8945*379<=3391000
    assert exp100(602)[1]<432*S<exp100(609)[0]
    assert 895-379==516
    h=Qlo(380)+432*Qlo(516)
    assert h>F(1,8000)
    # Chord of the single-coordinate overlap followed by the chord
    # of 1-prod(1-overlap_i) on total weight [0,384*432].
    floor=(1-(1-F(1,8000))**384)*inc/(384*432)
    assert floor>F(103,10000)>tau
    return dict(eigenvalue_pairs=len(coeff),nonconstant_min=least,constant_minus_min=coeff[0,0]-least,
        min_locations=[k for k,v in coeff.items()if v==least],valid_local_incidence_masks=valid,
        max_distance2_independent_neighbors=bound,
        incidence_lower=show(inc),overlap_lower=show(h),
        contradiction_if_success_ge_99='weighted failure would strictly exceed 0.0103',
        certified_conditional_lower_nano=floor.numerator*10**9//floor.denominator,
        caveat='This last bound is conditional on the success assumption, not an unconditional risk estimate.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(dict(scope='192-symbol ideal QPSK population, 0 dB, six independent old captures',
        memory=memory_certificate(),reference=sensing_certificate(),joint=dual_certificate(),
        marginal_trade=noisy_label_certificate()),
        sort_keys=True,indent=2))
