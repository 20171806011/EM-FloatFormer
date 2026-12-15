#!/usr/bin/env python3
"""Independent CPU certificate transcribed/rederived from Codex turn math.

No files from the reported ZIP, no solver imports, no floating-point gates.
Gaussian enclosures use rational series and exact grid rounding throughout.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb, isqrt
import json

N=192; qbits=2*N; D=9*comb(N,2); M7=128; M10=1024
assert D==165024
S=10**24

def sqrt_box(n):
    n=F(n)
    p=isqrt((n.numerator*S*S)//n.denominator)
    return F(p,S),F(p+1,S)

def log_box(x,n=64):
    """log(x)=2 sum_{j>=0} z^(2j+1)/(2j+1), z=(x-1)/(x+1)."""
    x=F(x); z=(x-1)/(x+1)
    assert x>0 and abs(z)<1
    s=2*sum((z**(2*j+1)/(2*j+1) for j in range(n)),F())
    tail=2*abs(z)**(2*n+1)/((2*n+1)*(1-z*z))
    return s-tail,s+tail

def atan_box(z,n=60):
    z=F(z)
    a=sum(((-1)**j*z**(2*j+1)/(2*j+1) for j in range(n)),F())
    b=a+(-1)**n*z**(2*n+1)/(2*n+1)
    return min(a,b),max(a,b)

def ceil_on_grid(x,s=S):
    return F(-((-x.numerator*s)//x.denominator),s)

def floor_on_grid(x,s=S):
    return F((x.numerator*s)//x.denominator,s)

A,B=atan_box(F(1,5)),atan_box(F(1,239))
pilo=16*A[0]-4*B[1]; pihi=16*A[1]-4*B[0]
# Machin formula, both numerator and denominator below are proven intervals.
norm_lo,norm_hi=sqrt_box(1/(2*pihi))[0],sqrt_box(1/(2*pilo))[1]

def integral_box(x,n=101):
    x=F(x)
    assert 0<=x<=6 and F(1,n+1)*x*x/2<1
    # Tail magnitude is then decreasing; y_n first omitted.
    term=x
    s=F()
    for j in range(n):
        s+=term
        term=-term*x*x*F(2*j+1,2*(j+1)*(2*j+3))
    return min(s,s+term),max(s,s+term)

def q_interval(xlo,xhi=None):
    xhi=xlo if xhi is None else xhi
    xlo,xhi=floor_on_grid(F(xlo)),ceil_on_grid(F(xhi))
    assert xlo<=xhi
    qlo = F(1,2)-norm_hi*integral_box(xhi)[1]
    qhi = F(1,2)-norm_lo*integral_box(xlo)[0]
    return qlo,qhi

def spectra():
    for n0 in range(N+1):
        aa=4*n0-N
        for n2 in range(N+1-n0):
            n1=N-n0-n2
            bb=2*(n0-n2); cc=n0+n2-n1
            hh=(aa*aa-2*aa-3*N)//2
            kk=hh+3*N//2
            assert aa==bb+cc and aa%4==0 and kk>=0
            yield (n0,n1,n2),aa,bb,cc,hh,kk
spec=list(spectra())
assert len(spec)==18721
C=spec[-1]
assert C==((192,0,0),576,384,192,165024,165312)

def certify10():
    floor=-21548; add=85893356
    res=[]
    for id,a,b,c,t,k in spec:
        value=b*t+74*t+59*(b*b-2*c)+22*(b*c-b)
        resid=value-floor-add*(id==(N,0,0))
        assert resid>=0
        res.append((resid,id))
    masks=0; hist=Counter()
    for S0 in range(512):
        es=[divmod(k,3) for k in range(9) if (S0>>k)&1]
        if all(a==c or b==d for i,(a,b) in enumerate(es) for c,d in es[:i]):
            masks+=1;hist[len(es)]+=1
            assert len(es)<=3 and len({a for a,b in es})+len({b for a,b in es})>=len(es)+1 if es else True
    assert masks==34 and hist=={0:1,1:9,2:18,3:6}
    # 3 sockets per other symbol, each pair-star uses e+1 for e<=3.
    cap= (3*(3*(N-1)))//4+3
    assert cap==432
    p0 = F(98,100)
    coeff=21548+59*384+432
    assert 2*F(add,M10)*p0-coeff>0 # increasing throughout [p0,1]
    A0=F(add,M10)*p0**2-coeff*p0
    assert A0==F(23561787739,640000)
    # Derive candidate cutoffs for h(432), as well as checking Q(3.80), Q(5.16).
    x,y=sqrt_box(80)
    l2=log_box(2); l3=log_box(3)
    L=4*l2[0]+3*l3[0]; U=4*l2[1]+3*l3[1]
    assert (40-L)/x < F(19,5)
    assert (40+U)/x < F(129,25)
    h0=q_interval(F(19,5))[0]+432*q_interval(F(129,25))[0]
    assert h0>F(1,8000)
    g=A0*(1-(1-F(1,8000))**384)/ (384*432)
    assert g>F(10401588149,10**12) > F(1,100)
    return {'spectral_residual_min_exact':min(res)[0],
            'number_tight':sum(v==0 for v,_ in res),
            'tight_example_n0_n1_n2':next(z for v,z in res if v==0),
            'local_masks':masks,'star_size_histogram':dict(hist),'cap':cap,
            'weighted_conflict_exact':str(A0),'h432_rational_lower_decimal':float(h0),
            'joint_contradiction_decimal':float(g)}

def certify7():
    """Different valid (weaker) certificate, all missing constants rederived."""
    c=F(89,40000); T=21; lam=F(21,40)
    muL,muH=sqrt_box(12)
    log2=log_box(2); logfrac=log_box(F(21,32))
    L=5*log2[0]+logfrac[0]; U=5*log2[1]+logfrac[1]
    lower=q_interval(muH-L/(2*muH))[0]+T*q_interval(muH+U/(2*muL))[0]
    assert lower>F(2228428057,10**12)>c
    e=F(1490); w=19*e; rr=F(199,200)
    lin=e*(c-c*c)
    quad=e*c*c/2+(e*c)**2/(4*w)
    v=1-lam*c*qbits
    rlist=[]
    for id,a,b,cc,t,k in spec[:-1]:
        z=k*(1-(1-lam*c*b)**2/(4*lam))-lin*a-quad*a*a
        rlist.append((z,id))
    m0,tight=min(rlist)
    m0=min(F(0),m0)
    # The nonconstant residual was m0*(s - sum_m mean(f_m)^2), not m0*s.
    n0,k0=C[1],C[-1]
    aconst=k0-lin*n0-quad*n0*n0-m0
    G=(aconst-k0*v*v/(4*lam))/M7
    assert G>0
    grad=2*G*rr+v*e/(2*lam)
    S=grad+qbits*c*e
    vcoef=e*T-w-S/2
    scoef=S/2+e*T+96*e*c*c+m0-288
    intercept=(S/2-G*rr*rr-M7*e*e/(4*lam*k0)-e*T
              -e*comb(qbits,2)*c*c/T)
    y=intercept+F(99,100)*scoef
    assert scoef>0 and vcoef>0
    assert y>F(D,100), (str(y),float(y))
    return {'eta':str(e),'young_coefficient':str(w),'tangent_r':str(rr),
            'gaussian_c0_rational_lower_decimal':float(lower),
            'own_residual_exact':str(m0),'tight_n0_n1_n2':tight,
            'own_constant_polynomial_psd':True,
            'C0':str(intercept),'Cs':str(scoef),'Cv':str(vcoef),
            'D_alpha_lower_exact':str(y),'D_alpha_lower':float(y),'alpha_lower':float(y/D),
            'scope':'Alternative independent proof; not the Codex original -16/1656.06 certificate.'}

def explicit_counterexamples():
    # Any original mapping of the 4 symbol alphabet to sign pairs is allowed.
    # GF(4) as 2-bit polynomials modulo x^2+x+1; check the whole signature deck.
    def mul(x,y):
        z=0
        for _ in range(2):
            if y&1:z^=x
            y>>=1
            x<<=1
            if x&4:x^=7
        return z
    def sig(i,a):
        digits=tuple((i>>2*j)&3 for j in range(4))
        return (a,*(mul(a,d) for d in digits))
    sigs={sig(i,a) for i in range(N) for a in (1,2,3)}
    assert len(sigs)==576 and (0,0,0,0,0) not in sigs
    x,y=q_interval(*sqrt_box(24)),q_interval(*sqrt_box(20))
    rr=384*(x[1]+y[1]); cc=384*x[1]+768*y[1]
    assert rr<F(18,10000) and cc<F(34,10000)
    # Independent witness that the generic overlap inequality needs its
    # source-end term. Encode each of 16 words in a unique label, and accept
    # iff the four-bit BSC output is exactly that word.
    actual=4*F(1,100)*F(99,100)**3
    assert actual==F(3881196,100000000)
    t=F(1,2); c=F(3,200) # t is positive; E_y min(1,tL)=p(1+t)
    r=F(99,100)**2;s=r*r;V=(1-r)**2
    assert F(1,100)/F(99,100)<t<F(99,100)/F(1,100)
    assert c==F(1,100)*(1+t) and c*r>F(1,100)*F(99,100)**3
    omitted=4*c*r-c*c*4*s/2-t*(1-s-V)
    restored=omitted-comb(4,2)*c*c/t
    assert restored<actual<omitted
    return {'signature_count':len(sigs),'fixed_branch_union_bound_upper':float(rr),
            'common_noise_union_bound_upper':float(cc),
            'independent_BSC_example':{'c':str(c),'t':str(t),'exact_L':str(actual),
                 'bad_omitted_bound_exact':str(omitted),'bad_omitted_bound':float(omitted),
                 'restored_bound_exact':str(restored),'restored_bound':float(restored)},
            'BSC_scope':'Alternative omission witness, not a replay of the Codex original test/parameters.'}

if __name__=='__main__':
    import os
    if hasattr(os,'sched_getaffinity'):os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    print(json.dumps({'spectral_parameter_pairs':len(spec),'K_min_exact':min(z[-1] for z in spec),
                 '7bit':certify7(),'10bit':certify10(),'counterexamples':explicit_counterexamples()},indent=2,sort_keys=True))
