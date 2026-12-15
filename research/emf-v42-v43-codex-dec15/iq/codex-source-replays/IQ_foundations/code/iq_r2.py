#!/usr/bin/env python3
"""Two captures, marginal risks: eight bits impossible. See sec. 1.11.
Gaussian integral and all spectral comparisons are integer inequalities."""
from fractions import Fraction as F
from iq_bound import S,CL,exp100
from iq_frontier import D,show
import json

def posterior_certificate():
    # 1 - nu = 2 exp(-4) / sqrt(2 pi) / sqrt(8)
    #          times int_0^infty exp(-t^2/16) / cosh(t) dt.
    # Monotone positive integrand, right Riemann sum to 10.
    scale=10**22
    integ=0
    for i in range(1,1001):
        # exp(-i^2/160000) >= exp(-j/100) (1-u/160000).
        j,u=divmod(i*i,1600)
        integ+=(scale*(160000-u)*exp100(-j)[0]*2)//(160000*(exp100(i)[1]+exp100(-i)[1]))
    assert 2829**2>8*10**6
    chi=2*F(exp100(-400)[0],S)*F(CL,S)/F(2829,1000)*F(integ,100*scale)
    assert chi>F(71,10000)
    # nu^j <= .9929^j. The pointwise spectral majorant uses
    # B^2-384I-2C-2H, which is entrywise nonpositive.
    upper=[F(9929,10000)**j for j in range(385)]
    T=10**8
    n=0;worst=None
    for w in range(193):
        a=576-4*w
        t=(a*a-2*a-576)//2
        for j in range(w,2*w+1):
            b=384-2*j
            z=b*b-384-2*(a-b)-2*t
            num=28600000+1850*t+909*z
            delta=num*upper[j].denominator-T*upper[j].numerator
            assert delta>0
            margin=delta*10**12//(T*upper[j].denominator)
            if worst is None or margin<worst[0]:worst=margin,w,j
            n+=1
    assert n==18721
    # AM-GM on clean edges gives <f,Hf> <= D*FA. On noisy edges
    # another AM-GM followed by Holder gives D*FA+288 >= g*r^3/E2.
    E2=F(286,1000)+F(1850,T)*F(D,100)
    r=F(985,1000)
    assert r*r<F(99,100)**3
    labels=(D+288)*r**3/(E2*(F(D,100)+288))
    assert labels>257
    return dict(scope='R2, uniform edit, both error probabilities at most 1%, arbitrary measurable encoders and decoders',
        one_minus_nu_lower=show(chi),upper_nu='0.9929',spectral_pairs=n,
        smallest_margin_trillionths_and_location_w_j=worst,posterior_second_moment_upper=str(E2),
        label_necessary_bound=show(labels),minimum_integer_label_lower=258,fixed_bit_lower=9)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(posterior_certificate(),indent=2,sort_keys=True))
