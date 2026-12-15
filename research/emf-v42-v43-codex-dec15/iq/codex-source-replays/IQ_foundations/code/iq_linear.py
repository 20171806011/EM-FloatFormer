#!/usr/bin/env python3
"""R=3, 7 old bits: converse for every binary affine encoder of the
clean old Gray bits, arbitrary nonlinear reference readout and independent
mixtures. A noisy hard-decision linear syndrome is covered by simulation.
The independent iq_nonlinear.py certificate covers nonlinear encoders.
"""
from fractions import Fraction as F
import json
from iq_bound import S,exp100
from iq_frontier import Qhi,Qlo,D

def audit():
    # mu=sqrt(12), a=log(49)/(2mu), nu=E[min(1,50 posterior_bit_error)].
    assert 3464**2<12*10**6<3465**2
    assert 2*3465*560<3890000 and 2*3464*565>3910000
    assert exp100(389)[1]<49*S<exp100(391)[0]
    assert 3465-560<=2910 and 3465+565<=4030
    assert 3464-565>=2890 and 3464+560>=4020
    assert Qlo(291)+49*Qlo(403)>F(317,100000)
    assert Qhi(289)+49*Qhi(402)<F(35,10000)
    q=F(271,10**6)
    assert Qhi(346)<q
    assert (1-q)**383>F(9,10)
    assert ((1+2*q)**384-1)/49<F(5,1000)
    # For K=60000, combine the list lower bound with edit multiplicities:
    # D*FA + K*miss >= c + min(2294-c,(K-c)/49) * Z(c,b).
    # b=# zero single-symbol signatures; c=# zero two-edit signatures.
    # Outside c<2294, the term c*(1-miss) alone already suffices.
    K=60000;den=10**8
    assert F(575*575,128)-F(577,2)>2294
    best=None;n=0
    for b in range(577):
        # From 2c+577 >= (b-1)^2 + (576-b)^2/127.
        c0=max(0,(127*((b-1)**2-577)+(576-b)**2+253)//254)
        for c in range(c0,2294):
            assert 127*(2*c+577-(b-1)**2)>=(576-b)**2
            assert b<=384
            Z=-500000+(384-b)*285300-(b+c)*1225
            # Z/1e8 = -.005 + (384-b)*.9*.00317 - (c+b)*.0035^2
            h49=min(49*(2294-c),K-c)
            lhs49=49*den*c+h49*Z
            if best is None or lhs49<best[0]:best=(lhs49,b,c)
            n+=1
    val=F(best[0],49*den)
    assert val>2262 and F(D+K,100)<2251
    assert n==51228
    return dict(scope='R3, 7 bits, binary affine old encoder and mixtures, every measurable reference test',
                integer_relaxation_cases=n,lowest_relaxed_b_c=best[1:],
                lower_D_times_FA_plus_K_times_miss=str(val),K=K,D=D,
                maximum_if_both_meet_one_percent=str(F(D+K,100)),
                lower_FA_if_miss_le_one_percent=str((val-F(K,100))/D),
                does_not_cover_nonlinear_old_encoder=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(audit(),indent=2,sort_keys=True))
