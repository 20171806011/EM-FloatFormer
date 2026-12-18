from fractions import Fraction as F
import json
s=F(1,32);p=F(1,4);H=288;W=256
def cdf(n,k,p):
    x=(1-p)**n; total=x
    for j in range(k):
        x*=F(n-j,j+1)*p/(1-p)
        total+=x
    return total
def simulate(shift,aided,stale=False):
    x=[F(1),F(0),F(0),F(0)]
    bad=trials=junk=F(0)
    for tick in range(H):
        v=F(1,2) if shift and tick<W and not stale else s
        high_prob=1-p if shift else p
        wrong=sum(x[:2] if shift else x[2:])
        bad+=p+(1-2*p)*wrong
        output=[F(0)]*4
        for i in range(4):
            for direction,prob in ((1,high_prob),(-1,1-high_prob)):
                dest=i+direction
                w=x[i]*prob
                if dest<0 or dest>3:
                    output[i]+=w
                elif i in (0,3):
                    if aided:
                        unguided=s/4
                        offered=(1-unguided)/2
                        trials+=w*offered
                        if not(shift and tick<W and not stale):
                            junk+=w*offered*v
                        gate=unguided+offered*v
                    else: gate=s
                    output[dest]+=w*gate
                    output[i]+=w*(1-gate)
                else:
                    output[dest]+=w
        assert sum(output)==1
        x=output
    reserve=F(2*H,1024) if aided else 0
    offers=F(H,512) if aided else 0
    reset=F(1,4)
    total=bad+trials/128+junk/32+reserve+offers+reset
    return dict(scored_loss=bad,actual_marks=trials,unnecessary_acceptances=junk,
                rollback_reserve=reserve,offer_price=offers,authenticated_reset=reset,total=total)
def main():
    base={i:simulate(i,False) for i in (0,1)}
    package={i:simulate(i,True) for i in (0,1)}
    neg=simulate(1,True,True)
    gain=[base[i]['total']-package[i]['total'] for i in (0,1)]
    stale_gain=base[1]['total']-neg['total']
    assert gain[0]<0<gain[1] and stale_gain<0
    delta=(gain[0]+gain[1])/2
    pi=cdf(4096,160,s)*(1-cdf(128,47,F(1,2)))
    Q=F(20*4096,4096)+F(20*128,128)
    r=pi*delta
    assert delta>0 and r>0
    ratio=Q/r
    k=-(-ratio.numerator//ratio.denominator)-1
    nplus=ratio.numerator//ratio.denominator+1
    for n in range(1,65):
        rr=r*n if n<=k else Q+r*k
        opt=min(r*n,Q)
        assert rr<=2*opt
    return dict(baseline=base,aided=package,stale=neg,gain_by_episode=gain,stale_gain=stale_gain,
       known_half_shift_net_gain=float(delta),pass_good=float(pi),cert_cost=Q,
       first_strict_known_profitable_N=nplus,unknown_N_rent_k=k,
       break_even_shift_frequency=float(-gain[0]/(gain[1]-gain[0])),
       conditional_mark_purchase_cap=F(1,2), expected_independently_verified_resets_per_episode=1)
if __name__=='__main__':print(json.dumps(main(),default=str,indent=2,sort_keys=True))
