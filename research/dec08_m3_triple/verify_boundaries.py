"""Exercise physical boundaries and periodic seams of the direct encoder."""
from decimal import Decimal as D, ROUND_CEILING, getcontext
import json

from verify_codec import Codec, floor, inverse_f

getcontext().prec = 90


def review(n):
    c=Codec(n)
    high=D(2).ln()
    checked=0
    maxerr=D(0)
    z_hi_words=set()
    fields = [set(),set(),set()]
    # Exact source boundaries and points just to either side of internal anchor
    # cuts. The actual sensor and target use exp(s) evaluated independently.
    eps=c.r/4096
    us=[D(1),D(1)+eps,2+high-eps,2+high]
    us += [1+i*c.H+off for i in (3,509) for off in (-eps,D(0),eps)]
    zs=[D(0),eps,1-eps,D(1)] + [i*c.H+off for i in (4,63) for off in (-eps,D(0),eps)]
    for u in us:
        ss=max(D(0),min(high,inverse_f(u)))
        actual_u=ss+ss.exp()
        i=floor((actual_u-1)/c.H)
        _,_,d=c.anchor(i)
        # First and high wrap seams in scaled Dv; include the physical endpoints.
        vs=[D(0),eps,high-eps,high]
        for k in (1, floor(high*d/(2*c.T))):
            vs.extend([(k*c.T+off)/d for off in (-eps,D(0),eps)])
        for z in zs:
            for v in vs:
                assert 0<=ss<=high and 0<=v<=high and 0<=z<=1
                word=c.encode(ss,v,z)
                ia,ja,ql,qp,qw,rx,ry,rz=word
                assert ia==i and ja==floor(z/c.H)
                assert 0<=ia<=floor((1+high)/c.H)
                assert 0<=ja<=floor(1/c.H)
                assert -8<=ql<=7 and -800*c.K<=qp<=12800*c.K-1 and -1<=qw<=3
                assert 0<=rx<(c.g/c.fine).to_integral_value(rounding=ROUND_CEILING)
                assert 0<=rz<(c.delta/c.fine).to_integral_value(rounding=ROUND_CEILING)
                assert 0<=ry<=1535
                for g, x in zip(fields,(ql,qp,qw)):
                    g.add((x>0)-(x<0))
                if z==1:
                    z_hi_words.add(ja)
                for idx,t in enumerate((D(0),c.sigma,D(1))):
                    for noise in (-c.B,c.B):
                        calls=[]
                        def observe(a):
                            calls.append(a)
                            return v-a*ss+noise
                        y=c.decode(word,idx,observe)
                        assert calls==[(D(0),c.d,D(1))[idx]] and -3<=y<=1
                        er=abs(y-(z-t*actual_u))/c.r
                        assert er<=1/D(64)+D('1e-45'), (er,word)
                        maxerr=max(maxerr,er)
                        checked+=1
    return {"r":f"2^-{n}","query_noise_cases":checked,
            "z_upper_endpoint_single_anchor":len(z_hi_words)==1,
            "quotient_signs":[sorted(v) for v in fields],
            "max_abs_error_over_r":format(maxerr,".12f")}


if __name__ == "__main__":
    print(json.dumps([review(n) for n in (88, 96)], indent=2, sort_keys=True))
