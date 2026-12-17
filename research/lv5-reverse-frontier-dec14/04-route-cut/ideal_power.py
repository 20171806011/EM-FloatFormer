"""Supplement after locking: exact upper bound on scripted gate miss probability.
No sample data, no float arithmetic. This is a model implication, not calibration.
"""
from fractions import Fraction as F
from math import ceil, floor
from itertools import product
from collections import Counter

N = 16384
DEN = 10**15


def bound(mgf, w, cutoff):
    # P(S >= k) for w>1, P(S <= k) for 0<w<1.
    # Use integers to avoid rounding and unnecessary gcd on large powers.
    assert w > 0 and w != 1 and cutoff >= 0
    n = mgf.numerator**N * w.denominator**cutoff
    d = mgf.denominator**N * w.numerator**cutoff
    return min(DEN,(n*DEN+d-1)//d)


def paired():
    # T correct iff et=0; PLAY chooses retained P. r,p,z and noisy cover d
    # are unconditionally independent fair. d already includes the cover flip.
    mass = Counter()
    for r,p,z,d,et,ez in product((0,1),repeat=6):
        v = (z^ez,d) if r==0 else (d,z^ez)
        e = (v[p]!=z)-(v[r^et]!=z)
        mass[e] += F(15**(2-et-ez),16*16*16)
    assert mass == {-1:F(15,512),0:F(384,512),1:F(113,512)}
    w = F(4,5)
    return bound(sum(m*w**y for y,m in mass.items()),w,floor(N*2*F(74,1000)))


def tails(px,pz,low,high):
    def estimate(w,k):
        return bound((1-px+px*w)*(1-pz+pz*w),w,k)
    # Rational tilt, not an optimization over held-out outcomes.
    return estimate(F(93,100),floor(2*N*low)),estimate(F(107,100),ceil(2*N*high))


def main():
    print('Supplementary ideal iid power bound in units 10^-15, outward rounded.')
    total = 0
    for age in (1,6):
        ef = F(9,32) - F(49,256)*F(3,4)**age
        for arm in ('FULL','CUT','FIX','DROP','FRESH','PLAY','SWAP','ZERO'):
            x = F(1,2) if arm=='DROP' else F(1,16)
            z = ef if arm in ('FULL','DROP') else F(23,256) if arm=='FRESH' else F(9,32)
            avg = (x+z)/2
            # Include endpoint as failure conservatively even if tie is legal.
            low,high = avg-F(1,50), avg+F(1,50)
            if arm!='DROP':
                if arm=='FRESH' or (arm=='FULL' and age==1):
                    high = min(high,F(1,8)-F(17,1000))
                else:
                    low = max(low,F(1,8)+F(17,1000))
            assert low<avg<high
            left,right = tails(x,z,low,high)
            total += left+right
            print(age,arm,'lower miss',left,'upper miss',right)
        paired_bound = paired()
        print(age,'PLAY-FRESH miss',paired_bound)
        total += paired_bound
    print('Union miss <=', total, '/',DEN)
    print('No hardware, invalid-trial or source drift probability is included.')


if __name__=='__main__':
    main()
