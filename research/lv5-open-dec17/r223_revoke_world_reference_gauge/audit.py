from fractions import Fraction as F
from itertools import product
import random,math,json
def main():
    c,s=F(24,25),F(7,25)
    amp=lambda D,G,a,b:1+(a*c+(-1)**(D^G)*b*s)**2
    for a,b in [(1,0),(0,1),(F(3,5),F(4,5)),(F(4,5),-F(3,5))]:
        assert amp(0,0,a,b)==amp(1,1,a,b) and amp(0,1,a,b)==amp(1,0,a,b)
    assert c*c+s*s==1
    plus,minus=1+(c+s)**2/2,1+(c-s)**2/2
    assert plus-minus==2*c*s
    rng=random.Random(223);n=8192
    def mark(v): return sum(abs(rng.gauss(0,math.sqrt(v)))>1 for _ in range(n))/n
    def chance(v): return math.erfc((2*float(v))**-.5)
    threshold=(chance(plus)+chance(minus))/2
    out=[]
    for D,G in product(range(2),repeat=2):
        cheap=mark(minus if D^G else plus)
        anchored=mark(minus if D else plus)
        predD=int(anchored<threshold);predG=predD^int(cheap<threshold)
        assert (predD,predG)==(D,G)
        out.append(dict(world=[D,G],cheap=cheap,physical_frame=anchored))
    return dict(exact_tilt_variances=[plus,minus],tested=out,missing_anchor='HOLD_NO_COVERAGE',
        co_reflected_control='INDISTINGUISHABLE_PARITY_ONLY',attempts_per_route=n)
if __name__=='__main__':print(json.dumps(main(),default=str,indent=2,sort_keys=True))
