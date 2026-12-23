from itertools import product
from fractions import Fraction as F
from collections import defaultdict
import json
def q(code,ternary=False,wrong=False,raw=False):
    d=defaultdict(lambda:[F(0),F(0)])
    a,p=(F(3,4),F(1,8)) if ternary else (F(1),F(0))
    for x in product((0,1),repeat=9):
        for t,z in product(range(9),range(2)):
            y=x[t]^z
            law=[(None,1-a)]
            law+=([(0,a/2),(1,a/2)] if wrong else [(z,a*(1-p)),(z^1,a*p)])
            for m,wt in law:
                d[(x if raw else code(x),t,m)][y]+=wt
    return F(1,2)-sum(min(v) for v in d.values())/(512*18)
def main():
    tribes=lambda x:int(any(x[j] and x[j+1] for j in (0,2,4,6)))
    sample=lambda x:x[-1]
    raw=[q(c) for c in (sample,tribes)]
    assert raw==[F(1,18),F(3,32)]
    qualified=[q(c,True) for c in (sample,tribes)]
    assert qualified==[F(9,16)*r for r in raw]
    wrong=[q(c,True,True) for c in (sample,tribes)]
    assert wrong==[0,0] and q(tribes,True,True,True)==0
    return dict(final_archive_bits=1,unsigned_advantages=raw,matched_advantages=qualified,
      wrong_root_advantages=wrong,delivery='3/4',flip='1/8',matched_multiplier='9/16')
if __name__=='__main__':print(json.dumps(main(),default=str,indent=2,sort_keys=True))
