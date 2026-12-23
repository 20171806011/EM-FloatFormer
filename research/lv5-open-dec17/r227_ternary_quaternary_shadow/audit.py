from itertools import product
from fractions import Fraction as F
import json
def machine(x,k,b,m,outer):
    # A: candidate all-one, D: current clause dead, I: inner OR succeeded, F: outer AND failed.
    s='A'
    for i,z in enumerate(x[:k*b*m]):
        if s=='A' and not z:s='D'
        if (i+1)%k==0:
            if s=='A':s='I'
            if s=='D':s='A'
        if outer and (i+1)%(k*b)==0:
            if s=='A':s='F'
            elif s=='I' and (i+1)<k*b*m:s='A'
    return s=='I'
def check(k,b,m,left,outer):
    n=k*b*m+left
    c=[0]*n
    for x in product((0,1),repeat=n):
        truths=[any(all(x[(i*b+j)*k:(i*b+j+1)*k]) for j in range(b)) for i in range(m)]
        f=all(truths) if outer else truths[0]
        assert machine(x,k,b,m,outer)==f
        for i,a in enumerate(x):c[i]+=(2*a-1)*(2*f-1)
    p=F(1,2**k);q=(1-p)**b
    opt=F(2*m*b*k)*p*(1-p)**(b-1)*(1-q)**(m-1)
    assert sum(map(abs,c))/F(2**n)==opt and all(v==0 for v in c[k*b*m:])
    return dict(n=n,total_signed_singletons=str(opt),query_advantage=str(opt/(2*n)),suffix=left)
def main():return [check(2,4,1,1,False),check(2,2,3,1,True)]
if __name__=='__main__':print(json.dumps(main(),sort_keys=True,indent=2))
