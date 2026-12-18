import itertools,math,json
from collections import Counter
from fractions import Fraction
h=Counter()
for tape in itertools.product(range(2),repeat=4):
    left=7
    n=0
    for flag in tape:
        if left<3: break
        left-=1
        if flag:
            left-=2
            n+=1
    cap=max(m for m in range(3) if sum(tape[:min(4,7-2*m)])>=m)
    assert n==cap
    h[n]+=1
def e(m):
    return sum((Fraction(int(2*j<m))+Fraction(int(2*j==m),2))*math.comb(m,j)*Fraction(3,4)**j*Fraction(1,4)**(m-j) for j in range(m+1))
risk=sum(Fraction(h[m],16)*e(m) for m in h)
assert [h[m] for m in range(3)]==[1,7,8] and risk==Fraction(17,64)
print(json.dumps(dict(error=str(risk),hist=[h[m] for m in range(3)]),sort_keys=True))
