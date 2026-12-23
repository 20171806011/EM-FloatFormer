import json
from collections import Counter
from fractions import Fraction as F
from itertools import product
from decimal import Decimal,localcontext
from math import comb
r,c=4,2
maps=list(product(range(1<<c),repeat=r))
def ev(A,x):
    y=0
    for i,a in enumerate(A):
        if x>>i&1:y^=a
    return y
def chi(x,y,z):return (-1)**(((x|(y<<r))&z).bit_count()&1)
corr={}
for x,y in product(range(1<<r),range(1<<c)):
    # Installed graph is zero; sign selected by legal readout only for y=0.
    corr[x,y]=F(sum(chi(x,y,z)*(chi(x,0,z) if y==0 else (-1 if z&1<<(r+c) else 1))
                    for z in range(1<<(r+c+1))),1<<(r+c+1))
    assert corr[x,y]==int(y==0)
hist=Counter()
for A in maps:
    bias=sum(corr[x,ev(A,x)] for x in range(1<<r))/(1<<r)
    rank=len({ev(A,x) for x in range(1<<r)}).bit_length()-1
    assert bias==F(1,2**rank)
    hist[str((1-bias)/2)]+=1
assert hist=={'0':1,'1/4':45,'3/8':210}
def run(A,replay=None):
    known={0:0}; timestamps=[]; path=[]; state=0
    for j in range(9):
        x=(3*j+state)%16;y=(j+3*state)%4
        a=ev(A,x)==y if replay is None else (known[x]==y if x in known else j in replay)
        if a and x not in known:
            known.update({k^x:v^y for k,v in tuple(known.items())})
            timestamps.append(j)
        path.append((x,y,a))
        state=(state*3+int(a)+j)%13
    return tuple(path),tuple(timestamps)
leaves={}
for A in maps:
    path,marks=run(A)
    assert run(None,marks)[0]==path
    leaves[path]=len(marks)
for j in range(r+1):
    assert sum(v==j for v in leaves.values())<=comb(9,j)
r,c,q,B=8,12,2,32
rho,beta,t=F(3,4),F(3,8),F(3,16)
g=(beta-t)/(1-t)
k=max([0]+[i for i in range(1,r+1) if 2**(i-1)<=g*2**(r-1)])
D=sum(comb(B,j) for j in range(q+1))
L=4*F(D)/(g*t*t*2**r)
assert k==5 and L<=2**(c-1)
cg=(rho-beta)/(1-beta)
with localcontext() as ctx:
    ctx.prec=50
    T=int(2**(c-1)*(k*Decimal(2).ln()+(Decimal(cg.numerator)/cg.denominator).ln()))+1
assert T>6000
print(json.dumps(dict(graph_errors=hist,adaptive_maps=len(maps),adaptive_leaves=len(leaves),
    raw_sign_checks=2**(2*(4+2)+1),k=k,L=str(L),required_good_fraction=str(cg),
    membership_certified_lower=T,aligned_upper=r),indent=2))
