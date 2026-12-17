from fractions import Fraction as F
from collections import Counter
from math import ceil
import json
def logsmall(x,terms=26):
    z=(x-1)/(x+1) # x in [1,2]
    low=2*sum(z**(2*j+1)/F(2*j+1) for j in range(terms))
    rest=2*z**(2*terms+1)/F(2*terms+1)/(1-z*z)
    return low,low+rest
ln2lo,ln2hi=logsmall(F(2))
def log2iv(x):
    k=0
    while x<1: x*=2; k-=1
    while x>=2: x/=2; k+=1
    a,b=logsmall(x)
    return k+a/ln2hi,k+b/ln2lo
def ent(ps):
    a=b=F(0)
    for x,m in ps:
        if not x: continue
        lo,hi=log2iv(x)
        a-=m*x*hi; b-=m*x*lo
    return a,b
def hh(x): return ent(((x,1),(1-x,1)))
def entropycombo(d):
    h=hh(d)
    c=[hh(p+d-2*p*d) for p in (F(1,16),F(3,8))]
    c=tuple((a+b)/2 for a,b in zip(*c))
    return [1-h[1],1-h[0]],[c[0]-h[1],c[1]-h[0]],[1+c[0]-2*h[1],1+c[1]-2*h[0]]
def fmt(iv):
    assert iv[1]-iv[0]<F(1,10**15)
    return round(float(sum(iv)/2),10)
r,s,k=entropycombo(F(39,500))
assert r[1]<F(61,100) and s[1]<F(38,100)
r08,s08,k08=entropycombo(F(2,25))
assert k08[1]<F(1)<2*r08[0]

n=15; D=32**n; N=1<<n
def syn(x):
    z=0
    for i in range(n):
        if x>>i&1: z^=i+1
    return z
sy=[syn(x) for x in range(N)]
def C(x):
    w=sy[x]
    return x^(1<<(w-1) if w else 0)
assert sum((x^C(x)).bit_count() for x in range(N))==N*15//16
ww=[7**j*25**(n-j) for j in range(n+1)]
hist=[]
for s0 in range(16):
    e0=(1<<(s0-1) if s0 else 0)
    p=Counter()
    for e in range(N):
        p[C(e^e0)]+=ww[e.bit_count()]
    assert len(p)==2048 and sum(p.values())==D
    hist.append(Counter(p.values()))
assert all(x==hist[1] for x in hist[1:])
E=[ent((F(x,D),count) for x,count in h.items()) for h in hist[:2]]
S=tuple((E[0][j]+15*E[1][j])/16 for j in (0,1))
assert S[1]<F(413,50)
assert F(32,7)**15 < 2**34
g=300000
assert 2*g*F(3,25)**2/34**2>7
assert F(27,10)**7>1000 and F(65,24)>F(27,10)
assert 2**int(g*F(3,25))>10000
assert F(1,16)+2*(F(1,1000)+F(1,10000))<F(13,200)
sepi=hh(F(13,200))
sep=[2-2*sepi[1],2-2*sepi[0]]
assert sep[0]>F(13,10)
print(json.dumps({'R140_D_08_joint_upper':fmt(k08),
 'R140_D_08_separate_lower':fmt([2*r08[0],2*r08[1]]),
 'Hamming_q15_r11_conditional_entropy':fmt(S),
 'Hamming_entropy_classes':[len(h) for h in hist[:2]],
 'Hamming_outer_inner_blocks':g,'Hamming_finite_upper_rate':'13/10',
 'Hamming_finite_target_D':'13/200','Hamming_separate_lower':fmt(sep),
 'Hamming_outer_existence_only':True},indent=2))
