"""Independent spot checks of seven manuscripts, Python 3.11+ and mpmath.
No imports from the authors' project. Numerical root checks are not interval proofs.
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from math import log2, sin, pi, exp, sqrt, log
import mpmath as mp
if not __debug__: raise RuntimeError("Enable Python assertions.")
def syndrome(v):
 y=0
 for i in range(1,8):
  if (v>>(i-1))&1:y^=i
 return y
def flip(v,i):
 return v^(1<<(i-1)) if i else v
for v in range(128):
 errors=[0]*8
 for seed in range(8):
  w=flip(v,seed)
  c=flip(w,syndrome(w))
  assert not syndrome(c)
  diff=v^flip(c,seed)
  assert not diff&(diff-1)
  errors[diff.bit_length()]+=1
 assert errors==[1]*8
f=lambda t: 1+t*log2(t)+(1-t)*log2(1-t)
early=(1+3*f(.35))/4
late=f(.08)/2
assert max(early,late)<.29945 and (f(.035/.58)+3*f(.035/.14))/4>.30933 and f(.035/.58)/2>.33559
assert F(13,140)-F(3,35)*F(61,164)==F(61,328)-F(1,8)==F(5,82)
print('01 PASS 128 x 8 Hamming dither tests. Per-cell risk 1/16. Branch rates', early,late,'and static witness 5/82.')
def gf(a,b):
 y=0
 while b:
  if b&1:y ^= a
  b >>= 1
  a <<= 1
  if a & 256:a ^= 0x11b
 return y
for a in range(1,256):
 assert sorted(gf(a,b) for b in range(256))==list(range(256))
z=[sin(j*pi/5)/.15 for j in (1,2)]
mills=sum(2*exp(-x*x/2)/(x*sqrt(2*pi)) for x in z)
assert mills < .000098
print('02 PASS 255 nonzero multiplication permutations in GF(256). Pentagon Mills bound',mills)
from cmath import exp as cexp
for k in range(2,17):
 for m in range(21):
  pre=[cexp(2j*pi*(m/21+j)/k) for j in range(k)]
  assert abs(sum(pre)/k)<1e-12
  if (k,m)==(2,0):
   assert sum(abs(z.real) for z in pre)==2
print('03 PASS 315 cosine/sine conditional-mean samples. For the two roots +1 and -1 the signed mean is 0, absolute mean 1.')
S=[[(0,)*4,(1,)*4],[x for x in product(range(2),repeat=4) if sum(x[1:])%2==0]]
def risk(rule, periods):
 laws=[]
 for support in S:
  traces=Counter(tuple(rule(x) for x in line) for line in product(support,repeat=periods))
  laws.append({t:F(a,len(support)**periods) for t,a in traces.items()})
 return sum(min(p,laws[1].get(t,0)) for t,p in laws[0].items())/2
assert risk(lambda x:x[1],3)==F(1,2)
def adaptive(x):return (x[1],x[2],x[3] if x[1] else x[0])
for t in [3,6]:
 fixed=[0]*(t+1)
 for b in range(1,t+1):
  opts=[]
  for size in range(1,min(b,4)+1):
   for A in combinations(range(4),size):
    P=[{tuple(x[i] for i in A) for x in bank} for bank in S]
    common=len(P[0]&P[1])
    d=[int(log2(len(q)//common)) for q in P]
    assert max(d)==d[1]==size-1
    opts.append(d[1]+fixed[b-size])
  fixed[b]=max(opts)
 assert F(1,2**(1+fixed[t])) == (F(1,8) if t==3 else F(1,32))
 assert risk(adaptive,t//3)==F(1,2**(1+t))
 print('04 PASS t',t,'fixed optimum',F(1,2**(1+fixed[t])),'adaptive witness',risk(adaptive,t//3))
p=F(1,4);D=1-2*p;T=2*p*(1-p);c=D+D**2/2;U=(1-p)**2;V=p**2+2*p*D/3;epsilon=D**2/4
assert (3*U+V)/(4-epsilon)==F(88,189)
assert 3*p/4-T*c/16==F(177,1024)
assert 3*p/4-T*(4*c-6*epsilon*U)/(16*(4-epsilon))==F(3739,21504)
R=[F(177,1024),F(1419,8192),F(3739,21504),F(11631,65536),F(93,512),F(3,16)]
assert R==sorted(set(R))
for k in range(2,24):
 M=2**k
 assert F(1,M)+(1-F(1,M-1))*(1-F(1,M))==1-F(1,M)
print('05 PASS analytic substitutions for randomized values and strict ordering. For Q=q=N=1 a direct probe attains V1=d without memory.')
mp.mp.dps=75
ln=mp.log
h=lambda x:-x*ln(x)-(1-x)*ln(1-x)
d=mp.findroot(lambda x:h(x)-ln(2)/2,'.11')
def atoms(size):
 for bits in product((0,1),repeat=size):
  a,b=bits[:size//2],bits[size//2:]
  yield sum(bits),sum(x!=all(b) for x in a)+sum(y!=all(a) for y in b)
def score(size,q,r):
 weights=[(i,j,q**i*r**j) for i,j in atoms(size)]
 Z=sum(x[2] for x in weights)
 e=sum(i*w for i,j,w in weights)/(Z*size)
 g=sum(j*w for i,j,w in weights)/(Z*size)
 s=ln(Z)/size-e*ln(q)-g*ln(r)
 return ln(Z)/size,e,g,s
def crossing(q,r,w):
 P=score(2,q,r)
 A=score(4,q,r)
 l,e,g,s=[(1-w)*u+w*v for u,v in zip(P,A)]
 return P[0]-A[0],e-g-d,s-ln(2)/2
q,r,w=mp.findroot(crossing,('.45','.28','.2'))
P=score(2,q,r)
A=score(4,q,r)
g=(1-w)*P[2]+w*A[2]
assert mp.mpf('.06665445259774145192403842')<g<mp.mpf('.06665445259774145192403843')
def one_read(q,r,w):
 P=score(2,q,r)
 e=q*r/(1+q*r)
 return P[0]-ln(1+q*r),(1-w)*(P[1]-P[2])-d,(1-w)*P[3]+w*h(e)-ln(2)/2
q1,r1,w1=mp.findroot(one_read,('.45','.29','.14'))
g1=(1-w1)*score(2,q1,r1)[2]+w1*q1*r1/(1+q1*r1)
assert mp.mpf('.06678697876961001664087342')<g1<mp.mpf('.06678697876961001664087343')
print('R304-I PASS independent P/A enumeration and root solve. q r w gamma gamma1')
for x in (q,r,w,g,g1):print(mp.nstr(x,46))
print('gain, percentage points',mp.nstr(100*(g1-g),25))
probs=[56/64]+[1/64]*8
H=-sum(p*log2(p) for p in probs)
assert H<3 and len(probs)>8 and sum(probs)==1
cost=P[0]-ln(1+q*r)
assert 0<cost<mp.mpf('.001751062')
print('R304-II PASS cap counterexample',len(probs),'symbols, entropy',H,'bits. Bound on kappa',mp.nstr(cost,22))
