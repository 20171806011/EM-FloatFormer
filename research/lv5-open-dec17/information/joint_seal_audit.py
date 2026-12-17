from itertools import product,combinations
from collections import Counter
import json
G=[(1,2,1,3),(1,1,3,2),(2,3,3,3),(1,3,2,1)]
gray=[0,1,3,2]
def check(a):return tuple(sum(v*g[i] for v,g in zip(a,G))%4 for i in range(4))
def w(u):return sum(min(x,4-x) for x in u)
def pack(u):return sum(gray[x]<<(2*i) for i,x in enumerate(u))
def col(u):
 a=u[:4];b=u[4:];z=check(a)
 return tuple((i-j)%4 for i,j in zip(b,z))
C=[a+check(a) for a in product(range(4),repeat=4)]
hist=Counter(map(w,C))
assert min(v for v in hist if v)>0 and min(v for v in hist if v)==6
assert Counter(col(u) for u in product(range(4),repeat=8))=={u:256 for u in product(range(4),repeat=4)}
S=list(map(pack,C))
worlds=0
for J in combinations(range(16),5):
 m=((1<<16)-1)^sum(1<<j for j in J)
 assert len({v&m for v in S})==256
 worlds+=1
def gf(a,b):
 s=0
 while b:
  if b&1:s^=a
  b>>=1;a<<=1
  if a&16:a^=0b10011
 return s
cols=[0x100|a|(gf(gf(a,a),a)<<4) for a in range(1,16)]+[0x100]
def syn(v):
 s=0
 for i,c in enumerate(cols):
  if v>>i&1:s^=c
 return s
L=Counter(v.bit_count() for v in range(1<<16) if syn(v)==0)
assert sum(L.values())==128 and min(k for k in L if k)==6
def sp(G):
 V={0}
 for u in G:V|={v^u for v in V}
 return frozenset(V)
sub=set(sp(J) for j in range(4) for J in combinations(range(1,8),j))
checks=0
for U,V in product(sub,repeat=2):
 d=max(len(U),len(V)).bit_length()-1
 assert max(len(K) for K in sub if (K&(U|V))=={0})==1<<(3-d)
 checks+=1
print(json.dumps(dict(lee=hist,possible_worlds=worlds,linear_weights=L,two_world_pairs=checks),sort_keys=True))
