from fractions import Fraction as F
from itertools import product
import json
S=None
B=2
C = {'a': ((2,0),(2,2)), 'b':((0,0),(0,0)), 'c':((1,1),(1,1))}
def prob(a,r,i):
    p={'a':F(1,2),'b':F(3,5),'c':F(4,5)}[a]
    return p if r==i else 1-p
def word(t):
    if t is None: yield (); return
    a,*kids=t
    for y,k in enumerate(kids):
        for w in word(k): yield ((a,y),)+w
def add(w,i):return sum(C[a][y][i] for a,y in w)
def corner(t):return tuple(B-max(add(w,i) for w in word(t)) for i in range(2))
def probword(w,i):
    p=F(1)
    for a,y in w:p*=prob(a,y,i)
    return p
def err(t):
    return 1-sum(max(probword(w,i)/2 for i in range(2)) for w in word(t))
menu=[S,('a',S,S),('b',S,S),('c',S,S),('b',('c',S,S),S)]
v,w=(1,0),(0,1)
safe=lambda t,x:all(a<=b for a,b in zip(x,corner(t)))
signatures=[[safe(t,u) for t in menu] for u in (v,w)]
assert signatures==[[True,False,True,True,True]]*2
branch=[all(u[i]+C['a'][0][i]<=B for i in range(2)) for u in (v,w)]
assert branch==[False,True]
assert [err(t) for t in menu]==[F(1,2),F(1,2),F(2,5),F(1,5),F(3,10)]
def settlement(corr):
    joint={(i,s,r):F(1,2)*(corr if i==s else 1-corr)*(F(2,3) if r==i else F(1,3))
           for i,s,r in product(range(2),repeat=3)}
    assert sum(joint.values())==1
    assert all(sum(joint[i,s,r] for i,r in product(range(2),repeat=2))==F(1,2) for s in range(2))
    assert all(max(s for (j,s,r),p in joint.items() if j==i and p)>0 for i in range(2))
    unobserved=1-sum(max(sum(joint[i,s,r] for s in range(2)) for i in range(2)) for r in range(2))
    observed=[1-2*sum(max(joint[i,s,r] for i in range(2)) for r in range(2)) for s in range(2)]
    return [str(unobserved),*[str(x) for x in observed]]
assert settlement(F(3,4))==['1/3','1/4','1/4']
assert settlement(F(1,2))==['1/3','1/3','1/3']
print(json.dumps(dict(corners=[corner(t) for t in menu],signatures=signatures,word_a0=branch,
              menu_error=[str(err(t)) for t in menu],settlement_A=settlement(F(3,4)),
              settlement_B=settlement(F(1,2))),sort_keys=True))
