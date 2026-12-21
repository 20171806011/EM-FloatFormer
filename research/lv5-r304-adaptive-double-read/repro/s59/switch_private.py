from fractions import Fraction as F
from itertools import product
if not __debug__:raise RuntimeError('assertions required')
Q,q=map(F,('.452635694306432','.452635694308432'))
R,r=map(F,('.283617917258245','.283617917258445'))
c,C=map(F,('1.1303531785','1.1303531790'))
assert c*c<1+Q**2+2*Q*R**2<1+q*q+2*q*r*r<C*C
def bit(x,j):return x>>j&1
def mass(x,g,z,f,k,w,b=None,lo=True):
    u,v,t=(Q,R,C)if lo else(q,r,c)
    assert x in (0,1) and 0<=g<2**(k+w) and 0<=z<2**w
    total=0
    for y in range(z<<k,(z+1)<<k):
        e=(y^g).bit_count()+(x^bit(f,y) if f>=0 else 0)+(x^b if b is not None else 0)
        total+=u**(x+y.bit_count())*v**e/t**(k+w+(f>=0))
    return total
def score(row,x,g,z,f):
    op,*a=row
    if op=='rw':
        ((s,),k,t),xs,gs=a[0]
        w=int(s==2)
        assert 0<=s<=2 and 0<=k<=1 and t in range(-1,1<<(1<<(k+w)))
        assert len(xs)==len(gs)==1+(t>=0) and all(y in (0,1)for y in xs)
        if not w and z!=s:return 0
        return sum(mass(y,gs[y][g],z*w,t,k,w) for y,j in enumerate(xs) if j==x)
    if (x,g)!=tuple(a[:2]):return 0
    if op=='obs':
        return mass(x,a[2],z,f,1,1)-mass(x,g,z,f,1,1,lo=False)
    assert op=='odds' and a[2] in (0,1) and a[3]==0
    return R if z==a[2] else -1
data=[[8,0,[[875168837,['odds',0,2,1,0]],[1890558642,['obs',0,3,2]],[255042671,['obs',1,1,3]],[6913420225,['obs',1,2,3]],[1221650929,['rw',[[[0],0,-1],[0],[[0,0,0,0]]]]],[98268529,['rw',[[[1],0,-1],[0],[[0,0,0,0]]]]],[4945717630,['rw',[[[2],0,-1],[0],[[0,0,1,0]]]]],[2836187681,['rw',[[[2],1,8],[0,1],[[0,0,2,0],[0,0,0,3]]]]]]],[11,1,[[94790334,['odds',0,0,0,0]],[51819168,['obs',0,3,2]],[883161486,['obs',1,1,3]],[2526022664,['odds',1,2,1,0]],[2078789944,['odds',1,3,1,0]],[131930597,['rw',[[[1],0,-1],[0],[[0,0,0,0]]]]],[13599251,['rw',[[[2],0,2],[0,0],[[0,0,0,0],[0,0,1,0]]]]],[4476878388,['rw',[[[2],0,2],[1,0],[[0,0,0,0],[0,0,1,0]]]]],[36549790,['rw',[[[1],0,-1],[1],[[0,0,0,0]]]]],[194755524,['rw',[[[2],1,2],[0,1],[[0,0,2,0],[1,0,0,0]]]]]]],[13,1,[[108329515,['obs',0,0,2]],[226922286,['odds',0,2,1,0]],[3233848860,['obs',0,3,2]],[10614740936,['obs',1,3,2]],[290627049,['rw',[[[0],0,-1],[0],[[0,0,0,0]]]]],[14614751,['rw',[[[1],0,-1],[0],[[0,0,0,0]]]]],[4526370522,['rw',[[[2],1,2],[1,0],[[0,0,2,0],[0,1,2,0]]]]]]]]
S=10**10
T0=F('.910184');T1=F('.485373')
assert {(f,b)for f,b,_ in data}=={(8,0),(11,1),(13,1)}
for f,b,rows in data:
    assert all(u>0 for u,row in rows)
    cost=F(sum(u for u,row in rows if row[0]=='rw'),S)
    gap=min(sum(u*score(row,x,g,z,f)for u,row in rows)/S-mass(x,g,z,f,1,1,b,False)
            for x,g,z in product(range(2),range(4),range(2)))
    assert cost<(T0,T1)[b] and gap>0
    print('switch',f,float(cost),float(gap))
assert F('.981')*(1+q*r*r)/c<T0
assert F('.981')*F('.490194')<T1
assert (T0+q*T1)/c<F('.99959')
def W(x,f):return q**x*r**(x^f)/c
def group(roles):
    n=len(roles)
    tot=0
    for b in product((0,1),repeat=n):
      for x in product((0,1),repeat=n):
        def inner(g):
            val=0
            for t in (0,1):
                w=W(t,g[-1])
                for i,a in enumerate(roles):
                    u=0
                    for z in range(1 if a==2 else 2):
                        f=(1-z)*b[i]+z*t if a==1 else (1-t)*b[i]+t*z
                        u+=W(z,g[i])*W(x[i],f) if a!=2 else W(x[i],f)
                    w*=W(b[i],x[i])*u
                val+=w
            return val
        tot+=max(inner(g)for g in product((0,1),repeat=n+1))
    return tot
for pair in [(0,0),(0,1),(1,1),(0,2),(1,2)]:
    a=group(pair)
    print('pair',pair,float(a))
    assert a<F('.99960')**2

def double(swap):
    total=0
    for a,b,x,y in product(range(2),repeat=4):
        def inner(g,h):
            return W(a,x)*W(b,y)*sum(W(t,g)*W(z,h)*
             W(x,(1-t)*a+t*z)*W(y,(1-(z if swap else t))*b+t*z)
             for t,z in product(range(2),repeat=2))
        total+=max(inner(g,h)for g,h in product(range(2),repeat=2))
    return total
for swap in [False,True]:
    print("double",swap,float(double(swap)))
    assert double(swap)<F('.99960')**2
assert F('.973')*F('1.0075')<F('.99960')**2
assert (q+r*r)/c<F('.490194')
assert F('.872810')<(1+Q*R*R)/C
print("PASS")
