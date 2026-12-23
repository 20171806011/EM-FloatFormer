"""R304 Supplement 92. Verify outlet classification and imbalanced graphs."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
from types import ModuleType

if not __debug__:
    raise RuntimeError("enable assertions")

path=Path(__file__).resolve().parents[1]/'s89-90'/'density.py'
src=path.read_bytes()
assert sha256(src).hexdigest()=='20fd833aa437ed5d86bdbda2292ce3a903a04aceea993cf3b32723c51c446dda'
D=ModuleType("density")
D.__file__=str(path)
exec(compile(src,str(path),"exec"),D.__dict__)
I,w,b0,rho=D.I,D.w,D.w/2,D.rfree

from math import isqrt


def outlets():
    def used(mask):
        return {i for i in range(3)
                if any(((mask>>x)^(mask>>(x^(1<<i))))&1 for x in range(8))}
    def tree(n):
        # All functions obtained with a root test followed on each
        # branch by a literal at a different address or a constant.
        for i in range(n):
            opts=[(0,0),(0,1)]+[(1<<j,c) for j in range(n) if j!=i for c in (0,1)]
            for choices in product(opts,repeat=2):
                m=0
                for x in range(1<<n):
                    addr,neg=choices[x>>i&1]
                    m|=(int(bool(x&addr))^neg)<<x
                yield m
    actual=set(tree(3))
    extension={m&255 for m in tree(4) if (m&255)!=(m>>8)}
    theory=set()
    for m in actual:
        vars=used(m)
        if len(vars)<=1 or (len(vars)==2 and any(
            len({m>>x&1 for x in range(8) if (x>>i&1)==v})==1
            for i in vars for v in range(2))):
            theory.add(m)
    assert theory==extension
    assignments=0
    for m in actual:
        for subset in range(1,8):
            if not any(subset>>i&1 for i in used(m)): continue
            for v in range(8):
                if v&~subset:continue
                reduced=sum(((m>>((x&~subset)|v))&1)<<x for x in range(8))
                assert reduced in extension
                assignments+=1
    print('PASS trees, outlet masks, external restrictions',
          len(actual),len(extension),assignments)


def constants():
    low=I('1.00000000001').log()
    high=D.lc-(1+D.q*D.r).log()
    assert 0<low<high<I('.001751062') and high<D.lam/2
    assert high/(2*D.S)<I('.00042651')
    print('kappa lower, upper',low.show(19),high.show(19))
    print('width per unit asymmetry',((high-low)/(2*D.S)).show(17))
    print('one-sided example lower, upper',
          *( (rho*(D.lc+x)/(2*D.S)).show(15) for x in (low,high)))
    # A three-to-one tile for the construction. Its loss is exhibited
    # only to test the accounting, never used as a minimum.
    Z=I(0)
    for x,y,z,t in product(range(2),repeat=4):
        err=(t^(z if x else y))+(x^t)+(y^t)+(z^t)
        Z+=D.q**(x+y+z+t)*D.r**err
    excess=(4*D.lc-Z.log())/2
    assert excess>high
    print('test tile loss per excess bit',excess.show(15))


def parameters(name):
    a=D.rstrong/3
    W=w
    if name=='free':
        return False,I(0),(I(0),rho),(I(0),I(0))
    if name=='free-ring':
        return False,a,(rho,a),(I(0),I(0))
    if name=='free-full':
        return False,a,(a,rho),(1-a,W/2)
    if name=='strong':
        return True,I(0),(b0,rho),(I(0),b0)
    if name=='strong-ring':
        return True,a,(a+b0,rho),(1-a-b0,W/2)
    if name=='strong-top':
        return True,D.rstrong,(rho,rho),(I(0),W)
    raise ValueError(name)

def construct(n,B,name):
    strong,alpha,u,v=parameters(name)
    budget=B-isqrt(B-1)-1
    beta=[a+x+(x-w).pluspart()-alpha for a,x in zip(u,v)]
    if strong:
        D.close(alpha,u[0]+u[1]-1+b0)
    else:
        D.close(alpha,D.iv.lower_min(u))
    def pins(x):
        if x.lo<=0:
            D.close(x,I(0))
            return 0
        return D.rounded(x*n/budget,'ceil')
    k=pins(alpha)
    ell=list(map(pins,beta))
    # ell[i] is a count of addresses in bank 1-i.
    side=int(ell[1]>ell[0])
    delta=abs(ell[0]-ell[1])
    copies,rest=divmod(delta,2)
    F=4*copies+rest
    K=2*k+sum(ell)
    m=(2*n-K-F)//2
    assert 2*m+K+F==2*n
    low=m+k
    start=[low+ell[1],low+ell[0]]
    blocks=[]
    for i in range(copies+rest):
        block=[]
        for s in (0,1):
            size=(3 if s==side else 1) if i<copies else int(s==side)
            block.append(list(range(start[s],start[s]+size)))
            start[s]+=size
        blocks.append(block)
    assert start==[n,n]
    b=D.rounded(b0*m,'near')
    C=2*b
    rings=min(D.rounded(alpha*m,'floor'),m-C-(b+len(blocks) if strong else 0))
    R=m-rings
    d=R-C
    assert k==0 and rings==0 or k>=2 and rings>=4*k
    assert not strong or d>=b+len(blocks)
    G=[[None]*n for _ in (0,1)]
    need=[0,0]
    def pin(i):
        h=need[i]
        need[i]+=1
        return low+h%ell[i]
    def near(x,maxcount):
        return min(maxcount,max(0,D.rounded(x*m,'near')))
    # Urgent A-quotas use distinct blocks, then fill any remaining slots.
    both=[near(x,C) for x in v]
    if strong and sum(both)<b:both[1]+=b-sum(both)
    cut=min(b,both[0]) if strong else 0
    forced=[list(range(cut)),list(range(cut,b)) if strong else []]
    spare=max(0,d-b-len(blocks))
    take0=near(u[0]-alpha-b0,spare)
    for i in (0,1):
        row=G[i]
        first=[2*h for h in forced[i]]
        marked=set(first)
        first.extend(j for j in range(C) if j not in marked)
        chosen=set(first[:both[i]])
        for j in range(C):
            x=j-j%2
            row[j]=(x,pin(i),x+1) if j in chosen else (x,x+1)
        plain=[]
        desired=near(u[i]-alpha,d)
        for h in range(d):
            pos=C+h
            alt=C+(h+1)%d if d>1 else 0
            if not strong:
                switch=h<desired
            elif h<b:
                switch=True
                if i==0:alt=2*h
            elif h<b+len(blocks):
                switch=True
                tile=blocks[h-b]
                if i!=side:
                    alt=tile[side][0]
            else:
                switch=i==int(h-b-len(blocks)>=take0)
            if switch:
                row[pos]=(pin(i),pos,alt)
            else:
                row[pos]=(pos,)
                plain.append(pos)
        amount=near((v[i]-w).pluspart(),len(plain))
        for j in plain[:amount]:
            row[j]=(j,pin(i),~pin(i))
    # Each larger tile has three copies and one T. At the first copy
    # the outlet is y AND (NOT j), equal to y under the prescribed pin.
    for block in blocks:
        xs,ys=block[side],block[1-side]
        if not ys:
            G[side][xs[0]]=(pin(side),) if strong else ()
            continue
        y,=ys
        G[1-side][y]=tuple(xs)
        for j in xs:G[side][j]=(y,)
        if strong:G[side][xs[0]]=(y,~pin(side))
    base=R
    for t in range(k):
        size=rings//k+int(t<rings%k)
        for i in (0,1):
            if strong:
                alt=base if i==0 else m+(t+1)%k
                G[i][m+t]=(low+t%ell[i],m+t,alt)
            else:G[i][m+t]=(m+t,)
            for j in range(size):
                G[i][base+j]=(m+t,base+j,base+(j+1-2*i)%size)
        base+=size
    assert base==m
    short=min(ell)
    if strong:assert short>=3
    for i in (0,1):
        for j in range(ell[1-i]):
            if not strong:
                G[i][low+j]=()
                continue
            alt=low+(j+2)%short
            if j==0:
                if i==1:alt=C
                elif k:alt=m
            G[i][low+j]=(low+j%short,low+(j+1)%short,alt)
    return G,(strong,m,C,R,k,low,ell,blocks,side,K,F,u,v,beta,need)

def verify(n,cap,name):
    G,info=construct(n,cap,name)
    strong,m,C,R,k,low,ell,blocks,side,K,F,u,v,beta,need=info
    E=[list(map(D.inputs,row)) for row in G]
    back=[[] for _ in range(2*n)]
    seen=set()
    def field(i,j):
        return low<=j<low+ell[i]
    counts=[]
    for i in (0,1):
        a=b=spent=0
        for j,g in enumerate(G[i]):
            ix=E[i][j]
            assert len(g)<=3 and len(set(ix))==len(ix)
            sign=tuple(h<0 for h in g)
            if sign not in seen:
                D.truth(g)
                seen.add(sign)
            for h in ix:
                assert 0<=h<n
                back[(1-i)*n+h].append(i*n+j)
            if len(ix)==3:
                if j in E[1-i][ix[0]]:b+=1
                else:a+=1
            if j<m or j>=low+ell[1-i]:
                spent+=sum(field(i,h) for h in ix)
            if j<C:
                start=j-j%2
                assert sorted(h for h in ix if not field(i,h))==[start,start+1]
                for x,y in product(range(2),repeat=2):
                    vals=[0 if field(i,h) else (x,y)[h-start] for h in ix]
                    assert D.gate(g,vals)==x*y
            elif j<R:
                # With all pins zero, even an unused tile value may vary.
                for x,y in product(range(2),repeat=2):
                    vals=[0 if field(i,h) else x if h==j else y for h in ix]
                    assert D.gate(g,vals)==x
            elif j<m:
                assert m<=g[0]<low and g[1]==j and R<=g[2]<m
                for bit in (0,1):
                    other=G[1-i][g[1+bit]]
                    assert (other[0],other[1+bit])==(g[0],j)
            elif j<low+ell[1-i]:
                for vals in product(range(2),repeat=len(ix)):
                    if any(field(i,h) and x for x,h in zip(vals,ix)):continue
                    desire=vals[ix.index(j)] if j<low else 0
                    assert D.gate(g,vals)==desire
        assert spent==need[i]
        assert -(K+F+10)<spent-beta[i]*m<K+F+10
        assert -6*(K+F+1)<a-u[i]*n<6*(K+F+1)
        assert -6*(K+F+1)<b-v[i]*n<6*(K+F+1)
        counts.append((a,b))
    for block in blocks:
        xs,ys=block[side],block[1-side]
        if not ys:
            g=G[side][xs[0]]
            assert all(field(side,h) for h in g)
            assert D.gate(g,[0]*len(g))==0
        else:
            y,=ys
            assert G[1-side][y]==tuple(xs)
            for j in xs:
                g=G[side][j]
                assert g[0]==y and all(field(side,h) for h in E[side][j][1:])
                for x in (0,1):
                    assert D.gate(g,[x]+[0]*(len(g)-1))==x
    def visit(edges):
        covered={0}
        stack=[0]
        while stack:
            for j in edges(stack.pop()):
                if j not in covered:
                    covered.add(j)
                    stack.append(j)
        return len(covered)==2*n
    def out(t):
        row,j=divmod(t,n)
        return [(1-row)*n+h for h in E[row][j]]
    largest=max(map(len,back))
    if strong:assert visit(out) and visit(back.__getitem__)
    assert largest<=cap,(name,n,cap,largest)
    print(name,n,cap,k,*ell,len(blocks),K,F,largest,*counts[0],*counts[1])


if __name__=='__main__':
    outlets()
    constants()
    print('case n B k ellX ellY tiles special tile_sites max U_X V_X U_Y V_Y')
    for n,cap in ((26003,529),(41501,961)):
        for name in ('free','free-ring','free-full','strong','strong-ring','strong-top'):
            verify(n,cap,name)
    print('PASS two-sided pin allocation, outlet access and hard caps')
