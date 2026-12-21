"""R304, Supplement 71. Python 3.10+. Check with assertions enabled.
The first part uses the 12 labels and polar calculation of Supplement 15.
"""
from itertools import combinations,product
from fractions import Fraction as F
import math
if not __debug__:raise RuntimeError("enable assertions")
q0,q1=map(F,('0.452635694306432','0.452635694308432'))
r0,r1=map(F,('0.283617917258245','0.283617917258445'))
c0,c1=map(F,('1.1303531785','1.1303531787'))
assert 1<c0<c1 and c0*c0 < 1+q0*q0+2*q0*r0*r0
assert c1*c1 > 1+q1*q1+2*q1*r1*r1
lower,upper=(q0,r0,c1),(q1,r1,c0)
units=10**13
def obs(T,s):
    return tuple(tuple(math.prod(T[j][a][u>>k&1] for k,j in enumerate(s))
                       for u in range(1<<len(s))) for a in (0,1))
def row(E,m,qr):
    q,r,c=qr
    return tuple(q**a*sum(t*r**(a^(m>>j&1)) for j,t in enumerate(E[a]))/c for a in (0,1))
recipes=[((),0,1),((0,),2,0),((0,),2,3),((2,),1,0),]
def basis(qr):
    T=[]
    for s,i,j in recipes:
        E=obs(T,s)
        A=row(E,i,qr),row(E,j,qr)
        T.extend([A,A[::-1]])
    # A four-cycle. The root depends on its prior and next neighbours
    # and an external input a. Other sites are AND of their two neighbours.
    q,r,c=qr
    H=[]
    for a in (0,1):
        h=[]
        for x in (0,1):
            val=0
            for y,z,w in product((0,1),repeat=3):
                f=216>>(w+2*y+4*a)&1
                b=(x^f)+(y^(x*z))+(z^(w*y))+(w^(z*x))
                val+=q**(x+y+z+w)*r**b/c**4
            h.append(val)
        H.append(tuple(h))
    T.extend([tuple(H),tuple(H[::-1])])
    # Three ANDs from a length-three path with the same parent at both ends.
    H=[]
    for x in (0,1):
        h=[]
        for y in (0,1):
            val=0
            for z,w in product((0,1),repeat=2):
                b=(y^(x*z))+(z^(w*y))+(w^(z*x))
                val+=q**(y+z+w)*r**b/c**3
            h.append(val)
        H.append(tuple(h))
    T.extend([tuple(H),tuple(H[::-1])])
    return T
lo,hi=basis(lower),basis(upper)
for i,H in enumerate(hi):
    for a,u in enumerate(H):
        if i in (2,3,4,5,8,9) and a==i%2:continue # P/P or A/P^2
        assert sum(u)<1
def norm(A):
    return tuple(x for u in A for x in u)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))
def det3(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0])
def vertices(B):
    B=[tuple(int(units*x) for x in r) for r in B]
    H=[(r,units) for r in B]
    H.extend((tuple(-int(i==j) for j in range(4)),0) for i in range(4))
    out=set()
    for block in combinations(H,4):
        # Orthogonal to differences of active planes with unit right hand side,
        # and to the active coordinate planes with zero right hand side.
        if not block[0][1]:continue # origin
        a=block[0][0]
        L=[tuple(x-y for x,y in zip(r,a)) if b else r for r,b in block[1:]]
        v=tuple((-1)**i*det3(*(r[:i]+r[i+1:] for r in L)) for i in range(4))
        if max(v)<=0:v=tuple(-x for x in v)
        d=dot(a,v)
        if min(v)<0 or d<=0 or any(dot(u,v)>d for u in B):continue
        g=math.gcd(*v,d)
        out.add((tuple(x//g for x in v),d//g))
    return sorted(out)

# Integer masks use the low-order slot first. A frozen table has rows
# parent = 0,1 in that order and columns for the truth of its own bit.
def masks():
    out=set()
    for a,b,c in product(range(3),repeat=3):
        if a in (b,c):continue
        for f,g in product(range(4),repeat=2):
            m=0
            for i in range(8):
                bit=(g>>((i>>c)&1) if i>>a&1 else f>>((i>>b)&1))&1
                m|=bit<<i
            out.add(m)
    assert len(out)==62
    return tuple(sorted(out))
M=(range(2),range(4),range(16),masks())
def uses(m,d,slots):
    return all(any(((m>>i)^(m>>(i^(1<<j))))&1 for i in range(1<<d)) for j in slots)
def unary(H,m,qr):
    return tuple(row(H,((m>>a)&1)+2*((m>>(a+2))&1),qr) for a in (0,1))
def library(qr):
    L=[None]*30
    for i,H in zip((28,6,22,25,20,4,8,27,23,7,24,17),basis(qr)):
        L[i]=H
    for i,j in ((5,1),(29,0)):
        L[i]=(row(((1,),(1,)),j,qr),)*2
    for i,m,j in ((0,7,6),(1,7,7),(2,13,25),(3,13,27),
         (9,11,7),(10,1,8),(11,11,6),(12,3,6),(13,1,6),(14,2,6),
         (15,2,8),(16,14,25),(18,4,23),(19,14,27),(21,12,28),(26,8,23)):
        L[i]=unary(L[j],m,qr)
    return L

def upwards(A):
    return tuple(math.ceil(units*v) for v in norm(A))
low=library(lower)
high=library(upper)
UU=[upwards(X) for X in high]
assert len(set(UU))==30
for i,H in enumerate(high):
    for x,w in enumerate(H):
        if (i,x) in ((4,1),(20,0),(21,0),(21,1),(22,0),(25,1),(7,1),(23,0)):
            continue  # P/c^2 or A/c^4
        assert sum(w)<1

# Exact equality test. Positive sums of products involving fewer than 12
# factors W are encoded in base 4096 in slots i+12*j+144*k, for q^i r^j c^-k.
# We use this only for at most 6 positions and one summation per position.
B=4096
sym=B,B**12,F(1,B**144)
S0=library(sym)
def exact(A):
    assert all(t.denominator==1 for t in norm(A))
    return tuple(int(t) for t in norm(A))
S1=list(map(exact,S0))
q,r,c=sym
# Two exact unit masses, identified only for equality of a saturated coordinate.
unit=(1,(1+q*q+2*q*r*r)/c**2,sum(S0[23][0]))
for i,x in ((4,1),(20,0),(21,0),(21,1),(22,0),(25,1),(7,1),(23,0)):
    assert sum(S0[i][x])==unit[2 if i in (7,23) else 1]
caps=[{int(q**z*b/c) for b in unit} for z in (0,1)]
def same(x,y,i):
    return x==y or (x in caps[i%2] and y in caps[i%2])
def direct(m,j):
    target=exact(unary(S0[j],m,sym))
    upper_row=norm(unary(high[j],m,upper))
    for h in range(30):
        for k in range(30):
            if k!=h and j not in (22,25):continue
            if all(10*a<=9*b+d or
                (same(x,y,i) and same(x,z,i))
                for i,(a,b,d,x,y,z) in enumerate(zip(upper_row,norm(low[h]),
                      norm(low[k]),target,S1[h],S1[k]))):
                return True
    return False

# Arguments are flat upward integer bounds for child kernels. The first
# input slot of a gate is the parent when external=True. The other slots
# are child observations. Rounding is always towards larger weights.
def W(qr):
    q,r,c=qr
    return tuple(math.ceil(units*q**x*r**(x^f)/c)
                 for x in (0,1) for f in (0,1))
a,b,e,f=W(upper)
def calc(ms,children,external=True):
    n=len(children)
    out=[]
    t0=[];t1=[]
    for h in range(1<<n):
        t0.append(math.prod(v[h>>j&1] for j,v in enumerate(children)))
        t1.append(math.prod(v[2+(h>>j&1)] for j,v in enumerate(children)))
    N=units**n
    for m in ms:
        ans=[]
        for p in (range(2) if external else range(1)):
            s=t=0
            for i,(x,y) in enumerate(zip(t0,t1)):
                if m>>((i<<int(external))+p)&1:
                    s+=b*x;t+=f*y
                else:
                    s+=a*x;t+=e*y
            ans.extend(((s+N-1)//N,(t+N-1)//N))
        if not external:ans*=2
        out.append(tuple(ans))
    return out

def score(v,T):
    return v[0]*T[0]+v[1]*T[1]+v[2]*T[2]+v[3]*T[3]
def frozen():
    V=vertices(list(map(norm,low)))
    print('frozen hull generators, polar vertices',len(low),len(V),flush=True)
    const={i for i,H in enumerate(S0) if H[0]==H[1]}
    assert const=={5,12,21,29}
    assert [exact((row(((1,),(1,)),m&1,sym),
                   row(((1,),(1,)),m>>1,sym))) for m in range(4)]==[
                   S1[j] for j in (29,6,28,5)]
    pool=sorted(set(range(30))-const)
    for n in range(1,4):
        # Three essential children leave no parent. Up to permutations
        # only ++,+-,-- remain. Fewer children allow a dummy parent.
        ms=[m for m in M[n+1] if uses(m,n+1,range(1,n+1))] if n<3 else [228,78,27]
        count=tied=0
        for ids in product(pool,repeat=n):
            for m,T in zip(ms,calc(ms,[UU[i] for i in ids],n!=3)):
                count+=1
                if any(score(v,T)>=d for v,d in V):
                    assert n==1 and direct(m,ids[0]),(m,ids,T)
                    tied+=1
        print('frozen children, products, exact',n,count,tied,flush=True)

# The output envelope K0 from Supplement 15, rows w and columns u.
def mixed():
    tables=[(1,0,1,0),(0,1,0,1)]
    for i,H in enumerate(lo):
        T=list(H)
        if i in (2,3,4,5,8,9):
            # A small mixture with the column swap preserves an exact unit row.
            row0=i%2
            u=F(int(units*H[row0][0]),units)
            theta=F(1,10**8)
            assert 2*u>1 and hi[i][row0][0]-u<theta*(2*u-1)
            T[row0]=(u,1-u)
            T[1-row0]=tuple((1-theta)*x for x in T[1-row0])
        tables.extend((norm(T),norm(tuple(t[::-1] for t in T))))
    v=vertices(tables)
    # A single row is handled by the frozen mass bound.
    m=[(a,d) for a,d in v if max(a[:2]) and max(a[2:])]
    print('output polar vertices, mixed',len(v),len(m),flush=True)
    return m

def pareto(rows):
    best=-1
    for a,b in sorted(set(rows),reverse=True):
        if b>best:
            best=b
            yield (a,b)
def close(k,m):
    # m sees only the children. For an upper table, use a row-wise
    # Pareto filter. This never drops a maximum for a nonnegative normal.
    for inputs in product(UU,repeat=k):
        yield calc((m,),inputs,False)[0][:2]
def split(k,m):
    mask=(1<<(1<<k))-1
    return (m&mask,m>>(1<<k))
def loss(rows,v):
    a,b=v
    return max(a*x+b*y for x,y in rows)
def residual(V,L,R):
    L=list(pareto(L))
    R=list(pareto(R))
    return [(v,d) for v,d in V if loss(L,v[:2])+loss(R,v[2:])>=d]
def paths(m):
    # Port x is the first child. Swapping either the two children or
    # the letters of w gives an equivalent case for the whole branch.
    out=set()
    for swap,invert in product((0,1),repeat=2):
        z=0
        for i in range(8):
            j=i^(invert<<2)
            if swap:j=(j&4)+2*(j&1)+((j>>1)&1)
            z|=((m>>j)&1)<<i
        out.add(z)
    return out
def coarse(V):
    pending={}
    for k in range(1,4):
        todo={m for m in M[k+1] if uses(m,k+1,range(k))} if k<3 else {228,78,27}
        cov=0
        while todo:
            if k==1:
                m=min(todo)
                pair={m,(m>>2)+((m&3)<<2)}
            elif k==2:
                m=next((x for x in (92,202,216) if x in todo),min(todo))
                pair=paths(m)
            else:
                m=min(todo);pair={m}
            assert pair<=todo
            todo-=pair
            cov+=len(pair)
            g,h=split(k,m) if k<3 else (m,m)
            L=list(pareto(close(k,g)))
            R=L if g==h else close(k,h)
            rem=residual(V,L,R)
            if rem:pending[k,m]=rem
        print('coarse children, masks',k,cov,flush=True)
    print('pairs, mixed directions needing refinement',
          [(k,len(v)) for k,v in sorted(pending.items())],flush=True)
    return pending

def all_gates():
    # x cannot see w. Keep exactly the same physical gate at w=0 and 1.
    # These lists use the child product order, including in the two ties.
    for i,H in enumerate(hi):
        yield (-1,i),[upwards(H)]
    for n in range(4):
        if n==3:
            for m in (228,78,27):
                yield (n,m),[v+v for v in pareto(close(n,m))]
            continue
        ms=[m for m in M[n+1] if uses(m,n+1,range(1,n+1))]
        tbl=[[] for _ in ms]
        for inp in product(UU,repeat=n):
            for q,T in zip(tbl,calc(ms,inp)):
                q.append(T)
        for m,t in zip(ms,tbl):
            yield (n,m),t

def one(u,X):
    # One remaining bit u, predicted by u_truth(x). Its two masses.
    h0,h1=(u&1),(u>>1&1)
    a0,a1=(b if h0 else a),(b if h1 else a)
    e0,e1=(f if h0 else e),(f if h1 else e)
    return [((x*a0+y*a1+units-1)//units,(z*e0+t*e1+units-1)//units)
            for x,y,z,t in X]
def two_weights(m,v):
    # For the second child choose any frozen upper kernel independently.
    # The linear functional on the first child's 4 entries, scaled by units^2.
    basis=(a,b,e,f)
    H=[basis[(2*i)+(m>>j&1)] for i in (0,1) for j in range(4)]
    for x,y,z,t in UU:
        yield (v[0]*(H[0]*x+H[2]*y),v[0]*(H[1]*x+H[3]*y),
               v[1]*(H[4]*z+H[6]*t),v[1]*(H[5]*z+H[7]*t))
def pair_max(T,wts):
    return max(max(a*x+b*y+c*z+d*t for x,y,z,t in T) for a,b,c,d in wts)
def refine(pending,G):
    nested={}
    eq=0
    for (k,m),V in sorted(pending.items()):
        g,h=split(k,m)
        if k==2:
            tests=[(list(two_weights(g,v[:2])),list(two_weights(h,v[2:])),d) for v,d in V]
            for key,T in G.items():
                for A,D,d in tests:
                    assert pair_max(T,A)+pair_max(T,D)<d*units**2,(k,m,key)
            continue
        assert k==1
        for key,T in G.items():
            # No dependence on w below u. Apply the ordinary one-observation
            # closure of Supplement 15. Constant gates can be integrated out.
            if key[0]<=0:continue
            L,R=one(g,T),one(h,T)
            rem=residual(V,L,R)
            if not rem:continue
            if (m,key)==(2,(1,2)):
                nested[m]=rem
                continue
            # Pair of upper kernels giving exactly H6 or H11.
            named={(1,(1,4)):(28,28,6),(2,(1,8)):(28,29,11)}
            i,j,label=named[m,key]
            X=unary(S0[i],key[1],sym)
            Y=unary(S0[j],key[1],sym)
            assert (row(X,g,sym),row(Y,h,sym))==basis(sym)[label]
            assert not residual(rem,L[:i]+L[i+1:],R)
            assert not residual(rem,L,R[:j]+R[j+1:])
            eq+=1
        print('one child, refined mask',m,flush=True)
    print('named pairs',eq,'nested',[(m,len(v)) for m,v in nested.items()],flush=True)
    return nested

def chain(V,L,R):
    # u=x(1-w), x=u(1-y). L,R are possible y kernels for the two w values.
    def evaluate(T,m):
        return one(m,[calc((2,),[Y])[0] for Y in T])
    return residual(V,evaluate(L,2),evaluate(R,0))
def final_layers(V,G):
    # y may see x and possibly w. The other slots are child observations.
    assert V
    count=0
    for i,H in enumerate(hi):
        T=[upwards(H)]
        assert not chain(V,T,T)
    failures=[]
    for n in range(4):
        for parent in (False,True):
            d=n+int(parent)
            if d>3:continue
            nd=min(d+1,3)
            ms=[m for m in M[nd] if uses(m,nd,range(d))]
            if n==3:ms=[228,78,27]
            for m in ms:
                g,h=split(d,m) if d<3 else (m,m)
                if n==3:
                    L=R=[v+v for v in pareto(close(n,m))]
                else:
                    L=[];R=[]
                    for T in product(UU,repeat=n):
                        q,s=calc((g,h),T,parent)
                        L.append(q);R.append(s)
                count+=1
                rem=chain(V,L,R)
                if rem:failures.append(((n,parent,m),rem))
    print('third vertex cases, unresolved',count+12,
          [(k,len(t)) for k,t in failures],flush=True)
    assert len(failures)==1
    key,rem=failures[0]
    assert key==(1,False,8)
    # y=z*w, so z is in w's bank. Use the same gate for z in both cases.
    for key,T in G.items():
        def rv(g):
            return [calc((g,),[r],False)[0] for r in T]
        assert not chain(rem,rv(0),rv(2)),key
    print('fourth vertex groups',len(G),flush=True)

def tree_check():
    frozen()
    V=mixed()
    pending=coarse(V)
    G=dict(all_gates())
    print('fixed child groups',len(G),flush=True)
    nested=refine(pending,G)
    assert set(nested)=={2}
    final_layers(nested[2],G)
    print('PASS shared input closure',flush=True)

def small():
    # Three internal sites, normalized true weights in the whole box.
    def Wb(s,j,t):
        q,r,c=t
        return q**s*r**(s^j)/c
    def mult(t):
        return (q0 if t>=0 else q1)**t
    def target(i,j,k,u,w):
        return sum(Wb(x,(i>>(y+2*u))&1,upper)*
                   Wb(y,(j>>(x+2*w))&1,upper)*
                   Wb(u,(k>>(x+2*w))&1,upper)
                   for x,y in product(range(2),repeat=2))
    cols=list(product(range(2),repeat=2))
    def keep(m,h,u,w):
        if h is None:
            return Wb(u,m>>w&1,lower)
        return sum(Wb(t,m>>u&1,lower)*Wb(u,h>>(t+2*w)&1,lower)
                   for t in range(2))
    candidates=[]
    for m,h,U,Wf in ((1,None,0,1),(1,None,1,0),(2,None,0,0),(2,None,1,1),
                      (1,7,1,1),(1,13,1,0),(2,2,0,0),(2,8,0,1)):
        candidates.append(tuple(keep(m,h,u,w)*mult(U*(1-2*u)+Wf*(1-2*w))
                                for u,w in cols))
    for i,t in cols:
        candidates.append(tuple(int(u==i)*mult(t*(1-2*w)) for u,w in cols))
        candidates.append(tuple(int((u,w)==(i,t))*c0/q1**w for u,w in cols))
    V=vertices(candidates)
    failures=[]
    peak=0
    for sig in product(range(16),repeat=3):
        T=tuple(math.ceil(units*target(*sig,u,w)) for u,w in cols)
        v=max(F(score(a,T),d) for a,d in V)
        if v>=1:failures.append(sig)
        else:peak=max(v,peak)
    assert failures==[(2,10,4),(10,10,12)]
    assert peak<F(999519,10**6)
    print('triple operations, polar vertices, masks, exceptions',
          len(candidates),len(V),4096,failures,flush=True)
    def pi(u):
        return sum(Wb(x,u,lower)*Wb(u,x,lower) for x in range(2))
    for u,w in cols:
        # Direct proof for three ANDs.
        v=(49540*pi(u)+39860*(u==0)+3364*(u==1)*mult(1-2*w)
           +7236*(u==w==0)*c0)/100000
        assert v>F(100073,100000)*target(8,8,8,u,w)
    Z5=sum(Wb(x,y*j,upper)*Wb(w,y*k,upper)*Wb(y,x*w,upper)
           *Wb(j,x*w,upper)*Wb(k,x*w,upper)
           for x,w,y,j,k in product(range(2),repeat=5))
    assert Z5<F(984406,10**6)
    print('PASS three-site reduction, direct AND mixture and five-site closure')

if __name__=='__main__':
    small()
    tree_check()
