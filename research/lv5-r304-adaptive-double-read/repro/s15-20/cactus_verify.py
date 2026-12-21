"""R304 cactus certificate. Python >=3.10. Keep assertions."""
from itertools import combinations,combinations_with_replacement as combi,product
from fractions import Fraction as F
import math
if not __debug__:raise RuntimeError("enable assertions")
q0,q1=map(F,('0.452635694306432','0.452635694308432'))
r0,r1=map(F,('0.283617917258245','0.283617917258445'))
c0,c1=map(F,('1.1303531785','1.1303531787'))
assert 1<c0<c1 and c0*c0 < 1+q0*q0+2*q0*r0*r0
assert c1*c1 > 1+q1*q1+2*q1*r1*r1
lower,upper=(q0,r0,c1),(q1,r1,c0)
units=10**12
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
def vertices():
    B=[(1,0,1,0),(0,1,0,1)]
    for A in lo:
        B.extend([norm(A),norm([u[::-1] for u in A])])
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
def tree_test():
    legit=set()
    for js,m in rule_masks_3((0,1,2)):
        legit.add(sum(truth(m,[bit(x,j) for j in js])<<x for x in range(8)))
    assert len(legit)==62
    V=vertices()
    print('nonzero dual vertices',len(V),flush=True)
    ident={(s,i,j) for s,u,v in recipes for i,j in ((u,v),(v,u))}
    closed=0;cost=0
    for k in range(4):
        count=same=copied=pinned=0
        for s in combi(range(12),k):
            E=obs(hi,s)
            if s!=(0,):
                q,r,c=upper
                t=sum(max(x+q*r*y,r*x+q*y) for x,y in zip(*E))/c
                assert t<1
                closed=max(closed,t)
            count+=1
            if k==3:continue
            Y=[row(E,m,upper) for m in range(1<<(1<<k))]
            for i,j in product(range(len(Y)),repeat=2):
                if k==2:
                    m=sum(bit(z,b)<<(2*b+a) for a,z in enumerate((i,j)) for b in range(4))
                    if m not in legit:continue
                if i==j:
                    same+=1;continue # trivial experiment by closed mass
                if (s,i,j) in ident:
                    copied+=1;continue
                if s==(0,) and {i,j}=={1,2}:
                    # f=not child vs f=child. Use the row of the copy pair twice.
                    assert all(a<b for a,b in zip(Y[1],row(obs(lo,s),2,lower)))
                    pinned+=1;continue
                u=tuple(math.ceil(units*z) for z in Y[i]+Y[j])
                for v,d in V:
                    h=dot(u,v)
                    assert h<d
                    if h*cost.denominator>cost.numerator*d:cost=F(h,d)
        print('children, products, identical rows, named, copy pair',k,count,same,copied,pinned)
    print('maxima strictly below',math.ceil(10**10*closed)/1e10,math.ceil(10**10*cost)/1e10)

def basis_bounds():
    q,r,c=lower
    for j in (8,9,10,11):
        for u in hi[j]:
            assert u[0]<1/c and u[1]<q/c
    for j in range(12):
        for k in range(12):
            if (j,k)==(0,0):continue # P/P
            assert sum(hi[j][x][y]*hi[k][y][x] for x,y in product((0,1),repeat=2))<1
import json,hashlib,sys,math
from itertools import product,combinations,combinations_with_replacement as combi
from functools import lru_cache
if not __debug__:raise RuntimeError("enable assertions")
def bit(m,i):return m>>i&1
def truth(m,y):
    return bit(m,sum(b<<i for i,b in enumerate(y)))
@lru_cache(None)
def gates(d):
    if d==0:return (0,1)
    vals=range(1<<d)
    S={0,(1<<(1<<d))-1}
    for j in range(d):
        t=sum(bit(x,j)<<x for x in vals)
        S.update((t,((1<<(1<<d))-1)^t))
    ms={sum(bit(f if not bit(x,j) else g,x)<<x for x in vals)
        for f,g in product(S,repeat=2) for j in range(d)}
    return tuple(m for m in sorted(ms) if all(any(bit(m,x)!=bit(m,x^(1<<j))
                 for x in vals) for j in range(d)))
assert list(map(lambda d:len(gates(d)),range(4)))==[2,2,10,24]
@lru_cache(None)
def kernel(d,s,m,up=True):
    if not s and d==1:return (hi if up else lo)[m]
    q,r,c=upper if up else lower
    E=obs(hi if up else lo,s)
    return tuple(tuple(q**b*sum(t*r**(b^bit(m,y+(u<<d))) for u,t in enumerate(E[b]))/c
                 for b in (0,1)) for y in range(1<<d))
def copies(d,s,m):
    return tuple(math.ceil(units*v) for z in kernel(d,s,m) for v in z)
def rule_masks(js):
    return [(I,m) for e in range(min(len(js),2)+1) for I in combinations(js,e) for m in gates(e)]
@lru_cache(None)
def constraints(cols,h,allow):
    q,r,c=lower
    t=len(cols)
    rows=set()
    for s in range(0 if allow else 1,1<<t):
        if s and not s&((1<<h)-1):continue
        drop=[i for i in range(t) if bit(s,i)]
        keep=[i for i in range(t) if i not in drop]
        L=[[(-1,b) for b in (0,1)]+[(j,b) for j in keep if cols[i]==cols[j] for b in (0,1)] for i in drop]
        live=[i for i in keep if i<h]
        opts=[rule_masks([j for j in keep if cols[i]!=cols[j]]) for i in live]
        for sub in product(*L):
            zs=[]
            for a in range(1<<t):
                z=[bit(a,i) for i in range(t)]
                if any(z[i]!=(b^(0 if j<0 else z[j])) for i,(j,b) in zip(drop,sub)):continue
                bonus=math.prod(upper[2]/upper[0]**z[i] for i in drop if i>=h)
                zs.append((a,z,bonus))
            for choices in product(*opts):
                out=[0]*(1<<t)
                for a,z,b in zs:
                    for i,(J,m) in zip(live,choices):
                        b*=q**z[i]*r**(z[i]^truth(m,[z[j] for j in J]))/c
                    out[a]=int(units*b)
                rows.add(tuple(out))
    return sorted(rows)
def plain(i):return not i[1] and (i[0]==2 or i[2]<2)
def singles():
    for j in range(2,12):
        yield (1,(),j),copies(1,(),j),((0,1),1,True)
    for j in range(12):
        for m in gates(3):
            yield (2,(j,),m),copies(2,(j,),m),((0,1,1),1,True)
def pairtarget(i,j):
    d=i[0]
    A=kernel(*i);B=kernel(*j)
    vals=[]
    for a in range(1<<(2+d)):
        x,y=bit(a,0),bit(a,1)
        u=bit(a,2)+2*y if d==2 else y
        v=bit(a,1+d)
        if j[0]==2:v=x+2*v
        vals.append(math.ceil(units*A[u][x]*B[v][y]))
    return tuple(vals),((0,)+(1,)*d+(0,),2,not (plain(i) and plain(j)))
def check_cost(A,w,target):
    # removed rows leave R(z)<=1; pay every unmet coordinate individually
    den=10**10
    assert all(type(i)==type(t)==int and 0<=i<len(A) and t>0 for i,t in w)
    extra=sum(max(0,h*den-sum(t*A[i][j] for i,t in w)) for j,h in enumerate(target))
    cost=units*sum(t for i,t in w)+extra
    assert cost<units*den
    return F(cost,units*den)
@lru_cache(None)
def cache_lp(args):
    import numpy as np
    return np.array(constraints(*args),dtype=float)/units
def propose(args,target):
    import numpy as np
    from scipy.optimize import linprog
    A=cache_lp(args);u=np.array(target,dtype=float)/units
    res=linprog(-u,A_ub=A,b_ub=np.ones(len(A)),method='highs-ds')
    assert res.success
    if -res.fun>=.9999995:return None
    return [[i,round(-float(v)*10**10)] for i,v in enumerate(res.ineqlin.marginals) if round(-float(v)*10**10)>0]
def stages(cert=None):
    obj=[];stats=[]
    def survives(args,L):
        w=propose(args,L) if cert is None else cert[len(obj)]
        obj.append(w)
        if w is None:return True
        stats.append(check_cost(constraints(*args),w,L))
        return False
    letters=[(1,(),0),(1,(),1)]+[(2,(),m) for m in gates(2)]
    for tag,L,args in singles():
        if survives(args,L):letters.append(tag)
    print('single',len(obj),len(stats),'survivors',len(letters)-12,'max',float(max(stats)),flush=True)
    print('added',letters[12:],flush=True)
    stats=[]
    N=len(letters);edges=[[] for _ in range(N)]
    for i,j in product(range(N),repeat=2):
        L,args=pairtarget(letters[i],letters[j])
        if survives(args,L):edges[i].append(j)
    print('pairs',N*N,len(stats),'remain',sum(map(len,edges)),'max',float(max(stats)),flush=True)
    if cert is not None:assert obj==cert
    print('total',len(obj),'multipliers',sum(len(w) for w in obj if w is not None),flush=True)
    return letters,edges,obj

def transfer(tag,up):
    K=kernel(*tag,up)
    rounding=math.ceil if up else int
    return [[rounding(units*K[d%2 if tag[0]==1 else (i//2+2*(d%2))][i%2])
             if d//2==i%2 else 0 for d in range(4)] for i in range(4)]
def mul(A,B):
    return [[sum(x*y for x,y in zip(u,v)) for v in zip(*B)] for u in A]
def hullpoints():
    B=[(units,0,units,0),(0,units,0,units)]
    for H in lo:
        for M in (H,[z[::-1] for z in H]):
            B.append(tuple(int(units*x) for y in M for x in y))
    return B

def chain(letters,adj):
    N=len(letters)
    L=[transfer(j,False) for j in letters]
    U=[transfer(j,True) for j in letters]
    def extend(w,P,Q):
        for i in (adj[w[-1]] if w else range(N)):
            yield w+(i,),mul(P,L[i]),mul(Q,U[i])
    return extend

def rule_masks_3(js):return [(I,m)for d in range(4) for I in combinations(js,d) for m in gates(d)]

def ceildiv(x,y):return (x+y-1)//y
def separation(letters,adj,cert=None):
    B=hullpoints()
    A=[tuple(a[i]*b[j]//units for i in range(4) for j in (0,2,1,3))
       for a in B for b in B]
    X=[]
    if cert is None:
        import numpy as np
        from scipy.optimize import linprog
        mat=np.array(A,dtype=float)/units
    extend=chain(letters,adj)
    I=[[int(i==j) for j in range(4)] for i in range(4)]
    paths=[((),I,I)]
    failed=[];peak=0
    for n in range(1,8):
        new=[];total=0
        for path in paths:
            for w,P,Q in extend(*path):
                if n>1 and w[1:] not in bad:continue
                total+=1
                L=tuple(ceildiv(x,units**(n-1)) for u in Q for x in u)
                if cert is None:
                    res=linprog(-np.array(L,dtype=float)/units,A_ub=mat,b_ub=np.ones(len(A)),method='highs-ds')
                    assert res.success
                    mult=None if -res.fun>=.9999995 else [[j,round(-v.item()*10**10)]
                           for j,v in enumerate(res.ineqlin.marginals) if round(-v.item()*10**10)>0]
                else:mult=cert[len(X)]
                X.append(mult)
                if mult is None:new.append((w,P,Q))
                else:peak=max(peak,check_cost(A,mult,L))
        # failure after pruning: every shorter contiguous piece also escaped
        bad={w for w,P,Q in new}
        print('split',n,total,len(new))
        if not new:break
        if n>=3 and n%2:failed.extend(new)
        paths=new
    assert not new
    if cert is not None:assert cert==X
    print('rank multipliers, max, short chains',sum(len(w) for w in X if w is not None),float(peak),len(failed))
    return failed,X
def borders(letters,adj,failed):
    V=vertices()
    best=0;tests=0;closed=0;ties=0;exact=0
    def check(Z):
        nonlocal best,tests
        tests+=1
        for y,d in V:
            a=dot(y,Z)
            assert a<d
            if a*best.denominator>d*best.numerator:best=F(a,d)
    A=(2,(),8)
    P=(1,(),0)
    q,r,c=upper
    for w,_,Q in failed:
        tags=tuple(letters[i] for i in w)
        n=len(w)
        # x reads only y from this cycle
        Y=[ceildiv(sum(Q[2*x+y][2*l+x] for l in (0,1)),units**(n-1))
               for x,y in product((0,1),repeat=2)]
        if tags==((2,(0,),216),P,(2,(),2)):
            # x=0 gives exactly the two independent copy pairs
            assert all(Y[2+i]<units*lo[2][0][i] for i in (0,1))
            exact+=1
        elif tags in ((A,A,A),((2,(),4),A,(2,(),2))):
            exact+=1 # primitive 10 or 11
        else:check(Y)
        # x reads both neighbours and an external bit
        for m in gates(3):
            if tags==(A,A,A) and m in (184,216,139,141):
                exact+=1;continue # primitive 8 or 9
            Y=[]
            for z,x in product((0,1),repeat=2):
                s=sum(Q[2*x+y][2*l+x]*r**(x^truth(m,(l,y,z)))
                      for l,y in product((0,1),repeat=2))
                Y.append(math.ceil(s*q**x/c/units**(n-1)))
            check(Y)
        # all sites on a closed cycle
        for j in adj[w[-1]]:
            if w[0] not in adj[j]:continue
            closed+=1
            if tags==(A,A,A) and letters[j]==A:
                ties+=1;continue
            M=mul(Q,transfer(letters[j],True))
            assert sum(M[i][i] for i in range(4))<units**(n+1)
    print('boundary tests, exact cases, max',tests,exact,float(best))
    print('closed cases, A',closed,ties)
def run(raw):
    tree_test();basis_bounds()
    if raw is None:s=t=None
    else:s,t=json.loads(raw)
    letters,adj,a=stages(s)
    failed,b=separation(letters,adj,t)
    borders(letters,adj,failed)
    buf=json.dumps([a,b],separators=(',',':')).encode()
    print('bytes, SHA-256',len(buf),hashlib.sha256(buf).hexdigest())
    return buf
if __name__=='__main__':
    if len(sys.argv)!=3 or sys.argv[1] not in ('--save','--read'):raise SystemExit("--read FILE or --save FILE")
    if sys.argv[1]=='--save':
        raw=run(None)
        open(sys.argv[2],"xb").write(raw)
    else:
        run(open(sys.argv[2],"rb").read())
