"""R304. Direct branch edges form a matching.
Requires branch.py from supplement 19. Python >= 3.10, keep assertions on."""
import branch as b
from itertools import product,combinations,combinations_with_replacement as combi
from functools import lru_cache
from fractions import Fraction as F
import math,sys,json,hashlib
if not __debug__:raise RuntimeError("enable assertions")
from branch import bit,truth
D=10**9;S=10**12
I=range(4)
J=(0,2,1,3)
N=(1,2,4,6,7,8,9,11,13,14,3,5,10,12,*range(16,28))
def slot(d,keep):
    return [(sum(1<<j for j in T),s,m) for T,s,m in b.tags(d,keep)]
def etag(i):
    if i<16:
        if i==10:return (1,(),0)
        if i==5:return (1,(),1)
        if i==12:return (2,(),0)
        if i==3:return (2,(),1)
        return 3,(),i
    if i<20:return 1<<(i%2),(),(2 if i<18 else 7)
    return 3,([0,7,8,2][(i-20)//2],),([184,216]if i<26 else[46,78])[i%2]
def swap(t,i,j):
    a,s,m=t
    use=[k for k in range(3)if bit(a,k)]
    if i in use and j in use:
        u,v=use.index(i),use.index(j)
        flip=(1<<u)+(1<<v)
        m=sum(bit(m,x^(flip if bit(x,u)!=bit(x,v) else 0))<<x for x in range(1<<(len(use)+len(s))))
    if bit(a,i)!=bit(a,j):a^=(1<<i)|(1<<j)
    return a,s,m
def front(t,j):
    if j==2:t=swap(t,1,2)
    if j:t=swap(t,0,1)
    a,s,m=min(t,swap(t,1,2))
    return a&1,(a>>1).bit_count(),s,m
def pair(t,j,f):
    return tuple(sorted((front(t,j),front(etag(f),0))))
def trip(t,g,r):
    if r==0:t=swap(t,0,1)
    if r!=2:t=swap(t,1,2)
    return min((t,tuple(g)),(swap(t,0,1),tuple(g)[::-1]))
def configs(x):
    if len(x[0])==4:return x
    (a,s,m),g=x
    return ((a&3,a>>2,s,m),)+tuple(front(etag(f),0)for f in g)
def graphs(shape):
    k=len(shape);p=k;L=[]
    for j,d in enumerate(shape):
        neigh=tuple(range(1,k)) if j==0 else (0,)
        L.append((neigh,tuple(range(p,p+d))))
        p+=d
    return L,p
@lru_cache(None)
def masks(d):
    if d==0:return (0,1)
    T={0,(1<<(1<<d))-1}
    for i in range(d):
        m=sum(bit(j,i)<<j for j in range(1<<d))
        T.update((m,m^((1<<(1<<d))-1)))
    return tuple(sorted({sum(bit(f if not bit(j,i)else g,j)<<j for j in range(1<<d))
                 for i in range(d) for f,g in product(T,repeat=2)}))
assert tuple(len(masks(d))for d in range(4))==(2,4,16,62)
def word(a,J):return sum(bit(a,i)<<j for j,i in enumerate(J))
@lru_cache(None)
def target(shape,x):
    L,t=graphs(shape)
    u=[F(1)]*(1<<t)
    for j,(a,d,s,m) in enumerate(x):
        hood,outside=L[j]
        g=tuple(i for h,i in enumerate(hood) if bit(a,h))+outside
        assert d==len(outside)
        K=b.kernel(len(g),s,m)
        for z in range(len(u)):u[z]*=K[word(z,g)][bit(z,j)]
    return tuple(math.ceil(S*v)for v in u)
@lru_cache(None)
def rows(shape):
    L,t=graphs(shape);k=len(shape);centers=(1<<k)-1
    q,r,c=b.lower
    R=[]
    for D0 in range(1<<t):
        if D0==0:
            if k==3:continue
        elif not D0&centers:continue
        if k==3 and D0>>k and D0&centers!=centers:continue
        pin=[j for j in range(t)if bit(D0,j)]
        live=[j for j in range(k)if j not in pin]
        vs=[tuple(i for i in sum(L[j],())if i not in pin)for j in live]
        for p in range(1<<len(pin)):
            pos=[z for z in range(1<<t)if word(z,pin)==p]
            bonus=math.prod(b.c0/b.q1**bit(pos[0],j) for j in pin if j>=k)
            for fs in product(*(masks(len(v))for v in vs)):
                u=[0]*(1<<t)
                for z in pos:
                    h=bonus
                    for j,v,f in zip(live,vs,fs,strict=True):
                        h=h*q**bit(z,j)*r**(bit(z,j)^bit(f,word(z,v)))/c
                    u[z]=int(h*S)
                R.append(tuple(u))
    return R
def cost(x,weights):
    u=configs(x);shape=tuple(t[1]for t in u)
    A=rows(shape);t=target(shape,u)
    k,*w=weights
    assert type(k)==int and 1<=k<=10
    d=10**k
    assert all(type(i)==type(h)==int and 0<=i<len(A) and h>0 for i,h in w)
    total=S*sum(h for _,h in w)+sum(max(0,v*d-sum(h*A[i][j]for i,h in w))for j,v in enumerate(t))
    assert total<S*d
    return F(total,S*d)
@lru_cache(None)
def floatrows(shape):
    import numpy as np
    from scipy.sparse import csc_matrix
    return csc_matrix(np.array(rows(shape),dtype=float)/S)
def propose(x):
    import numpy as np
    from scipy.optimize import linprog
    u=configs(x);shape=tuple(t[1]for t in u)
    A=floatrows(shape);t=target(shape,u)
    res=linprog(-np.array(t,dtype=float)/S,A_ub=A,b_ub=np.ones(A.shape[0]),
                method="highs-ds",options=dict(presolve=False))
    assert res.success
    if -res.fun>.999997:return None
    for k in range(2,11):
        w=[k]+[[i,h]for i,v in enumerate(res.ineqlin.marginals) if (h:=round(-float(v)*10**k))>0]
        try:val=cost(x,w)
        except AssertionError:continue
        if val<F(999999,10**6):return w
    return None
def prune(pool,cert):
    K=set();H=[];tests=[]
    for n,x in enumerate(sorted(pool)):
        w=propose(x) if cert is None else cert[n]
        tests.append(w)
        if w is not None:H.append(cost(x,w))
        else:K.add(x)
    assert cert is None or cert==tests
    print('pool, removed, multipliers, max',len(pool),len(H),sum(len(w)-1 for w in tests if w is not None),float(max(H)),flush=True)
    return K,tests
def screen(data=None):
    B=b.local()
    E=slot(2,B);M=slot(3,B)
    assert set(E)==set(map(etag,N)) and len(M)==90
    for t in M:
        for i,j in combinations(range(3),2):assert swap(t,i,j)in M and swap(swap(t,i,j),i,j)==t
    atoms={pair(t,0,f) for t in M for f in N}
    atoms={x for x in atoms if sum(t[0]for t in x) and sum(t[1]for t in x)}
    G,c1=prune(atoms,None if data is None else data[0])
    transitions={tuple(sorted((f,g)))for f in N for g in N if pair(etag(f),0,g)in G}
    K={(t,j):{f for f in N if pair(t,j,f)in G}for t in M for j in range(3)}
    singles=[];halves=[];tests=set()
    for t in M:
        for f in product(*(sorted(K[t,j])for j in range(3))):
            if tuple(sorted(f))!=f or not any(etag(g)[0]&1 for g in f):continue
            a=tuple(trip(t,f[:j]+f[j+1:],j)for j in range(3))
            tests.update(a);singles.append((t,f,a))
        for f,g in product(sorted(K[t,1]),sorted(K[t,2])):
            if f>g:continue
            a=trip(t,(f,g),0)
            tests.add(a);halves.append((t,f,g,a))
    print('pair screen',len(transitions),len(singles),len(halves),len(tests),flush=True)
    H,c2=prune(tests,None if data is None else data[1])
    singles=[(t,f)for t,f,a in singles if all(t0 in H for t0 in a)]
    halves=[(t,f,g)for t,f,g,a in halves if a in H]
    print('singletons, halves',len(singles),len(halves),flush=True)
    return transitions,singles,halves,[c1,c2]

packed=[
    (569948214,462853365,-103069013,-24132749,1442410459,136276145,31907922,433735144,121367610,115396682),
    (874190661,331716962,41575012,167979512,1727904924,-8274724,-319787130,73552569,130115538,541281090),
    (989024365,878036525,-182182416,-31236646,1100721798,-38135556,-59257115,384451663,112971838,203962727),
    (907140647,218501771,-60963824,107464931,931441727,87963512,-155059051,279036777,108760424,627729364),
    (251035209,251073290,-3508064,5445306,884891398,-4582606,7113237,499425344,246785825,352073092),
    (906556610,726515755,-202011,44126353,1394361848,1460446,-319013697,113573088,113163770,489439682),
    (730449567,165204221,-138485319,154407720,1330373992,207776207,-231665355,440430391,68980029,450155489),
    (780833238,231016771,-87175583,116326468,257729854,5311659,61204011,420988677,336671481,639875250),
    (257088577,314732431,-12344067,-57757150,1170945143,59315492,-173452123,405887541,168063649,315688950),
    (919804210,244698844,-80699320,78694140,252009519,14272117,-13917490,298977265,219638248,576744148),
    (530047821,530047821,-29149081,-29149081,530047821,-29149081,-29149081,338264321,338264321,338264321),
    (119340246,420778232,16412349,4654836,1483609486,57867815,16412349,476295042,135085808,38312755),
    (885787953,251225334,47448689,167297924,71252006,13457298,47448689,39300983,138570171,488580456),
    (944665170,944665170,-146413514,-146413514,944665170,-146413514,-146413514,350888536,350888536,350888536),
    (829808372,903441551,-33449415,-13102720,983608583,-36417554,-14265392,238993645,93617985,36671800),
    (797417076,797417076,25983236,25983236,797417076,25983236,25983236,150067985,150067985,150067985),
    (875615339,366798833,46373387,154453365,153653526,19426001,64701144,39472081,131467550,437871948),
    (953142063,953142063,-137587473,-137587473,953142063,-137587473,-137587473,319202208,319202208,319202208),
    (832783592,583201196,21637819,77896104,1165294715,58920617,-70679564,153094137,113994750,245132773),
    (876883343,751368278,-46679595,-30084398,1280604684,-47126029,-235515788,250028260,157120502,370004173),
    (839281902,585533305,4028180,72012599,1174682762,50844932,-89497677,167147499,116552273,295819846),
    (862739345,739010014,-24618337,-23614488,1239004882,-19977716,-202799525,225001208,155575203,355252493),
    (827412966,626926066,3392124,42949076,1076282373,43663569,12307228,170376076,124433710,293223094),
    (846058988,729289180,-22907650,-32004839,1273875421,8756143,-73602334,201612165,129715079,262663275),
    (967392571,281571666,-89954781,50626809,336346647,-29205022,7677934,272045966,199043764,528177021),
    (867690256,356116129,-55552841,88245085,423266536,-17962299,42400980,288226825,216251990,515590482),
]
def gram(i):
    it=iter(packed[N.index(i)])
    R=[[0]*4 for j in I]
    for j,k in combi(I,2):R[k][j]=R[j][k]=next(it)+40*int(j==k)
    return R
P={i:gram(i) for i in N}
def rev(i):return N[list(map(etag,N)).index(swap(etag(i),0,1))]
def table(t,d):
    a,s,m=t
    U=b.kernel(a.bit_count(),s,m)
    J0=[j for j in range(d)if bit(a,j)]
    return tuple(tuple(math.ceil(D*x)for x in U[word(h,J0)])for h in range(1<<d))
E={i:b.edge(table(etag(i),2))for i in N}
from branch import mul,transpose,pos
def turn(A):return [[A[i][j]for j in J]for i in J]
@lru_cache(None)
def advance(f,g):
    return mul(mul(E[f],turn(P[g])),E[rev(f)])
def edges(G):
    Z={i:[]for i in N}
    for i in N:
        j=rev(i)
        assert E[j]==[list(v)for v in transpose(E[i])]
        pos([u+v for u,v in zip(P[i],E[i])]+[u+v for u,v in zip(E[j],P[j])])
        for g in N:
            if tuple(sorted((j,g))) not in G:continue
            Z[i].append(g)
            A=mul(mul(P[j],turn(P[g])),P[j])
            pos([[D**2*P[j][x][y]-A[x][y]for y in I]for x in I])
    print('edge blocks, ordered transitions',len(P),sum(map(len,Z.values())),flush=True)
    return Z
@lru_cache(None)
def vertex(t):return b.vertex(table(t,3))
def kron(A,B):
    return [[x*y for x in a for y in c]for a in A for c in B]
@lru_cache(None)
def outer(i,j):return kron(P[i],P[j])
@lru_cache(None)
def left(t,i,j):
    V=vertex(t)
    return mul(mul(V,outer(i,j)),transpose(V))
def dot(A,B):
    return sum(x*y for a,b0 in zip(A,B,strict=True)for x,y in zip(a,b0,strict=True))
def sq(A):
    return sum(x*y for a,c in zip(A,zip(*A))for x,y in zip(a,c))
def singles(B,Z):
    peak=[0]*3;visited=0
    for t,g in B:
        Q=[];F0=None
        for k,i in enumerate(g):
            j,h=g[:k]+g[k+1:]
            v=t
            if k==2:v=swap(v,1,2)
            if k:v=swap(v,0,1)
            H=left(v,j,h)
            A=mul(H,P[i])
            Q.append(sq(A))
            T=dot(H,P[i])**2
            if F0 is None:F0=T
            assert T==F0
            for w in Z[i]:
                peak[2]=max(peak[2],dot(H,advance(i,w))**2)
                visited+=1
        peak[0]=max(peak[0],sum(Q)+2*max(Q))
        peak[1]=max(peak[1],4*max(Q)+F0)
    den=5*D**10
    assert peak[0]<den and 125*peak[1]<127*den
    assert peak[2]*1000<1005*D**14
    print('B3, B2, changed, changes',peak[0]/den,peak[1]/den,peak[2]/D**14,visited,flush=True)
def singles4(t,i,j,H):
    # H on the shared leg includes the metric supplied by the other endpoint
    u=vertex(swap(t,0,1));v=vertex(swap(swap(t,1,2),0,1))
    X=mul(mul(mul(u,kron(H,P[j])),transpose(u)),P[i])
    Y=mul(mul(mul(v,kron(H,P[i])),transpose(v)),P[j])
    return sq(X),sq(Y)
def cross4(t,u,p,q,r,s):
    # the two cross partitions of a direct pair
    A=vertex(t);B=vertex(u)
    M=mul(transpose(A),[B[j]for j in J])
    out=[]
    for z in (False,True):
        R=[[M[4*i+j][4*l+k if z else 4*k+l]for j in I for l in I]for i in I for k in I]
        h,g=(s,r)if z else (r,s)
        H=mul(mul(mul(R,outer(q,g)),transpose(R)),outer(p,h))
        out.append(sq(H))
    return out
def change4(t,i,j,H,Z):
    peak=n=0
    for a,c,h in ((i,j,t),(j,i,swap(t,1,2))):
        V=vertex(h)
        for w in Z[a]:
            X=mul(mul(V,kron(advance(a,w),P[c])),transpose(V))
            peak=max(peak,dot(H,X)**2)
            n+=1
    return peak,n
def direct(C,Z):
    den=D**16
    tested=large=altered=count=0
    peak=[0]*8
    flip={c:turn(left(*c))for c in C}
    for h0,h1 in combi(C,2):
        t,p,q=h0;u,r,s=h1
        if not (t[0]&1 or u[0]&1) or t[0]==u[0]==1:continue
        if not u[0]&1 and not (etag(p)[0]&1 or etag(q)[0]&1):continue
        if not t[0]&1 and not (etag(r)[0]&1 or etag(s)[0]&1):continue
        tested+=1
        H=left(*h0);K=left(*h1)
        A=flip[h0];B=flip[h1]
        F0=dot(H,B)**2
        peak[0]=max(peak[0],F0)
        # Every S4 fourth power is at most the squared Hilbert-Schmidt square.
        if 100*F0<96*den:continue
        large+=1
        Q=singles4(*h0,B)+singles4(*h1,A)
        mid=sq(mul(H,B))
        cr=cross4(t,u,p,q,r,s)
        assert max(*Q,mid,*cr)<=F0
        peak[1]=max(peak[1],max(cr))
        peak[2]=max(peak[2],sum(Q)+max(*Q,mid,*cr))
        for i,j,d in [(0,1,mid),(2,3,mid),(0,2,cr[0]),(1,3,cr[0]),(0,3,cr[1]),(1,2,cr[1])]:
            z=3 if i//2==j//2 else 4
            peak[z]=max(peak[z],Q[i]+Q[j]+d+2*max(Q[i],Q[j],d))
        peak[5]=max(peak[5],4*mid+F0)
        peak[6]=max(peak[6],4*max(cr)+F0)
        peak[7]=max(peak[7],4*max(Q)+F0)
        if F0>=den:
            for v,h in ((h0,B),(h1,A)):
                mx,a=change4(*v,h,Z)
                altered=max(altered,mx)
                count+=a
    assert peak[0]*1000<1031*den and peak[1]*100<96*den
    bounds=[(1,1),(127,125),(125,127),(127**2,125**2),(125**2,127**2),(1,1)]
    for a,(num,d)in zip(peak[2:],bounds,strict=True):
        assert d*a<5*num*den
        assert 96*d<100*num
    assert 100*altered<99*D**20
    print('C, large, changed',tested,large,count,flush=True)
    print('large maxima',[x/den for x in peak[:2]]+[x/(5*den) for x in peak[2:]],altered/D**20,flush=True)
def verify(raw):
    G,B,C,checks=screen(None if raw is None else json.loads(raw))
    Z=edges(G)
    singles(B,Z)
    direct(C,Z)
    enc=json.dumps(checks,separators=(',',':')).encode()
    print('bytes, SHA256',len(enc),hashlib.sha256(enc).hexdigest())
    return enc
if __name__=='__main__':
    if len(sys.argv)!=3 or sys.argv[1]not in ('--read','--save'):raise SystemExit('--read FILE or --save FILE')
    if sys.argv[1]=='--read':verify(open(sys.argv[2],'rb').read())
    else:open(sys.argv[2],'xb').write(verify(None))
