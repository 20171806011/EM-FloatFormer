"""A reciprocal AND with an arbitrary signed extra literal, both directions.
Independent enclosure checks. Use Python 3.10+ with assertions.
The proof, including the exact equality and two exceptional components,
is in MATCHED.md. No floating-point operations or external dependencies.
"""
import itertools as it
from functools import lru_cache
from fractions import Fraction as Q
from iv import Interval as I,span
q=span('.452635694306432','.452635694308432')
r=span('.283617917258245','.283617917258445')
P=1+q*q+2*q*r*r
d=q*r*(1-r)/P
eps=1-(1+q*r)**2/P
def bits(k):return it.product(range(2),repeat=k)
def hi(*a):return I.raw(max(x.lo for x in a),max(x.hi for x in a))
def lo(*a):return I.raw(min(x.lo for x in a),min(x.hi for x in a))
def absiv(a):return hi(a,-a,I(0))
def prod(xs):
    t=I(1)
    for a in xs:t=t*a
    return t
@lru_cache(None)
def K(x,y,a,b):
    return q**(x+y)*r**((x^(y&a))+(y^(x&b)))/P
def H(x,a,b):return K(x,0,a,b)+K(x,1,a,b)
def M(x,a):return H(x,a,a)
def local():
    assert 0<d<I('.072') and eps>0
    # H(0,a,b) is independent of b by construction.
    for a in range(2):
        assert H(1,a,1-a)<M(1,a)
        tv=absiv(K(1,0,a,1)/H(1,a,1)-K(1,0,a,0)/H(1,a,0))
        assert tv<I('.54')
        assert M(1,a)/(M(1,a)+r*M(0,a))<I('.451')
    for x,a in bits(2):assert r*M(x,a)<M(x,1-a)
    assert I('.451')*I('.54')<I('.25')
    print('conditional variation < .54, one-label probability < .451, joint port base .25')
def table(s):
    if len(s)==1:return {(x,a):M(x,a^s[0]) for x,a in bits(2)}
    return {(x,y,a,b):K(x,y,a^s[0],b^s[1]) for x,y,a,b in bits(4)}
types=list(bits(1))+list(bits(2))
T={s:table(s) for s in types}
U=[[I(1),I(Q(5,6))],[I(0),I(Q(9,10))]]
V=[[I(1),I(Q(-25,27))],[I(0),I(Q(10,9))]]
def gauge(s):
    k=len(s)
    def w(p,t):
        return prod(U[a][b] if j<k else V[b][a] for j,(a,b) in enumerate(zip(p,t)))
    return {p:sum(w(p,t)*x for t,x in T[s].items()) for p in bits(2*k)}
G={s:gauge(s) for s in types}
def det(a):
    if len(a)==1:return a[0][0]
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in a[1:]]) for j,x in enumerate(a[0]))
def splits(a,S):
    k=len(next(iter(a)))
    def pos(w,W):return tuple(w[i] for i in W)
    R=[i for i in range(k) if i not in S]
    return {(pos(w,S),pos(w,R)):t for w,t in a.items()}
def norms():
    mini=I(1);mx=I(0);n=m=0
    for s in types:
        k=len(s)
        for h in range(1,k+1):
            for S in it.combinations(range(2*k),h):
                A=splits(G[s],S)
                B=[[int(i==j)-sum(A[i,u]*A[j,u] for u in bits(2*k-h))
                    for j in bits(h)] for i in bits(h)]
                for j in range(1,len(B)+1):
                    val=det([row[:j] for row in B[:j]])
                    assert val>0,(s,S,j,val)
                    mini=lo(mini,val)
                n+=1
    print('operator tests',n,'minimum leading minor',mini)
    for s,t in it.product(types,repeat=2):
        k,j=len(s),len(t)
        for h in range(1,2*min(k,j)+1):
            if h==2*k==2*j:continue
            for a in it.combinations(range(2*k),h):
                for b in it.permutations(range(2*j),h):
                    if any((i<k)==(l<j) for i,l in zip(a,b)):continue
                    A=splits(G[s],a);B=splits(G[t],b)
                    val=sum(sum(A[w,x]*B[w,y] for w in bits(h))**2
                            for x in bits(2*k-h) for y in bits(2*j-h))
                    assert val<I('.999'),(s,t,a,b,val)
                    mx=hi(mx,val);m+=1
    print('open pair contractions',m,'max squared Frobenius norm',mx)
def closed():
    for n in (2,3):
        count=equal=bad=0
        mx=I(0)
        for labs in it.combinations_with_replacement([(0,),(1,),(0,1)],n):
            slots=[(i,v) for i,a in enumerate(labs) for v in a]
            L=len(slots)
            by=[[l for l,(i,v) in enumerate(slots) if i==j] for j in range(n)]
            for E in it.permutations(range(L)):
                if any(slots[j][0]==slots[h][0] or slots[j][1]==slots[h][1] for j,h in enumerate(E)):continue
                # No isolated cell is possible. For 2 or 3 cells this is connected.
                for sg in bits(L):
                    count+=1
                    def term(vals):
                        return prod(T[tuple(sg[j] for j in ix)][tuple(vals[j] for j in ix)+
                            tuple(vals[E[j]] for j in ix)] for ix in by)
                    v=sum(term(w) for w in bits(L))
                    if n==2 and L==4 and sum(sg)==0:
                        assert not (v<1 or 1<v) # exact A, by the analytic identity
                        equal+=1
                    elif (n,L) in [(2,2),(3,4)] and sum(sg)==L:
                        assert 1<v<I('1.00438')
                        bad+=1
                    else:
                        assert v<1,(labs,E,sg,v)
                        mx=hi(mx,v)
        print('closed order',n,'tested',count,'analytic A',equal,'exceptional',bad,'other max',mx)
        assert bad==1 and equal==int(n==2)
def raw_block(n,kinds):
    # R = X_i,Y_j for n=2, and X_i,Y_j,X_c,Y_c for n=3.
    # O = Y_i,X_j. External bits are the signed literal answers.
    def inp(k,s,peer,center):
        t,w=k
        return w^dict(ext=s,peer=peer,center=center,const=0)[t]
    def calc(uv,R,O):
        X,Y=R[:2];U1,V1=O
        if n==3:
            xx,yy=R[2:]
            a,z=1-yy,1-xx
            c=K(xx,yy,1-Y,1-X)
        else:
            a,z=1-Y,1-X
            c=I(1);xx=yy=0
        b=inp(kinds[0],uv[0],V1,xx)
        e=inp(kinds[1],uv[1],U1,yy)
        return c*K(X,U1,a,b)*K(V1,Y,e,z)
    return {(uv,R,O):calc(uv,R,O) for uv in bits(2) for R in bits(2*n-2) for O in bits(2)}
def exceptional():
    ext=('ext',0)
    for n in (2,3):
        fixed=[(t,k) for t in (['const','peer']+(['center'] if n==3 else [])) for k in range(2)]
        Rs=list(bits(2*n-2))
        def summary(A):
            return {(uv,R):sum(A[uv,R,O] for O in bits(2)) for uv in bits(2) for R in Rs}
        # Both external addresses absent
        total=I(0)
        for kinds in it.product(fixed,repeat=2):
            if all(k[0]=='peer' for k in kinds):continue # another label cycle
            A=raw_block(n,kinds)
            total=hi(total,sum(A[(0,0),R,O] for R in Rs for O in bits(2)))
        assert total<1
        print(n,'zero external max',total)
        # One external address. Endpoint exchange is a bank swap.
        one=I(0);var=I(0)
        for k in fixed:
            A=raw_block(n,[k,ext])
            W=summary(A)
            env={R:hi(*(W[(0,t),R] for t in (0,1))) for R in Rs}
            mass=sum(env.values())
            tv=sum(env[R]*sum(absiv(A[(0,0),R,O]/W[(0,0),R]-A[(0,1),R,O]/W[(0,1),R])
                        for O in bits(2))/2 for R in Rs)/mass
            assert mass<1 and tv<I('.11')
            one=hi(one,mass);var=hi(var,tv)
        print(n,'one external max',one,'mean TV max',var)
        W=summary(raw_block(n,[ext,ext]))
        if n==2:
            A=H(1,0,0);B=H(1,0,1);u=(A*A-B*B)/2
            assert u>0
            H0={R:W[(1,1),R]-(u if sum(R)==1 else I(0)) for R in Rs}
            assert H0[1,0]>W[(0,1),(1,0)] and H0[0,1]>W[(1,0),(0,1)]
            mass=sum(H0.values())+2*u
            sw=2*u/mass
            assert mass<I('.997') and sw<I('.0075')
        else:
            F={(t,R):hi(W[(t,0),R],W[(t,1),R]) for t in (0,1) for R in Rs}
            diff={(t,R):(F[t,R]-F[1-t,R]).pluspart() for t in (0,1) for R in Rs}
            D=[sum(diff[t,R] for R in Rs) for t in (0,1)]
            assert 0<D[0]<D[1]
            H0={R:F[1,R]-diff[1,R]*D[0]/D[1] for R in Rs}
            mass=sum(F[1,R] for R in Rs)
            sw=D[0]/mass
            assert mass<I('.9976') and 0<sw<I('.0034')
        assert all(t>0 for t in H0.values())
        for J in [(0,),(1,),(0,1)]:
            prob=sum(t for R,t in H0.items() if all(R[j] for j in J))/sum(H0.values())
            assert prob*I('.54')**len(J)<I('.25')**len(J)
        print(n,'two external mass',mass,'switch probability',sw)
    for upper,prob in [(I('.997'),I('.0075')),(I('.9976'),I('.0034'))]:
        ratio=upper*(1+prob/4)*(7*I('1.25')**2*prob*I('.0075')).exp()
        assert ratio<I('.9995')
        print('final per component upper',ratio)
if __name__=='__main__':
    local()
    norms()
    closed()
    exceptional()

