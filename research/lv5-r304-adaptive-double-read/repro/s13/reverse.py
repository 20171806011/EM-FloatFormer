"""R304. Relaxed reverse maps, one-sided permutations and backup reuse."""
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
from math import lcm, prod, factorial
if not __debug__: raise RuntimeError("enable assertions")
D=10**15
Q,R=452635694307433,283617917258345
P=D**3+(Q-2)**2*D+2*(Q-2)*(R-1)**2
C=D*P
A,L,d=F("0.99808"),F("1.031413"),F("0.295")
N=10000; b=804; det=N*N-b*b; W=10**12
X=(N,b,b,N); J=(N,-b,-b,N)
Z=[2048,5100,9910,14620]
SIM=[100,105,125,165]; CM=lcm(*SIM)
I=range(4); T=range(2); PAIRS=list(combinations(I,2))
G=[[100000000, 110638687, 143973673, 190754282],
[115050070, 121448008, 138312618, 186976085],
[101246987, 104943808, 114835807, 141529683],
[117320950, 122374079, 136703493, 157576605],
[108865668, 116394569, 170403729, 226537881],
[138313762, 146312813, 164314779, 220797791],
[111271416, 115445527, 124590414, 153216240],
[140566256, 144515702, 170025020, 196520182],
[81110889, 91361563, 135106607, 179515106],
[108596443, 115041350, 128380283, 174490949],
[82750561, 86527849, 94038935, 119948115],
[110449069, 115350349, 135952730, 156860998],
[104090957, 122070112, 173762003, 230498752],
[137255824, 145429237, 163437655, 224258400],
[105618215, 110828679, 121590023, 158551158],
[139889661, 148277597, 172388075, 199098571]]
assert all(v>0 for h in G for v in h) and len(G)==16
def up(a,c):return -(-a//c)
def mul(U,V):
    a,b,c,d=U; e,f,g,h=V
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def one(i,x,g):
    def cell(u,v):
        j=x+v
        k=(x^((1,2,13,14)[i]>>(2*u+v)&1))+(g^u)
        return Q**j*R**k*D**(4-j-k)
    return tuple(cell(u,v) for u in T for v in T)
RAW=[[[one(i,x,g) for g in T] for x in T] for i in I]
def tests():
    for i in I:
        for x in T:
            for raw in RAW[i][x]:
                assert min(mul(J,raw))>0 and min(mul(J,mul(raw,X)))>0
        a,h=[max(abs(t[0]*t[3]-t[1]*t[2]) for t in row) for row in RAW[i]]
        v=(C*d)**2-a-h
        assert v>=0 and v*v>=4*a*h
    for z in Z:
        assert min(N*N-b*z,N*z-N*b)>0
def words(*lens):
    for m in lens:yield from product(I,repeat=m)
def idx(w):return w[0]+4*w[1]
def scale(w):return L**sum(i>=2 for i in w)/A**len(w)
@lru_cache(None)
def cache(w):
    if not w:return [[(1,0,0,1)]]
    return rows(w)
def rows(w):
    return [[mul(t,p) for t in r for p in r1]
            for r in cache(w[:-1]) for r1 in RAW[w[-1]]]
def lift(a,c,l):
    # (a,c)/l dominated by nonnegative sum of (1,z/N), weights in units 1/W
    assert a>0 and c>=0
    j=1
    while j<3 and a*Z[j]<N*c:j+=1
    p,q=Z[j-1:j+1]
    h=[0]*4
    h[j-1]=max(0,up((q*a-N*c)*W,l*(q-p)))
    h[j]=max(0,up((N*c-p*a)*W,l*(q-p)))
    assert sum(h)*l>=W*a and sum(x*z for x,z in zip(h,Z))*l>=N*W*c
    return h
def liftrow(r,m):
    t=[mul(J,mul(q,X)) for q in r]
    return [lift(max(N*f[0]+z*f[2] for f in t),max(N*f[1]+z*f[3] for f in t),
                 N*det*C**m) for z in Z]
def wedge(H):
    U=[[H[i][j]*SIM[j]*(CM//SIM[i]) for j in I] for i in I]
    a=min(map(sum,U)); assert a>0
    b=max(sum(abs(U[i][k]*U[j][l]-U[j][k]*U[i][l]) for k,l in PAIRS)
          for i,j in PAIRS)
    return up(b,a*CM)
def mult(w):
    m=len(w)
    H=[liftrow(r,m) for r in cache(w)]
    Y=[[sum(t[i][j] for t in H) for j in I] for i in I]
    a=scale(w)
    K=[[up(x*a.numerator,a.denominator) for x in row] for row in Y]
    u,v=[up(x*a.numerator,a.denominator) for x in (sum(map(wedge,H)),wedge(Y))]
    o=a*d**m
    e=up(o.numerator*W,o.denominator)
    t=max(up(sum(x*y for x,y in zip(row,h)),G[idx(w)][i]) for i,row in enumerate(K) for h in G)
    k=t**3+3*u**3+3*v**3+e**3
    assert k<W**3,(w,k/W**3)
    return (K,u,e,k)
def check2(w,best):
    a=scale(w);h=C**len(w)
    z=sum(max(s[0]+s[3] for s in r) for r in rows(w))
    val=z*a/h
    assert val<1,(w,float(val))
    return max(best,val)
def cycles(B):
    short=F(0)
    for w in words(2,3,4,5):short=check2(w,short)
    direct=[];edge=0;count=0
    for i,j in ((3,3),(3,4),(4,4)):
        for w in words(i):
            Y,u,e,_=B[w]
            for t in words(j):
                M,v,f,_=B[t];count+=1
                h=sum(Y[i][j]*M[j][i] for i in I for j in I)+3*u*v+e*f
                if h>=W*W:
                    direct.append(w+t)
                    short=check2(w+t,short)
                else:edge=max(edge,h)
    print("cycle",len(B),max(b[-1] for b in B.values())/W**3,
          count,edge/W**2,direct,float(short),flush=True)
def step(K,H):
    return [max(up(sum(k*h for k,h in zip(r,row)),W) for row in H) for r in K]
def paths(B):
    # t=0 positive main at final gate, t=1 negative. Classes 1,2,3,>=4
    E=[[[0]*2 for _ in T] for k in range(8)]
    H=[[[[0]*4 for k in range(16)] for v in T] for t in T]
    pref=[]
    for w in words(1,2,3,4,5):
        m=len(w);t=1-w[-1]%2
        s=scale(w);a=s.numerator;h=C**m*s.denominator
        R0=rows(w)
        Y=E[4*t+min(3,m-1)]
        for u in T:
            for v in T:
                j=2*u+v
                y=sum(max(r[j] for r in row) for row in R0)
                Y[u][v]=max(Y[u][v],up(W*a*y,h))
        if m>=3:
            for v in T:
                q0=H[t][v][idx(w)]
                for i,z in enumerate(Z):
                    l=N*N-b*z;p=N*z-N*b
                    y=sum(max(l*r[v]+p*r[v+2] for r in row) for row in R0)
                    q0[i]=max(q0[i],up(W*a*y,det*h))
        if m==3:
            for u in T:
                U=[0]*4
                for row in R0:
                    j=2*u
                    y=max(N*r[j]+b*r[j+1] for r in row)
                    z=max(b*r[j]+N*r[j+1] for r in row)
                    U=[x+y for x,y in zip(U,lift(a*y,a*z,N*h))]
                pref.append((u,U))
    rounds=[]
    for t in T:
        for v in T:
            M=H[t][v]
            for rnd in range(5000):
                M0=[r[:] for r in M]
                for w,(K,*_) in B.items():
                    j=idx(w)
                    M0[j]=[max(a,b) for a,b in zip(M0[j],step(K,M))]
                if M0==M: break
                M=M0
            else:raise ArithmeticError("no closure")
            rounds.append(rnd)
            assert min(min(row) for row in M)>0
            for u,U in pref:
                l=step([U],M)[0]
                E[4*t+3][u][v]=max(E[4*t+3][u][v],l)
    print("paths",rounds,E,flush=True)
    return E
def combine(E,h,l,p):
    z=L**(-h)
    l=F(l,1000);p=F(p,1000)
    R0=(1,l,0,p);S0=(1,-l/p,0,1/p)
    trace=norm=F(0)
    for j,e in enumerate(E):
        for x,y in ((1,z),(z,1)):
            a,b,c,d0=[F(t,W) for row in e for t in row]
            M=(a*x,b*y,c*x,d0*y)
            if j%4!=0:trace=max(trace,M[0]+M[3])
            norm=max(norm,sum(q*q for q in mul(R0,mul(M,S0))))
    return max(1,trace**2,norm)
def run():
    tests()
    B={w:mult(w) for w in words(3,4)}
    cycles(B)
    E=paths(B)
    table=[[27,-198,531,9999873,3],
           [28,-248,548,9997836,52],
           [29,-295,557,9995977,97],
           [30,-344,567,9994271,139],
           [32,-330,558,9991275,211],
           [36,-292,541,9986582,325],
           [40,-325,534,9983187,408],
           [44,-296,525,9980800,466]]
    assert Q*R*sum(F(206,100)**i/factorial(i) for i in range(16))>D**2
    for h,l,p,yy,delta in table+[[108,-95,608,9999890,2]]:
        y=combine(E,h if h<108 else 0,l,p)
        U=F(yy,10**7)
        assert y*A**(2*h)<=U**(2*h)
        assert (1-U)*100>=412*F(delta,10**6)
        print(h, float(y), float(U), delta)
run()
