"""R304. Pair main addresses, arbitrary signs, selector permutations.
Verify an upper bound incorporating prescribed raw pins and backup values."""
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
from math import lcm, prod
if not __debug__: raise RuntimeError("enable assertions")
D=10**15
Q,R=452635694307433,283617917258345
P=D**3+452635694307431**2*D+2*452635694307431*283617917258344**2
C=D*P
rho=F("0.999245")
L=F("1.0363064")
scale=F("1.0525373")
zs=list(map(F,["0.8236718","0.9117841","0.3646113","1.1487636"]))
mu=list(map(F,["0.9931667","1.0255199","1.0166731","0.9842548"]))
p0,p1,g00,g01,g11=map(F,["0.9283553","0.4533191","0.854547","0.4375711","0.2240585"])
G=[[F(1),p0,p1],[p0,g00,g01],[p1,g01,g11]]
def bits(m):return product(range(2),repeat=m)
def labels():
    return product(range(2),range(2),range(4))
@lru_cache(None)
def raw(s,t,k):
    A=[]
    for x,y,a,b in bits(4):
        f=s if a else y^(k&1)
        h=t if b else x^(k>>1)
        i=x+y
        j=(x^f)+(y^h)
        A.append(Q**i*R**j*D**(4-i-j))
    return A
@lru_cache(None)
def wire(o,d,h):
    # o=1 output, o=0 input. h=0 free, 1 pinned zero, 2 pinned one.
    if h:
        a=mu[2*h-2+d]**(2*o-1)
        return [[a*(j==h-1) for j in range(2)]]
    r,s=zs[2*d:2*d+2]
    a=scale**(d*(2*o-1))
    if o:return [[a,a*r],[0,a*s]]
    return [[a,0],[-a*r/s,a/s]]
def T(lab,flags):
    u,v,s,t,k=lab
    B=raw(s,t,k)
    for i,(h,d) in enumerate(zip(flags,lab)):
        A=wire(int(i<2),d,h)
        m=len(B)//2
        B=[r*a+z*b for a,b in zip(B[:m],B[m:]) for r,z in A]
    factor=L**(s+t)/(C*rho*G[flags[0]][flags[1]])
    return [x*factor for x in B]
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**k*v*det([a[:k]+a[k+1:] for a in M[1:]])
               for k,v in enumerate(M[0]))
@lru_cache(None)
def index(A):
    B=A+tuple(i for i in range(4) if i not in A)
    return [sum(v<<(3-j) for j,v in zip(B,x)) for x in bits(4)]
def gram(data,A):
    n=2**(4-len(A))
    p=[data[i] for i in index(A)]
    rows=[p[i:i+n] for i in range(0,16,n)]
    return [[sum(x*y for x,y in zip(a,b)) for b in rows] for a in rows]
def rows(H):return [x for a in H for x in a]
def verify():
    # Positive parameters determine the weights. Use exact decimals throughout.
    assert 0<rho<1<L and scale>0 and min(zs+mu)>0
    assert 1>p0>p1>0 and 1>g00>g01>g11>0
    # ln(1/(qr)) < 2.06 by a finite lower bound for exp(2.06)
    t=S=F(1)
    for j in range(1,20):
        t*=F(206,100*j)
        S+=t
    assert S*(Q-2)*(R-1)>D**2
    for h,y,b in [(46,999946,13),(47,999802,48),(48,999668,80),(49,999543,110),
                  (50,999427,139),(51,999320,165),(52,999245,183)]:
        u=L**(-h)
        A=p0+p1*u
        B=g00+2*g01*u+g11*u*u
        z=F(y,10**6)
        print("degree",h,float(A),float(B),flush=True)
        assert rho<=z<1 and max(A*A,B)<=(z/rho)**h
        assert (1-z)>F(b,10**6)*F(412,100)
    labs=[(a,b,s,t,k) for a,b in bits(2) for s,t,k in labels()]
    peak=F(0)
    n=0
    for h in product(range(3),repeat=4):
        if not any(h):continue
        for lab in labs:
            v=sum(w*w for w in T(lab,h))
            peak=max(peak,v);n+=1
            assert v<1,(h,lab,float(v))
    print("special",n,float(peak),flush=True)
    assert n==5120
    store={};n=0
    for lab in labs:
        Y=T(lab,(0,0,0,0))
        d=lcm(*(x.denominator for x in Y))
        z=[int(d*x) for x in Y]
        for k in range(1,5):
            for H in combinations(range(4),k):
                for J in {H,tuple(reversed(H))}:
                    M=gram(z,J)
                    store[lab,J]=d*d,rows(M)
                if k>2:continue
                m=len(M)
                for h in range(1,m+1):
                    assert det([[d*d*(i==j)-M[i][j] for j in range(h)] for i in range(h)])>0
                n+=1
    print("flattenings",n,flush=True)
    assert n==640
    peak=F(0);n=0
    for k in range(1,5):
        for H in combinations(range(4),k):
            J=tuple(3-i for i in H)
            for i,j in product(labs,repeat=2):
                if any(i[s]!=j[t] for s,t in zip(H,J)):continue
                e,A=store[i,H];d,B=store[j,J]
                z=sum(a*b for a,b in zip(A,B))
                assert 0<=z<d*e,(i,j,H)
                peak=max(peak,F(z,d*e));n+=1
    print("contractions",n,float(peak),flush=True)
    assert n==16640
    n=0;peak=F(0)
    # All derangements on three indices are shifts by +1 or -1.
    for p,b in product([1,2],repeat=2):
        index3=[]
        for a in bits(6):
            index3.append(tuple(8*a[i]+4*a[3+i]+2*a[3+(i+p)%3]+a[(i+b)%3] for i in range(3)))
        for s,t,k in product(labels(),repeat=3):
            A,B,C0=raw(*s),raw(*t),raw(*k)
            z=sum(A[i]*B[j]*C0[l] for i,j,l in index3)
            v=z*L**(sum(s[:2]+t[:2]+k[:2]))/(C*rho)**3
            assert v<1
            peak=max(peak,v);n+=1
    print("triangles",n,float(peak),flush=True)
    assert n==16384
if __name__=="__main__": verify()
