"""Exact finite checks for reference aliasing, quotient coding and minimax parity."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, gcd

def bits(a):
    return [i for i in range(a.bit_length()) if a>>i&1]

def partitions(n):
    xs=[]
    def rec(k):
        if k==n:
            yield tuple(xs)
            return
        v=1<<k
        for i in range(len(xs)):
            xs[i]|=v
            yield from rec(k+1)
            xs[i]^=v
        xs.append(v)
        yield from rec(k+1)
        xs.pop()
    yield from rec(0)

def tol(m,r):
    return [[(i-j)%m for j in range(-r,r+1)] for i in range(m)]

def quotient():
    checks=arcs=0
    for n in range(1,6):
        ps=list(partitions(n))
        for h in range(1,5):
            m=n*h
            for r in range((m-2)//2+1):
                am=[sum(1<<i for i in z) for z in tol(m,r)]
                j=m-(2*r+1)
                L=n-j
                arcs+=m*n
                for c in range(m):
                    complement=[v for v in range(m) if (am[c]>>v)&1==0]
                    for t in range(n):
                        got=any(v%n==t for v in complement)
                        start=(c+r+1)%m
                        assert got==((t-start)%n<j)
                @lru_cache(None)
                def allowed(a,b):
                    vals={((x+y+k*n)%m) for x in bits(a) for y in bits(b) for k in range(h)}
                    mask=sum(1<<i for i in vals)
                    return any(mask&z==mask for z in am)
                feasible=set()
                for a in ps:
                    for b in ps:
                        checks+=1
                        if all(allowed(u,v) for u in a for v in b):
                            feasible.add((len(a),len(b)))
                for C,D in product(range(1,n+1),repeat=2):
                    actual=any(c<=C and d<=D for c,d in feasible)
                    expect=(n+C-1)//C+(n+D-1)//D<=L+1
                    assert actual==expect,(m,n,r,C,D,actual,expect)
    print(f'Quotient: {arcs:,} arc/alias-incidence checks and {checks:,} old/bridge partition pairs (no shape or encoder restriction).')

def dft_periods():
    P=97
    checks=0
    for m in (2,3,4,6,8,12):
        root=pow(5,(P-1)//m,P)
        assert len({pow(root,i,P) for i in range(m)})==m
        powers=[[pow(root,i*k,P) for i in range(m)] for k in range(m)]
        for code in range(1<<m):
            idx=bits(code)
            # Fields with m|P−1 have a faithful m-th root and exact DFT inversion.
            s=[k for k in range(m) if sum(powers[k][i] for i in idx)%P]
            h=gcd(m,*s)
            n=m//h
            got=[j for j in range(m) if all((code>>i)&1 == (code>>((i+j)%m))&1 for i in range(m))]
            assert got==list(range(0,m,n)),(m,code,s,got)
            checks+=1
    print(f'Fourier support: {checks:,} binary profiles checked with exact Fourier inversion field F_97.')

def tau(q,p):
    return sum((F(1) if 2*j>q else F(1,2) if 2*j==q else F(0))*
               comb(q,j)*p**j*(1-p)**(q-j) for j in range(q+1))

def parity():
    checks=0
    for h in (1,2,3,6,9):
        m=2*h
        for q in range(8):
            for p in (F(0),F(1,16),F(1,4),F(2,5),F(1,2)):
                for r in range(h):
                    # Bayes oracle knows x; fix x=0 via translation symmetry.
                    arcs=tol(m,r)
                    oracle=F(0); achieved=[F(0)]*m
                    for zpr in product(range(2),repeat=q):
                        odd=sum(zpr)
                        profile=tuple(p**(odd if y%2==0 else q-odd)*
                                      (1-p)**(q-odd if y%2==0 else odd) for y in range(m))
                        oracle+=max(sum(profile[y] for y in ts) for ts in arcs)/m
                        win=F(1) if odd>q-odd else F(0) if odd<q-odd else F(1,2)
                        for c,ts in enumerate(arcs):
                            # Arc's first point has favored parity; uniform shift
                            # amongst starts of that parity makes risk statewise equal.
                            cp=(c-r)%2
                            prob=(win if cp else 1-win)/h
                            for y in ts: achieved[y]+=prob*profile[y]
                    exact=(r+1-tau(q,p))/h
                    assert oracle==exact and set(achieved)=={exact}
                    assert F(2*r+1,m)<=exact
                    checks+=1
    print(f'Parity: {checks} rational finite-q parameter checks, every common true phase plus unrestricted Bayes oracle.')
    h,r,p=6,4,F(1,4)
    print('M=12, r=4, p=1/4, C=D=2: minimax success', [(q,(r+1-tau(q,p))/h) for q in (1,2,3,5,9)], '; limiting 5/6; zero-bit cap 3/4.')

if __name__=='__main__':
    quotient()
    dft_periods()
    parity()
