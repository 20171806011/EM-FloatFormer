"""Exact Gaussian covariance/contrast checks; no Monte Carlo or data."""
from fractions import Fraction as F
from itertools import product
from random import Random


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))


def basis(n,k):
    return tuple(int(i==k) for i in range(n))


def cov(a,b,S):
    return dot(a,[dot(row,b) for row in S])


def gram(vectors,S):
    return [[cov(a,b,S) for b in vectors] for a in vectors]


def eps_model(p,signs):
    q,v,c,u,r,s=map(F,p[:6])
    private=list(map(F,p[6:]))
    assert len(signs)==len(private)
    n=3+len(private)
    S=[[F(0) for _ in range(n)] for _ in range(n)]
    S[0][:3]=[q,c,r];S[1][:3]=[c,v,s];S[2][:3]=[r,s,u]
    for i,x in enumerate(private,3):S[i][i]=x
    assert all(S[i][i]>sum(abs(z) for j,z in enumerate(S[i]) if j!=i) for i in range(n))
    A,C=basis(n,0),basis(n,1)
    refs=[]
    for j,sgn in enumerate(signs,3):
        z=list(basis(n,j));z[2]=sgn;refs.append(tuple(z))
    contrasts=[diff(z,refs[0]) for z in (A,C,*refs[1:])]
    return S,A,C,refs,gram(contrasts,S)


def cross(S,A,C,R):
    # +,+,- when U is orthogonal, or +,+,-,- when coupling is arbitrary.
    if len(R)==3:
        zs,zt=R[1:]
        return tuple((cov(diff(A,R[0]),diff(w,zs),S)+cov(diff(A,R[0]),diff(w,zt),S))/2
                     for w in (A,C))
    assert len(R)==4
    av=lambda a,b:tuple((F(x)+y)/2 for x,y in zip(a,b))
    r0,r1=av(R[0],R[2]),av(R[1],R[3])
    return tuple(cov(diff(A,r0),diff(w,r1),S) for w in (A,C))


def two_known_errors_demo(K,q,v):
    # D=c/v sum ζ_i + U, allowing each ζ_i mutually independent.
    # Feasibility of that latent U gives the endpoint 4v/K.
    c=q/2
    latent=q-K*c*c/v
    if latent<0:return None
    S=[F(v)]*K+[latent]
    D=[c/v]*K+[F(1)]
    R=[diff(D,basis(K+1,i)) for i in range(K)]
    V=[[sum(x*y*d for x,y,d in zip(a,b,S)) for b in R] for a in R]
    assert all(V[i][j] == (v if i==j else 0) for i,j in product(range(K),repeat=2))
    return V


def main():
    b=(4,4,2,4,0,0)
    masks=0
    for det in (F(1),F(1,2),F(1,4)):
        M=[]
        for d in (-det,det):
            p=(4+d,4+d,2+d,4+d,0,0,8-2*d,8-2*d)
            M.append(eps_model(p,(1,-1))[-1])
            assert p[0]-2*p[2]==-d
        assert M[0]==M[1]
        M=[]
        for d in (-det,det):
            p=(4+d,4+d,2+d,4+d,d,d,8,8,8-4*d)
            M.append(eps_model(p,(1,1,-1))[-1])
            assert p[0]-2*p[2]==-d
        assert M[0]==M[1]
        for n in (2,3,4,7):
            M=[]
            for d in (-det,det):
                p=(4-d,4-d,2-d,4+d,0,0)+(8,)*n
                M.append(eps_model(p,(1,)*n)[-1])
                assert p[0]-2*p[2]==d
            assert M[0]==M[1]
            masks+=1
        masks+=2

    white=0
    for k,v in product(range(1,9),map(F,(1,2,3,5))):
        end=4*v/k
        assert two_known_errors_demo(k,F(0),v)==two_known_errors_demo(k,end,v)
        assert two_known_errors_demo(k,end+F(1,16),v) is None
        white+=1
    # Two independent witness noises with variance v=1 admit a truly
    # independent old/new receiver contrast q=2 at the masking endpoint.
    assert two_known_errors_demo(2,F(0),F(1))==two_known_errors_demo(2,F(2),F(1))

    r=Random(821)
    designs=0
    for j in range(240):
        q=r.randint(4,9);v=r.randint(4,9);u=r.randint(5,9);c=F(r.randint(-2,2),2)
        wd=[r.randint(1,9) for _ in range(4)]
        parts=[(q,v,c,u,0,0,*wd[:3]),(q,v,c,u,r.randint(-2,2),r.randint(-2,2),*wd)]
        for p,sgn in zip(parts,((1,1,-1),(1,1,-1,-1))):
            S,A,C,Z,_=eps_model(p,sgn)
            assert cross(S,A,C,Z)==(q,c)
            if len(Z)==4:
                L=diff(A, tuple(F(x+y,2) for x,y in zip(Z[0],Z[2])))
                B=tuple(F(x+y,2) for x,y in zip(Z[1],Z[3]))
                for j in (-1,1):
                    Sg=tuple(a+2*j*b-(1+2*j)*z for a,b,z in zip(A,C,B))
                    assert cov(L,Sg,S)==q+2*j*c
            designs+=1

    known_v=0
    for k in range(100):
        q=r.randint(4,9);v=r.randint(4,9);u=r.randint(5,9);c=F(r.randint(-2,2),2)
        rr=r.randint(-2,2);ss=r.randint(-2,2);w1=r.randint(1,9);w2=r.randint(1,9)
        M=eps_model((q,v,c,u,0,0,w1),(1,))[-1]
        ref=M[1][1]-v
        assert (M[0][0]-ref,M[0][1]-ref)==(q,c)
        M=eps_model((q,v,c,u,rr,ss,w1,w2),(1,-1))[-1]
        uu=v+M[1][2]-M[1][1]
        assert uu==u and uu+M[0][0]-M[0][2]==q
        assert uu+M[0][1]-(M[0][2]+M[1][2])/2==c
        known_v+=2
    for t in (F(-1,2),F(1,2)):
        B=eps_model((4,4,2,4,0,0,8),(1,))[-1]
        G=eps_model((4+2*t,4,2+t,4,t,0,8),(1,))[-1]
        assert B==G

    # One conservative, exact calibration planning fixture; not a rate estimate.
    # Four crossed references with pair-averaged private variance 1, q=4, v=2, c=1.
    Qs=F(4); Vs=F(2); Cs=F(1); vref=F(1)
    M=Qs-2*Cs
    A=Qs+vref;B=Qs+4*Vs-4*Cs+vref
    assert (M,A,B)==(2,5,9)
    product_variance=A*B+M*M
    assert product_variance==49 and product_variance<=2*A*B
    N=8*A*B/(F(1,20)*M*M)
    assert N==1800

    print(f"Exact same-contrast, opposite-margin gauge witnesses: {masks}; "
          f"known-white-witness masking endpoints: {white}.")
    print(f"Crossed three-/four-shot covariance reconstructions: {designs}, "
          "including unequal private variances and unknown coupled common errors.")
    print(f"Known operational RMSE cross-checks: {known_v}; one-shot coupled failure with fixed RMSE.")
    print("Four-shot planning fixture: M=2, Var R=5, Var S=9; "
          "conservative 5%-risk certification with gap 2 uses >1800 independent panels.")
    print("Synthetic Gaussian covariance algebra only; no RF, device, recording, or measurement result.")


if __name__=="__main__":
    main()
