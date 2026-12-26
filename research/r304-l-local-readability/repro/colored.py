"""Section 8.5: exact finite tests of ordered substitutions and cross terms.
Under an arbitrary fixed center the different colors are NOT orthogonal.
The stronger identity uses both orientations of the triangular coefficient.
"""
from fractions import Fraction as F
from itertools import product
from math import prod

n=4; dim=tuple(range(n)); vv=list(product((0,1),repeat=n))
subsets=[tuple(i for i in dim if q[i]) for q in vv]
color=(0,1,2,0); ranks=3
groups=list(product(range(1,1+ranks),range(3)))
pairs=[(g,h) for g in groups for h in groups if g<h and g[1]!=h[1]]
a=F(1,5);b=F(1,16);theta=(a-b)/(1-2*b);sd=F(2,5)
gam=b*(1-b)/(a*(1-a))
def mass(y,p):return prod(p if t else 1-p for t in y)
def f(v):
    i=sum(x<<j for j,x in enumerate(v))
    return F((i*i+3*i+5)%17-8,8)
def chi(v):return [(t-a)/sd for t in v]
def mono(x,S):return prod(x[i] for i in S)
fourier={S:sum(mass(v,a)*f(v)*mono(chi(v),S) for v in vv) for S in subsets}
def selected(S,l):
    if len(S)<l or len({color[i] for i in S[-l:]})!=l:return None
    return S[-l]

def coefficients(v):
    X=chi(v)
    assert sum(fourier[S]*mono(X,S) for S in subsets)==f(v)
    D={g:[F(0)]*n for g in groups}
    H={g:[[F(0)]*n for _ in dim] for g in groups}
    for S in subsets:
        for l in range(1,ranks+1):
            i=selected(S,l)
            if i is None:continue
            g=(l,color[i])
            D[g][i]+=fourier[S]*mono(X,[k for k in S if k!=i])
            for j in S:
                if j<=i:continue
                assert color[j]!=color[i]
                H[g][i][j]+=fourier[S]*mono(X,[k for k in S if k not in (i,j)])
    return D,H
coeff={v:coefficients(v) for v in vv}
def ip(x,y):return sum(p*q for p,q in zip(x,y))
def decomp(g,h,N,D,H):
    A=[sum(N[i]*H[g][i][j] for i in dim) if color[j]==h[1] else F(0) for j in dim]
    C=[sum(N[j]*H[g][i][j] for j in dim if color[j]==h[1]) for i in dim]
    dbar=[x-z for x,z in zip(D[g],C)]
    assert ip(N,D[g])==ip(N,dbar)+ip(N,A)
    return A

def main():
    mse=F(0);nonzero=0
    for y in vv:
        p=[b+(1-2*b)*x for x in y]
        cross={gh:F(0) for gh in pairs}
        ordered={gh:F(0) for gh in pairs}
        for v in vv:
            q=prod(t if w else 1-t for t,w in zip(p,v))
            N=[(t-u)/sd for t,u in zip(v,p)]
            D,H=coeff[v]
            scores={g:ip(N,D[g]) for g in groups}
            aux={(g,c):decomp(g,(0,c),N,D,H) for g in groups for c in range(3) if g[1]!=c}
            for g,h in pairs:
                cross[g,h]+=q*scores[g]*scores[h]
                ordered[g,h]+=gam*q*(ip(D[h],aux[g,h[1]])+ip(D[g],aux[h,g[1]]))
            mse+=mass(y,theta)*q*(f(v)-sum(scores.values())/(ranks*gam))**2
        assert cross==ordered
        nonzero+=sum(int(z!=0) for z in cross.values())
    assert nonzero>0
    predicted=F(0)
    for S,w in fourier.items():
        r=sum(int(selected(S,l) is not None) for l in range(1,ranks+1))
        predicted+=w*w*((1-F(r,ranks))**2+F(r,ranks*ranks)*(1/gam-1))
    assert mse==predicted
    print('conditional cross checks',len(vv)*len(pairs),'nonzero',nonzero)
    print('ideal residual second moment',mse,'exact match on all Fourier sets')
    print('PASS')
if __name__=='__main__':main()
