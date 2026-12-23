"""Python >= 3.10, standard library only. Arithmetic certificate for the R304 proposal.
Does not prove the coding/graph lemmas or global optimality for k=2.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

S = 10**26
@lru_cache(None)
def small_log(x):
    # x in [1,2]. Outward-rounded fixed-point enclosure, in units of 1/S.
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    power = z
    lo = 0
    for i in range(33):
        lo += int(S*2*power/(2*i+1))
        power *= z*z
    assert S*2*power/(67*(1-z*z)) < 1
    return lo, lo+34

L2,U2 = small_log(F(2))
@lru_cache(None)
def ln(x):
    x = F(x)
    assert x > 0
    e = x.numerator.bit_length()-x.denominator.bit_length()
    if x < F(2)**e:
        e -= 1
    v,w = small_log(x/(F(2)**e))
    return F(v+min(e*L2,e*U2),S), F(w+max(e*L2,e*U2),S)

def entropy_bounds(ps):
    assert sum(ps)==1 and min(ps) >= 0
    l = sum(p*ln(1/p)[0] for p in ps if p)
    u = sum(p*ln(1/p)[1] for p in ps if p)
    return l*S/U2,u*S/L2

def h(x):
    return entropy_bounds((x,1-x))

dlo, dhi = map(F, ('0.11002786443835','0.11002786443837'))
blo, bhi = map(F, ('0.0623792733382','0.0623792733383'))
assert h(dlo)[1] < F(1,2) < h(dhi)[0]
assert h(blo)[1]+h(blo+dhi)[1] < 1 < h(bhi)[0]+h(bhi+dlo)[0]
print('oracle d in',float(dlo),float(dhi))
print('full-read regret b in',float(blo),float(bhi))

def dual(q,r,Z):
    # Z is an upper bound per pair. Weighted average of the two regrets.
    assert 0 < q < 1 and 0 < r < 1
    top = ln(F(2)/Z)[0] - 2*ln(1/q)[1]*dhi
    assert top>0
    return top/(2*ln(1/(q*r))[1])

def block(m, f, q, r):
    # f maps the opposite m-bit centre-relative residual to m guesses.
    out=[]
    for x,y in product(range(2**m),repeat=2):
        e0=x.bit_count()+y.bit_count()
        ek=(x^f(y)).bit_count()+(y^f(x)).bit_count()
        out.append((q**e0*r**ek,F(e0,2*m),F(ek,2*m)))
    Z=sum(t[0] for t in out)
    hlow=entropy_bounds(tuple(t[0]/Z for t in out))[0]/m
    D0,Dk=[sum(t[0]*t[j] for t in out)/Z for j in (1,2)]
    return hlow,D0,Dk,Z

def check_mix(w, first, second):
    hh,d0,dk=[(1-w)*first[j]+w*second[j] for j in range(3)]
    assert hh>1
    print('H_lower per pair, D0, Dk:',*[format(float(a),'.13f') for a in (hh,d0,dk)])
    return max(d0-dlo,dk)

q=F('.448655379350730')
r=F('.289204199620689')
c=block(1,lambda x:0,q,r)
p=block(1,lambda x:x,q,r)
assert c[3]==(1+q*r)**2 and p[3]==1+2*q*r*r+q*q
low1=dual(q,r,max(c[3],p[3]))
up1=check_mix(F('.85752058'),c,p)
assert F('.0667869787')<low1<=up1<F('.066786980')
print('one-probe lower and upper',float(low1),float(up1))

q=F('.452635694307432')
r=F('.283617917258345')
p=block(2,lambda x:x,q,r)
a=block(2,lambda x:3 if x==3 else 0,q,r)
up2=check_mix(F('.204070'),p,a)
assert up2 < F('.06665449') < low1
assert low1-up2 > F('.00013248')
print('two-probe achievable upper',float(up2))
print('strict improvement at least (percentage points)',float((low1-up2)*100))

def exhaustive_pair(q,r):
    # 4^4 maps on each bank. Under a fixed first map the best response
    # of the opposite bank maximizes separately in each input row.
    A=range(4)
    wt=[[q**(x.bit_count()+y.bit_count()) for y in A] for x in A]
    e=[[r**((x^g).bit_count()) for g in A] for x in A]
    opt=F(0)
    for f in product(A,repeat=4):
        z=sum(max(sum(wt[x][y]*e[x][f[y]]*e[y][g] for y in A) for g in A) for x in A)
        opt=max(opt,z)
    return opt

best=exhaustive_pair(q,r)
assert best==max(a[3],p[3])
# Conservative rational upper bound on sqrt(best) by integer arithmetic.
from math import isqrt
zup=F(1+isqrt((best.numerator*S*S)//best.denominator),S)
assert zup*zup>best
low2block=dual(q,r,zup)
assert F('.06665444')<low2block<=up2
print('two-by-two disjoint block class lower',float(low2block))
print('Rational test points passed. Global k=2 converse remains open.')

# Exact characterization of the disjoint optimum using an intermediate
# value argument. All interval endpoints are rational.
def plus(x,y): return x[0]+y[0],x[1]+y[1]
def minus(x,y): return x[0]-y[1],x[1]-y[0]
def times(x,y):
    v=[i*j for i in x for j in y]
    return min(v),max(v)
def quotient(x,y):
    assert y[0]>0
    return times(x,(1/y[1],1/y[0]))
def log_iv(x): return ln(x[0])[0],ln(x[1])[1]
def factor(k,x): return times((F(k),F(k)),x)
def moment_iv(m,f,Q,R):
    totals=[(F(0),F(0)) for _ in range(3)]
    for x,y in product(range(1<<m),repeat=2):
        i=x.bit_count()+y.bit_count()
        j=(x^f(y)).bit_count()+(y^f(x)).bit_count()
        W=(Q[0]**i*R[0]**j,Q[1]**i*R[1]**j)
        totals=[plus(t,factor(k,W)) for k,t in zip((1,i,j),totals)]
    Z,I,J=totals
    D0=quotient(I,factor(2*m,Z))
    D2=quotient(J,factor(2*m,Z))
    H=quotient(minus(factor(F(1,m),log_iv(Z)),
        factor(2,plus(times(D0,log_iv(Q)),times(D2,log_iv(R))))),ln(F(2)))
    return minus(D0,D2),D2,H

def evaluate_iv(Q,R):
    dp,ep,hp=moment_iv(1,lambda t:t,Q,R)
    da,ea,ha=moment_iv(2,lambda t:3 if t==3 else 0,Q,R)
    w=quotient(minus(dp,(dlo,dhi)),minus(dp,da))
    assert 0<w[0]<=w[1]<1
    val=plus(ep,times(w,minus(ea,ep)))
    H=plus(hp,times(w,minus(ha,hp)))
    return H,val

# A(q,r) - P(q,r)^2 = 2 q (r-1) * J(q,r).
def curve(u,v): return 2*u*u*v*v+u*(1-v)*(1+v)**2-2*v
Q=(q-F('1e-12'),q+F('1e-12'))
R=(r-F('1e-13'),r+F('1e-13'))
# J strictly increases in u for positive u. Enclose its end signs
# uniformly for every v in R using positive factors separately.
assert 2*Q[0]**2*R[1]**2+Q[0]*(1-R[0])*(1+R[1])**2-2*R[0]<0
assert 2*Q[1]**2*R[0]**2+Q[1]*(1-R[1])*(1+R[0])**2-2*R[1]>0
def at_endpoint(v):
    l,u=Q
    for _ in range(34):
        m=(l+u)/2
        if curve(m,v)<0: l=m
        else: u=m
    assert curve(l,v)<=0<=curve(u,v)
    return evaluate_iv((l,u),(v,v))[0]
assert at_endpoint(R[0])[1]<1<at_endpoint(R[1])[0]
_,val=evaluate_iv(Q,R)
assert F('.06665445257') < val[0] <= val[1] < F('.06665445263')
print('Balanced point: regret enclosed by',float(val[0]),float(val[1]))

# Robust upper bounds at the exact, implicitly defined balanced point.
# All coefficient polynomials are nonnegative. Discard a decoder F only
# when its unrestricted best-response Z at the upper corner is strictly
# smaller than P(lower corner)^m. For survivors check the best response
# row by row throughout the box and certify a polynomial identity.
from collections import Counter
def poly_product(U,V):
    T=Counter()
    for (i,j),a0 in U.items():
        for (k,l),a1 in V.items():
            T[i+k,j+l]+=a0*a1
    return T
def coefficients(f,g):
    return Counter((x.bit_count()+y.bit_count(),(x^fy).bit_count()+(y^gx).bit_count())
                   for x,gx in enumerate(g) for y,fy in enumerate(f))
polyP=coefficients((0,1),(0,1))
polyA=coefficients((0,0,0,3),(0,0,0,3))
def test_survivor(m,fs):
    W=[[[u**i*v**j for j in range(2*m+1)] for i in range(2*m+1)] for u,v in zip(Q,R)]
    B=range(1<<m)
    gs=[]
    for x in B:
        def row(w,g):
            return sum(w[x.bit_count()+y.bit_count()][(x^fs[y]).bit_count()+(y^g).bit_count()] for y in B)
        opts=[row(W[0],g) for g in B]
        top=opts.index(max(opts))
        assert all(opts[top]>row(W[1],g) for g in B if g!=top)
        gs.append(top)
    z=coefficients(fs,gs)
    for nA in range(m//2+1):
        T=Counter({(0,0):1})
        for U in [polyA]*nA+[polyP]*(m-2*nA): T=poly_product(T,U)
        if z==T: return
    raise AssertionError('unclassified near-optimal polynomial')

Plo=1+Q[0]**2+2*Q[0]*R[0]**2
def verify_small(m):
    from itertools import combinations_with_replacement
    B=range(1<<m)
    masks=[sum(1<<y for y in B if y&(1<<i)) for i in range(m)]
    full=(1<<(1<<m))-1
    one=[0,full]+masks+[full^s for s in masks]
    trees=sorted({(t&i)|((~t)&j) for t in masks for i in one for j in one})
    assert len(trees)==[0,4,16,62][m]
    scale=(Q[1].denominator*R[1].denominator)**(2*m)
    W=[[int(scale*Q[1]**i*R[1]**j) for j in range(2*m+1)] for i in range(2*m+1)]
    assert all(W[i][j]==scale*Q[1]**i*R[1]**j for i,j in product(range(2*m+1),repeat=2))
    T=[[[[W[x.bit_count()+y.bit_count()][(y^g).bit_count()+(x^f).bit_count()]
           for g in B] for f in B] for y in B] for x in B]
    goal=Plo**m*scale
    ns=0
    for maps in combinations_with_replacement(trees,m):
        fs=[sum(((fn>>y)&1)<<j for j,fn in enumerate(maps)) for y in B]
        z=sum(max(map(sum,zip(*(ty[v] for ty,v in zip(tx,fs))))) for tx in T)
        if z>=goal:
            test_survivor(m,fs)
            ns+=1
    assert ns>0
    print('Verified balanced-point inequality for size',m,'survivors:',ns)

for size in (1,2,3): verify_small(size)

# Optional: python3 r304_check.py --four   (requires a C++17 compiler).
# Screen all representative maps with integer upper bounds. Re-check all
# survivors using arbitrary-precision arithmetic in this Python process.
CPP = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U = uint64_t;
using Row = array<U,16>;
alignas(64) Row tab[16][16][16];
int bits(int x) { return __builtin_popcount(unsigned(x)); }
int main() {
    U w[9][9], goal;
    for(auto &row : w) for(auto &t : row) if(!(cin>>t) || t>10000000000000000ULL) return 2;
    if(!(cin>>goal)) return 2;
    for(int x=0;x<16;x++) for(int y=0;y<16;y++)
        for(int f=0;f<16;f++) for(int g=0;g<16;g++)
            tab[x][y][f][g]=w[bits(x)+bits(y)][bits(x^f)+bits(y^g)];
    // Each scalar function has a permutation orbit. For sorted output
    // tuples, the first entry of an orbit-minimal tuple is orbit-minimal.
    // Then check every permutation to select a canonical orbit member.
    int d; cin>>d; if(d!=166) return 2;
    vector<int> masks(d); for(auto &t:masks) cin>>t;
    vector<vector<int>> perms(24,vector<int>(d));
    for(auto &p:perms) for(auto &j:p) if(!(cin>>j) || j<0 || j>=d) return 2;
    U visited=0, covered=0;
    for(int a=0;a<d;a++){
        bool skip=false;
        for(int l=0;l<24;l++) {
            if(perms[l][a]<a) skip=true;
        }
        if(skip) continue;
        for(int b=a;b<d;b++) for(int c=b;c<d;c++) for(int h=c;h<d;h++){
            array<int,4> ix{a,b,c,h}; bool canonical=true;
            int fix=0;
            for(int l=0;l<24;l++){
                auto &p=perms[l];
                array<int,4> tmp{p[a],p[b],p[c],p[h]}; sort(tmp.begin(),tmp.end());
                if(tmp<ix){ canonical=false; break; }
                if(tmp==ix) fix++;
            }
            if(!canonical)continue;
            visited++; covered+=24/fix;
            int f[16];
            for(int y=0;y<16;y++)
                f[y]=((masks[a]>>y)&1)+2*((masks[b]>>y)&1)+4*((masks[c]>>y)&1)+8*((masks[h]>>y)&1);
            U z=0;
            for(int x=0;x<16;x++) {
                Row totals{};
                for(int y=0;y<16;y++){
                    const auto &row=tab[x][y][f[y]];
                    for(int g=0;g<16;g++) totals[g]+=row[g];
                }
                z+=*max_element(totals.begin(),totals.end());
            }
            if(z>=goal) cout<<a<<" "<<b<<" "<<c<<" "<<h<<"\n";
        }
    }
    cout<<"done "<<visited<<" "<<covered<<"\n";
}
"""

def verify_four():
    from itertools import permutations
    from math import comb, ceil
    import subprocess, tempfile, pathlib, os
    B = range(16)
    masks = [sum(1 << y for y in B if y & (1 << i)) for i in range(4)]
    one = [0,65535]+masks+[65535 ^ mask for mask in masks]
    trees = sorted({(m & i) | ((~m) & j) for m in masks for i in one for j in one})
    assert len(trees)==166
    idx={v:i for i,v in enumerate(trees)}
    perms=[]
    for perm in permutations(range(4)):
        tr=[sum(((y>>p)&1)<<i for i,p in enumerate(perm)) for y in B]
        perms.append([idx[sum(((fn>>t)&1)<<i for i,t in enumerate(tr))] for fn in trees])
    assert len({tuple(p) for p in perms})==24
    # Each z adds at most 256 terms bounded by 10^16, safe in uint64.
    unit=10**16
    assert 256*unit<2**64
    whi = [ceil(unit*Q[1]**i*R[1]**j) for i in range(9) for j in range(9)]
    goal=ceil(unit*Plo**4)
    data=whi+[goal,len(trees)]+trees+[v for p in perms for v in p]
    with tempfile.TemporaryDirectory() as temp:
        exe=pathlib.Path(temp)/'bound'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-x','c++','-','-o',str(exe)],
                       input=CPP,text=True,check=True)
        lines=subprocess.check_output([str(exe)],input=' '.join(map(str,data)),text=True).splitlines()
    flag,nrep,ncover=lines[-1].split()
    assert flag=='done' and int(ncover)==comb(166+3,4)
    assert len(lines)>1
    for line in lines[:-1]:
        fs = [trees[int(j)] for j in line.split()]
        assert len(fs)==4
        pred=[sum(((fn>>y)&1)<<j for j,fn in enumerate(fs)) for y in B]
        test_survivor(4,pred)
    print('4+4 orbits, covered sorted maps, survivors:',nrep,ncover,len(lines)-1)
    print('Exact upper bound verified for all disjoint mixtures of sizes 1 through 4.')

if __name__=='__main__':
    import sys
    if '--four' in sys.argv:
        verify_four()
