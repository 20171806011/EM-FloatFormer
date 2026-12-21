#!/usr/bin/env python3
"""Exact R304 common-first-probe certificate. Python >=3.10, no dependencies.
A query can choose a different second address on each branch. All non-root
reverse functions may be arbitrary. Refer to pivot.md for the reduction.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod,comb

assert __debug__
D=10**15
Q=452635694308432
R=283617917258445
ql,rl=F(452635694306432,D),F(283617917258245,D)
q,r=F(Q,D),F(R,D)
pl=1+ql*ql+2*ql*rl*rl
bl=1+ql*rl
bh=1+q*r
delta=(q+r)/bl
assert delta<1

def ceil(a,b):
    return -((-a)//b)
def upper(x):
    return ceil(x.numerator*D,x.denominator)
C=upper(bh*bh/pl)
B0=upper(bh/pl)
assert C<D

@lru_cache(None)
def trees(n):
    if n==0:return ((0,),(1,))
    X=range(1<<n)
    L=[tuple((x>>i)&1 for x in X) for i in range(n)]
    lits=L+[tuple(1-y for y in l) for l in L]+[(0,)*len(X),(1,)*len(X)]
    allf={tuple((h if y else l)[x] for x,y in enumerate(mask)) for mask,h,l in product(L,lits,lits)}
    essential=tuple(sorted(f for f in allf if all(any(f[x]!=f[x^(1<<i)] for x in X) for i in range(n))))
    assert len(essential)==[2,2,10,24][n]
    return essential

# t marked outputs in the group. s indicates their negated literals.
# h,l count extra unmarked direct, inverse literals. The h+l=H boundary
# stands for h+l>=H using the hidden private bit as side information.
H=5
@lru_cache(None)
def group(t,s,h,l):
    k=t+h+l
    assert k>=1 and (t or h+l<H)
    vals=[]
    for x in range(1<<t):
        a=(x^s).bit_count()
        if h+l<H:
            z=0
            for i in range(h+1):
                for j in range(l+1):
                    d=a+i+l-j
                    z+=comb(h,i)*comb(l,j)*q**(i+j)*max(
                        r**(d+g)+q*r**(k-d+1-g) for g in (0,1))
            value=q**x.bit_count()*z/(pl*bl**(k-1))
        else:
            value=q**x.bit_count()*(r**a*delta**l+q*r**(t-a)*delta**h)/(pl*bl**(t-1))
        vals.append(upper(value))
    return tuple(vals)

alpha=group(0,0,2,0)[0]
def check_unmarked():
    assert 100*delta<95
    for k in range(1,H):
        for l in range(k+1):
            if l==0 and k in (1,2):continue
            assert 100*group(0,0,k-l,l)[0]<95*D
    assert 100*bh/pl*(1+q*delta**H)<95
    assert 95*D<100*alpha<97*D

def partitions(I):
    if not I:
        yield ()
        return
    for mask in range(1<<(len(I)-1)):
        X=(I[0],)+tuple(u for j,u in enumerate(I[1:]) if mask>>j&1)
        for Y in partitions(tuple(u for u in I if u not in X)):
            yield (X,)+Y

def proj(x,I):return sum((x>>j&1)<<i for i,j in enumerate(I))

@lru_cache(None)
def options(t,prune):
    A=[]
    if t==1:
        for y in (0,1):
            A.append((1,'o' if y else 'z',(upper(r**y/bl),upper(q*r**(1-y)/bl))))
    for s in range(1<<t):
        for h in range(H+1):
            for l in range(H+1-h):
                name={(1,0,0,0):'s',(1,1,0,0):'n',(2,0,0,0):'d'}.get((t,s,h,l),'?')
                A.append((t+h+l-1,name,group(t,s,h,l)))
    if not prune:return A
    # Use dominance only for d=3, where no exceptional classes survive.
    keep=[]
    for a in sorted(A):
        if any(all(y>=x for x,y in zip(a[2],b[2])) for b in keep):continue
        keep.append(a)
    return keep

@lru_cache(None)
def projected(d):
    A=[]
    for I in partitions(tuple(range(d))):
        for W in product(*(options(len(J),d==3) for J in I)):
            e=sum(w[0] for w in W)
            k=max(0,e-1)
            T=tuple(ceil(B0*C**k*prod(w[2][proj(x,J)] for J,w in zip(I,W)),
                         D**(k+len(I))) for x in range(1<<d))
            # Singleton labels mark each observed site. 'd' marks the two
            # sites of a direct duplicated group. '?' rules out other labels.
            label=['?']*d
            for (a,name,v),J in zip(W,I):
                for z in J:label[z]=name
            A.append((''.join(label),e,T))
    return A

def scores(g,b):
    d=len(g).bit_length()-1
    return sorted(((ceil((Q if b else D)*sum((R if b!=j else D)*v for j,v in zip(g,T)),D**2),sig,e)
                   for sig,e,T in projected(d)),reverse=True)

def near():
    counts=[]
    survivors=[]
    for d in range(4):
        for g in trees(d):
            x,y=scores(g,0),scores(g,1)
            for a,s,e0 in x:
                if a+y[0][0]<D:break
                for b,t,e1 in y:
                    if a+b<D:break
                    survivors.append((g,s,t,e0,e1,a,b))
        counts.append((d,len(projected(d))))
    # Explicit exceptional classes. Reversing the order of the two marked
    # coordinates preserves the decision problem.
    G=(0,1)
    A=(0,0,0,1)
    X=(0,1,0,0)
    Y=(0,0,1,0)
    assert sorted(w[:5] for w in survivors)==sorted([
        (G,'z','o',1,1),(G,'z','n',1,0),(A,'zz','dd',2,1),
        (X,'zs','nz',1,1),(Y,'sz','zn',1,1)])
    assert next(w[-2:] for w in survivors if w[0]==X)==next(w[-2:] for w in survivors if w[0]==Y)
    print('Marked-coordinate cases per phase (d, #)',counts)
    return [w for w in survivors if w[0]!=Y and w[2]!='o']

def extend():
    for g,f0,f1,e0,e1,z0,z1 in near():
        # Any unmarked nonstandard group loses at least 5%.
        assert 95*min(z0,z1)+100*max(z0,z1)<100*D
        # The only possible unmarked duplicate is a single one in phase 1.
        assert z0*alpha+z1*D<D**2
        assert z0*D**2+z1*alpha**2<D**3
        # Thirteen or more extra zero outputs would lose at least 12 powers.
        assert min(z0,z1)*C**12+max(z0,z1)*D**12<D**13
        for a,b,k1 in product(range(13),range(13),range(2)):
            u,v=e0+a-1,e1+b+k1-1
            if min(u,v)<0:continue
            x=u-max(0,e0-1)
            y=v-max(0,e1-1)
            if z0*C**x*D**(y+k1)+z1*C**y*alpha**k1*D**x<D**(1+x+y+k1):continue
            yield g,f0,f1.replace('d','j'),a,b,k1,u

def perms(cnt,prev=''):
    if not any(cnt.values()):
        yield prev
        return
    for x in cnt:
        if cnt[x]:
            cnt[x]-=1
            yield from perms(cnt,prev+x)
            cnt[x]+=1

def cases(options):
    for g,f0,f1,a,b,k1,e0 in options:
        # The private bit assigned to a marked site in phase 1 may be
        # unused, assigned to a marked site, or assigned elsewhere at b=0.
        for mode in ['extra']+(['unused'] if e0 else [])+(['core'] if 's' in f0 else []):
            aa=f0.replace('s','j') if mode=='core' else f0
            J=int(mode=='extra')
            for n in range(max(a+J,b+2*k1),a+J+b+2*k1+1):
                p0='z'*a+'j'*J+'s'*(n-a-J)
                for p1 in perms({'z':b,'d':2*k1,'s':n-b-2*k1}):
                    if any(x==y=='s' for x,y in zip(p0,p1)):continue
                    if p1[:a]!=''.join(sorted(p1[:a])) or p1[a+J:]!=''.join(sorted(p1[a+J:])):continue
                    yield g,aa+p0,f1+p1

# At the last step keep the guessed value for private bit j common to
# the two phases, revealing the phase to all other private-bit guesses.
@lru_cache(None)
def weights(k,d,g):
    # k outputs, d mismatches against the v_j=0 branch. q^{|x|} is
    # multiplied separately. This factor has denominator D^(2*k+2).
    return (R**(d+g)*D**(2*k+2-d-g)
            +Q*R**(k-d+1-g)*D**(2*k+2-1-(k-d+1-g)))

@lru_cache(None)
def held(f,u):
    # The convention for weights leaves k unused q-powers in D. Divide
    # by D**k after inserting the actual q^{|x|} for the nonconstant sites.
    m=len(f)
    markers='jsndz'
    J,S,N,H,Z=tuple(sum(1<<i for i,t in enumerate(f) if t==c) for c in markers)
    unused=m-1-S.bit_count()-bool(H)-1
    assert unused>=0 and H.bit_count() in (0,2)
    j=(J|N).bit_count()
    a=(u&J).bit_count()+(~u&N).bit_count()
    n=(u&S).bit_count()
    z=(u&Z).bit_count()
    nz=u.bit_count()-z
    w=(D*D+Q*R)**unused*(Q*R)**z*D**(2*(Z.bit_count()-z))
    w*=max(weights(1,0,g) for g in (0,1))**(S.bit_count()-n)
    w*=max(weights(1,1,g) for g in (0,1))**n
    if H:w*=max(weights(2,(u&H).bit_count(),g) for g in (0,1))
    w*=Q**nz
    ans=[]
    for g in (0,1):
        y,rem=divmod(w*weights(j,a,g),D**nz)
        assert rem==0
        ans.append(y)
    return tuple(ans)

def bound(g,f0,f1):
    m=len(f0)
    assert m==len(f1)
    z=0
    for u in range(1<<m):
        x=g[u%len(g)]
        z+=max((R if x else D)*D*a + Q*(D if x else R)*b
               for a,b in zip(held(f0,u),held(f1,u)))
    den=(pl.numerator*(D**4//pl.denominator))**m
    assert D**4%pl.denominator==0
    return z,den

def main():
    check_unmarked()
    L=list(extend())
    valid=list(cases(L))
    print('Surviving unmarked profiles',len(L),'aligned models',len(valid))
    assert len(L)==37 and len(valid)==146
    assert len(set(valid))==len(valid)
    eq=[]
    for x in valid:
        z,d=bound(*x)
        if z>=d:eq.append(x)
        else:assert 100000*z<99956*d
    assert eq==[((0,0,0,1),'zz','jj')]
    print('PASS. Equality requires one of the copy or paired AND cores.')

if __name__=='__main__':main()
