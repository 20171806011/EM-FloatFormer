#!/usr/bin/env python3
"""All depth-two maps, 5+5. Standard Python >= 3.10 and C++17. Run python3 five.py.
No dependency on the initial R304 script. Arithmetic parameters use the same box.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import ceil, comb, factorial
import argparse
from pathlib import Path
import os
import subprocess
import tempfile

m=5
N=1<<m
B=range(N)
xx=[sum(((x>>j)&1)<<x for x in B) for j in range(m)]
all1=(1<<N)-1
leaves=[0,all1]+xx+[all1^x for x in xx]
trees=sorted({(x&a)|((all1^x)&b) for x in xx for a in leaves for b in leaves})
idx={f:j for j,f in enumerate(trees)}
D=len(trees)
assert D==352
def actions():
    for perm in permutations(range(m)):
        ys=[sum(((x>>j)&1)<<i for i,j in enumerate(perm)) for x in B]
        yield tuple(idx[sum(((t>>y)&1)<<x for x,y in enumerate(ys))] for t in trees)
perms=list(actions())
assert len(set(perms))==factorial(m) and all(sorted(p)==list(range(D)) for p in perms)

# Independent orbit census by Burnside. A fixed multiset has a constant
# multiplicity on each cycle of the permutation on scalar functions.
def burnside(k):
    count=0
    for p in perms:
        seen=set()
        dp=[1]+[0]*k
        for x in range(D):
            if x in seen: continue
            l=0
            while x not in seen:
                seen.add(x)
                x=p[x]
                l+=1
            for j in range(l,k+1): dp[j]+=dp[j-l]
        count+=dp[k]
    assert count%len(perms)==0
    return count//len(perms)

ql=Q('.452635694306432')
qh=Q('.452635694308432')
rl=Q('.283617917258245')
rh=Q('.283617917258445')
plo=1+ql*ql+2*ql*rl*rl
phi=1+qh*qh+2*qh*rh*rh
threshold=Q('0.99649')
unit=16000
unit2=10**15
target=threshold*plo**m
goal1,goal2=ceil(unit*target),ceil(unit2*target)
u16=ceil(65536*rh)
assert u16<=18600
z=unit
for i in range(m):
    z+=1+z*u16//65536
    assert z < 65536
assert 1024*unit2<2**64
wt=int.bit_count
def stdin():
    rows=[ceil(unit*qh**(i+wt(x))*rh**wt(x^f))
          for i in range(m+1) for f in B for x in B]
    cols=[ceil(unit2*qh**i*rh**j)
          for i in range(2*m+1) for j in range(2*m+1)]
    table=[u16,goal1,goal2]+rows+cols+trees+[t for p in perms for t in p]
    return ' '.join(map(str,table))+'\n'

# Exact tie checks. All monomials are nonnegative on the rational box.
base=10**15
scale=base**(4*m)
weights=[[[int(scale*q**i*r**j) for j in range(2*m+1)]
          for i in range(2*m+1)] for q,r in [(ql,rl),(qh,rh)]]
assert all(scale*q**i*r**j==W[i][j] for (q,r),W in
    zip([(ql,rl),(qh,rh)],weights) for i in range(2*m+1) for j in range(2*m+1))

def costs(F,W):
    return [[sum(W[wt(x)+wt(y)][wt(x^F[y])+wt(y^g)] for y in B)
             for g in B] for x in B]
def histogram(F,x,g):
    return Counter((wt(x)+wt(y),wt(x^F[y])+wt(y^g)) for y in B)

def response(F):
    lo,hi=[costs(F,W) for W in weights]
    G=[]
    for x in B:
        g=max(B,key=lambda h:(lo[x][h],h==F[x]))
        for h in B:
            if g==h or lo[x][g]>hi[x][h]: continue
            assert histogram(F,x,g)==histogram(F,x,h)
        G.append(g)
    return G,lo,hi

def scalar_bounds(G,hi):
    # Fix just one of G's outputs to an admissible function different
    # from the optimal one, relaxing all its other outputs separately.
    for j in range(m):
        restricted=[[max(hi[x][g] for g in B if (g>>j)&1==b) for b in (0,1)] for x in B]
        t0=sum(((G[x]>>j)&1)<<x for x in B)
        z=max(sum(restricted[x][(t>>x)&1] for x in B) for t in trees if t!=t0)
        yield t0 in trees,Q(z,scale)/plo**m

def profile(ix):
    # Recognize the nine surviving representatives directly at the
    # scalar-function level. All indices refer to numerically sorted masks.
    cp=xx
    aa=lambda j,k: xx[j]&xx[k]
    priority=[xx[0]^(xx[0]&xx[4]),xx[4]]
    overlap=[aa(0,1)]*2+[aa(0,2)]*2+[cp[3]]
    ideal=[
      cp,
      [aa(0,1)]*2+cp[2:],
      [aa(0,1)]*2+[aa(2,3)]*2+[cp[4]]]
    near=[priority+cp[1:4],priority+[aa(1,2)]*2+[cp[3]]]
    eq=lambda arr:sorted(idx[t] for t in arr)==ix
    if any(eq(arr) for arr in ideal): return 'PA'
    if any(eq(arr) for arr in near): return 'B'
    if eq(overlap): return 'S'
    return 'other'

def report(lines):
    flag,prefix,nrep,covered,passed,finals=lines[-1].split()
    assert flag=='total'
    assert int(covered)==comb(D+4,5)
    assert int(nrep)==burnside(5)
    assert int(finals)==len(lines)-1 and int(passed)>=int(finals)
    print('scalar functions',D,'canonical length-4 prefixes',prefix)
    print('5+5 orbits',nrep,'sorted F maps',covered,'adaptive-filter survivors',passed,'direct survivors',finals)
    counts=Counter()
    for line in lines[:-1]:
        tag,*rest=line.split()
        assert tag=='candidate'
        ix=list(map(int,rest[:-1]))
        assert len(ix)==5 and int(rest[-1])>=goal2
        F=[sum(((trees[j]>>y)&1)<<i for i,j in enumerate(ix)) for y in B]
        G,lo,hi=response(F)
        zlo=Q(sum(row[g] for row,g in zip(lo,G)),scale)/phi**m
        zhi=Q(sum(row[g] for row,g in zip(hi,G)),scale)/plo**m
        name=profile(ix)
        counts[name]+=1
        print('tree indices',ix,name,'Z_relax/P^5 approx.',f'{float(zhi):.10f}')
        if name=='PA':
            assert F==G
            bounds=list(scalar_bounds(G,hi))
            assert all(ok and bound<Q('.99446') for ok,bound in bounds)
        elif name=='B':
            assert F==G
            assert Q('.99699477')<zlo<=zhi<Q('.99699478')
        elif name=='S':
            assert Q('.99779276')<zlo<=zhi<Q('.99779277')
            ok,bound=next(scalar_bounds(G,hi))
            assert not ok and bound<Q('.98572')
        else:
            assert zhi<Q('.99651')
    assert counts==Counter(PA=3,B=2,S=1,other=3)
    print('Only aligned P/A products attain P^5 at the crossing.')
    print('Second legal value divided by P^5 = Z_B/P^2 in (0.99699477,0.99699478).')
    print('Best relaxed value off P/A divided by P^5 in (0.99779276,0.99779277).')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--native',action='store_true',help='speed option on supporting CPUs')
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'five'
        cmd=[os.environ.get('CXX','c++'),'-O3','-std=c++17']
        if args.native: cmd+=['-march=native','-mprefer-vector-width=512']
        cmd+=[str(Path(__file__).with_suffix('.cpp')),'-o',str(exe)]
        subprocess.run(cmd,check=True)
        out=subprocess.run([str(exe)],input=stdin(),check=True,capture_output=True,text=True)
        report(out.stdout.splitlines())
