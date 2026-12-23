#!/usr/bin/env python3
"""Full 6+6 certificate. Python 3.10+ and C++17. Run without -O."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr
from itertools import permutations
from math import ceil,comb,factorial
from pathlib import Path
import argparse,os,subprocess,tempfile

m=6
N=1<<m
B=range(N)
wt=int.bit_count
ql=Fr('.452635694306432')
qh=Fr('.452635694308432')
rl=Fr('.283617917258245')
rh=Fr('.283617917258445')
plo=1+ql*ql+2*ql*rl*rl
goal=plo**m
xx=[sum(((x>>i)&1)<<x for x in B) for i in range(m)]
all1=(1<<N)-1
leaves=[0,all1]+xx+[all1^t for t in xx]
Q0=10**15
rank=[int(qh*Q0)**wt(x)*Q0**(m-wt(x)) for x in B]
def gate_order(t):
    return -sum(rank[x] for x in B if (t>>x)&1),t
trees=sorted({(x&a)|((all1^x)&b) for x in xx for a in leaves for b in leaves},key=gate_order)
D=len(trees)
assert D==644
idof={t:i for i,t in enumerate(trees)}
def actions():
    for p in permutations(range(m)):
        z=[sum(((x>>j)&1)<<i for i,j in enumerate(p)) for x in B]
        yield tuple(idof[sum(((t>>i)&1)<<j for j,i in enumerate(z))] for t in trees)
def burnside(k,perms):
    ans=0
    for p in perms:
        seen=set()
        a=[1]+[0]*k
        for v in range(D):
            if v in seen: continue
            l=0
            while v not in seen:
                seen.add(v)
                v=p[v]
                l+=1
            for j in range(l,k+1):a[j]+=a[j-l]
        ans+=a[-1]
    assert ans%len(perms)==0
    return ans//len(perms)

S=14000
L=9400
W=10**14
R,Q,RQ=map(lambda x:ceil(65536*x),(rh,qh,rh/qh))
assert max(R,Q,RQ)<65536
def mul(a,b):return 1+(a*b//65536)
def state(j):
    s=qh*rh**j
    return max(1+s*rh,rh+s)/max(1,s)
def sizes():
    t=S
    C={j:state(j) for j in range(-m,m+1)}
    u={j:ceil(L*b) for j,b in C.items()}
    for l in range(1,m+1):
        t=t+mul(t,R)
        assert t<65536
        C1={};u1={}
        for j in range(l-m,m-l+1):
            a,b=(j+1,j-1) if j>=0 else (j-1,j+1)
            mult=qh if j==0 else rh/qh if j==-1 else rh
            x,y=C[a],mult*C[b]
            C1[j]=max(C[j],x,y,(x+y)/(1+rh))
            u1[j]=max(u[j]+mul(u[j],R),u[a]+mul(u[b],ceil(65536*mult)))
            assert u1[j]<65536
        C,u=C1,u1
    assert 4096*W<2**64
    assert Fr('1.39429')<C[0]<Fr('1.39430')
    return C[0],t,u[0]
cap,plain_limit,pair_limit=sizes()
def data(perms):
    goals=[ceil(S*goal/cap**2),ceil(S*goal/cap),ceil(L*goal),ceil(S*goal),ceil(W*goal)]
    nums=[R,Q,RQ]+goals
    weights=[[qh**i*rh**j for j in range(13)] for i in range(13)]
    def addtable(n,unit):
        vals=[[ceil(unit*a) for a in line] for line in weights]
        nums.extend(vals[i+wt(x)][wt(x^f)] for i in range(7) for f in range(n) for x in range(n))
    for n in (16,32,64):addtable(n,S)
    for j in range(-6,7):addtable(32,L*state(j))
    nums.extend(ceil(W*a) for line in weights for a in line)
    nums.extend(trees)
    nums.extend(t for p in perms for t in p)
    return (' '.join(map(str,nums))+'\n').encode()
def profile(ix):
    # Exact structural equality test. Only disjoint copies and repeated ANDs.
    F=Counter(trees[j] for j in ix)
    used=[]
    count=0
    for i in range(6):
        if xx[i] in F:
            assert F[xx[i]]==1
            used.append(i)
        for j in range(i+1,6):
            t=xx[i]&xx[j]
            if t in F:
                assert F[t]==2
                used.extend((i,j))
                count+=1
    assert sorted(used)==list(range(6)),ix
    return count
def report(lines,perms,full):
    rows=[]
    totals=[]
    for line in lines:
        tag,*t=line.split()
        if tag=='candidate':
            ix=[int(j) for j in t[:-1]]
            assert len(ix)==6 and ix==sorted(ix) and int(t[-1])>=ceil(W*goal)
            rows.append(ix)
        elif tag=='total':
            vals=list(map(int,t));assert len(vals)==12
            totals.append(vals)
    assert totals
    k=totals[0][1]
    assert sum(row[-1] for row in totals)==len(rows)
    assert all(row[1]==k and row[2]==totals[0][2] for row in totals)
    P=Counter(profile(ix) for ix in rows)
    print('raw labelled prefix/suffix hits by number of AND blocks',dict(P))
    if not full: return
    assert sorted(row[0] for row in totals)==list(range(k))
    assert totals[0][2]==burnside(3,perms)
    p4,cover,f4,p5,f5,d5,p6,f6,hits=[sum(z) for z in zip(*(row[3:] for row in totals))]
    assert p4==burnside(4,perms) and cover==comb(647,4)
    assert set(P)==set(range(4))
    print('canonical prefixes length 3 and 4',totals[0][2],p4,'labelled length-4 multisets',cover)
    print('length-4 retained',f4,'length-5 tested',p5,'retained',f5,'paired extension retained',d5)
    print('length-6 tested',p6,'directly evaluated',f6,'finalists',hits)
    print('full length-6 multiset count',comb(649,6),'orbit count',burnside(6,perms))
    print('PASS. Only disjoint paired copies and double ANDs survive.')
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--parts',type=int,default=16)
    ap.add_argument('--part',type=int,default=None,help='only this shard, incomplete test')
    ap.add_argument('--native',action='store_true')
    ap.add_argument('--check-log',type=Path,help='audit the census in a run log, no kernel rerun')
    args=ap.parse_args()
    print('gates',D,'adaptive completion cap',float(cap),'16-bit limits',plain_limit,pair_limit,flush=True)
    perms=list(actions())
    assert len(set(perms))==factorial(m) and all(sorted(p)==list(range(D)) for p in perms)
    if args.check_log:
        report(args.check_log.read_text().splitlines(),perms,True)
        return
    payload=data(perms)
    pieces=range(args.parts) if args.part is None else [args.part]
    assert 1<=args.parts<=10000 and 1<=args.jobs<=64
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'six'
        cmd=[os.environ.get('CXX','c++'),'-O3','-std=c++17']
        if args.native:cmd+=['-march=native','-mprefer-vector-width=512']
        cmd+=[str(Path(__file__).with_suffix('.cpp')),'-o',str(exe)]
        subprocess.run(cmd,check=True)
        def run(j):
            prefix=f'{j} {args.parts} '.encode()
            z=subprocess.run([str(exe)],input=prefix+payload,capture_output=True,check=True)
            return z.stdout.decode().splitlines()
        lines=[]
        with ThreadPoolExecutor(args.jobs) as pool:
            for shard in pool.map(run,pieces):
                print('\n'.join(shard),flush=True)
                lines.extend(shard)
    report(lines,perms,args.part is None)
if __name__=='__main__':main()
