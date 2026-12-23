#!/usr/bin/env python3
"""Full 7+7 certificate. Python 3.10+ and C++17. Run without -O."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor,as_completed
from fractions import Fraction as Fr
from itertools import permutations
from math import ceil,comb,factorial
from pathlib import Path
import argparse,os,subprocess,tempfile

m=7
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
raw={(x&a)|((all1^x)&b):(i,j,k) for i,x in enumerate(xx)
     for j,a in enumerate(leaves) for k,b in enumerate(leaves)}
assert len(raw)==1066
trees=sorted((t for t in raw if not t&1),key=gate_order)
forms=[raw[t] for t in trees]
D=len(trees)
assert D==533
idof={t:i for i,t in enumerate(trees)}
def actions():
    for p in permutations(range(m)):
        vals=[xx[j] for j in p]
        new=[0,all1]+vals+[all1^t for t in vals]
        yield tuple(idof[(vals[i]&new[j])|((all1^vals[i])&new[k])] for i,j,k in forms)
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


def root(a,n):
    d=10**16
    v=ceil(a*d**n)
    lo,hi=0,3*d
    assert hi**n>=v>=0
    while hi>lo+1:
        t=(lo+hi)//2
        if t**n>=v:hi=t
        else:lo=t
    return Fr(hi,d)
def hellinger():
    a=qh**2/(1+qh**2)
    b=rh**2/(1+rh**2)
    t=b+(1-2*b)*(1-a)**2
    assert t>a
    fidelity=root(a*t,2)+root((1-a)*(1-t),2)
    k=(1+qh**2)*(1+rh**2)
    assert k**7*fidelity<goal
    return float(fidelity)
def coeffs():
    a=root((1+root(rh**7,4))**4,7)
    b=root((1+root(qh**7,4))**4,7)
    z=root((1+root(rh**7,3))**3,7)
    knots=[Fr(x,1000) for x in (388,590,780,1000)]
    assert knots[0]**4<=rh**3<=knots[1]**4
    values=[1+knots[0]*rh]+[a*root((1+root(t**7,3))**3,7) for t in knots[1:]]
    pairs=[]
    for u,v,l,h in zip(knots,knots[1:],values,values[1:]):
        slope=ceil(65536*(h-l)/(v-u))
        base=ceil(65536*(l*v-h*u)/(v-u))
        assert 0<slope<=base<65536
        assert base+slope*u>=65536*l and base+slope*v>=65536*h
        pairs.append((base,slope))
    return b*z,pairs

S=23800
L=S
W=10**10
W32=10**6
WX=2**20
R32=ceil(rh*2048)
a=W32
for _ in range(7):
    assert a*R32<2**32
    a+=1+a*R32//2048
assert 128*a<2**64 and 128*65536*WX<2**64
R,Q,RQ=map(lambda x:ceil(65536*x),(rh,qh,rh/qh))
assert max(R,Q,RQ)<65536
Rf=ceil(2**24*rh)
cap,chords=coeffs()
def mul(a,b):return 1+(a*b//65536)
def state(j):
    s=qh*rh**j
    return max(1+s*rh,rh+s)/max(1,s)
def sizes():
    P=[ceil(S*qh**t) for t in range(m+1)]
    C={j:[a+mul(a,ceil(65536*(state(j)-1))) for a in P] for j in range(-m,m+1)}
    final=P[:]
    def psi(a,b):
        hi,lo=max(a,b),min(a,b)
        return max([hi+mul(lo,R)]+[mul(hi,x)+mul(lo,y) for x,y in chords])
    def pair(j,t):
        a,b=(j+1,j-1) if j>=0 else (j-1,j+1)
        factor=Q if j==0 else RQ if j==-1 else R
        x,y=C[j][t:t+2]
        return max(max(x,y)+mul(min(x,y),R),C[a][t]+mul(C[b][t+1],factor),
                   C[a][t+1]+mul(C[b][t],factor))
    w=W
    for l in range(1,m+1):
        P=[psi(a,b) for a,b in zip(P,P[1:])]
        final=[max(a,b)+mul(min(a,b),R) for a,b in zip(final,final[1:])]
        C={j:([pair(j,t) for t in range(m-l+1)] if -l<=j<l else
              [a+mul(a,ceil(65536*(state(j)-1))) for a in final]) for j in range(l-m,m-l+1)}
        assert max(P)<65536 and max(max(v) for v in C.values())<65536
        assert w*Rf<2**64
        w+=1+w*Rf//(2**24)
    assert N*w<2**64
    return P[0],C[0][0]
plain_limit,pair_limit=sizes()
def data(perms):
    goals=[ceil(S*WX*goal/cap**k) for k in (3,2,1)]+[ceil(L*WX*goal),ceil(S*WX*goal),ceil(W*goal),ceil(W32*goal)]
    nums=[R,Q,RQ,Rf,R32]+[ceil(WX*qh**wt(x)) for x in B]
    weights=[[qh**i*rh**j for j in range(15)] for i in range(15)]
    coarse=[[ceil(W32*a) for a in line] for line in weights]
    nums.extend(coarse[i+wt(x)][wt(x^f)] for i in range(8) for f in B for x in B)
    nums.extend([x for uv in chords for x in uv]+goals)
    def addtable(n,unit):
        vals=[[ceil(unit*a) for a in line] for line in weights]
        nums.extend(vals[i][wt(x^f)] for i in range(8) for f in range(n) for x in range(n))
    for n in (16,32,64,128):addtable(n,S)
    for j in range(-2,2):
        t=qh*rh**j
        nums.extend(ceil(L*weights[0][wt(x)]*(1+t*rh)/max(1,t)) for x in range(64))
    nums.extend(ceil(65536*(state(j)-1)) for j in range(-7,8))
    nums.extend(ceil(W*a) for line in weights for a in line)
    nums.extend((t>>(64*i))%2**64 for t in trees for i in range(2))
    nums.extend(t for p in perms for t in p)
    return (' '.join(map(str,nums))+'\n').encode()
def profile(ix):
    # Exact structural equality test. Only disjoint copies and repeated ANDs.
    F=Counter(trees[j] for j in ix)
    used=[]
    count=0
    for i in range(7):
        if xx[i] in F:
            assert F[xx[i]]==1
            used.append(i)
        for j in range(i+1,7):
            t=xx[i]&xx[j]
            if t in F:
                assert F[t]==2
                used.extend((i,j))
                count+=1
    assert sorted(used)==list(range(7)),ix
    return count
def report(lines,perms,full):
    rows=[]
    totals=[]
    for line in lines:
        tag,*t=line.split()
        if tag=='candidate':
            ix=[int(j) for j in t[:-1]]
            assert len(ix)==7 and ix==sorted(ix) and int(t[-1])>=ceil(W*goal)
            rows.append(ix)
        elif tag=='total':
            vals=list(map(int,t));assert len(vals)==14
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
    p4,cover,f4,p5,f5,p6,f6,h6,p7,f7,hits=[sum(z) for z in zip(*(row[3:] for row in totals))]
    assert p4==burnside(4,perms) and cover==comb(D+3,4)
    assert set(P)==set(range(4))
    print('canonical prefixes length 3 and 4',totals[0][2],p4,'labelled length-4 multisets',cover)
    print('length-4 retained',f4,'length-5 tested',p5,'retained',f5)
    print('length-6 tested',p6,'retained',f6,'paired extension retained',h6)
    print('length-7 tested',p7,'directly evaluated',f7,'finalists',hits)
    print('zero-preserving length-7 multisets',comb(D+6,7),'orbit count',burnside(7,perms))
    print('PASS. Only disjoint paired copies and double ANDs survive.')
def checkpoints(path,k):
    done={}
    if path is None:return done
    buf=[]
    for line in path.read_text().splitlines():
        if line.startswith('candidate '):buf.append(line)
        elif line.startswith('total '):
            vals=list(map(int,line.split()[1:]))
            assert len(vals)==14 and vals[1]==k and vals[-1]==len(buf)
            assert 0<=vals[0]<k and vals[0] not in done
            done[vals[0]]=buf+[line]
            buf=[]
    return done
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--jobs',type=int,default=1)
    ap.add_argument('--parts',type=int,default=256)
    ap.add_argument('--part',type=int,default=None,help='only this shard, incomplete test')
    ap.add_argument('--resume-from',type=Path,help='reuse complete shards in a trusted local partial log')
    ap.add_argument('--native',action='store_true')
    ap.add_argument('--check-log',type=Path,help='audit the census in a run log, no kernel rerun')
    args=ap.parse_args()
    print('Hellinger',hellinger(),'gates',D,'Holder completion cap',float(cap),'16-bit limits',plain_limit,pair_limit,flush=True)
    perms=list(actions())
    assert len(set(perms))==factorial(m) and all(sorted(p)==list(range(D)) for p in perms)
    if args.check_log:
        report(args.check_log.read_text().splitlines(),perms,True)
        return
    payload=data(perms)
    pieces=range(args.parts) if args.part is None else [args.part]
    assert 1<=args.parts<=10000 and 1<=args.jobs<=64
    done=checkpoints(args.resume_from,args.parts)
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'seven'
        cmd=[os.environ.get('CXX','c++'),'-O3','-std=c++17']
        if args.native:cmd+=['-march=native','-mprefer-vector-width=512']
        cmd+=[str(Path(__file__).with_suffix('.cpp')),'-o',str(exe)]
        subprocess.run(cmd,check=True)
        def run(j):
            if j in done:return done[j]
            prefix=f'{j} {args.parts} '.encode()
            z=subprocess.run([str(exe)],input=prefix+payload,capture_output=True,check=True)
            return z.stdout.decode().splitlines()
        lines=[]
        with ThreadPoolExecutor(args.jobs) as pool:
            futures=[pool.submit(run,j) for j in pieces]
            for task in as_completed(futures):
                shard=task.result()
                print('\n'.join(shard),flush=True)
                lines.extend(shard)
    report(lines,perms,args.part is None)
if __name__=='__main__':main()
