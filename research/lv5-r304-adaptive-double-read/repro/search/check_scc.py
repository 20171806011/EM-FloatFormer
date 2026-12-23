#!/usr/bin/env python3
"""Independently check all saved SCC winners with rational box bounds.
Run 'python3 check_scc.py'. Use --partial only while exploration is running.
Python >= 3.10 and a C++17 compiler are required.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import os
import subprocess
import tempfile
from scc_runs import here,jobs

HIST=r"""
#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
int w(int x){return __builtin_popcount(unsigned(x));}
int main(){
    int a,b;
    while(cin>>a>>b){
        assert(2<=b && b<=a && a<=13);
        vector<int> f(1<<b),g(1<<a);
        for(int& x:f) if(!(cin>>x)||x<0||x>=(1<<a))return 1;
        for(int& y:g) if(!(cin>>y)||y<0||y>=(1<<b))return 1;
        int L=a+b+1;
        vector<unsigned long long> counts(L*L);
        for(int x=0;x<(1<<a);x++) for(int y=0;y<(1<<b);y++)
            counts[(w(x)+w(y))*L+w(x^f[y])+w(y^g[x])]++;
        for(auto z:counts) cout<<z<<' ';
        cout<<'\n';
    }
}
"""

D=10**15
ql,rl=452635694306432,283617917258245
qh,rh=452635694308432,283617917258445
P=lambda q,r:D**3+q*q*D+2*q*r*r
pL,pH=P(ql,rl),P(qh,rh)
@lru_cache(None)
def weights(t,q,r):
    return [q**i*r**j*D**(2*t-i-j) for i in range(t+1) for j in range(t+1)]
def interval(t,z):
    # Square the ratio to handle unbalanced odd totals with no irrational arithmetic.
    L=sum(a*b for a,b in zip(z,weights(t,ql,rl)))
    H=sum(a*b for a,b in zip(z,weights(t,qh,rh)))
    return L*L,(pH*D)**t,H*H,(pL*D)**t

def evaluate(tree,x,n):
    i,l,r=tree
    assert 0<=i<n and all(1<=abs(j)<=n or abs(j)==14 for j in (l,r))
    j=r if x>>i&1 else l
    if abs(j)==14: return int(j>0)
    return (x>>(abs(j)-1)&1)^int(j<0)
def table(trees,n):
    return [sum(evaluate(t,x,n)<<i for i,t in enumerate(trees)) for x in range(1<<n)]

def verify_graph(a,b,f,g):
    # Reconstruct essential supports from truth tables, no reliance on search labels.
    edges=[set() for _ in range(a+b)]
    for out,start,n in [(f,0,b),(g,a,a)]:
        for j in range(n):
            mask=0
            for x,y in enumerate(out): mask|=y^out[x^(1<<j)]
            for i in range(a+b-n):
                if mask>>i&1: edges[start+i].add((a if start==0 else 0)+j)
    for source in range(a+b):
        reach={source}
        for _ in range(a+b): reach.update(*(edges[i] for i in tuple(reach)))
        assert len(reach)==a+b

def records(partial):
    for parity in (0,1):
        seen=set()
        log=here/f'scc_{parity}.log'
        if partial and not log.exists(): continue
        for line in log.read_text().splitlines():
            parts=line.split()
            spec=tuple(map(int,parts[:5]))
            a,b=spec[:2]
            assert len(parts)==9+a+b and spec not in seen
            seen.add(spec)
            trees=[tuple(map(int,s.split(','))) for s in parts[9:]]
            f,g=table(trees[:a],b),table(trees[a:],a)
            verify_graph(a,b,f,g)
            yield spec,parts[5:9],f,g
        alljobs=set(jobs(parity))
        assert seen<=alljobs if partial else seen==alljobs

def main(partial):
    data=[]
    lines=[]
    for job,stats,f,g in records(partial):
        data.append((job,stats))
        lines.append(' '.join(map(str,[*job[:2],*f,*g])))
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'hist'
        cmd=[os.environ.get('CXX','c++'),'-O3','-march=native','-std=c++17','-x','c++','-','-o',str(exe)]
        subprocess.run(cmd,input=HIST,check=True,text=True)
        rows=subprocess.check_output([str(exe)],input='\n'.join(lines)+'\n',text=True).splitlines()
    assert len(data)==len(rows)>0
    stats_by_size=defaultdict(list)
    for (job,stats),row in zip(data,rows):
        t=sum(job[:2])
        z=list(map(int,row.split()))
        assert min(z)>=0 and len(z)==(t+1)**2 and sum(z)==1<<t
        L,dl,H,dh=interval(t,z)
        if L>dl: raise AssertionError(f'Certified counterexample! Recheck job {job}.')
        assert H<dh, f'Inconclusive interval {job}'
        # Floating check is diagnostic only.
        assert (L/dl)**.5-1e-11 <= float(stats[3]) <= (H/dh)**.5+1e-11
        # Rational decimal upper bound via integer square root, denominator 10^10.
        from math import isqrt
        upper=isqrt((10**20*H)//dh)+1
        stats_by_size[job[:2]].append((upper,job[2]))
    print('Validated log lines',len(data),'restarts',sum(job[3] for job,stats in data))
    print('coordinate updates',sum(int(stats[0]) for job,stats in data),
          'accepted changes',sum(int(stats[1]) for job,stats in data),
          'scored replacements (not distinct graphs)',sum(int(stats[2]) for job,stats in data))
    print('rows = A B upper_for_largest_saved_ratio seed')
    for key in sorted(stats_by_size,key=lambda x:(sum(x),x)):
        upper,seed=max(stats_by_size[key])
        print(*key,f'{upper//10**10}.{upper%10**10:010d}',seed)
    print('All saved winners are below 1. This is not an exhaustive theorem.')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--partial',action='store_true')
    main(ap.parse_args().partial)
