"""Shape-stratified second-order certificate for the pinned ternary replay."""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys
from urllib.request import urlopen
import numpy as np

up=Path(__file__).resolve().parent.parent/"q9_partial_truth_certificates"
sys.path.insert(0,str(up))
import audit as a

def mul(p,q):
    o=Counter()
    for xs,t in p.items():
        for ys,k in q.items():
            key=tuple(sorted(set(xs)|set(ys)))
            o[key]+=t*k
    return {k:v for k,v in o.items() if v}

def terms(n,u,v):
    A=(u-1,) if u else ()
    D=(v,) if v<n else ()
    if u==v:return mul({A:1},{D:1})
    B=(u,); C=(v-1,)
    left=Counter(dict([((),-1)]));left[A]+=1;left[B]+=1
    right=Counter(dict([((),-1)]));right[C]+=1;right[D]+=1
    return mul(left,right)

def shape(row):
    return row.count(0),sum(x<=1 for x in row)

def eval_terms(poly, C, truth):
    return sum(k*all(truth[i]==C[i] for i in S) for S,k in poly.items())

def test_exhaustive():
    probes=0
    for n in range(1,15):
        Y=list(combinations_with_replacement(range(3),n))
        for C in Y:
            p=terms(n,*shape(C))
            assert max(map(len,p))<=2
            for t in Y:
                assert eval_terms(p,C,t)==(C==t)
                probes+=1
    return probes

def witness(a,b,pos,neg,arity):
    def map_stats(rows):
        code=lambda i,t:(t[i]==a[i])+2*(t[i]==b[i])
        ans=[]
        for I in combinations_with_replacement(range(len(a)),arity):
            for pat in product(range(4),repeat=arity):
                ans.append(sum(tuple(code(i,t) for i in I)==pat for t in rows))
        return ans
    assert map_stats(pos)==map_stats(neg)
    assert map_stats([t for t in pos if t!=a])==map_stats([t for t in neg if t!=a])
    score=lambda rows,C:sum(sum(y==x for y,x in zip(t,C)) for t in rows)
    old=(score(pos,a),score(neg,a)); new=(score(pos,b),score(neg,b))
    assert old[0]==old[1] and new[0]==new[1] and new[0]>old[0]
    assert pos.count(a)==neg.count(a)==1 and pos.count(b)==2 and neg.count(b)==0
    return len(pos),old[0],new[0],1,-1

def fixtures():
    a3=(0,0);b3=(0,1)
    p3=[a3]+2*[(0,1),(1,2)];m3=[a3]+2*[(0,2),(1,1)]
    a4=(0,0,0);b4=(0,1,2)
    p4=[a4]+2*[(0,1,2),(0,2,3),(1,1,1),(1,2,2)]
    m4=[a4]+2*[(0,1,1),(0,2,2),(1,1,2),(1,2,3)]
    return witness(a3,b3,p3,m3,1),witness(a4,b4,p4,m4,2)

def run(data):
    assert len(data)==11455 and sha256(data).hexdigest()==a.DIGEST
    frames=list(a.records(data)); keep=np.delete(np.arange(30),a.ANCHOR)
    order=np.stack([np.roll(a.ORDER,-i)[:6] for i in range(29)])
    tables=defaultdict(Counter); tissues=defaultdict(Counter); sizes=Counter(); raw=Counter()
    for mode in (1,2,3):
        group=[row for row in frames if row[1]==mode]; _,_,z=group[0]
        thr=np.quantile(np.abs(z[keep]),[1/3,2/3],method="linear")
        def cls(v):return np.searchsorted(thr,np.abs(v),side="right")
        orig=np.sort(cls(z)[order],axis=1).tolist()
        for _,_,v in group[1:]:
            truth=np.sort(cls(v)[order],axis=1).tolist()
            new=np.sort(cls(z*(v[a.ANCHOR]/z[a.ANCHOR]))[order],axis=1).tolist()
            for A,B,Y in zip(orig,new,truth):
                old_ok=(A==Y)
                for arm,C in enumerate((A,B)):
                    s=shape(C); pol=terms(6,*s)
                    sizes[arm,sum(len(S)==2 for S in pol)]+=1
                    k=(arm,*s)
                    assert max(map(len,pol))<=2
                    for S in pol:
                        ok=all(C[i]==Y[i] for i in S)
                        tables[k][S]+=ok
                        if arm: tissues[old_ok,*s][S]+=ok
                    raw[arm]+=C==Y
    totals=Counter()
    for (arm,u,v),tab in tables.items():
        totals[arm]+=sum(coef*tab[S] for S,coef in terms(6,u,v).items())
    new_by_old=Counter()
    for (old_ok,u,v),tab in tissues.items():
        new_by_old[old_ok]+=sum(coef*tab[S] for S,coef in terms(6,u,v).items())
    assert dict(totals)==dict(raw)=={0:174,1:142}
    assert new_by_old[False]==37 and new_by_old[True]==105
    return len(tables),totals,new_by_old,sizes

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--data',type=Path);x=p.parse_args()
    if x.data:data=x.data.read_bytes()
    else:
        with urlopen(a.URL,timeout=30) as resp:data=resp.read()
    print("Exhaustive ternary candidate/truth vectors with 1-14 ranks:",test_exhaustive())
    print("Finite strict reversals (rows, old item points, new item points, two net group gains):",fixtures())
    shapes,counts,cohorts,sizes=run(data)
    print(f"Intel trace: {shapes} arm-by-candidate-shape strata, no label above pair order.")
    print(f"Whole correctness reconstructed from those strata: old {counts[0]}, new {counts[1]}, net {counts[1]-counts[0]}.")
    print(f"With independent retained old whole-truth flag: repaired {cohorts[False]}, retained {cohorts[True]}, damaged {counts[0]-cohorts[True]}.")
    print("Number of distinct nonconstant degree-two terms per row (arm,count):",sorted(sizes.items()))
