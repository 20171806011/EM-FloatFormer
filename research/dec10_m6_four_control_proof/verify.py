"""Deterministic collision-flat test, TSV certificate menu, grader entry point."""
from collections import Counter
from itertools import combinations_with_replacement
from functools import reduce
from operator import xor
from argparse import ArgumentParser

HIGH=tuple(q for q in range(128) if q.bit_count()>=4)
SHORT=tuple(q for q in range(128) if q.bit_count()<=2)

def push_from_cols(cols):
    return [reduce(xor,(v for i,v in enumerate(cols) if q>>i&1),0) for q in range(128)]

def obstruction_profile(P):
    R=[[] for _ in range(16)]
    for r in SHORT:
        R[P[r]].append(r)
    missing=next((q for q in HIGH if not R[P[q]]),None)
    if missing is not None:
        return ('missing',missing)
    witnesses={}
    for q in HIGH:
        if len(R[P[q]])==1:
            r=R[P[q]][0]
            witnesses[q^r]=(q,r)
    a={0}
    independent=[]
    for h,(q,r) in sorted(witnesses.items()):
        if h not in a:
            a |= {v^h for v in a}
            independent.append((h,q,r))
    kernel={q for q in range(128) if not P[q]}
    assert len(kernel)==8
    assert a==kernel, (P,R,independent)
    return ('pair-only',independent)

def from_projection(cols,d):
    # Canonical W projection: basis first three raw coordinate restrictions.
    # Direction representative has zero slots 0..2, and bits d in slots 3..6.
    return push_from_cols([v | (8*((d<<3)>>i&1)) for i,v in enumerate(cols)])

def columns(rows):
    return [1,2,4]+[sum((r>>j&1)<<i for i,r in enumerate(rows)) for j in range(4)]

def families():
    for rows in combinations_with_replacement(range(16),3):
        cols=columns(rows)
        ds={d:obstruction_profile(from_projection(cols,d)) for d in range(1,16)}
        yield rows,cols,ds

def rank_basis(X):
    span={0}
    b=[]
    for q in X:
        if q not in span:
            span|={x^q for x in span}
            b.append(q)
    return b

def directions_for_controls(masks):
    """Control mask 0 supplies low output bit. Output uses these given coordinates."""
    assert len(masks)==4 and len(rank_basis(masks))==4 and all(0<=x<128 for x in masks)
    def ctrl(x):
        return sum(((x&m).bit_count()%2)<<i for i,m in enumerate(masks))
    base=rank_basis(x for x in range(128) if ctrl(x)==0)
    assert len(base)==3
    out={}
    for d in range(1,16):
        rep=next(x for x in range(128) if ctrl(x)==d)
        P=push_from_cols([sum(((s>>i)&1)<<j for j,s in enumerate(base+[rep])) for i in range(7)])
        out[d]=obstruction_profile(P)
    return out

def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--tsv',action='store_true')
    cli.add_argument('--controls',nargs=4,type=lambda x:int(x,0))
    args=cli.parse_args()
    if args.controls is not None:
        for d,(status,data) in directions_for_controls(args.controls).items():
            print(d,status,data,sep='\t')
        return
    stats=Counter()
    if args.tsv:
        print('sorted_row_types\tseven_W_columns\tallowed_control_directions')
    for rows,cols,ds in families():
        good=[d for d,(status,_) in ds.items() if status=='pair-only']
        stats[len(good)]+=1
        if args.tsv:
            print(','.join(map(str,rows)),','.join(map(str,cols)),','.join(map(str,good)),sep='\t')
    assert stats=={0:187,6:220,7:136,8:225,9:48}
    if not args.tsv:
        print('sorted W profiles:',sum(stats.values()))
        print('directions checked:',15*sum(stats.values()))
        print('allowed directions histogram:',', '.join(f'{k}:{v}' for k,v in sorted(stats.items())))
        print('allowed directions total:',sum(k*v for k,v in stats.items()))
        print('allowed directions whose unique-witness contrasts fail to span V-perp: 0')

if __name__=='__main__':
    main()
