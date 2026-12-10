"""Exact integer compatible completions, no continuous optimization."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product

def project(row, S):
    return tuple(row[i] for i in S)

def local_tables(rows, cliques):
    return [Counter(project(row,C) for row in rows) for C in cliques]

def interval(cliques, parents, tabs):
    on=lambda C:(1,)*len(C)
    a=[T[on(C)] for C,T in zip(cliques,tabs)]
    margins=0
    for i in range(1,len(cliques)):
        S=set(cliques[i]).intersection(cliques[parents[i]])
        I=tuple(j for j,x in enumerate(cliques[i]) if x in S)
        margins+=sum(v for x,v in tabs[i].items() if all(project(x,I)))
    return max(0,sum(a)-margins),min(a)

def complete(cliques, parents, orig, n, k):
    """Complete exactly k ones, reserving them before the greedy assembly."""
    lo,hi=interval(cliques,parents,orig)
    assert lo<=k<=hi
    tabs=[t.copy() for t in orig]; N=sum(tabs[0].values())
    for t,C in zip(tabs,cliques): t[(1,)*len(C)]-=k
    rows=[[-1]*n for _ in range(N-k)]
    known=set()
    for C,T in zip(cliques,tabs):
        J=tuple(j for j,i in enumerate(C) if i in known)
        D=tuple(i for i in C if i in known)
        R=defaultdict(list); W=defaultdict(list)
        for row in rows:R[project(row,D)].append(row)
        for tup,count in T.items():W[project(tup,J)].extend([tup]*count)
        assert set(R) <= set(W) or not rows
        for S,rr in R.items():
            vv=W[S]; assert len(rr)==len(vv)
            if all(S):
                # A failing new clique goes to an old all-pass row first.
                rr.sort(key=lambda row:not all(row[j] for j in known))
                vv.sort(key=all)
            for row,pattern in zip(rr,vv):
                for idx,value in zip(C,pattern):
                    assert row[idx] in (-1,value)
                    row[idx]=value
        known.update(C)
    out=[tuple(row) for row in rows]+[(1,)*n]*k
    assert len(known)==n and local_tables(out,cliques)==orig
    assert sum(all(row) for row in out)==k
    return out

def sliding(n,w):
    return [tuple(range(i,i+w)) for i in range(n-w+1)], [0]+list(range(n-w))

def exhaustive():
    signatures=0; counts=0
    # Exact independent enumerate all 3-row completions on width four.
    trees=[sliding(4,w) for w in (1,2,3,4)]
    trees.append(([(0,1),(1,2),(1,3)],[0,0,0]))
    trees.append(([(0,1,2),(1,2,3)],[0,0]))
    domain=list(product((0,1),repeat=4))
    for C,P in trees:
        data=defaultdict(set)
        for X in combinations_with_replacement(domain,3):
            t=tuple(tuple(sorted(s.items())) for s in local_tables(X,C))
            data[t].add(X.count((1,1,1,1)))
        for key,vals in data.items():
            T=[Counter(dict(x)) for x in key]
            lo,hi=interval(C,P,T)
            assert vals==set(range(lo,hi+1))
            for k in vals:
                complete(C,P,T,4,k)
            signatures+=1; counts+=len(vals)
    return signatures,counts

def audited_intervals(rows, stratifier):
    strata=defaultdict(list); old_total=sum(all(o) for *_,o,n in rows)
    for seq,mode,idx,o,n in rows:
        strata[stratifier(seq,mode,idx,o)].append(tuple(map(int,n)))
    ans=[]; witnesses=0
    for w in range(1,7):
        C,P=sliding(6,w); L=U=0
        for items in strata.values():
            T=local_tables(items,C); lo,hi=interval(C,P,T)
            for k in {lo,hi}:complete(C,P,T,6,k); witnesses+=1
            assert lo<=sum(all(row) for row in items)<=hi
            L+=lo; U+=hi
        ans.append([L-old_total,U-old_total])
    return ans,witnesses
