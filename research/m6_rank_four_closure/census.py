"""Exact F2 enumeration. CPU only; Python 3.10+, standard library; no external input."""
import itertools as it
import json
import sys
from collections import Counter

WGT = tuple(x.bit_count() for x in range(128))
RAW = tuple(x for x in range(128) if WGT[x] <= 2)
SHORT = tuple(x for x in RAW if WGT[x] <= 1)
HIGH = tuple(x for x in range(128) if WGT[x] >= 4)
PROFILES = [(a,b,c) for c in range(16) for b in range(c+1) for a in range(b+1)]

def dot(x,y): return WGT[x & y] % 2

def syndromes(a,b,c):
    return [dot(q,1+8*a)+2*dot(q,2+8*b)+4*dot(q,4+8*c) for q in range(128)]

def profilescan(a,b,c):
    p=syndromes(a,b,c)
    rs=[[r for r in RAW if p[r]==i] for i in range(8)]
    short={p[r] for r in SHORT}
    H=[q for q in HIGH if p[q] not in short]
    menus={q:{q^r for r in rs[p[q]]} for q in H}
    direction=[d for d in range(1,16) if all(any(dot(q^r,8*d)==0 for r in rs[p[q]]) for q in HIGH)]
    return p,H,menus,direction

def min_hitting(menus):
    m=tuple(sorted({tuple(sorted(t)) for t in menus},key=len))
    if not m: return 0
    if not m[0]: return None
    def rec(left,depth):
        if not left: return True
        if depth==0: return False
        return any(rec(tuple(e for e in left[1:] if i not in e),depth-1) for i in left[0])
    return next(k for k in range(16) if rec(m,k))

def span(xs):
    s={0}
    for x in xs:s |= {z^x for z in s}
    return s

def rank(xs): return len(span(xs)).bit_length()-1

def witness():
    p,h,menus,_=profilescan(1,1,1)
    Q=(51,83,99,115)
    M=[sorted(menus[q]) for q in Q]
    assert M==[[48,63],[80,95],[96,111],[112,127]]
    triples=[]
    for ind in it.combinations(range(4),3):
        hs=next(x for x in it.product(*(M[i] for i in ind)) if rank(x)==3)
        ds=[d for d in range(1,16) if all(not dot(d,x>>3) for x in hs)]
        assert len(ds)==1
        raw=[Q[i]^h for i,h in zip(ind,hs)]
        assert all(WGT[r]==2 for r in raw)
        for x in range(128):
            assert all(dot(q,x)==(dot(h,x)^dot(r,x)) for q,h,r in zip([Q[i] for i in ind],hs,raw))
        triples.append(dict(queries=[Q[i] for i in ind],physical_normals=hs,raw_xors=raw,matching_direction=ds[0]))
    all_fixed=[]
    for d in range(1,16):
        def compatible(ind):
            return any(rank(hs)==3 and all(not dot(d,h>>3) for h in hs) for hs in it.product(*(M[i] for i in ind)))
        if all(compatible(ind) for ind in it.combinations(range(4),3)): all_fixed.append(d)
    assert not all_fixed
    return dict(queries=Q,menus=M,three_query_codes=triples,common_directions_for_all_four_triples=all_fixed)

def main():
    cert=[]; hist=Counter(); classifications=Counter(); dirs=Counter(); dis=Counter(); case4=[]
    for a,b,c in PROFILES:
        p,H,M,D=profilescan(a,b,c)
        dirs[len(D)]+=1
        if D: hist[min_hitting(M.values())]+=1
        if not H:
            tag='simplex';case4.append((a,b,c))
            assert len({p[r] for r in SHORT})==8
            orth=[h for h in HIGH if p[h]==0]
            assert len(span(orth))==16
            assert all(any(dot(h,8*d) for h in orth) for d in range(1,16))
            pair=(0,0)
        else:
            tag='empty menu' if any(not t for t in M.values()) else 'two disjoint nonempty menus'
            pairs=[(q,q2) for q,q2 in it.combinations(H,2) if M[q].isdisjoint(M[q2])]
            pair=max(pairs,key=lambda x:WGT[x[0]^x[1]])
            dis[WGT[pair[0]^pair[1]]]+=1
        classifications[tag]+=1;cert.append(128*pair[0]+pair[1])
    if sys.argv[1:]==['--lean-data']:
        packed=lambda xs,k:sum(x<<(k*i) for i,x in enumerate(xs))
        print('namespace M6Closure')
        print('def packedWeights : Nat := '+hex(packed(WGT,3)))
        print('def packedCerts : Nat := '+hex(packed(cert,14)))
        print('end M6Closure')
        return
    if sys.argv[1:]: raise ValueError('only option: --lean-data')
    assert (classifications['empty menu'],classifications['two disjoint nonempty menus'],classifications['simplex'])==(51,761,4)
    assert hist=={2:172,4:187,5:270}
    print(json.dumps(dict(profiles=len(PROFILES),primary=dict(classifications),exceptional_profiles=case4,
       distance_of_selected_disjoint_witness=dis,secondary_allowed_directions=dirs,
       total_allowed_directions=sum(k*n for k,n in dirs.items()),secondary_minimum_hitting_number=hist,
       four_query_witness=witness()),indent=2,sort_keys=True))
if __name__=='__main__':main()
