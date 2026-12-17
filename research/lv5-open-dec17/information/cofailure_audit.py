#!/usr/bin/env python3
"""Independent fixture checks for two failed tracks, Python stdlib."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import ceil, log2
from random import Random

def check(x,*why):
    if not x:
        raise AssertionError(why)

def edges(k):
    return list(combinations(range(k),2))

def parity(x,vs):
    return sum(x>>u & 1 for u in vs)&1

def chromatic(k,E,max_cols=None):
    if not k: return []
    adj=[set() for _ in range(k)]
    for a,b in E:
        adj[a].add(b)
        adj[b].add(a)
    def paint(num):
        c=[-1]*k
        sat=[set() for _ in range(k)]
        def walk(left,used):
            if not left:return True
            u=max(left,key=lambda u:(len(sat[u]),len(adj[u]),-u))
            left.remove(u)
            for col in range(min(used+1,num)):
                if col in sat[u]:continue
                c[u]=col
                change=[v for v in adj[u]&left if col not in sat[v]]
                for v in change:sat[v].add(col)
                if walk(left,max(used,col+1)):return True
                for v in change:sat[v].remove(col)
            c[u]=-1
            left.add(u)
            return False
        return c if walk(set(range(k)),0) else None
    for n in range(1,k+1) if max_cols is None else [max_cols]:
        a=paint(n)
        if a is not None:
            check(all(a[i]!=a[j] for i,j in E))
            return a
    return None

def direct_confusion(k,E):
    # Adversary fixed same surviving values and can pick either differing lost bit.
    masks={1<<u for pair in E for u in pair}
    masks|={(1<<i)|(1<<j) for i,j in E}
    return sorted((x,x^w) for x in range(1<<k) for w in masks if x<(x^w))

def decode_syndrome(msg,x,F,cols):
    reads=[i for i in range(len(cols)) if i not in F]
    out=msg
    for i in reads:
        if x>>i&1:out^=cols[i]
    sols=[(a,b) for a,b in [(0,0),(1,0),(0,1),(1,1)]
          if (a*cols[F[0]])^(b*cols[F[1]])==out]
    check(len(sols)==1,F,cols,msg)
    return sols[0]

def check_full():
    rd=Random(2026121701); total=queries=0; details={}
    graphs=[(4,m) for m in range(64)]+[(5,m) for m in sorted(set([0,1023,19,55,215,347]+rd.sample(range(1024),24)))]
    for k,m in graphs:
        E=[e for t,e in enumerate(edges(k)) if m>>t&1]
        active={t for F in E for t in F}
        ng=chromatic(k,E)
        col=[ng[i]+1 if i in active else 0 for i in range(k)]
        q=max(col)
        B=q.bit_length() # ceil(log2(q+1))
        conf=direct_confusion(k,E)
        check(chromatic(1<<k,conf,1<<B) is not None,k,m,B)
        if B:
            check(chromatic(1<<k,conf,1<<(B-1)) is None,k,m,B)
        for x in range(1<<k):
            y=0
            for i in range(k):
                if x>>i&1:y^=col[i]
            for F in E:
                check(decode_syndrome(y,x,F,col)==tuple(x>>u&1 for u in F),k,m)
                queries+=2
        total+=1
        if k==4 and (E==[(0,1),(2,3)] or m in [0,63]):
            details[str(E)]=B
    # For k=3 the edge-to-marginal map has determinant -2, so is injective.
    M=[[1 if i in e else 0 for e in edges(3)] for i in range(3)]
    a,b,c=M[0];d,e,f=M[1];g,h,i=M[2]
    det=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    check(abs(det)==2,det)
    return {"graphs":total,"exhaustive_recoveries":queries,"k4_examples":details,
            "k3_marginal_matrix_determinant":det}

def pack(counts,E):
    k=len(counts);pairs=[(i,j) for i,j in edges(k) if (i,j) not in E]
    triples=list(combinations(range(k),3))
    @lru_cache(None)
    def sol(c):
        ans=(0,0,())
        for S in pairs+triples:
            if not all(c[i]>0 for i in S):continue
            d=list(c)
            for i in S:d[i]-=1
            a,b,h=sol(tuple(d))
            candidate=(a+1,b+(len(S)==2),(S,*h))
            if candidate>ans:ans=candidate
        return ans
    return sol(tuple(counts))

def one_probe_direct():
    sampled=tested=0
    for m in range(64):
        EE={e for t,e in enumerate(edges(4)) if m>>t&1}
        active=sorted({i for F in EE for i in F})
        E={(active.index(i),active.index(j)) for i,j in EE}
        k=len(active);N=1<<k
        U=(1<<N)-1
        var=[sum((x>>i&1)<<x for x in range(N)) for i in range(k)]
        admissible=[]
        for F in E:
            for u in F:
                # Any one-query rule is one of 0,1,y,1-y.
                funcs=(0,U,*[v for i in range(k) if i not in F for v in (var[i],var[i]^U)])
                admissible.append([U^(f^var[u]) for f in funcs])
        mx=1
        # Translate cell by any of its members to include zero without losing recovery.
        for camp in range(1,1<<N,2):
            if camp.bit_count()<=mx:continue
            tested+=1
            if all(any((a & camp)==camp for a in aa) for aa in admissible):
                mx=camp.bit_count()
        v=pack((1,)*k,E)
        check(mx==1<<v[0],m,active,mx,v)
        sampled+=1
    E=set(edges(4))-{(2,3)}
    b=pack((2,)*4,E)
    check(b[0]==3 and b[1]==1,b)
    return {"graphs":sampled,"larger_fibres_checked":tested,
            "greedy_counterexample":{"max_group_count":3,
              "optimal_pairs":1,"greedy_pair_count":2,"greedy_group_count":2,
              "witness_groups":b[2]}}

def grid_repair():
    tracks=edges(4); check(len(tracks)==6)
    touches=[tuple(i for i,e in enumerate(tracks) if j in e) for j in range(4)]
    tested_k=tested_m=0
    for x in range(64):
        stored=[parity(x,vs) for vs in touches[:3]]
        allp=stored+[stored[0]^stored[1]^stored[2]]
        check(allp[3]==parity(x,touches[3]))
        for i,j in edges(6):
            for target,other in [(i,j),(j,i)]:
                endpoint=next(v for v in tracks[target] if v not in tracks[other])
                side=[u for u in touches[endpoint] if u!=target]
                check(len(side)==2 and other not in side)
                check((allp[endpoint]^parity(x,side))==(x>>target&1))
                tested_k+=1
        halves=((0,2,4),(1,3,5))
        m=[parity(x,side) for side in halves]
        for i,j in [(0,1),(2,3),(4,5)]:
            for target,other in ((i,j),(j,i)):
                g=target%2
                side=[u for u in halves[g] if u!=target]
                check(other not in side and len(side)==2)
                check((m[g]^parity(x,side))==(x>>target&1))
                tested_m+=1
    return {"complete_K6_queries":tested_k,"matching_queries":tested_m,
            "complete_bits":3,"matching_bits":2,"max_probes":2}

def layouts_check():
    rd=Random(2026121702);summ=[]
    for k in (16,63,127):
        for r in (1,4,k//2,k-2):
            s=min(r+1,1+(k-1)//16);hits=Counter()
            for t in range(512):
                p=list(range(k)); rd.shuffle(p)
                for z in range(0,k,s):
                    hits.update(combinations(sorted(p[z:z+s]),2))
            check(max(hits.values(),default=0)<=128,k,r,s,hits.most_common(1))
            summ.append({"k":k,"r":r,"s":s,"worst_collisions_of_512":max(hits.values(),default=0),
                         "bits_per_frame_by_explicit_construction":ceil(k/s),
                         "charged_seed_bits":9})
    k=8
    public_roster=edges(k)
    calls=0
    for x in range(1<<k):
        for F in public_roster:
            for target in F:
                mistakes=0
                for collision_pair in public_roster:
                    stored_par=parity(x,collision_pair)
                    if target not in collision_pair:
                        retained=x>>target&1
                        mistakes+=2*(retained!=(x>>target&1))
                    elif collision_pair==F:
                        mistakes+=sum(b!=(x>>target&1) for b in (0,1))
                    else:
                        u=next(v for v in collision_pair if v!=target)
                        check(u not in F)
                        est=stored_par^(x>>u&1)
                        mistakes+=2*(est!=(x>>target&1))
                    calls+=1
                check(mistakes==1)
    return {"layout_panel":summ,"exhaustive_layout_witness_calls":calls,
            "witness_maximum_error":"1/56","fixed_layout_bad_pair_error":"1/2"}

def pilot_tests():
    ret={}
    k=4
    for p in (Fraction(1,4),Fraction(3,8)):
        for x in range(1<<k):
            for F in edges(k):
                for target in F:
                    # On early reveal, writer saves both coordinates. On null,
                    # neither is available; reader guesses from an independent coin.
                    keep=tuple(x>>u&1 for u in F)
                    fail_exact=keep[F.index(target)]!=(x>>target&1)
                    fail_null=sum(b!=(x>>target&1) for b in [0,1])/2
                    actual=(1-p)*int(fail_exact)+p*Fraction(fail_null)
                    check(actual==p/2)
        ret[str(p)]=str(actual)
    return ret

def tv_small():
    # Integer-composition net: any two rational probabilities in same
    # 'floor(T*p)' bin have TV at most K/(2T). Test an independent grid.
    m=4; T=6; N=36; coords={}
    count=pair_tests=0
    for cuts in combinations(range(N+m-1),m-1):
        a=[cuts[0],*(j-i-1 for i,j in zip(cuts,cuts[1:])),N+m-2-cuts[-1]]
        check(sum(a)==N)
        coords.setdefault(tuple(T*v//N for v in a),[]).append(a)
        count+=1
    for g in coords.values():
        for a,b in combinations(g,2):
            check(Fraction(sum(abs(i-j) for i,j in zip(a,b)),2*N)<Fraction(m,2*T))
            pair_tests+=1
    # A free shared coin can perfectly coordinate selection of the layout
    # while omitting its index. With fixed unrecorded layouts, worst-case
    # collision remains certain at a bad pair; theorems do not identify these.
    return {"rational_points":count,"integer_bins":len(coords),
            "within_bin_tv_pair_checks":pair_tests}
if __name__ == "__main__":
    print(json.dumps({"full_surviving":check_full(),"one_probe":one_probe_direct(),
          "two_probe":grid_repair(),"charged_seed":layouts_check(),
          "early_pilot":pilot_tests(),"simplex_check":tv_small()},indent=2,sort_keys=True))

