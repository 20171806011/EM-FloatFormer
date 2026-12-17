"""Exact legal-support, projection and weighted difference-only audit checks."""
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from heapq import heappush, heappop
from random import Random

INF = float("inf")


def B(x,i):
    return (x>>i)&1


def diff(x,u,v):
    return B(x,u)^B(x,v)


def parity(x,T):
    return (x&T).bit_count()%2


def components(n,edges):
    unused=set(range(n));groups=[]
    while unused:
        todo=[unused.pop()];group=set(todo)
        for i in todo:
            for u,v,*_ in edges:
                if i in (u,v):
                    j=v if i==u else u
                    if j in unused:group.add(j);unused.remove(j);todo.append(j)
        groups.append(sum(1<<i for i in group))
    return groups


def brute_tjoin(n,edges,T):
    best=INF
    for m in range(1<<len(edges)):
        s=w=0
        for k,(u,v,c) in enumerate(edges):
            if B(m,k):
                s^=(1<<u)^(1<<v);w+=c
        if s==T:best=min(w,best)
    return best


def pairing_cost(n,edge,T):
    D=[[0 if i==j else INF for j in range(n)] for i in range(n)]
    for i,j,w in edge:D[i][j]=D[j][i]=min(D[i][j],w)
    for k,i,j in product(range(n),repeat=3):
        D[i][j]=min(D[i][j],D[i][k]+D[k][j])

    @lru_cache(None)
    def match(U):
        if not U:return 0
        k,*rr=U
        return min((D[k][j]+match(tuple(x for x in rr if x!=j)) for j in rr),default=INF)
    return match(tuple(i for i in range(n) if B(T,i)))


def cost_endpoint_cover(edges,T):
    best=INF
    for k in range(1<<len(edges)):
        hit=0;w=0
        for j,(u,v,c) in enumerate(edges):
            if B(k,j):hit|=(1<<u)|(1<<v);w+=c
        if hit&T==T:best=min(w,best)
    return best


def least_odd_cycle(n,edges):
    best=INF
    for ix,(a,b,d,w) in enumerate(edges):
        arrival={(a,0):0}
        queue=[(0,a,0)]
        while queue:
            c,u,e=heappop(queue)
            if c!=arrival[u,e]:continue
            if (u,e)==(b,d^1):
                best=min(best,c+w);break
            for iy,(v,k,h,p) in enumerate(edges):
                if iy==ix or u not in (v,k):continue
                z=k if u==v else v
                nd=(z,e^h)
                if c+p<arrival.get(nd,INF):
                    arrival[nd]=c+p;heappush(queue,(c+p,*nd))
    return best


def odd_graph_brute(n,edges):
    best=INF
    for S in range(1<<len(edges)):
        d=[e for j,e in enumerate(edges) if B(S,j)]
        w=sum(e[-1] for e in d)
        if w>=best:continue
        if not any(all(diff(z,u,v)==t for u,v,t,_ in d) for z in range(1<<n)):
            best=w
    return best


def audit_bits(x,G):
    return sum(diff(x,u,v)<<i for i,(u,v,*_) in enumerate(G))


def overlap_proof(n,T,G):
    obs={}
    for x in range(1<<n):
        a=audit_bits(x,G);p=parity(x,T)
        if a in obs and obs[a]!=p:return False
        obs[a]=p
    return True


def unit(q):
    return (1-q*q)/(1+q*q),2*q/(1+q*q)


def sign_walsh(t,k):
    return 1-2*((t&k).bit_count()%2)


def physical_ring(m):
    support=[];truth=[];encoded=[]
    for u,b in product(range(m),(0,1)):
        v=(u+b)%m
        U=unit(F(2*u+1,4*(m+1)))
        V=unit(F(2*v+2,4*(m+1)))
        modes=((F(1),F(0)),U,V)
        wave=[tuple(sum(s[ax]*sign_walsh(t,k) for k,s in enumerate(modes))
                    for ax in (0,1)) for t in range(4)]
        decode=tuple(tuple(sum(w[ax]*sign_walsh(t,k) for t,w in enumerate(wave))/4
                           for ax in (0,1)) for k in range(3))
        assert decode==modes and sum(a*a+b*b for a,b in wave)==12
        assert U[1]!=V[1]
        truth.append(int(U[1]>V[1]))
        support.append((u,v))
        encoded.append(tuple(wave))
    assert len(set(encoded))==2*m and sum(truth)==1 and truth[-1]==1
    assert all(len({v for a,v in support if a==i}&{v for a,v in support if a==j})<2
               for i,j in combinations(range(m),2))
    return support,truth


def main():
    ring=0; comparisons=0
    for m in range(3,19):
        S,y=physical_ring(m)
        n=len(S); x=sum(v<<i for i,v in enumerate(y))
        G=[(i,(i+1)%n,1) for i in range(n)]
        for a,b,_ in G:
            assert ((S[a][0]==S[b][0])+(S[a][1]==S[b][1]))==1
            comparisons+=1
        # Cost m: all endpoints have to be touched, matching them works.
        M=G[::2]
        assert len(M)==m and sum(diff(x,u,v) for u,v,_ in M)%2==1
        assert sum((1<<u)|(1<<v) for u,v,_ in M)==(1<<n)-1
        if n<=10:
            assert brute_tjoin(n,G,(1<<n)-1)==m
        assert diff(x,n-2,n-1)==diff(x,n-1,0)==1
        ring+=len(S)

    D=[(0,1,1),(1,2,1),(3,4,1),(4,5,1)]
    assert brute_tjoin(6,D,63)==INF and cost_endpoint_cover(D,63)==4
    E=D+[(2,3,1)]
    assert brute_tjoin(6,E,63)==cost_endpoint_cover(E,63)==3
    assert audit_bits(0,D)==audit_bits(7,D) and parity(0,63)!=parity(7,63)
    assert audit_bits(0,E)!=audit_bits(7,E)

    # Partial status-only key projects this prohibited swap to a false loop.
    tuple0=(True,False);tuple1=(True,True)
    assert tuple0[0]==tuple1[0] and tuple0!=tuple1
    assert least_odd_cycle(1,[(0,0,1,3)])==3   # improperly collapsed
    assert least_odd_cycle(2,[(0,1,1,3)])==INF # full features apart

    rng=Random(1973)
    weighted=0; signed=0; parity_classes=0
    for n in range(2,8):
        pairs=list(combinations(range(n),2))
        for _ in range(45):
            G=[(u,v,rng.randrange(1,10)) for u,v in rng.sample(pairs,rng.randrange(min(9,len(pairs))+1))]
            T=rng.randrange(1<<n)
            C=components(n,G)
            known=all(parity(S,T)==0 for S in C)
            assert known==overlap_proof(n,T,G)
            val=pairing_cost(n,G,T)
            assert val==brute_tjoin(n,G,T) and (val<INF)==known
            weighted+=1

            P=[(rng.randrange(n),rng.randrange(n),rng.randrange(2),rng.randrange(1,9)) for _ in range(rng.randrange(8))]
            assert least_odd_cycle(n,P)==odd_graph_brute(n,P)
            signed+=1

            # Exact additive classification observed through arbitrary subsets
            # of legal single-axis physical swaps on a 3x3 partial support.
            S=rng.sample(list(product(range(3),repeat=2)),rng.randrange(1,10))
            g=[(i,j,1) for i,j in combinations(range(len(S)),2)
               if (S[i][0]==S[j][0] or S[i][1]==S[j][1]) and rng.randrange(2)]
            cyc=[]
            for U in range(1<<len(S)):
                axis=0
                for i,(a,b) in enumerate(S):
                    if B(U,i):axis^=(1<<a)|(1<<(b+3))
                if axis==0:cyc.append(U)
            cm=components(len(S),g)
            alg=all(parity(Q,T)==0 for Q,T in product(cm,cyc))
            allowed=set(sum((B(a,i)^B(b,j))<<k for k,(i,j) in enumerate(S))
                        for a,b in product(range(8),repeat=2))
            allobs={}
            determinate=True
            for x in range(1<<len(S)):
                o=audit_bits(x,g); ok=x in allowed
                if o in allobs and allobs[o]!=ok:determinate=False;break
                allobs[o]=ok
            assert alg==determinate
            parity_classes+=1

    print(f"Exact constant-energy analytic physical cycle cells: {ring}; lawful one-axis swaps: {comparisons}.")
    print("Six-cell fixture: no legal rectangle; one edge per single-block rejection vs three XOR-only interactions.")
    print("Odd 3+3 split: no difference-only audit; absolute endpoint cost 4; one lawful bridge enables cost 3.")
    print(f"Weighted T-join / arbitrary compatible responses: {weighted}; "
          f"minimum contradictory quotient checks: {signed}; full additive-audit menus: {parity_classes}.")
    print("Synthetic support only. No held sample, stage score, host run, physical capture, or use of hidden metadata.")


if __name__=="__main__":
    main()
