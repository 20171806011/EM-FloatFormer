"""Exact finite enumeration of selective parity revision."""
from itertools import combinations,product

def partitions(n):
    def visit(seq,r):
        if len(seq)==n:
            yield tuple(seq)
            return
        for a in range(r+2):
            yield from visit(seq+[a],max(r,a))
    yield from visit([],-1)

def signed_states(n):
    for z in partitions(n):
        roots={z.index(a) for a in set(z)}
        other=[i for i in range(n) if i not in roots]
        for v in product(range(2),repeat=len(other)):
            t=[0]*n
            for i,b in zip(other,v): t[i]=b
            yield z,tuple(t)

def model_worlds(z,t):
    # Pin physical vertex zero to 0; each other component root is a free sign.
    for u in product(range(2),repeat=max(z)):
        a=(0,)+u
        yield tuple(a[r]^v for r,v in zip(z,t))

def projected(worlds,ij):
    cols=[{x[i]^x[j] for x in worlds} for i,j in ij]
    return tuple(next(iter(v)) if len(v)==1 else None for v in cols)

def graph_update(z,t,u,v,b,ij):
    a,c=z[u],z[v]
    if a==c:
        return () if t[u]^t[v]==b else None
    shift=t[u]^t[v]^b
    return tuple((i,j,t[i]^t[j]^shift)
                 for i,j in ij if {z[i],z[j]}=={a,c})

def stirling_table(n):
    S=[[0]*(n+1) for _ in range(n+1)]
    S[0][0]=1
    for m in range(1,n+1):
        for k in range(1,m+1): S[m][k]=S[m-1][k-1]+k*S[m-1][k]
    return S

def count(n,S):
    return sum(S[n][k]*2**(n-k) for k in range(1,n+1))

def check(n,S):
    ij=list(combinations(range(n),2))
    states=list(signed_states(n))
    assert len(states)==count(n,S)
    signatures=[]
    probes=[]
    for z,t in states:
        orig=list(model_worlds(z,t))
        old=projected(orig,ij)
        sig={}
        for u,v in ij:
            for b in (0,1):
                filtered=[x for x in orig if (x[u]^x[v])==b]
                got=graph_update(z,t,u,v,b,ij)
                if not filtered:
                    assert got is None
                    continue
                new=projected(filtered,ij)
                assert all(x==y for x,y in zip(old,new) if x is not None)
                want=tuple((i,j,bv) for (i,j),x,bv in zip(ij,old,new) if x is None and bv is not None)
                assert got==want
                sig[u,v,b]=got
        signatures.append(sig)
        pz=z+(n,); pt=t+(0,)
        pqty=[(i,n) for i in range(n)]
        probes.append(tuple(graph_update(pz,pt,i,n,0,pqty) for i in range(n)))
    pair_checks=0
    for i,j in combinations(range(len(states)),2):
        a,b=signatures[i],signatures[j]
        conflict=any(a[k]!=b[k] for k in a.keys() & b.keys())
        want=max(states[i][0])!=0 or max(states[j][0])!=0
        assert conflict==want
        pair_checks+=1
    assert len(set(probes))==count(n,S)
    assert len(set(p[0] for p in probes))==3**(n-1)
    return len(states),sum(map(len,signatures)),pair_checks

if __name__=='__main__':
    S=stirling_table(32)
    print('ports | old signed states | legal update checks | history-pair conflict checks')
    for n in range(2,6): print(n,*check(n,S),sep=' | ')
    print('ports | fixed isolated probe bits | late isolated probe bits | arbitrary-pair delta bits | locations-only bits')
    for n in (4,8,16,32):
        row=(3**(n-1),count(n,S),count(n,S)-2**(n-1)+1,sum(S[n]))
        print(n,*[(c-1).bit_length() for c in row],sep=' | ')
