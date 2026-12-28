"""Exact archive for delayed abstract cycle queries, with future absolute references.
Vertices labelled 0,...,n-1; H and F disjoint static undirected edges, q>=2.
No physical signals. All absent slots / magnitudes / flags must be supplied separately.
"""
from b_math import edges,canonical,circulation
from collections import deque,Counter
import itertools as it, json
def layout(n,H,F):
    """Choose gauge-fixing forest T on H after contracting F, retaining H edge labels."""
    if set(H)&set(F):raise ValueError("H and F must be disjoint")
    par=list(range(n))
    def find(i):
        while i!=par[i]:i=par[i]
        return i
    def join(i,j):
        x,y=find(i),find(j)
        if x==y:return False
        par[x]=y;return True
    for i,j in F:join(i,j)
    blocks=tuple(find(i) for i in range(n))
    T=[];R=[]
    for e in sorted(H):(T if join(*e) else R).append(e)
    return blocks,T,R

def raw_archive(n,x,F,q):
    H=tuple(sorted(x));blocks,T,R=layout(n,H,F)
    adj={i:[] for i in blocks};h={}
    for i,j in T:
        a,b=blocks[i],blocks[j];adj[a].append((b,x[i,j]));adj[b].append((a,-x[i,j]))
    for root in adj:
        if root in h:continue
        h[root]=0;queue=deque([root])
        while queue:
            a=queue.popleft()
            for b,add in adj[a]:
                if b not in h:h[b]=(h[a]+add)%q;queue.append(b)
    v=0
    for i,j in R:v=v*q+(x[i,j]+h[blocks[i]]-h[blocks[j]])%q
    return v,len(R)

def encode(n,x,F,q):
    if q<2 or any(type(s)!=int or not 0<=s<q for s in x.values()):raise ValueError("phase alphabet")
    v,d=raw_archive(n,x,F,q);nbyte=((q**d-1).bit_length()+7)//8
    return v.to_bytes(nbyte,"big")

def decode(n,H,F,q,payload):
    blocks,T,R=layout(n,H,F)
    nbyte=((q**len(R)-1).bit_length()+7)//8
    if len(payload)!=nbyte:raise ValueError("length does not match known mask/reference model")
    v=int.from_bytes(payload,"big");d={e:0 for e in T}
    if v>=q**len(R):raise ValueError("unused code")
    for e in reversed(R):v,s=divmod(v,q);d[e]=s
    return d

def all_cycles(n,ed):
    for k in range(3,n+1):
        for v in it.permutations(range(n),k):
            if v[0]!=min(v) or v[1]>v[-1]:continue
            if all(tuple(sorted((i,j))) in ed for i,j in zip(v,v[1:]+v[:1])):yield v
def ncomp(n,ed):
    cs=[{i} for i in range(n)]
    for i,j in ed:
        a=next(t for t in cs if i in t);b=next(t for t in cs if j in t)
        if a!=b:cs.remove(a);cs.remove(b);cs.append(a|b)
    return len(cs)

def mask_codec(q):
    n=4;es=edges(n);offset=0;lookup={}
    for mask in range(1<<len(es)):
        H=[e for k,e in enumerate(es) if mask>>k&1]
        d=len(H)-n+ncomp(n,H)
        lookup[mask]=(offset,d);offset+=q**d
    width=((offset-1).bit_length()+7)//8
    def enc(x):
        mask=sum(1<<i for i,e in enumerate(es) if e in x)
        raw,d=raw_archive(n,x,[],q);off,wd=lookup[mask];assert wd==d
        return (off+raw).to_bytes(width,"big")
    def dec(buf):
        if len(buf)!=width:raise ValueError("length")
        v=int.from_bytes(buf,"big")
        for mask,(off,d) in lookup.items():
            if off<=v<off+q**d:
                H=[e for k,e in enumerate(es) if mask>>k&1]
                size=((q**d-1).bit_length()+7)//8
                return decode(4,H,[],q,(v-off).to_bytes(size,"big"))
        raise ValueError("unused code")
    return enc,dec,width
def test():
    n=4;es=edges(n);q=4;cfg=0;total=0;query_checks=0;rho=Counter();codes_global=set()
    encU,decU,W=mask_codec(q)
    for colouring in it.product(range(3),repeat=len(es)):
        H=tuple(e for e,t in zip(es,colouring) if t==1);F=tuple(e for e,t in zip(es,colouring) if t==2)
        HF=set(H)|set(F);C=list(all_cycles(n,HF));d=len(H)-ncomp(n,F)+ncomp(n,HF)
        bins={};signatures=set();cfg+=1;rho[d]+=1
        for entries in it.product(range(q),repeat=len(H)):
            x=dict(zip(H,entries));b=encode(n,x,F,q);y=decode(n,H,F,q,b)
            arg=x|{e:0 for e in F};s=tuple(circulation(arg,c,q) for c in C)
            if b in bins:assert bins[b]==s
            else:bins[b]=s
            signatures.add(s)
            # Compare every cycle in full augmented graph also with nonconstant known offsets.
            z={e:(i+1)%q for i,e in enumerate(sorted(F))};l=x|z;r=y|z
            assert all(circulation(l,c,q)==circulation(r,c,q) for c in C)
            query_checks+=len(C);total+=1
            if not F:
                u=encU(x);v=decU(u);assert set(v)==set(x) and canonical(n,x,q)==canonical(n,v,q);codes_global.add(u)
        assert len(bins)==len(signatures)==q**d
    assert len(codes_global)==274 and W==2
    print(json.dumps(dict(vertices=n,alphabet=q,edge_configurations=cfg,assignments=total,
            checked_cycle_answers=query_checks,exponent_hist=dict(rho),mask_codec_distinct=len(codes_global),
            mask_codec_fixed_bytes=W,test="passed"),sort_keys=True,indent=2))
if __name__=="__main__":test()
