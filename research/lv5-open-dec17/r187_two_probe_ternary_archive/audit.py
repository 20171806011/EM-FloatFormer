from itertools import product
import json
def columns(B):
    W=1<<B
    leaves={tuple([a]*W) for a in range(3)}
    for i,a,b in product(range(B),range(3),range(3)):
        leaves.add(tuple(b if s>>i&1 else a for s in range(W)))
    covers=set()
    for root,lo,hi in product(range(B),leaves,leaves):
        L=tuple(hi[s] if s>>root&1 else lo[s] for s in range(W))
        bad=tuple(sorted(sum(1<<s for s in range(W) if L[s]==j) for j in range(3)))
        if len(set(L))>=2:covers.add(bad)
    return sorted(covers)
def find(B,n):
    cols=columns(B);full=(1<<(1<<B))-1
    surv=[0]*(n+1);vis=[0]*(n+1)
    def visit(i,last,F,ls):
        surv[i]+=1
        if i==n:return ls
        for j in range(last,len(cols)):
            vis[i+1]+=1
            nxt={f&~b for f in F for b in cols[j]}
            if 0 in nxt:continue
            result=visit(i+1,j,nxt,ls+[j])
            if result is not None:return result
        return None
    solution=visit(0,0,{full},[])
    return dict(bits=B,lanes=n,partitions=len(cols),visits=vis,prefix_survivors=surv,solution=solution)
def action(s):
    return 2*(s>>2&1) if s&1 else s>>1&1
A={x for x in range(8) if action(x)!=0}
assert {2,6,5}<=A and 2^6^5 not in A
assert all(any(action(x)!=action(x^(1<<i)) for x in range(8)) for i in range(3))
result=find(3,4)
assert result['partitions']==72 and result['prefix_survivors']==[1,72,2163,5816,0]
tw=[(a,a) for a in range(3)]
th=[(0,0,0),(1,1,0),(1,0,1),(0,1,1),(2,2,2)]
C=[a+b for a,b in product(tw,th)]
checks=0
for h in product(range(3),repeat=5):
    label=next(i for i,a in enumerate(C) if all(x!=y for x,y in zip(a,h)))
    sealed=[label>>p&1 for p in range(4)]
    for i in range(5):
        u=sum(v<<j for j,v in enumerate(sealed))
        assert C[u][i]!=h[i]
        checks+=1
print(json.dumps(dict(adaptive_two=result,non_affine_filter=sorted(A),
        four_read_construct_labels=len(C),four_read_construct_queries=checks),indent=2))
