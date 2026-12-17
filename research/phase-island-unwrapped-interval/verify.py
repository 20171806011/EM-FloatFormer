from itertools import combinations
from math import inf

pairs=list(combinations(range(4),2))

def dist(edges, skip):
    d=[[inf]*4 for _ in range(4)]
    for i in range(4): d[i][i]=0
    for k,(u,v,w) in enumerate(edges):
        if k not in skip: d[u][v]=d[v][u]=min(d[v][u],w)
    for k in range(4):
        for i in range(4):
            for j in range(4): d[i][j]=min(d[i][j],d[i][k]+d[k][j])
    return d[0]

def witness(edges,t,s):
    deletions=[set(d) for n in range(min(len(edges),2*t+s)+1)
               for d in combinations(range(len(edges)),n)]
    D=max(deletions,key=lambda d:dist(edges,d)[3])
    ds=dist(edges,D)
    r=ds[3] if ds[3]!=inf else 123
    h=[min(x,r) for x in ds]
    removed=sorted(D)
    erase=set(removed[:s])
    plus_bad=set(removed[s:s+t])
    minus_bad=set(removed[s+t:])
    assert h[3]-h[0]==r
    for k,(u,v,w) in enumerate(edges):
        if k in erase: continue
        z=h[v]-h[u]
        y=-z if k in plus_bad else z if k in minus_bad else 0
        if k not in plus_bad: assert abs(y-z)<=w
        if k not in minus_bad: assert abs(y+z)<=w
    return ds[3]

count=0
for mask in range(64):
    for wt in (lambda i:1, lambda i:(0,1,3)[i%3]):
        g=[(u,v,wt(i)) for i,(u,v) in enumerate(pairs) if mask>>i&1]
        for t in (0,1):
            for s in (0,1,2):
                witness(g,t,s)
                count+=1
for w in (1,100):
    assert witness([(0,3,1),(0,3,1),(0,3,w)],1,0)==w
print(f"{count} exact integer common-transcript witnesses; 2 parallel-link examples")
