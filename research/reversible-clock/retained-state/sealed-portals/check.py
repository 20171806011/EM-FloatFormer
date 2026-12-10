from collections import namedtuple
from fractions import Fraction as Q
from math import sqrt
from random import Random

Edge=namedtuple("Edge","u v w b p z f")
EPS=Q(1,2);Z=4
def setup(B,E,L):
    wmin=min(e.w for e in E); wmax=max(e.w for e in E)
    q=1+EPS/(4*L); r=1+EPS
    assert q**(2*L)<=1+EPS
    pos=[e.b for e in E if e.b]
    br=[Q(0)]
    if pos:
        br.append(Q(min(pos)))
        while br[-1]<max(pos):br.append(br[-1]*r)
    wr=[Q(0),Q(wmin)]
    while wr[-1]<q**L*L*wmax:wr.append(wr[-1]*q)
    return br,wr
def step(k,e,br,wr):
    u,p,z,m=k
    v=next(i for i,b in enumerate(br) if b>=e.b)
    x=list(m);x[v]=next(i for i,w in enumerate(wr) if w>=wr[m[v]]+e.w)
    return e.v,max(p,e.p),z+e.z,tuple(x)
def dp(B,E,L,s,br,wr):
    init=(s,B[s],0,(0,)*len(br))
    cur={init:(0,())};out={}
    for _ in range(L):
        new={}
        for k,(fee,seq) in cur.items():
            for idx,e in enumerate(E):
                if e.u!=k[0] or k[2]+e.z>Z:continue
                k2=step(k,e,br,wr);w=fee+e.f
                if e.v==s:continue
                dest=out if e.v<len(B) else new
                if k2 not in dest or w<dest[k2][0]:dest[k2]=(w,seq+(idx,))
        cur=new
    return out
def enumerate_walks(B,E,L,s):
    def rec(u,z,seq):
        if len(seq)>=L:return
        for idx,e in enumerate(E):
            if e.u!=u or z+e.z>Z or e.v==s:continue
            tail=seq+(idx,)
            if e.v<len(B):yield tail
            else:yield from rec(e.v,z+e.z,tail)
    return list(rec(s,0,()))
def sig(B,E,s,seq,br,wr):
    k=(s,B[s],0,(0,)*len(br))
    for i in seq:k=step(k,E[i],br,wr)
    return k
def path_cost(E,seq,t,c):
    return sum(Q(E[i].w**2)/x+(E[i].b+c)*x+E[i].f for i,x in zip(seq,t))
def certified_clock_case(B,E,s,seq,key,tab,br,wr,R):
    hold=Q(R.randrange(19),3)
    ts=[Q(R.randrange(1,40),R.randrange(1,12)) for i in seq]
    w=[Q(0)]*len(br); t=[Q(0)]*len(br)
    for i,z in zip(seq,ts):
        e=E[i]; j=next(j for j,b in enumerate(br) if b>=e.b);t[j]+=z;w[j]+=e.w
    for j,total in enumerate(w):assert total<=wr[key[3][j]]
    fee,rep=tab[key]
    assert fee<=sum(E[i].f for i in seq) and sig(B,E,s,rep,br,wr)==key
    ehat=fee+sum(wr[key[3][i]]**2/t[i]+(b+hold)*t[i] for i,b in enumerate(br) if t[i])
    assert ehat<=(1+EPS)*path_cost(E,seq,ts,hold)
    wa=[Q(0)]*len(br)
    for i in rep:
        e=E[i];j=next(j for j,b in enumerate(br) if b>=e.b);wa[j]+=e.w
    tu=[]
    for i in rep:
        e=E[i];j=next(j for j,b in enumerate(br) if b>=e.b);tu.append(t[j]*e.w/wa[j])
    assert sum(tu)==sum(ts)
    assert path_cost(E,rep,tu,hold)<=ehat
def optimum_mass(E,B,walks):
    opt={}
    for seq in walks:
        u=E[seq[-1]].v
        p=max(E[i].p for i in seq); z=sum(E[i].z for i in seq); w=sum(E[i].w for i in seq)
        for P in range(p,7):
            for Z0 in range(z,Z+1):
                k=(u,P,Z0)
                opt[k]=min(opt.get(k,w),w)
    return opt
def short_mass(E,B,s):
    from heapq import heappop,heappush
    out={}
    for P in range(B[s],7):
        d={(s,0):0}; h=[(0,s,0)]
        while h:
            D,u,z=heappop(h)
            if D!=d[u,z]:continue
            if u!=s and u<len(B):
                for Z0 in range(z,Z+1):
                    key=(u,P,Z0);out[key]=min(out.get(key,D),D)
                continue
            for e in E:
                if e.u!=u or e.v==s or e.p>P or z+e.z>Z:continue
                new=(e.v,z+e.z); D2=D+e.w
                if D2<d.get(new,float("inf")):d[new]=D2;heappush(h,(D2,*new))
    return out
if __name__=="__main__":
    r=Random(20261210)
    nwalk=ncases=nexact=0
    for run in range(120):
        k=2+run%2;n=1+run%4;L=n+1
        live=[r.randrange(1,5) for _ in range(k+n)];B=live[:k]
        E=[]
        for i in range(k+n-1):
            for j in range(i+1,k+n):
                if r.random()>.53 and j!=i+1:continue
                p=max(live[i],live[j],r.randrange(1,7));w=r.randrange(1,31);b=r.choice([0,1,2,3,7,15]);z=r.randrange(3)
                E.append(Edge(i,j,w,b,p,z,r.randrange(14) if z else 0))
                if not z or r.random()<.24:E.append(Edge(j,i,w,b,p,0,0))
        br,wr=setup(B,E,L)
        for s in range(k):
            ws=enumerate_walks(B,E,L,s); table=dp(B,E,L,s,br,wr);ref={}
            for seq in ws:
                key=sig(B,E,s,seq,br,wr);fee=sum(E[i].f for i in seq)
                ref[key]=min(ref.get(key,fee),fee)
                nwalk+=1
                certified_clock_case(B,E,s,seq,key,table,br,wr,r)
            assert {k:a for k,(a,_) in table.items()}==ref
            assert optimum_mass(E,B,ws)==short_mass(E,B,s)
            ncases+=1; nexact+=len(short_mass(E,B,s))
    print("rounded-kernel versus exhaustive sealed walk tables",ncases)
    print("exact rational clock transfer and (1+epsilon) conservative bounds",nwalk)
    print("same-rate exact shortest-mass kernel versus bounded walks budget cells",nexact)
