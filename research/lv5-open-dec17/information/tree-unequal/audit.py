#!/usr/bin/env python3
from itertools import product,combinations
from random import Random
from json import dumps
Q=257
def solve(A,b,n):
    Z=[list(r)+[v] for r,v in zip(A,b)]
    for j in range(n):
        i=next((i for i in range(j,len(Z)) if Z[i][j]%Q),None)
        if i is None:return None
        Z[j],Z[i]=Z[i],Z[j]
        k=pow(Z[j][j],-1,Q);Z[j]=[k*x%Q for x in Z[j]]
        for i in range(len(Z)):
            if i!=j:
                k=Z[i][j];Z[i]=[(x-k*y)%Q for x,y in zip(Z[i],Z[j])]
    if any(z[-1]%Q for z in Z[n:]):return None
    return [Z[i][-1] for i in range(n)]
def scan(g,r):
    u=0;ans=[]
    for a,b in zip(g,r):
        c=max(u,b);w=min(a,c);ans.append((c,w));u=c-w
    return ans
def dp(g,r):
    d=[0]
    for h in range(len(g)):
        d.append(max([d[h]]+[d[j]+min(r[j],sum(g[j:h+1])) for j in range(h+1)]))
    return d[-1]
def prev(C,a):return max((v for v in C if v<=a),default=0)
class Rec:
    def __init__(self,L,C,r,T,table):
        self.L=L;self.C=tuple(C);self.r=dict(zip(C,r));self.t=0;self.tab=table
        self.state={};self.req=[];self.stats={"merge_retains_later_start":0,"clipped_later_start":0,"birth_from_nonempty_merged_rows":0,"recoveries":0}
        self.root={i:max((a for a in C if i<=a<i+L),default=0) for i in range(1,T+1)}
    def g(self):
        return {b:[i for i in range(1,self.t+1) if prev(self.C,self.root[i])==b] for b in self.C}
    def slots(self):
        return dict(zip(self.C,scan([len(x) for x in self.g().values()], [self.r[b] for b in self.C])))
    def H(self,R,J):
        if self.tab is None:return [[int(q[0]<=self.root[i]) for i in J] for q in R]
        return [[self.tab.get((q,i),0) for i in J] for q in R]
    def keys(self,b):
        return sorted(q for q in self.state if prev(self.C,q[0])==b)
    def inspect(self):
        P=self.g();want=self.slots()
        assert len(self.state)==dp([len(P[b]) for b in self.C],[self.r[b] for b in self.C])
        for b,I in P.items():
            c,w=want[b];R=self.keys(b)
            assert len(R)==w
            for z in sorted(set(self.root[i] for i in I)):
                assert sum(q[0]<=z for q in R)>=min(c,sum(self.root[i]<=z for i in I))
    def refine(self,C,r,manual):
        assert set(C)<=set(self.C) and all(a>=self.t for a in C)
        assert all(r[a]<=self.r[a] for a in C)
        prior=dict(self.state)
        self.C=tuple(C);self.r=dict(r)
        kept={}
        for b,(c,w) in self.slots().items():
            R=self.keys(b);assert len(R)>=w
            for q in R[:w]:kept[q]=prior[q]
            if manual:
                self.stats["merge_retains_later_start"]+=sum(q[0]>b for q in R[:w])
                self.stats["clipped_later_start"]+=sum(q[0]>b for q in R[w:])
        self.state=kept;self.inspect()
    def append(self,ident,value):
        t=self.t+1
        C=tuple(a for a in self.C if a>=t)
        self.refine(C,{a:self.r[a] for a in C},False)
        available=self.g();prior=self.slots()
        self.t=t
        b=prev(self.C,self.root[t])
        if b and self.slots()[b][1]>prior[b][1]:
            R=self.keys(b);J=available[b]
            assert len(R)==len(J)
            q=(b,ident,t)
            assert q not in self.state
            self.req.append((R,J))
            if R and any(a[0]>b for a in R):self.stats["birth_from_nonempty_merged_rows"]+=1
            old=0
            if self.tab is not None:
                A=self.H(R,J);rhs=self.H([q],J)[0]
                w=solve(list(map(list,zip(*A))),rhs,len(R))
                assert w is not None
                old=sum(a*self.state[u] for a,u in zip(w,R))%Q
            self.state[q]=old
        if self.tab is not None:
            for q in self.state:self.state[q]=(self.state[q]+value*self.tab.get((q,t),0))%Q
        self.inspect()
    def recover(self,data):
        if self.t not in self.C:return
        assert self.C[0]==self.t
        J=list(range(max(1,self.t-self.L+1),self.t+1));R=sorted(self.state)
        for k in range(min(len(J),self.r[self.t])+1):
            for U in combinations(J,k):
                U=list(U);self.req.append((R,U))
                if self.tab is None:continue
                V=[i for i in J if i not in U]
                rhs=[(self.state[q]-sum(x*data[i] for x,i in zip(A,V)))%Q for q,A in zip(R,self.H(R,V))]
                assert solve(self.H(R,U),rhs,len(U))==[data[i] for i in U]
                self.stats["recoveries"]+=1
def quest(L,C,r,when,branches):
    T=C[-1]
    def run(branch,data,table):
        newC,newR=branches[branch]
        rec=Rec(L,C,r,T,table)
        widths=[]
        for t in range(1,max(newC)+1):
            rec.append("pre" if t<=when else branch,data[t])
            if t==when:
                widths.append((t,"pre",len(rec.state)))
                if branch=="clip" and table is not None:
                    bad=[q for q in rec.state if prev(newC,q[0])==4 and q[0]>4] + [q for q in rec.state if prev(newC,q[0])==6]
                    assert len(bad)==2 and all(v==[0] for v in rec.H(bad,[1]))
                rec.refine(newC,dict(zip(newC,newR)),True)
            rec.recover(data)
            widths.append((t,"post",len(rec.state)))
        return rec, widths
    zero={i:0 for i in range(1,T+1)}
    plans=[run(b,zero,None)[0] for b in branches]
    req=[case for p in plans for case in p.req]
    rows={q for R,J in req for q in R}
    # Every actually retained row that matters is either in a recovery or an initialization
    # requirement. A row unused by any one case can harmlessly have zero coefficients.
    rnd=Random(T+L+when)
    for attempt in range(1,100):
        tab={(q,i):rnd.randrange(Q) for q in rows for i in range(1,T+1) if plans[0].root[i]>=q[0]}
        if all(solve([[tab.get((q,i),0) for i in J] for q in R],[0]*len(R),len(J)) is not None for R,J in req):break
    else:raise AssertionError("synthetic search exhausted")
    result={}
    for b in branches:
        totals={}
        for phase in range(3):
            X={i:(i+phase+3)**3%Q for i in range(1,T+1)}
            rec,w=run(b,X,tab)
            for s,v in rec.stats.items():totals[s]=totals.get(s,0)+v
        result[b]={"widths":w,**totals}
    return result
if __name__=="__main__":
    A=quest(4,(4,5,6),(3,2,1),4,{"merge":((4,6),(2,1)),"clip":((4,6),(1,1)),"drop":((6,),(1,))})
    B=quest(5,(4,5,6,9),(4,2,1,2),3,{"grow_merged":((4,9),(4,2)),"budget":((4,5,6,9),(2,0,1,1))})
    assert A["merge"]["merge_retains_later_start"] and A["clip"]["clipped_later_start"]
    assert B["grow_merged"]["birth_from_nonempty_merged_rows"]
    print(dumps({"clip_merge_and_drop":A,"growth_and_budget_only":B},indent=2))
