#!/usr/bin/env python3
from itertools import product,combinations
from random import Random
from json import dumps
Q=257

def scan(g,r):
    z=[];u=0
    for a,b in zip(g,r):
        c=max(u,b);w=min(a,c);z.append(w);u=c-w
    return z

def dp(g,r):
    d=[0]
    for h in range(len(g)):
        d.append(max([d[h]]+[d[j]+min(r[j],sum(g[j:h+1])) for j in range(h+1)]))
    return [b-a for a,b in zip(d,d[1:])]

def solve(H,b,k):
    R=[list(row)+[v] for row,v in zip(H,b)]
    pc=0
    for j in range(k):
        i=next((i for i in range(pc,len(R)) if R[i][j]%Q),None)
        if i is None:return None
        R[pc],R[i]=R[i],R[pc]
        a=pow(R[pc][j],-1,Q); R[pc]=[x*a%Q for x in R[pc]]
        for i in range(len(R)):
            if i!=pc:
                a=R[i][j]; R[i]=[(x-a*y)%Q for x,y in zip(R[i],R[pc])]
        pc+=1
    if any(row[-1]%Q for row in R[k:]):return None
    return [R[i][-1] for i in range(k)]

def halfspaces(L,C,r):
    T=C[-1]
    deadline={i:max((a for a in C if i<=a<i+L),default=0) for i in range(1,T+1)}
    before={};after={}
    def req(t,last):
        A=[i for i,a in enumerate(C) if a>=t]
        g=[sum(deadline[j]==C[i] for j in range(1,last+1)) for i in A]
        a=[r[i] for i in A]
        v=scan(g,a)
        assert v==dp(g,a)
        return {C[i]:k for i,k in zip(A,v)}
    for t in range(1,T+1):
        before[t]=req(t,t-1);after[t]=req(t,t)
    return deadline,before,after

def fixture(L,C,r):
    T=C[-1]
    deadline,bef,aft=halfspaces(L,C,r)
    def rows(v):return [(a,k) for a,w in v.items() for k in range(w)]
    reqs=[]
    for t in range(1,T+1):
        i=deadline[t]
        if i and aft[t][i]>bef[t][i]:
            J=[j for j in range(1,t) if deadline[j]==i]
            R=[(i,k) for k in range(bef[t][i])]
            assert len(R)==len(J)
            reqs.append((R,J))
        if t in C:
            J=list(range(max(1,t-L+1),t+1))
            for b in range(min(r[C.index(t)],len(J))+1):
                reqs.extend((rows(aft[t]),list(U)) for U in combinations(J,b))
    rnd=Random(L+sum(C)+sum(r))
    for tries in range(1,200):
        tab={(a,k,i):rnd.randrange(Q) for a in C for k in range(L) for i in range(1,T+1) if deadline[i]>=a}
        def H(R,J):return [[tab.get((a,k,i),0) for i in J] for a,k in R]
        if all(solve(H(R,J),[0]*len(R),len(J)) is not None for R,J in reqs):break
    else:raise AssertionError("failed small generic fixture search")
    shrink=sum(1 for t in range(2,T+1) for a,w in bef[t].items() if 0<w<aft[t-1].get(a,0))
    grow=checks=discard=0
    for phase in range(3):
        data={t:(t+5*phase)**3%Q for t in range(1,T+1)}
        state={}
        for t in range(1,T+1):
            oldrows=set(rows(bef[t]))
            assert oldrows<=set(state)
            state={k:v for k,v in state.items() if k in oldrows}
            newrows=set(rows(aft[t]))-oldrows
            assert len(newrows)<=1
            if not deadline[t]:discard+=1
            for a,k in newrows:
                J=[i for i in range(1,t) if deadline[i]==a]
                R=[(a,h) for h in range(bef[t][a])]
                # Solve for the linear combination of prior row values, no raw history read.
                expected=H([(a,k)],J)[0]
                matrix=H(R,J)
                coefs=solve(list(map(list,zip(*matrix))),expected,len(R))
                assert coefs is not None
                state[a,k]=sum(v*state[key] for v,key in zip(coefs,R))%Q
                if R:grow+=1
            for a,k in state:state[a,k]=(state[a,k]+tab.get((a,k,t),0)*data[t])%Q
            assert len(state)==sum(aft[t].values())
            # Independent assertion, not used to update state.
            past=range(1,t+1)
            assert all(v==sum(x*data[i] for i,x in zip(past,H([row],past)[0]))%Q for row,v in state.items())
            if t in C:
                R=rows(aft[t]); J=list(range(max(1,t-L+1),t+1))
                for n in range(min(r[C.index(t)],len(J))+1):
                    for U in combinations(J,n):
                        visible=[i for i in J if i not in U]
                        z=[(state[row]-sum(a*data[i] for i,a in zip(visible,H([row],visible)[0])))%Q for row in R]
                        assert solve(H(R,U),z,len(U))==[data[i] for i in U]
                        checks+=1
    return {"widths":[sum(v.values()) for _,v in sorted(aft.items())],
       "full_recoveries":checks,"live_nonzero_shrink_events":shrink,
       "new_row_initialized_from_previous_nonempty_state":grow,"irrelevant_arrivals":discard,"matrix_tries":tries}

if __name__=="__main__":
    cases=shr=0
    for n in range(1,5):
        for g in product(range(3),repeat=n):
            for r in product(range(4),repeat=n):
                w=scan(g,r)
                assert w==dp(g,r);cases+=1
                for cut in range(1,n):
                    assert all(x<=y for x,y in zip(scan(g[cut:],r[cut:]),w[cut:]))
                    shr+=1
    examples=[(3,(1,2,3),(0,2,1)),(7,(7,8,11),(3,1,2)),
        (2,(3,7),(2,1)),(6,(3,4,6,8,10),(3,3,3,4,1))]
    t=[fixture(*f) for f in examples]
    assert t[0]["widths"]==[1,2,1] and t[0]["live_nonzero_shrink_events"]>0
    assert t[0]["new_row_initialized_from_previous_nonempty_state"]>0
    assert t[2]["irrelevant_arrivals"]>0
    print(dumps({"scan_matches_interval_DP":cases,"expiration_monotonicity_checks":shr,
         "causal_trajectory_fixtures":t},indent=2))
