#!/usr/bin/env python3
from itertools import combinations,product
from random import Random
from json import dumps

def solve(H,b,k,Q):
    z=[list(row)+[v] for row,v in zip(H,b)]
    for j in range(k):
        i=next((i for i in range(j,len(z)) if z[i][j]%Q),None)
        if i is None:return None
        z[j],z[i]=z[i],z[j]
        a=pow(z[j][j],-1,Q);z[j]=[v*a%Q for v in z[j]]
        for i in range(len(z)):
            if i!=j:
                a=z[i][j];z[i]=[(v-a*w)%Q for v,w in zip(z[i],z[j])]
    if any(row[-1]%Q for row in z[k:]):return None
    return [z[i][-1] for i in range(k)]

def scan(g,r):
    z=[];u=0
    for a,b in zip(g,r):
        c=max(u,b);w=min(a,c);z.append(w);u=c-w
    return z
def dp(g,r):
    d=[0]
    for h in range(len(g)):
        d.append(max([d[h]]+[d[j]+min(r[j],sum(g[j:h+1])) for j in range(h+1)]))
    return d[-1]

def alpha(i,L,cal):
    return max((a for a in range(i,i+L) if cal(a) is not None),default=0)

def plan(t,L,cal):
    window=range(max(1,t-L+1),t+1)
    calendar=[a for a in range(t,t+L) if cal(a) is not None]
    P={b:[i for i in window if alpha(i,L,cal)==b] for b in calendar}
    G=[len(P[b]) for b in calendar]
    G0=[sum(i<t for i in P[b]) for b in calendar]
    r=[cal(b) for b in calendar]
    now=scan(G,r);old=scan(G0,r)
    assert sum(now)==dp(G,r)
    rows=[(b,h) for b,w in zip(calendar,now) for h in range(w)]
    before=[(b,h) for b,w in zip(calendar,old) for h in range(w)]
    extra=sorted(set(rows)-set(before))
    assert len(extra)<=1
    prefix=None
    if extra:
        b,k=extra[0]
        R=[u for u in before if u[0]==b]
        J=[i for i in P[b] if i<t]
        assert len(R)==len(J)
        prefix=(R,J)
    req=[]
    if cal(t) is not None:
        for k in range(1,min(len(window),cal(t))+1):
            for U in combinations(window,k):
                A=[]
                for i in U:
                    A.append(next(z for z in rows if z not in A and z[0]<=alpha(i,L,cal)))
                req.append((A,list(U)))
    return rows,before,extra,prefix,req

def sig(R,J,L,M,cal):
    assert len({(a%M,j) for a,j in R})==len(R)
    assert len({i%M for i in J})==len(J)
    return tuple(tuple((a%M,k,i%M) if a<=alpha(i,L,cal) else None for i in J) for a,k in R)
def H(table,R,J,L,M,cal):
    return [[table.get(v,0) for v in row] for row in sig(R,J,L,M,cal)]
def dot(a,b,Q):return sum(x*y for x,y in zip(a,b))%Q

def replay(T,L,M,Q,cal,table,reps=None):
    state={};cases=0;widths=[];wr=0;gaps=0
    wave=lambda i:((i+43)**3+11*i)%Q
    for t in range(1,T+1):
        rows,before,extra,prefix,req=plan(t,L,cal)
        if reps is not None:
            local=set(sig(A,J,L,M,cal) for A,J in req)
            if prefix is not None and prefix[0]:local.add(sig(*prefix,L,M,cal))
            assert local<=reps
        assert set(before)<=set(state)
        state={r:state[r] for r in before}
        if extra:
            row=extra[0];R,J=prefix
            A=H(table,R,J,L,M,cal)
            b=H(table,[row],J,L,M,cal)[0]
            v=solve(list(map(list,zip(*A))),b,len(R),Q)
            assert v is not None
            state[row]=dot(v,[state[r] for r in R],Q)
        for a,k in state:
            state[a,k]=(state[a,k]+H(table,[(a,k)],[t],L,M,cal)[0][0]*wave(t))%Q
        assert len(state)==len(rows)
        widths.append(len(rows))
        # Independent assertion; raw test payload values are not used to update the recorder.
        past=list(range(max(1,t-L+1),t+1))
        assert all(alpha(i,L,cal)<row[0] for i in range(1,max(1,t-L+1)) for row in state)
        for row,v in state.items():
            assert v==dot(H(table,[row],past,L,M,cal)[0],[wave(i) for i in past],Q)
        for A,U in req:
            V=[i for i in range(max(1,t-L+1),t+1) if i not in U]
            rhs=[(state[r]-dot(row,[wave(i) for i in V],Q))%Q
                 for r,row in zip(A,H(table,A,V,L,M,cal))]
            assert solve(H(table,A,U,L,M,cal),rhs,len(U),Q)==[wave(i) for i in U]
            cases+=1
        wr+=int(t%M==0)
        gaps+=int(not alpha(t,L,cal))
    return {"recoveries_nonempty_masks":cases,"wraps":wr,"irrelevant_arrivals":gaps,"widths":widths}

def prime_after(x):
    q=x+1
    while any(q%i==0 for i in range(2,int(q**.5)+1)):q+=1
    return q

def periodic():
    L=4;M=P=10
    cal=lambda t:{1:1,2:3,7:2}.get(t%P)
    base=set()
    for t in range(1,L+M+1):
        rows,before,extra,growth,req=plan(t,L,cal)
        if growth and growth[0]:base.add(sig(*growth,L,M,cal))
        base.update(sig(R,U,L,M,cal) for R,U in req)
    degree=sum(map(len,base));q=prime_after(max(2,2*degree))
    rng=Random(32)
    V=sorted({v for m in base for row in m for v in row if v is not None})
    a=0
    while True:
        T={v:rng.randrange(q) for v in V};a+=1
        if all(solve([[T.get(v,0) for v in row] for row in m],[0]*len(m),len(m),q) is not None for m in base):break
    z=replay(81,L,M,q,cal,T,base)
    W=z.pop("widths")
    assert W[L:]==[W[L+i%P] for i in range(len(W)-L)]
    return {"distinct_modular_minors":len(base),"degree":degree,"field":q,"draws":a,
      "steady_width_period":W[L:L+P],**z}

def universal_two():
    L=M=3;R=2;Q=11
    rows=list(product(range(M),range(R)))
    ar={r:i for i,r in enumerate(rows)}
    T={(a,k,c):pow((ar[a,k]-(M*R+c))%Q,-1,Q) for a,k in rows for c in range(M)}
    checked=0
    for m in range(1,R+1):
        for rs in combinations(rows,m):
            for cs in combinations(range(M),m):
                for z in product((0,1),repeat=m*m):
                    if not ((m==1 and z[0]) or (m==2 and ((z[0] and z[3]) or (z[1] and z[2])))):
                        continue
                    A=[[T[(*r,c)]*z[i*m+j] for j,c in enumerate(cs)] for i,r in enumerate(rs)]
                    assert solve(A,[0]*m,m,Q) is not None
                    checked+=1
    C={2:1,5:2,6:0,12:1,15:2,19:1,20:2,23:0,29:1,31:2,35:0,37:2}
    re=replay(37,L,M,Q,C.get,T)
    return {"all_matching_masks_checked":checked,"field":Q,**re}
if __name__=="__main__":print(dumps({"periodic":periodic(),"universal_R2":universal_two()},indent=2))
