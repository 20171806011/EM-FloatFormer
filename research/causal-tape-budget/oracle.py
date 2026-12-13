"""Exact independent checks, standard library only. Regret units U=(1/4)^2."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from functools import lru_cache
import json

ZERO, ONE = F(0), F(1)

def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for i in range(n+1):
        for rest in compositions(n-i, k-1):
            yield (i,)+rest

def private_prices(s, z):
    d = z / (6*s)
    return tuple([ZERO,d]*(s//2) + ([d/2] if s%2 else []))

def solve_occupancy(d, q):
    """Fixed private-key occupancy. Entry free. Unused mass may stop.
    Return exact improvements 1-D, by matching a prior lower certificate
    and a direct table, not by searching a discretized forecast grid.
    """
    pos = sorted((x,y) for x,y in zip(d,q) if y)
    cap = min((x for x,y in zip(d,q) if not y),default=F(100))
    a, b = F(2), ZERO
    for x,y in pos:
        if a<=b*x:
            break
        a += x/y
        b += 1/y
    t = min(cap, a/b) if b else cap
    w = [max(ZERO,t-x)/(2*y) if y else ZERO for x,y in zip(d,q)]
    if sum(w) < 1:
        j = next(i for i,x in enumerate(d) if x==t and q[i]==0)
        w[j] += 1-sum(w)
    assert min(w)>=0 and sum(w)==1
    primal = min(x+2*y*v for x,y,v in zip(d,q,w))-sum(y*(x+v*v) for x,y,v in zip(d,q,w))
    dual = sum(x*v+y*(v*v-x) for x,y,v in zip(d,q,w))
    assert primal==dual
    return primal

def finite_test():
    rows=[]
    for N in (2,4,6,8):
        for s in range(2,min(N+1,6)+1):
            d = private_prices(s,F(1,N))
            best, at_free, groups = ZERO, ZERO, 0
            for n in compositions(N,s+1):
                q = tuple(F(i,N) for i in n[:-1])
                # Free private prices, including no-purchase cells.
                zero = 1/sum(1/x for x in q) if all(q) else ZERO
                at_free = max(at_free,zero)
                value = solve_occupancy(d,q)
                best = max(best,value)
                groups+=1
            a,r = divmod(N,s)
            balanced = 1/(N*(F(s-r,a)+F(r,a+1))) if a else ZERO
            assert at_free == balanced
            if s<=N:
                assert best <= F(1,s*s) - F(1,3600*N*N)
                assert best >= F(1,s*s) - F(4,N*N)
                assert (at_free == F(1,s*s)) == (r==0)
            else:
                assert at_free==0
            rows.append(dict(N=N,s=s,profiles=groups,free_D=str(1-at_free),
                             repriced_D=str(1-best)))
    return rows

def catalogs():
    # For each of three fixed source families exhaust all maps from
    # (source atom, receipt) to one of s keys or stop. Fractions only.
    out=[]
    for s,weights in ((2,((1,1),(2,3))), (3,((1,2,3),(1,1,1))),
                      (4,((1,2,4),(3,5,8)))):
        tables=set()
        for w in weights:
            v=[F(k,2*sum(w)) for k in w for _ in range(2)]
            for f in product(range(s+1),repeat=len(v)):
                q=[ZERO]*(s+1)
                for i,p in zip(f,v):
                    q[i]+=p
                tables.add(tuple(q[:-1]))
        mesh=min([F(1,s)]+[a-b for q in tables if sum(q)==1 for a,b in product(q,repeat=2) if a>b])
        d=private_prices(s,mesh)
        best=max(solve_occupancy(d,q) for q in tables)
        assert best<=F(1,s*s)-mesh**2/3600
        out.append(dict(s=s,mesh=str(mesh),occupancies=len(tables),
                        D_at_test=str(1-best)))
    return out

def partitions(n,k,m=None):
    if k==0:
        if not n:
            yield ()
        return
    if m is None:
        m=n
    for j in range(min(n,m),-1,-1):
        if j*k<n:
            break
        for y in partitions(n-j,k-1,j):
            yield (j,)+y

def alternating(seq,shift):
    t=list(seq)
    out=[]
    if shift and t:
        out.append([t.pop(0)])
    return out+[t[i:i+2] for i in range(0,len(t),2)]

def pairing(p):
    """Use precisely the constructive alternatives of the proof."""
    n=len(p)
    b=F(1,n)
    high=[i for i in range(n) if p[i]>=b]
    low=[i for i in range(n) if 0<p[i]<b]
    high.sort(key=lambda i:-p[i])
    low.sort(key=lambda i:p[i])
    options=[alternating(high,0)+alternating(low,1),
             alternating(high,1)+alternating(low,0)]
    if n%2 and all(p):
        if len(high)==1 or len(low)==1:
            options=[alternating(high,0)+alternating(low,0)]
        else:
            items=high+low[::-1]
            options=[alternating(items,r) for r in (0,1)]
    best=ZERO
    for groups in options:
        assert sorted(i for g in groups for i in g)==[i for i,x in enumerate(p) if x]
        q=[ZERO]*n
        for g in groups:
            m=sum(p[i] for i in g)/len(g)
            for i in g:q[i]=m
        gain=sum(y*(2*x**2-(x*x/y)**2) for x,y in zip(p,q) if y)
        if gain>best:
            best=gain
            win=groups,q
    assert best>=b*b
    groups,q=win
    assert len(groups)<=n//2+1
    return groups,q

def rounded(p,N):
    n=[int(a*N) for a in p]
    left=N-sum(n)
    lead=sorted((i for i,a in enumerate(p) if a),key=lambda i:-p[i])[:left]
    assert len(lead)==left
    for i in lead:n[i]+=1
    q=[F(a,N) for a in n]
    assert sum(q)==1
    assert max(abs(y-x) for x,y in zip(p,q))<=F(1,N)
    assert sum((y-x)*x*x for x,y in zip(p,q))>=0
    excess=max([ZERO]+[2*x*x for x,y in zip(p,q) if not y])
    value=sum(y*(2*x*x-(x*x/y)**2) for x,y in zip(p,q) if y)-excess
    assert value>=F(1,len(p)**2)-F(4,N*N)
    return [i for i,k in enumerate(n) for _ in range(k)],q

def profile_test():
    count=Counter()
    for n in range(2,12):
        for d in (12,17):
            for row in partitions(d,n):
                p=[F(x,d) for x in row]
                pairing(p)
                count["profiles"]+=1
                if n%2 and all(p):count["odd_full"]+=1
                for N in (2,6,16):
                    rounded(p,N)
                    count["roundings"]+=1
    return count
def hit(i,r,a):
    j,b=a
    return (i==j)==(r==b)

@lru_cache(None)
def gross(ok,x):
    # Rebuild the four truth/sign atoms and directly score the reported
    # probability using amplitude 1/4. Clipping may only improve the bound.
    u=F(1,4)
    x=min(x,ONE)
    loss=ZERO
    for y,z in product((0,1),(-1,1)):
        prob=(F(1,2)+z*(2*y-1)*u*ok)/2
        assert prob>0
        forecast=F(1,2)+z*u*x
        loss+=prob*(y-forecast)**2
    return (F(1,4)-loss)/(u*u)

class Posted:
    def __init__(self,n,c,fees):
        self.n=n
        self.c=c
        self.keys=list(product(range(n),range(2)))
        self.fees=fees
        # Optimize the informed branches from the physical joint score.
        self.action=[]
        self.W=[]
        for i in range(n):
            row=[]
            best=ZERO
            for r in range(2):
                val,a=max((gross(hit(i,r,a),ONE if hit(i,r,a) else ZERO)-fees[r,a],a) for a in self.keys)
                row.append(a if val>0 else None)
                best+=max(ZERO,val)/2
            self.action.append(row)
            self.W.append(max(ZERO,best-c))

    def play(self,groups,x):
        # One plan per group, one common private seed for the two branches.
        # The root always enters; zero-value members stop on their branch.
        total=[-self.c]*self.n
        assert sum(k for k,_,_ in groups)==1
        for weight,i,j in groups:
            def plan(l,r):
                acts=[]
                for z,k in enumerate((l,r)):
                    a=self.action[k][z] if self.W[k] else None
                    acts.append((z,k,a))
                return sum(self.fees[z,a] for z,k,a in acts if a is not None),acts
            _,chosen=min([plan(i,j),plan(j,i)],key=lambda pair:pair[0])
            for z,k,a in chosen:
                if a is None:
                    continue
                for h in range(self.n):
                    total[h]+=weight*(gross(hit(h,z,a),x[k])-self.fees[z,a])/2
        return max(w-v for w,v in zip(self.W,total))

def direct_profiles():
    count=Counter()
    for n in range(2,10):
        b=F(1,n)
        rows=[]
        for shape in partitions(12,n):
            p=[F(x,12) for x in shape]
            # Construct fees with a prescribed rational water-fill.
            c=b*b/3
            t=1-2*p[0]*p[0]-c
            if t+2*p[-1]*p[-1] >= 0:
                rows.append((p,c,t))
        if n>=3:
            p=[F(705,1000)]+[F(295,1000*(n-1))]*(n-1)
            t=-2*p[-1]**2
            c=(1-t-2*p[0]**2)/2
            assert 0<c<b*b
            rows.append((p,c,t))
        for p,c,t in rows:
            W=[t+2*x*x for x in p]
            prices={}
            for j in range(n):
                fee=1-W[j]-c if W[j] else ONE
                low=max(ZERO,2*fee-1)
                for r in (0,1):
                    prices[r,(j,r)]=low if (j+r)%2 else 2*fee-low
                    prices[r,(j,1-r)]=F(2)
            game=Posted(n,c,prices)
            assert game.W==W
            groups,q=pairing(p)
            x=[v*v/y if y else ZERO for v,y in zip(p,q)]
            atoms=[(sum(p[i] for i in g),g[0],g[-1]) for g in groups]
            assert game.play(atoms,x)<=1-b*b
            count["paired_policies"]+=1
            if min(W)==0:count["clipped_members_cases"]+=1
            for N in (6,8,16,32):
                bound=1-b*b+F(4,N*N)
                if max(W)<=bound:
                    count["root_stops"]+=1
                    continue
                slots,q=rounded(p,N)
                x=[v*v/y if y else ZERO for v,y in zip(p,q)]
                atoms=[(F(2,N),slots[i],slots[i+1]) for i in range(0,N,2)]
                assert game.play(atoms,x)<=bound
                count["uniform_policies"]+=1
    return count

def direct_threshold():
    count=Counter()
    for K in range(1,7):
        N=2*K
        z=F(1,N)
        for n in range(2,N+1):
            for k in range(13):
                keys=list(product(range(n),range(2)))
                fees={(r,a):F((5*r+3*a[0]+a[1]+k*k)%11,4) for r,a in product(range(2),keys)}
                c=z*z/8 if k<11 else ONE
                for i in range(n):
                    if i==0 or (k+i)%3:
                        for r in range(2):
                            fees[r,(i,r)]=z*z*((k+i+2*r)%5)/4 if i else z*z/8
                game=Posted(n,c,fees)
                W=game.W
                if max(W)<=1-z*z/2:
                    count["stop"]+=1
                    continue
                active=[i for i in range(n) if W[i]>1-z*z]
                full=active+[W.index(max(W))]*(N-len(active))
                x=[max(ZERO,w-1+z*z)/(2*z) for w in W]
                atoms=[(F(2,N),full[j],full[j+1]) for j in range(0,N,2)]
                assert game.play(atoms,x)<=1-z**3/4
                count["enter"]+=1
    return count

def reusable():
    count=0
    for L in range(2,7):
        for n in compositions(7,L):
            remaining=[F(x,7) for x in n]
            mass=ONE
            for _ in range(40):
                i=remaining.index(max(remaining))
                remaining[i]-=mass/L
                mass*=F(L-1,L)
                assert min(remaining)>=0 and sum(remaining)==mass
                count+=1
    return count

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(json.dumps(dict(uniform=finite_test(),catalog=catalogs(),
                          profiles=profile_test(),direct=direct_profiles(),
                          threshold=direct_threshold(),greedy_steps=reusable()),
                     sort_keys=True,indent=2))
