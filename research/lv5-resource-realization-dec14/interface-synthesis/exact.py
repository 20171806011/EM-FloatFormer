"""All equality and strict tests are integer or rational. No external dependencies."""
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, combinations_with_replacement
import json


def solve(arc):
    """Lower-bounded integer circulation. Return flow or violated Hoffman cut."""
    f = {}
    adj = defaultdict(list)
    gap = Counter()
    for e, (v,w,l,h) in arc.items():
        assert 0 <= l <= h
        f[e]=l
        gap[w]+=l
        gap[v]-=l
        adj[v].append((e,1,w))
        adj[w].append((e,-1,v))
    while any(z>0 for z in gap.values()):
        s=next(v for v in gap if gap[v]>0)
        prev={s:None}
        q=deque([s])
        while q:
            v=q.popleft()
            if gap[v]<0:
                break
            for e,d,w in adj[v]:
                amt=(arc[e][3]-f[e] if d>0 else f[e]-arc[e][2])
                if w not in prev and amt:
                    prev[w]=(v,e,d,amt)
                    q.append(w)
        else:
            incoming=sum(l for v,w,l,h in arc.values() if v not in prev and w in prev)
            outgoing=sum(h for v,w,l,h in arc.values() if v in prev and w not in prev)
            assert incoming>outgoing
            return None,dict(side=sorted(prev),low_in=incoming,high_out=outgoing)
        amt=min(gap[s],-gap[v])
        p=v
        while v!=s:
            v,_,_,a=prev[v]
            amt=min(amt,a)
        gap[p]+=amt
        gap[s]-=amt
        while p!=s:
            p,e,d,_=prev[p]
            f[e]+=amt*d
    check(arc,f)
    return f,None


def check(arc,f):
    gap=Counter()
    for e,(v,w,l,h) in arc.items():
        assert l<=f[e]<=h
        gap[v]-=f[e]
        gap[w]+=f[e]
    assert all(g==0 for g in gap.values())


def graph(n,access,meters,mem):
    """The start is a dummy seal; items use bitmasks in access."""
    assert len(access)==len(meters)==len(mem)>0
    arcs={}
    H=len(mem)+1
    for t,(a,r,k) in enumerate(zip([0]+access,[0]+meters,[0]+mem)):
        assert 0<=k<=n and 0<=a<1<<n and r>=0
        v=(t+1)%H
        arcs['idle',t]=(('P',t),('P',v),n-k,n)
        arcs['meter',t]=(('P',t),('G',t),0,r)
        for i in range(n):
            arcs['read',t,i]=(('G',t),('I',t,i),0,(a>>i)&1)
            arcs['hold',t,i]=(('I',t,i),('O',t,i),0,int(t!=0))
            arcs['keep',t,i]=(('O',t,i),('I',v,i),0,1)
            arcs['evict',t,i]=(('O',t,i),('P',v),0,1)
    return arcs


def calendar(n,access,meters,mem,u,d):
    """Integer gains u[t][i] in units of 1/d. Return d hard schedules or obstruction."""
    T=len(access)
    assert len(u)==T and d>0 and all(len(row)==n for row in u)
    arc=graph(n,access,meters,mem)
    req={('hold',t+1,i):u[t][i] for i in range(n) for t in range(T)}
    assert all(0<=r<=d for r in req.values())
    hard={e:(a,b,max(d*l,req.get(e,0)),d*h) for e,(a,b,l,h) in arc.items()}
    F,cut=solve(hard)
    if cut:
        return None,cut
    # Construct least bank using one common vector of acquisitions.
    z=[[F['read',t,i] for i in range(n)] for t in range(T+1)]
    bank=[[0]*n for _ in range(T+1)]
    for t in reversed(range(T+1)):
        for i in range(n):
            bank[t][i]=max(u[t-1][i] if t else 0,0 if t==T else bank[t+1][i]-z[t+1][i])
            enum=max([0]+[u[m-1][i]-sum(z[s][i] for s in range(t+1,m+1))
                          for m in range(max(t,1),T+1)])
            assert bank[t][i]==enum
            assert 0<=bank[t][i]<=F['hold',t,i]
        assert sum(bank[t])<=(mem[t-1] if t else 0)*d
    # Canonical lift, reducing unnecessary re-reads.
    lift={}
    for t,row in enumerate(bank):
        for i,b in enumerate(row):
            k=min(b,bank[(t+1)%(T+1)][i])
            lift['hold',t,i]=b
            lift['read',t,i]=max(0,b-bank[t-1][i])
            lift['keep',t,i]=k
            lift['evict',t,i]=b-k
            assert lift['read',t,i]<=z[t][i]
        lift['meter',t]=sum(lift['read',t,i] for i in range(n))
        lift['idle',t]=d*n-sum(row)
    check(hard,lift)
    planes=[]
    for m in reversed(range(d)):
        shell={e:(a,b,max(l,lift[e]-m*h),min(h,lift[e]-m*l)) for e,(a,b,l,h) in arc.items()}
        f,err=solve(shell)
        assert err is None
        check(arc,f)
        read=lambda t:[i for i in range(n) if f['read',t,i]]
        keep=lambda t:[i for i in range(n) if f['hold',t,i]]
        plane=[]
        for t in range(1,T+1):
            R,K=read(t),keep(t)
            assert len(R)<=meters[t-1] and all(access[t-1]>>i&1 for i in R)
            assert len(K)<=mem[t-1] and set(K)<=set(keep(t-1))|set(R)
            plane.append((R,K))
        planes.append(plane)
        for e in lift:
            lift[e]-=f[e]
    assert not any(lift.values())
    for t in range(1,T+1):
        for i in range(n):
            assert sum(i in p[t-1][1] for p in planes)==bank[t][i]
            assert sum(i in p[t-1][0] for p in planes)<=z[t][i]
    return planes,None


def brute(n,access,meters,mem,u,d):
    """Small independent finite oracle, only for checking the polynomial graph."""
    seen=[(0,())]
    for a,m,k in zip(access,meters,mem):
        seen=[(z,word+(z,)) for p,word in seen for z in range(1<<n)
              if z.bit_count()<=k and (z&~p).bit_count()<=m and not z&~(p|a)]
    req=[(t,i,v) for t,row in enumerate(u) for i,v in enumerate(row) if v]
    for seed in combinations_with_replacement((word for p,word in seen),d):
        if all(sum(p[t]>>i&1 for p in seed)>=v for t,i,v in req):
            return True
    return False


def network_tests():
    # Exhaust all 2-step 2-packet 1-read calendars on a denominator-two grid.
    n=2
    counts=Counter()
    for a in product(range(4),repeat=2):
        for k in product((1,2),repeat=2):
            for x in product(range(3),repeat=4):
                args=(n,list(a),[1,1],list(k),[x[:2],x[2:]],2)
                p,cut=calendar(*args)
                assert (p is not None)==brute(*args)
                counts['feasible' if p else 'violated']+=1
    # Every proper subset works, but all tests fail.
    n=7
    a=[(1<<n)-1]+[0]*(n-1)
    r=[n-1]+[0]*(n-1)
    k=[n-1]*n
    d=2*n
    u=[[int(i==j)*(d-1) for i in range(n)] for j in range(n)]
    for i in range(n):
        sub=[row[:] for row in u]
        sub[i][i]=0
        assert calendar(n,a,r,k,sub,d)[1] is None
    p,cut=calendar(n,a,r,k,u,d)
    assert p is None and cut['low_in']>cut['high_out']
    # Truly fractional schedule. All hard constraints are checked in each seed.
    opt=calendar(3,[7,4,3,4],[2,1,1,1],[2,2,2,1],
                 [[2,2,1],[1,2,3],[2,2,2],[0,0,3]],3)
    assert opt[1] is None
    return dict(grid=dict(counts),deleted_single_test=7,full_cut=(
                cut['low_in'],cut['high_out']),sample_seed_plans=opt[0])


def coded_tests():
    # Uniform triple; any first encoder (3->1), one adaptive second probe,
    # any second state transition (2->1). Test every vector of distinct deadlines.
    n=3
    worlds=tuple(product((0,1),repeat=n))
    def stat(labels):
        # product of true-coordinate probabilities at each seal (across worlds).
        sizes=Counter(labels)
        ans=[]
        for i in range(n):
            counts=Counter((l,x[i]) for l,x in zip(labels,worlds))
            P=Q(1)
            for l,x in zip(labels,worlds):
                P*=Q(counts[l,x[i]],sizes[l])
            # mutual information gain for the entire population is log2(ans).
            ans.append(P*(1<<len(worlds)))
        return ans
    stats={labels:stat(labels) for labels in product((0,1),repeat=8)}
    eq=tried=zero=0
    for first,A in stats.items():
        for sel in product(range(n),repeat=2):
            choices=[sel[i] for i in first]
            prob=Counter(choices)
            keys=[2*b+x[s] for b,s,x in zip(first,choices,worlds)]
            for table in product((0,1),repeat=4):
                B=stats[tuple(table[k] for k in keys)]
                # At cut 1 take, for each fact, best of zero, seal-1 gain,
                # or seal-2 gain minus probability of an adaptive read.
                val=Q(1)
                for i in range(n):
                    val*=max(1,A[i],B[i]/(1<<prob[i]))
                assert val<=(1<<len(worlds))
                eq+=int(val==(1<<len(worlds)))
                zero+=int(val==1)
                tried+=1
    return dict(controllers=tried,deadlines_per_controller=3**n,
                tight=eq,zero_lower_bound=zero)


def bsc_code():
    # Each codeword has exactly sixteen preimages, one flip in each bit.
    cells=defaultdict(Counter)
    for x in range(1<<15):
        def syndrome(word):
            s=0
            for j in range(15):
                if word>>j&1:
                    s^=j+1
            return s
        y=syndrome(x)
        code=x if not y else x^(1<<(y-1))
        assert syndrome(code)==0
        cells[code][y]+=1
    assert len(cells)==(1<<11)
    assert all(counts==dict.fromkeys(range(16),1) for counts in cells.values())
    p=Q(1,4)
    cross=p+(1-2*p)/16
    assert cross==Q(9,32) and 3**6*23**345>2**1568
    return dict(source_words=32768,codewords=len(cells),cell_size=16,
                posterior_crossover=str(cross),
                positive_integer_slack_sha256=sha256(str(3**6*23**345-2**1568).encode()).hexdigest())


def early_side_information():
    # Before stage 2 a public mode asks either A with a B reread or vice versa.
    x=tuple(product((0,1),repeat=2))
    both=[]
    for bits in product((0,1),repeat=4):
        ok=[]
        for j in (0,1):
            pairs={(m,a[1-j]) for m,a in zip(bits,x)}
            ok.append(len(pairs)==4)
        if all(ok):
            both.append(bits)
    assert both==[(0,1,1,0),(1,0,0,1)]
    return dict(optimal_zero_error_first_labels=both)


def wrong_symbol():
    """Independent rational interval checks for the non-erasure log-loss class."""
    # 2*atanh((x-1)/(x+1)) series with positive bounded tail; x >= 1.
    def logbox(x):
        assert x>=1
        z=(x-1)/(x+1)
        y=z*z
        S=Q(0)
        w=z
        for k in range(100):
            S+=2*w/(2*k+1)
            w*=y
        return S,S+2*w/(201*(1-y))
    def parts(total,m,lo=0):
        if m==1:
            yield (total,)
        else:
            for a in range(lo,total//m+1):
                for xs in parts(total-a,m-1,a):
                    yield (a,)+xs
    check_count=0
    for q in range(3,10):
        n=3*q
        L=logbox(Q(q))
        U=logbox(Q(q,q-1))
        phi=[(Q(0),Q(0))]+[(k*lo,k*hi) for k in range(1,n+1)
                            for lo,hi in [logbox(Q(n,k))]]
        for p in parts(n,q):
            if p[-1]==n or p[0]==p[-1]: # Both equalities by identity.
                continue
            a=sum(phi[n-y][0] for y in p)
            b=sum(phi[y][1] for y in p)
            assert a*L[0]>(q-1)*U[1]*b
            check_count+=1
    return dict(q_values=list(range(3,10)),denominator='3q',strict_sorted=check_count)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('leave assertions on')
    print(json.dumps(dict(flow=network_tests(),adaptive=coded_tests(),
                          log_loss=bsc_code(),wrong_symbol=wrong_symbol(),branch=early_side_information()),indent=2))
