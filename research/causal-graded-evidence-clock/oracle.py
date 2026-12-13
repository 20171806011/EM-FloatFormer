"""Exact reference computation from the conditional channels, Python 3 stdlib."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from functools import lru_cache
import json

Z=Q(0)
R=Q(1,3)
T={'-':0,'S':2,'L':3}
C={j:Q(1,t)+t if t else Z for j,t in T.items()}

def binary(a,b):
    return ((1-a,b),(a,1-b))

def reports(errors):
    # Draw a uniform grade, then flip the bit with that grade's error.
    return tuple(v for e in errors for v in
                 (((1-e)/3,e/3),(e/3,(1-e)/3)))

B={'S':binary(Q(1,6),Q(1,4)),'L':binary(Q(7,45),Q(2,9))}
G={'S':reports((Q(1,16),Q(1,6),Q(3,8))),
   'L':reports((Q(1,16),Q(1,6),Q(3,10)))}

def channel_checks(K):
    for A in K.values():
        assert all(x>0 and y>0 and x!=y for x,y in A)
        assert all(sum(v)==1 for v in zip(*A))
    rates=[(Q(1,48),Q(1,24))] if K is B else [(Z,Z),(Z,Z),(Q(3,16),Q(3,16))]
    for i,(u,v) in enumerate(rates):
        for y in (0,1):
            a,b=K['L'][2*i][y],K['L'][2*i+1][y]
            assert (a*(1-u)+b*v,a*u+b*(1-v))==(K['S'][2*i][y],K['S'][2*i+1][y])

def best(a,b):
    return min((b,'0'),(a,'1'),(R*(a+b),'-'))

def frontier(points):
    # Keep the lower convex chain in increasing risk, decreasing energy.
    chain=[]
    for x,y,*_ in sorted(points):
        if chain and (x==chain[-1][0] or y>=chain[-1][1]):
            continue
        while len(chain)>=2:
            (a,b),(c,d)=chain[-2:]
            if (y-d)*(c-a)>(d-b)*(x-c):
                break
            chain.pop()
        chain.append((x,y))
    for (a,b),(c,d) in zip(chain,chain[1:]):
        price=(c-a)/(b-d)
        assert price>0 and min(x+price*y for x,y,*_ in points)==a+price*b
    return chain

def at(chain,cap):
    if cap<chain[0][0]:
        return None
    for (a,b),(c,d) in zip(chain,chain[1:]):
        if a<=cap<=c:
            return b+(d-b)*(cap-a)/(c-a)
    return chain[-1][1]

def direct(K,word,details=False):
    """Expand truth and every raw report. Use Bayes terminal actions, never
    feeding a realized future report to an earlier duration choice."""
    if word=='-':
        return (R,Z,Z,Z,0)
    t=word[0]
    assert len(word)==len(K[t])+1
    mass=Counter()
    times=Counter()
    e=nr=Z
    for y in (0,1):
        for i,(a,b) in enumerate(K[t]):
            p=(a,b)[y]/2
            u=word[1+i]
            assert T[t]+T[u]<=5
            times[T[t]+T[u]]+=p
            e+=p*(C[t]+C[u])
            nr+=p*(1+(u!='-'))
            for j,z in enumerate(K[u] if u!='-' else [(Q(1),Q(1))]):
                mass[i,j,y]+=p*z[y]
    assert sum(mass.values())==sum(times.values())==1
    outcomes=sorted(set((i,j) for i,j,y in mass))
    terminal=[best(mass[i,j,0],mass[i,j,1]) for i,j in outcomes]
    risk=sum(r for r,_ in terminal)
    elapsed=sum(k*p for k,p in times.items())
    if not details:
        return risk,e,elapsed,nr,max(times)
    return dict(script=word,risk=risk,energy=e,mean_time=elapsed,reads=nr,
                elapsed_law=dict(times),actions=''.join(a for _,a in terminal))

def raw_front(K):
    fixed=[(R,Z,'-')]
    flex=[]
    for t in K:
        for a in product('-SL' if t=='S' else '-S',repeat=len(K[t])):
            w=t+''.join(a)
            r,e,_,_,_=direct(K,w)
            (flex if 'S' in a and 'L' in a else fixed).append((r,e,w))
    flex+=fixed
    return fixed,flex

def root_certificate(K,k):
    # Independent branch-sum check; entries in reported table are conditional.
    starts={}
    for t in K:
        table=[]
        rows=[]
        for i,(a,b) in enumerate(K[t]):
            w=(a+b)/2
            d={'-':best(a,b)[0]/(a+b)}
            for u in K:
                if T[t]+T[u]<=5:
                    d[u]=sum(best(a*x,b*y)[0] for x,y in K[u])/(a+b)
            r={u:min(d['-'],d[u]+k*C[u]) if u in d else d['-'] for u in K}
            table.append(dict(mass=w,posterior_one=b/(a+b),loss=d,clipped=r))
            rows.append((w*r['S'],w*r['L']))
        pre=k*C[t]+min(map(sum,zip(*rows)))
        flex=k*C[t]+sum(min(a,b) for a,b in rows)
        xp=sum(max(Z,a-b) for a,b in rows)
        xn=sum(max(Z,b-a) for a,b in rows)
        assert pre-flex==min(xp,xn)
        starts[t]=dict(rows=table,pre=pre,flex=flex,excesses=[xp,xn])
    p=min(R,starts['S']['pre'],starts['L']['pre'])
    f=min(R,starts['S']['flex'],starts['L']['flex'])
    alt=min(R,starts['L']['flex'])
    assert p-f==min(*starts['S']['excesses'],max(Z,alt-starts['S']['flex']))
    return dict(price=k,starts=starts,pre=p,flex=f,gap=p-f)

def partitions(n):
    """Each canonical post-stop encoder exactly once, modulo state renaming.
    Zero stops now. Positive numbers label retained continuation messages."""
    def walk(prefix,used):
        if len(prefix)==n:
            yield prefix,used
        else:
            for j in range(used+2):
                yield from walk(prefix+(j,),max(j,used))
    yield from walk((),0)

def state_front(K):
    """At the cut, aggregate masses with the SAME continuation label.
    The decoder only sees the state and the next report; no raw history."""
    n=len(K['S'])
    @lru_cache(None)
    def one(t,indices,u):
        a=sum((K[t][i][0] for i in indices),Z)/2
        b=sum((K[t][i][1] for i in indices),Z)/2
        loss=sum(best(a*x,b*y)[0] for x,y in K[u])
        return (loss,(a+b)*C[u])
    common=[(R,Z,0,'-')]
    more=[]
    counts=Counter()
    for p,m in partitions(n):
        counts[m]+=1
        groups=[tuple(i for i,j in enumerate(p) if j==s) for s in range(1,m+1)]
        for t in K:
            stop=sum((best(*K[t][i])[0]/2 for i,s in enumerate(p) if s==0),Z)
            for us in product('SL' if t=='S' else 'S',repeat=m):
                r,e=stop,C[t]
                for g,u in zip(groups,us):
                    rr,ee=one(t,g,u)
                    r+=rr
                    e+=ee
                script=t+''.join(map(str,p))+':'+''.join(us)
                (more if len(set(us))>1 else common).append((r,e,m,script))
    rows=[]
    for M in range(1,n+1):
        def analyze(points):
            keep=[(r,e,label) for r,e,m,label in points if m<=M]
            r,e,w=min(keep)
            chain=frontier(keep)
            assert chain[0]==(r,e)
            return dict(pure=len(keep),risk=r,energy=e,witness=w,chain=chain)
        pre=analyze(common)
        flex=analyze(common+more)
        assert pre['risk']==flex['risk']
        if M==1:
            assert pre['chain']==flex['chain']
        if K is G and M>=2:
            expect=Q(1111,9720)+(4-M)*(Q(29,12960) if M<=4 else Q(5,4608))
            assert flex['risk']==expect
            assert pre['energy']==Q(5,2)+max(M,4)*Q(5,9)
            assert pre['energy']-flex['energy']==Q(5*(M-2),36)
        rows.append(dict(messages=M,pre=pre,flex=flex))
    return dict(partition_counts=dict(counts),rows=rows)

def cell_duals():
    out=[]
    for rent in (Q(29,12960),Q(5,4608)):
        credits=(Q(1,96),)*2+(Q(151,1296*6)+rent,)*2+(Q(59,360*6)+rent,)*2
        assert sum(credits)==Q(1111,9720)+4*rent
        rows={}
        for t in G:
            stops=[best(a,b)[0]/2-v for (a,b),v in zip(G[t],credits)]
            assert all(r>=0 for r in stops)
            assert [i for i,r in enumerate(stops) if r==0]==[0,1]
            for u in G:
                if T[t]+T[u]>5:
                    continue
                tight=[]
                slack=[]
                for mask in range(64):
                    idx=[i for i in range(6) if mask>>i&1]
                    a=sum((G[t][i][0] for i in idx),Z)/2
                    b=sum((G[t][i][1] for i in idx),Z)/2
                    x=sum(best(a*p,b*q)[0] for p,q in G[u])
                    d=x+rent-sum((credits[i] for i in idx),Z)
                    assert d>=0
                    if d==0:
                        tight.append(mask)
                    else:
                        slack.append(d)
                allowed=([4,8] if t==u else [4,8,16,20,32,40]) if rent==Q(29,12960) else (
                    [1,2,4,8] if t==u else [1,2,4,8,16,32])
                assert tight==allowed
                rows[t+u]=dict(tight=tight,positive_min=min(slack))
        out.append(dict(rent=rent,credit=credits,cells=rows))
    return out

def check(K):
    channel_checks(K)
    is_b=K is B
    cap=Q(971,6480) if is_b else Q(1111,9720)
    price=Q(1,108) if is_b else Q(1,200)
    e0,e1=(Q(65,12),Q(775,144)) if is_b else (Q(85,18),Q(40,9))
    cert=root_certificate(K,price)
    fixed,flex=raw_front(K)
    states=state_front(K)
    summaries={}
    for name,points,e in [('pre',fixed,e0),('flex',flex,e1)]:
        chain=frontier(points)
        assert chain==states['rows'][-1][name]['chain']
        assert at(chain,cap)==e
        assert min(r+price*y for r,y,w in points)==cert[name]==cap+price*e
        ties=[w for r,y,w in points if r+price*y==cert[name]]
        summaries[name]=dict(choices=len(points),chain=chain,ties=ties)
        if is_b or name=='pre':
            assert at(states['rows'][-1][name]['chain'],cap)==e
        if not is_b:
            assert at(states['rows'][2][name]['chain'],cap) is None
            assert at(states['rows'][3][name]['chain'],cap)==e
    if is_b:
        aa=Q(9,14)
        d0,d1,d2=(direct(K,w,True) for w in ('LSS','LS-','SSL'))
        mix={k:aa*d0[k]+(1-aa)*d1[k] for k in ('risk','energy','mean_time','reads')}
        assert mix['risk']==cap==d2['risk']
        assert mix['energy']==e0 and d2['energy']==e1
        assert mix['mean_time']==Q(14,3) and d2['mean_time']==Q(107,24)
        assert mix['reads']==Q(11,6) and d2['reads']==2
        assert summaries['flex']['ties']==['SSL']
        sample=dict(mass_full=aa,pre_components=[d0,d1],pre=mix,flex=d2)
    else:
        d0,d1=(direct(K,w,True) for w in ('S--LLLL','S--SSLL'))
        assert d0['risk']==d1['risk']==cap and d0['energy']==e0 and d1['energy']==e1
        assert d0['reads']==d1['reads']==Q(5,3)
        assert d0['mean_time']==4 and d1['mean_time']==Q(11,3)
        assert summaries['pre']['ties']==['S--LLLL'] and summaries['flex']['ties']==['S--SSLL']
        sample=dict(pre=d0,flex=d1)
    return dict(risk_cap=cap,savings=e0-e1,scores=cert,unrestricted=summaries,
                witness=sample,compressed=states)

def run():
    if not __debug__:
        raise RuntimeError('Assertions must remain enabled')
    totals=dict(binary=check(B),graded=check(G),cell_duals=cell_duals())
    print(json.dumps(totals,sort_keys=True,indent=2,default=str))
if __name__=='__main__':
    run()

