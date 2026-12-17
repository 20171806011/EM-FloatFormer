"""Exact integer/rational checks; no floating point is used."""
from collections import deque
from fractions import Fraction as F
from math import isqrt
import json

PA=[1,2,3,2,1,4,1,2,3,2,1,5,6,7,8,9,10,9,8,7,6,5,1,2,1,3,4,3,1,2,1,11,12,11,13,14,15,16,17,16,15,14,13,18,13,14,15,14,13,16,17,16,13,14,15,14,13,11,12,11,1,2,3,4,5,6,7,8,9,8,7,6,5,4,3,2,1,10,1,2,3,4,5,6,7,8,9,8,7,6,5,4,3,2,1,19,20,19,21,22,23,22,21,24,21,22,21,23,21,22,21,19,20,19,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]
PB=[1,2,1,3,4,3,5,3,4,3,6,7,8,7,9,7,8,7,6,3,4,5,4,3,10,11,12,13,12,11,10,14,15,14,16,14,15,14,10,11,10,12,13,12,10,11,10,17,18,17,19,20,19,17,18,17,10,11,12,11,10,13,14,15,14,13,10,11,12,11,10,16,10,11,12,13,12,11,10,14,15,14,10,11,12,13,12,11,10,21,22,21,23,24,23,21,22,21,10,11,12,13,12,11,14,15,16,15,14,11,12,13,12,11,17,18,19,20,19,18,17,11,12,11,13,14,15,16,15,14,13,11,12,11,10,3,4,5,6,7,8,9,8,7,6,5,4,3,1,2,1]

def route(q,n):
    state=0; seen={0}; h=[0]*n
    for i in q:
        assert 1<=i<=n and (i==1 or state&(1<<(i-2)))
        nxt=state^(1<<(i-1))
        assert nxt not in seen
        h[min(state.bit_count(),nxt.bit_count())]+=1
        seen.add(nxt); state=nxt
    assert state==1<<(n-1)
    return tuple(h)

Q=10**13
def at(h,k):
    # lambda=k/Q. Each clock is rounded down on the Q grid.
    den=2*Q
    a=[2*k+(2*i+1)*Q for i in range(len(h))]
    clocks=[isqrt(Q*Q*den//b) for b in a]
    return sum(v*g for v,g in zip(h,clocks)),a,clocks

def cert(h,D):
    lo=0;hi=Q
    while at(h,hi)[0]>D*Q: hi*=2
    while lo<hi:
        m=(hi+lo)//2
        if at(h,m)[0]<=D*Q: hi=m
        else: lo=m+1
    k=lo
    dur,a,tau=at(h,k); assert dur<=D*Q
    ub=sum(v*(F(Q,t)+F((2*i+1)*t,2*Q)) for i,(v,t) in enumerate(zip(h,tau)) if v)
    lb=sum(v*F(2*isqrt(Q*Q*b//(2*Q)),Q) for v,b in zip(h,a))-F(k*D,Q)
    assert lb<=ub and ub-lb<F(1,1000)
    return lb,ub

def positive_free(diff):
    # Lower integral multiple of 1/Q on 2*sum diff[i]*sqrt(i+1/2).
    return sum(2*c*(isqrt(Q*Q*(2*i+1)//2)+(c<0)) for i,c in enumerate(diff))>0

def bigger_all(h,g):
    # price curve of h strictly above g at every nonnegative price.
    from itertools import accumulate
    d=[x-y for x,y in zip(h,g)]
    return all(t>=0 for t in accumulate(d)) and positive_free(d)

def crossing(a,b):
    # b is cheaper once the deadline is sufficiently loose.
    def direction(k):
        d=F(k,10**6); x,y=cert(a,d),cert(b,d)
        if x[1]<y[0]:return -1
        if x[0]>y[1]:return 1
        raise AssertionError(('outward bounds overlap at this grid point',k,x,y))
    lo,hi=10**6,30*10**6
    assert direction(lo)==-1 and direction(hi)==1
    while hi>lo+1:
        c=(lo+hi)//2
        if direction(c)==-1:lo=c
        else:hi=c
    return lo,hi

def display(v):
    a,b=v; return [a.numerator*10**4//a.denominator,-((-b.numerator)*10**4//b.denominator)]

def le(v,w): return all(x<=y for x,y in zip(v,w))
def sig(h):
    # m_i = i+1/2; common factor 2 omitted in comparison.
    return (sum(h),)+tuple(sum(min(2*i+1,2*j+1)*v for i,v in enumerate(h)) for j in range(len(h)))
def graph(n,M):
    initial=(0,)*M; dest=1<<(n-1)
    bags={0:{initial:sig(initial)}}; q=deque([(0,initial)]); inserted=1; reject=0; popped=0
    while q:
        s,h=q.popleft()
        if h not in bags[s] or s==dest: continue
        popped+=1
        for i in range(n):
            if i and not s&(1<<(i-1)):continue
            t=s^(1<<i); level=min(s.bit_count(),t.bit_count())
            if level>=M:continue
            hh=h[:level]+(h[level]+1,)+h[level+1:]; v=sig(hh); labels=bags.setdefault(t,{})
            if any(le(x,v) for x in labels.values()):reject+=1;continue
            for z in [z for z,x in labels.items() if le(v,x)]:del labels[z]
            labels[hh]=v;q.append((t,hh));inserted+=1
    # Independent Bellman inclusion certificate on every surviving label/edge.
    assert initial in bags[0]
    for s,labels in bags.items():
        vals=list(labels.values())
        assert all(not le(y,z) for i,y in enumerate(vals) for j,z in enumerate(vals) if i!=j)
        if s==dest: continue
        for i in range(n):
            if i and not s&(1<<(i-1)): continue
            t=s^(1<<i); j=min(s.bit_count(),t.bit_count())
            if j>=M: continue
            delta=sig((0,)*j+(1,)+(0,)*(M-j-1))
            for y in vals:
                upper=tuple(u+v for u,v in zip(y,delta))
                assert any(le(z,upper) for z in bags[t].values())
    return sorted(bags.get(dest,{})), inserted,reject,popped
def brute(n,M):
    dest=1<<(n-1); hs=set();count=0
    def rec(s,seen,h):
        nonlocal count
        if s==dest:
            count+=1;hs.add(h);return
        for i in range(n):
            if i and not (s&(1<<(i-1))):continue
            t=s^(1<<i);j=min(s.bit_count(),t.bit_count())
            if t in seen or j>=M:continue
            rec(t,seen|{t},h[:j]+(h[j]+1,)+h[j+1:])
    rec(0,{0},(0,)*M)
    return count,hs
def main():
    a,b=route(PA,24),route(PB,24)
    assert (sum(a),sum(b))==(149,151)
    assert (max(i+1 for i,v in enumerate(a) if v),max(i+1 for i,v in enumerate(b) if v))==(19,9)
    print('two simple clean 24-node routes; four-decimal integer bounds = energy times 10000')
    for D,sign in [(32,-1),(50,1),(80,-1)]:
        u,v=cert(a,D),cert(b,D); lo,hi=u[0]-v[1],u[1]-v[0]
        assert (hi<0 if sign==-1 else lo>0)
        print('D',D,'A',display(u),'B',display(v),'A-B',display((lo,hi)))
    print('M-bounded frontier: n M target profiles after cap-order / all simple routes and histograms')
    small=0
    for n in range(1,6):
        for m in range(1,n+1):
            labels,*_=graph(n,m); count,full=brute(n,m); small+=count
            assert set(labels)<=full and all(any(le(sig(x),sig(y)) for x in labels) for y in full)
            print(n,m,len(labels),count,len(full))
    print('simple full-graph reference routes checked',small)
    print('larger instances: n M profiles inserts rejected popped; best histogram for D=1, 10, 20')
    for n,m in [(8,4),(8,5),(8,8),(9,8),(9,9)]+[(12,m) for m in range(1,13)]:
        hs,ins,rej,pop=graph(n,m)
        wins=[]
        for D in (1,10,20):
            boxes=sorted((cert(h,D),h) for h in hs)
            if boxes:
                (l,u),h=boxes[0]
                assert all(u<other[0][0] for other in boxes[1:])
                wins.append((D,sum(h),h,display((l,u))))
        print(n,m,len(hs),ins,rej,pop,wins)
        if n==12:
            if m<5:assert hs==[]
            elif m<12:
                g=min(hs,key=sum)
                assert all(h==g or bigger_all(h,g) for h in hs)
                print("all D: unique optimal histogram M",m,g,"moves",sum(g))
            else:
                a,b,*other=sorted(hs,key=sum)
                assert len(other)==3 and all(bigger_all(h,b) for h in other)
                from itertools import accumulate
                d=[x-y for x,y in zip(b,a)]
                assert all(t>=0 for t in accumulate(d)) and sum(d)>0 and positive_free([-q for q in d])
                print("M=12 only A and B; A minus B sign switches; D* brackets in millionths",crossing(a,b))
if __name__=='__main__':main()
