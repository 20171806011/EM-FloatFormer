"""Rebuild the R32 finite records with exact integers and Fractions only."""
from functools import cache
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import lcm
import json
from assay import WORLDS, calendars, calendar_score, static_calendar, weighted_word, score, summarize
from vector_game import partitions, optimum

if not __debug__:
    raise RuntimeError("run without -O; checks must be active")


def record(rows, **details):
    data=json.dumps(rows,default=str,separators=(',',':')).encode()
    return dict(count=len(rows),sha256=sha256(data).hexdigest(),**details)


@cache
def scalar(t,k):
    if t==0 or k>=1<<t:
        return F(0), None
    if k==1:
        return F(1), None
    entries=[]
    for i in range(1,k//2+1):
        (u,x),(v,y)=sorted(((scalar(t-1,i)[0],i),(scalar(t-1,k-i)[0],k-i)))
        p=(1+v)/(2+v-u)
        c=2*p-1
        assert c==p*u+(1-p)*v==(u+v)/(2+v-u)
        entries.append((c,(x,y,p)))
    return min(entries)


@cache
def words(t,k):
    c,entry=scalar(t,k)
    if not t:
        return (((),F(1)),)
    if c==1:
        return (((1,)*t,F(1)),)
    if c==0:
        return tuple((w,F(1,1<<t)) for w in product((-1,1),repeat=t))
    i,j,p=entry
    return tuple(((a,)+v,q*b) for a,cap,q in ((1,i,p),(-1,j,1-p))
                 if q for v,b in words(t-1,cap))


@cache
def restricted(t,k,d):
    # Independent grid optimization: try every numerator from 1 to d-1 and
    # every capacity split. Denominator d is fixed BEFORE tree construction.
    if t==0:
        return 0
    if min(k,d)==1:
        return d
    return min(max(abs(d-2*m),restricted(t-1,i,m)+restricted(t-1,k-i,d-m))
               for i in range(1,k) for m in range(1,d))


@cache
def uniform(t,m):
    if not t or not m:
        return 0
    return min(max(abs(m-2*j),uniform(t-1,j)+uniform(t-1,m-j)) for j in range(m+1))


def check_scalars():
    rows=[]
    samples=[]
    for t in range(1,13):
        for k in range(1,129):
            x=scalar(t,k)[0]
            assert (x==1)==(k<=t)
            assert (x==0)==(k>=1<<t)
            assert x<=F(uniform(t,k),k)
            if k>1:
                assert x<=scalar(t,k-1)[0]
            rows.append((t,k,x,uniform(t,k)))
            if (t,k) in [(2,3),(3,4),(4,8),(5,16),(7,64),(8,128)]:
                samples.append(dict(T=t,K=k,weighted_optimum=x/4,
                                    uniform_lower=F(uniform(t,k),4*k)))
    grid=[]
    exact=0
    for t in range(1,7):
        for k in range(1,13):
            for d in range(k,25):
                y=F(restricted(t,k,d),d)
                x=scalar(t,k)[0]
                assert x<=y
                if k==d:
                    assert y==F(uniform(t,d),d)
                grid.append((t,k,d,y))
                exact+=int(y==x)
    return record(rows,samples=samples),record(grid,matches_continuum=exact)


def check_words():
    rows=[]
    visits=0
    largest=0
    examples=[]
    for t in range(1,9):
        for k in range(1,17):
            x=scalar(t,k)[0]
            v=words(t,k)
            assert len(v)<=k and sum(b for _,b in v)==1 and all(b>0 for _,b in v)
            d=lcm(*(b.denominator for _,b in v))
            largest=max(largest,d)
            support=tuple(w for w,_ in v)
            assert len(set(support))==len(v)
            weights=tuple(int(d*b) for _,b in v)
            assert sum(weights)==d
            def eval_plan(alt):
                return summarize([weighted_word(support,weights,o,alt) for o in WORLDS])
            fixed,envelope,_,nv=eval_plan(False)
            alt,worst,_,na=eval_plan(True)
            visits+=nv+na
            assert fixed==(t*x/4,x/4,x/4)
            assert alt==(x/4,x/2 if t>=2 else x/4,x/2 if t>=2 else x/4)
            assert envelope==worst==(x,x)
            rows.append((t,k,support,weights,fixed,alt))
            if (t,k)==(4,8):
                examples=[dict(signs="".join("+" if z>0 else "-" for z in w),
                               mass=F(num,d)) for w,num in zip(support,weights)]
    return record(rows,visits=visits,largest_denominator=largest,T4_K8=examples)


def check_calendars():
    rows=[]
    visits=static_visits=static_cases=0
    for t in range(1,15):
        for k in range(t+1):
            r=t-k
            plan=calendars(t,k)
            assert len(plan)==t and all(sum(m)==k for m,_ in plan)
            assert all(sum(m[j] for m,_ in plan)==k for j in range(t))
            assert sum(y for _,y in plan)==min(k,r)
            for m,y in plan:
                if k*r:
                    assert y==(m==(0,)*r+(1,)*k)
            def test(fn,expose):
                return summarize([fn(m,y and not expose,o) for m,y in plan for o in WORLDS])
            v,envelope,cuts,n=test(calendar_score,False)
            v0,env0,cuts0,n0=test(calendar_score,True)
            assert all(q==F(k,4*t) for q in cuts) and cuts==cuts0
            target=F(1,4)+F(max(k,r),8*t) if k*r else F(k,4*t)
            assert v==(F(k,4),target,F(k,4*t))
            assert v0==(F(k,4),F(3,8) if k*r else F(k,4*t),F(k,4*t))
            assert envelope==env0==(int(k>0),F(k,t))
            visits+=n+n0
            if t<=7:
                for exposed,out in [(False,v),(True,v0)]:
                    ans,env,all_cuts,nq=test(static_calendar,exposed)
                    assert (ans,env,all_cuts)==(out,envelope,cuts)
                    static_visits+=nq
                    static_cases+=1
            rows.append((t,r,v,v0,cuts))
    return record(rows,visits=visits,explicit_seed_cases=static_cases,
                  explicit_seed_visits=static_visits)


def check_schedules():
    # Exhaust all T equally likely schedule labels with exactly k marked
    # slots per label and k per column. Labeled matrices, not just rotations.
    out=[]
    for t in range(2,8):
        for k in range(1,t):
            options=[tuple(int(i in v) for i in range(t)) for v in combinations(range(t),k)]
            last=(0,)*(t-k)+(1,)*k
            @cache
            def fill(res):
                m=sum(res)//k
                if not m:
                    return 1,0
                total=0
                best=-1
                for w in options:
                    nxt=tuple(x-y for x,y in zip(res,w))
                    if min(nxt)<0 or max(nxt)>=m:
                        continue
                    cnt,val=fill(nxt)
                    if cnt:
                        total+=cnt
                        best=max(best,val+int(w==last))
                return total,best
            ct,b=fill((k,)*t)
            assert b==min(k,t-k)
            out.append((t,k,ct,b))
    return record(out,matrices=sum(x[2] for x in out))


def check_vectors():
    rows=[]
    uniform_cases=0
    largest=0
    attained=0
    for t,limit in ((1,10),(2,9),(3,5),(4,2)):
        for d in range(1,limit+1):
            for w in partitions(d):
                before,after,size=optimum(t,w)
                largest=max(largest,size)
                k=len(w)
                lo=scalar(t,k)[0]/4
                assert lo<=F(restricted(t,k,d),4*d)<=after<=before
                attained+=int(after==lo)
                if k==d:
                    uniform_cases+=1
                    assert after>=F(uniform(t,d),4*d)
                rows.append((t,w,before,after,size))
    return record(rows,largest_frontier=largest,uniform_cases=uniform_cases,
                  matches_weighted_optimum=attained)


def check_programs():
    rows=[]
    nodes=0
    # Public state is the complete base-eight transcript with a leading sentinel.
    def next_state(t,v,q,a,z):
        return v*8+4*q+int(a>0)*2+int(z>0)
    for t in range(1,6):
        for weights in ((1,),(1,1),(1,3,5),(2,5,1,2,1)):
            for salt in range(5):
                def move(stage,v,q,i):
                    y=(v*0x45d9f3b+17*salt+5*i+31*q+19*stage)&0xffffffff
                    y=(y^(y>>14))*0x119de1f3
                    return 1 if ((y>>6)^(y>>18))&1 else -1
                res,envelope,cuts,n=summarize([score(t,weights,move,next_state,1)])
                nodes+=n
                assert min(res[0],res[1])>=scalar(t,len(weights))[0]/4
                rows.append((t,weights,salt,res,envelope,cuts))
    return record(rows,visits=nodes)


def main():
    scalar_table,integer_grid=check_scalars()
    answer=dict(scalar_table=scalar_table,integer_grid=integer_grid,
                exhaustive_vector_games=check_vectors(),direct_weighted_words=check_words(),
                schedules=check_calendars(),all_regular_matrices=check_schedules(),
                history_sensitive=check_programs())
    print(json.dumps(answer,default=str,sort_keys=True,indent=2))


if __name__=="__main__":
    main()

