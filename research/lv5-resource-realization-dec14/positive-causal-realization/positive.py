"""Independent exact checks; no floating point or external modules."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import prod
import json

L,U,A=F(1,4),F(3,4),F(1,8)


def pulse(x,e):
    return A*x+(1-A)*(U if e else L)


def phase(word,init=F(1,2)):
    for e in word:
        init=pulse(init,e)
    return init


def words(m):
    return tuple(product((0,1),repeat=m))


def diag(p):
    return F(1,4)+p/2


def sensors(p,s):
    if s in (0,1):
        return F(1,2),pulse(p,s)
    e=s-2
    den=diag(p) if e else 1-diag(p)
    return den,p*(F(3,4) if e else F(1,4))/den


def word_test(p,ss):
    u=F(1)
    for s in ss:
        m,p=sensors(p,s)
        u*=m
    return u


def rank(mat):
    if not mat:
        return 0
    A=[list(map(F,row)) for row in mat]
    idx=0
    for j in range(len(A[0])):
        q=next((i for i in range(idx,len(A)) if A[i][j]),None)
        if q is None:
            continue
        A[idx],A[q]=A[q],A[idx]
        div=A[idx][j]
        A[idx]=[v/div for v in A[idx]]
        for i in range(idx+1,len(A)):
            c=A[i][j]
            if c:
                A[i]=[v-c*u for u,v in zip(A[idx],A[i])]
        idx+=1
        if idx==len(A):
            break
    return idx


def rank_two():
    ranks=[]
    ts=[w for k in range(4) for w in product(range(4),repeat=k)]
    for t in range(1,13):
        ws=words(t)
        points=tuple(phase(w) for w in ws)
        assert len(set(points))==1<<t
        assert len(set(map(diag,points)))==1<<t
        if t<=5:
            M=[[word_test(p,w) for w in ts] for p in points]
            ranks.append(rank(M))
    assert ranks==[2]*5
    return dict(paid_labels=[1<<t for t in range(1,13)],stage_hankel_ranks=ranks)


def cost_and_projectivity():
    mixtures=zero=0
    vals=(F(0),F(1,2),F(1))
    def vec(p):
        return [1-p,p]
    def trans(A,p):
        return [sum(a*x for a,x in zip(row,p)) for row in A]
    for A0 in product(vals,repeat=4):
        M=[A0[:2],A0[2:]]
        if any(sum(M[i][j] for i in range(2))>1 for j in range(2)):
            continue
        for p,q,w in product(vals,repeat=3):
            a,b=trans(M,vec(p)),trans(M,vec(q))
            massA,massB=sum(a),sum(b)
            z=[w*x+(1-w)*y for x,y in zip(a,b)]
            direct=trans(M,vec(w*p+(1-w)*q))
            assert z==direct
            if sum(z)==0:
                continue
            t=w*massA/sum(z)
            s=[t*a_i/massA if massA else F(0) for a_i in a]
            u=[(1-t)*b_i/massB if massB else F(0) for b_i in b]
            assert [x/sum(z) for x in z]==[x+y for x,y in zip(s,u)]
            zero+=int(min(massA,massB)==0)
            mixtures+=1
    # Same averaged posterior and averaged cost, different branch-specific spend.
    def mean(rows):
        return tuple(sum(F(row[i])*w for w,row in rows) for i in range(2))
    good=[(F(1,2),(0,1)),(F(1,2),(1,0))]
    bad=[(F(1,2),(0,0)),(F(1,2),(1,1))]
    assert mean(good)==mean(bad)==(F(1,2),F(1,2))
    # Extra charge 1 iff latent category 1 produces the costly response.
    max_cost=lambda rows:max(p+s for w,(p,s) in rows if w)
    assert max_cost(good)==1 and max_cost(bad)==2
    return dict(projective=mixtures,one_zero_mass_vertex=zero,
                same_unconditioned_summary=True,conditional_spend_good_bad=[1,2])


def cut_front(m):
    allw=1<<m
    tails=allw>>1
    front={}
    for P in range(1<<tails):
        K=allw-P.bit_count()
        cross=sum(not(P>>(e>>1)&1) and bool(P>>(e&(tails-1))&1) for e in range(allw))
        final=allw-cross
        front[K]=min(final,front.get(K,allw))
    return front


def brute_menu(m):
    m2=1<<m
    mask=m2-1
    half=(m2>>1)-1
    # True policy tasks have one deterministic action for each
    # distinct representative predictive scalar. Derive labels
    # by merging only equal continuation signatures for each action.
    front={}
    for policy in range(1<<m2):
        S=set()
        labels=set()
        for w in range(m2):
            if policy>>w&1:
                q=(2*w)&mask
                S.update((q,q+1))
                labels.add((True,q,q+1))
            else:
                S.add(w)
                labels.add((False,w))
        K=len(labels)
        front[K]=min(len(S),front.get(K,m2))
    return front


def finite_budget(front):
    keys=sorted(front)
    out=[]
    v=10**10
    for k in keys:
        v=min(v,front[k])
        out.append([k,v])
    return out


def suffix_atlas():
    trials=0
    gates=[]
    for m in range(1,6):
        near={}
        T=m+2
        eps=(U-L)*A**m/4
        for h in (T,T+1):
            for word in words(h):
                q=diag(phase(word))
                near.setdefault(word[-m:],[]).append(q)
        assert len(near)==1<<m
        intervals={z:(min(x),max(x)) for z,x in near.items()}
        assert all(b-a<=2*eps for a,b in intervals.values())
        ordered=sorted(intervals.values())
        assert all(c-b>2*eps for (_,b),(c,_) in zip(ordered,ordered[1:]))
        front=cut_front(m)
        if m<=4:
            bf=brute_menu(m)
            assert finite_budget(bf)==finite_budget(front)
            trials+=1<<(1<<m)
        z=finite_budget(front)
        g=min((max(k,l),k,l) for k,l in z)
        if m>=2:
            assert g[0]<=3*2**(m-2)
        gates.append(dict(m=m,eps=str(eps),minimum_max=tuple(g),
                          nondominated=[pair for i,pair in enumerate(z)
                                        if i==0 or pair[1]<z[i-1][1]]))
    # Closed-form certificate, independently check reachability/outgoing counts
    # on longer words without enumerating policies or cuts.
    parity=[]
    for n in range(1,14):
        M=1<<n
        C=set()
        for x in words(n):
            if 1 in x and x.index(1)%2:
                C.add(int(''.join(map(str,x)),2))
        if n%2:
            C.add(0)
        internal=sum(v in C for u in C for v in ((u<<1)&(M-1),((u<<1)+1)&(M-1)))
        assert internal==n%2
        r=sum(v not in C for u in C for v in ((u<<1)&(M-1),((u<<1)+1)&(M-1)))
        old,new=M+len(C),2*M-r
        assert max(old,new)==(4*M+2)//3
        assert 3*(max(old,new)-1)<4*M
        parity.append([n,old,new])
    return dict(full_policy_comparisons=trials,calendars=gates,closed_form_checks=parity)


def trim(p):
    p=list(p)
    while len(p)>1 and p[-1]==0:
        p.pop()
    return tuple(p) if p else (0,)


def add(p,q):
    z=[F(0)]*max(len(p),len(q))
    for i,v in enumerate(p): z[i]+=v
    for i,v in enumerate(q): z[i]+=v
    return trim(z)


def mult(p,q):
    z=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            z[i+j]+=a*b
    return trim(z)


def divrem(p,q):
    p=list(trim(p))
    v=[F(0)]*max(1,len(p)-len(q)+1)
    while len(p)>=len(q) and p!=[0]:
        d=len(p)-len(q)
        a=p[-1]/q[-1]
        v[d]=a
        for j,b in enumerate(q):
            p[d+j]-=a*b
        p=list(trim(p))
    return trim(v),trim(p)


@lru_cache(None)
def cyc(n):
    q=[F(-1)]+[F(0)]*(n-1)+[F(1)]
    for d in range(1,n):
        if n%d==0:
            q,r=divrem(q,cyc(d))
            assert r==(0,)
    return q


def det3(M):
    ans=(0,)
    for ijk,s in (((0,1,2),1),((0,2,1),-1),((1,0,2),-1),
                   ((1,2,0),1),((2,0,1),1),((2,1,0),-1)):
        p=(s,)
        for i,j in enumerate(ijk):
            p=mult(p,M[i][j])
        ans=add(ans,p)
    return ans


def cyclic():
    per=[]
    for n in range(3,19):
        modulus=cyc(n)
        def red(p): return divrem(p,modulus)[1]
        def z(t):
            return red([F(0)]*(t%n)+[F(1)])
        def f(t):
            return red(add((F(1,2),),mult((F(1,16),),add(z(t),z(-t)))))
        assert z(n)==(1,) and all(z(t)!=(1,) for t in range(1,n))
        M=[[f(i+j) for i in range(3)] for j in range(3)]
        assert red(det3(M))!=(0,)
        # (X-1)(X^2-(z+z^{-1})X+1), with formal coefficients.
        k=add(z(1),z(-1))
        c=[(-1,),add((1,),k),add((-1,),mult((-1,),k)),(1,)]
        for t in range(n+2):
            v=(0,)
            for i in range(4):
                v=add(v,mult(c[i],f(t+i)))
            assert red(v)==(0,)
        per.append([n,3,n+2])
    # An exact rational nonnegative rank-3 predictive factorization for n=4.
    vs=((3,0),(-3,2),(-3,-2))
    unit=((1,0),(0,1),(-1,0),(0,-1))
    for x,y in unit:
        a=F(x+3,6)
        w=(a,(1-a+F(y,2))/2,(1-a-F(y,2))/2)
        assert min(w)>=0 and sum(w)==1
        for t,u in enumerate(unit):
            report=lambda x: F(1,2)+sum(i*j for i,j in zip(x,u))*F(1,8)
            assert all(0<report(v)<1 for v in vs)
            assert sum(r*report(v) for r,v in zip(w,vs))==report((x,y))
    return dict(exact_cyclotomic_n_rank_table_tests=per,positive_triangle_witness_n=4)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('leave assertions enabled')
    print(json.dumps(dict(filter=rank_two(),atlas=cost_and_projectivity(),
                          codes=suffix_atlas(),cycle=cyclic()),indent=2))
