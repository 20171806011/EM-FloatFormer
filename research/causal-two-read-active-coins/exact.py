"""Exact finite replay. No simulation, external data or numerical libraries."""
from itertools import product, combinations
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
import json

def need(b,item):
    if not b:raise ValueError(item)

SIG=(-1,1)
def sign(b):return 1 if b else -1
def degree(x,y):return (x^y).bit_count()
def good(n,i):return 0<=i<=n and i not in (1,n-1)
def folded(q,w):
    # Rows in the order (minus orientation 7 roots, plus orientation 7 roots).
    need(len(w)==14 and all(0<=z<=q for z in w),w)
    s=sum(w)
    need(s%2==0,w)
    n=7*q
    i=s//2
    # Three distinct y=k/4 evaluate exact quadratic polynomials; 4s=t.
    for k,t in product(range(1,4),(-3,-1,1,3)):
        a=[4*(2*j+1)+k*e for e in SIG for j in range(7)]
        weights=[56**2+3*x*x+56*t*x for x in a]
        need(min(weights)>0,weights)
        need(7*sum(z*v for z,v in zip(w,weights))==i*sum(weights),(q,i,k,t,w))
    return i

def sweep(q):
    # Exhaust (q+1)^14 by grouping orientations with same count and moments.
    # A row pair survives iff both first moments vanish, counts coincide,
    # and centred square deviations are opposite.
    m=defaultdict(list)
    for u in product(range(q+1),repeat=7):
        if sum(i*a for i,a in enumerate(u,-3))==0:
            m[sum(u),sum(a*(i*i-4) for i,a in enumerate(u,-3))].append(u)
    hist=defaultdict(int)
    for (i,r),xs in list(m.items()):
        for x,y in product(xs,m.get((i,-r),[])):
            need(folded(q,x+y)==i,(q,i))
            hist[i]+=1
    possible={i for i in range(7*q+1) if good(7*q,i)}
    if q==1:possible={0,2,5,7}
    need(set(hist)==possible,hist)
    return dict(configurations=(q+1)**14,orientation_arrays=(q+1)**7,
                all_valid=sum(hist.values()),numerators=[[i,hist[i]] for i in sorted(hist)])

# Distinct masks on the two root orientations are essential at numerator 3.
BASE={
    0:(0,)*14,2:(0,1,0,0,0,1,0)*2,3:(0,0,2,0,0,1,0, 1,0,0,1,0,0,1),
    4:(0,2,0,0,0,2,0)*2,5:(1,0,1,1,1,0,1)*2,6:(1,0,2,1,0,1,1)*2,7:(1,)*14,
}
@lru_cache(None)
def make(k,i):
    q=1<<k
    n=7*q
    need(k>=1 and good(n,i),(k,i))
    if k==1:
        v=BASE[i] if i<=7 else tuple(2-z for z in BASE[14-i])
    else:
        h=n//2
        a=0 if i+2<=h or i==h else 2 if i==h-1 else 3 if i==h+1 else h
        b=i-a
        v=tuple(x+y for x,y in zip(make(k-1,a),make(k-1,b)))
    need(folded(q,v)==i,(k,i,v))
    return v

def spectra():
    allrows=[sweep(q) for q in (1,2)]
    tallies=[]
    for k in range(1,9):
        n=7<<k
        idx=[i for i in range(n+1) if good(n,i)]
        for i in idx:make(k,i)
        late={a+b-n for a,b in product(idx,repeat=2) if n<a+b<2*n}
        corner={a+b-n for a,b in product(idx,(0,n)) if n<a+b<2*n}
        need(late==set(range(1,n-1)) and corner==late-{1},n)
        tallies.append([k,n,len(idx),len(corner),len(late)])
    return dict(sweeps=allrows,columns='k N binary_events narrow_levels wide_levels',
                higher=tallies,positive_k_constructed=make.cache_info().currsize,
                erase_old=[list(make(1,i)) for i in (6,)],
                new_window=[list(make(1,i)) for i in (3,12)])

def front(g,n):
    # Integers are scaled by 2*n*denominator, where g is exact.
    a,b=g.numerator,g.denominator
    A=max(2*n*b,n*b+2*n*a)
    def bar(i):return min((3*n-i)*b,(3*n+i)*a)
    narrow=max(A,max(bar(i) for i in range(2,n-1)))
    wide=max(narrow,bar(1))
    need((wide>narrow)==(n*b<(n+1)*a and 2*n*a<(2*n-1)*b),(g,n,'window'))
    need((3*n+1)*(wide-narrow)<=(n-1)*b,(g,n,'peak'))
    need(((3*n+1)*(wide-narrow)==(n-1)*b)==((3*n+1)*a==(3*n-1)*b),(g,n,'peak witness'))
    if 2*a>b:need(6*n*a*b-(a+b)*narrow<2*a*b,(g,n,'near bound'))
    if 2*a<=b:need(wide==2*n*b,(g,n,'baseline'))
    left,right=F(narrow,2*n*b),F(wide,2*n*b)
    need(left<=right<=max(F(1),3*g/(1+g)),(g,n,'old bound'))
    return left,right

def curves():
    vals={F(i,j) for j in range(1,65) for i in range(j)}
    for k in range(1,9):
        n=7<<k
        vals.update([F(n,n+1),F(2*n-1,2*n),F(3*n-1,3*n+1)])
    rows=[]
    for k in range(1,9):
        n=7<<k
        for g in sorted(vals):
            left,right=front(g,n)
            if g==F(3,4):need(left==right==F(9,7),n)
            if g==F(3*n-1,3*n+1):
                rows.append([k,n,str(g),str(left),str(right),str((right-left)/20)])
    return dict(checked_gammas=len(vals),prices=8*len(vals),
                columns='k N gamma_at_peak gain2 gain3 peak_risk_gap',peaks=rows)

def launch(mode,d,k,i,g):
    # Modes carry: only initial and first-packet code see the same bit.
    # two_local: same executable code but the two local bits are independent.
    # folded: one-sided or double-sided (depending on i) at late k.
    need(d>=2,(mode,d))
    n=7<<k
    baseline=mode in ('baseline','carry','two_local')
    if baseline:
        if mode=='baseline':coins=((1,1),);goal=g+F(1,2)
        elif mode=='carry':coins=tuple((b,b) for b in SIG);goal=1+g/2
        else:coins=tuple(product(SIG,repeat=2));goal=g/2
        counts=(n,0)
        need(k==0 and d==2,(k,d))
    else:
        need(mode=='folded',(mode,))
        coins=((1,1),)
        if k==0:
            need(i in (2,3,5),i)
            counts=(5,5) if i==3 else (n,i)
        else:
            counts=(3,n-2) if i==1 else (n,i)
            for c in counts:make(k,c)
        need((d==2 and counts[0]==n) or d==3,(d,counts))
        goal=min((3-F(i,n))/2,g*(3+F(i,n))/2)
    # Fixed role table. One action per actual midpoint; later code sees no coins.
    l=2 if d==2 else 6
    corners={(1,1):0,(1,-1):1,(-1,1):3 if d==2 else 4,(-1,-1):2}
    reports={j:(u,q) for (u,q),j in corners.items()}
    def initial(h,c,s0):
        if baseline:return 0 if h==s0 else 1 if h*c==1 else 2
        return 0 if h==c==1 else 1 if h==c==-1 else 2
    def packet(e,z,b,s1):
        if baseline:
            h,c=(s1,b) if e==0 else (-s1,-s1*sign(e==1))
        else:
            h,c=(-b,b) if e==2 else (sign(e==0),sign(e==0))
        return 0 if c*z<0 else 1 if h*z==1 else l
    def terminal(j,q):
        if j==0:f=F(counts[int(q<0)],n)
        else:f=F(int(j==1))
        return {corners[(u,q)]:p for u,p in ((1,f),(-1,1-f)) if p}
    def action(j):return sign(j!=0)
    use=[set() for _ in range(3)]
    cost=[0,0,0]
    results={}
    paths=0
    for h,c in product(SIG,repeat=2):
        mass=loss=F(0)
        for s0,s1 in coins:
            e=initial(h,c,s0)
            for t,v,z,b,q in product(SIG,repeat=5):
                j=packet(e,z,b,s1)
                a=action(j)
                s=v*(F(1,2)+F(t*c*a,4))
                p=F(1,4*len(coins))*(1+F(z*t,2))/2*(1+b*c*g)/2
                for out,eta in terminal(j,q).items():
                    prob=p*(1+q*s)/2*eta
                    need(prob>0,(mode,prob));mass+=prob
                    u,vv=reports[out]
                    need(vv==q,out)
                    loss+=prob*(abs(h*t-u)+4*abs(v-vv))/10
                    for idx,(src,dst) in enumerate(((0,e),(e,j),(j,out))):
                        need(0<=dst<1<<d,dst)
                        use[idx].add(dst)
                        cost[idx]=max(cost[idx],degree(src,dst))
                    paths+=1
        need(mass==1,mass)
        results[str((h,c))]=6-20*loss
    need(max(cost)<=1,cost)
    need(all(len(x)<=limit for x,limit in zip(use,(3,3,4))),use)
    need(min(results.values())==goal,(mode,counts,g,goal,results))
    if mode in ('carry','two_local'):need(len(set(results.values()))==1,results)
    return dict(mode=mode,d=d,k=k,level_numerator=i,q_counts=counts,gamma=str(g),
        gains={a:str(b) for a,b in results.items()},guarantee=str(goal),risk=str((6-goal)/20),
        words=[sorted(x) for x in use],flips=cost,integrated_branches=paths)

def candidates():
    rows=[]
    for g in map(F,['0','1/2','2/3','7/10','3/4','18/23','63/64']):
        for mode in ('carry','two_local','baseline'):rows.append(launch(mode,2,0,None,g))
        for i in (2,3,5):rows.append(launch('folded',3 if i==3 else 2,0,i,g))
    for k in range(1,4):
        n=7<<k
        for i in range(1,n-1):
            # Exercise each valid late middle value at its balancing gamma.
            gamma=F(3*n-i,3*n+i)
            row=launch('folded',3 if i==1 else 2,k,i,gamma)
            need(F(row['guarantee'])==3*gamma/(1+gamma),row)
            rows.append(row)
    for k in range(4,9):
        n=7<<k
        for i in (1,2,n-2):
            rows.append(launch('folded',3 if i==1 else 2,k,i,F(3*n-i,3*n+i)))
    return dict(programs=len(rows),physical_events=sum(x['integrated_branches'] for x in rows),
        anchor=[x for x in rows if x['gamma']=='3/4'],first_new_peak=[
            x for x in rows if x['gamma']=='41/43'])

def geometry():
    checks=[]
    for d in range(2,6):
        v=range(1<<d)
        ns=[{j}|{j^(1<<i) for i in range(d)} for j in v]
        triples=0
        for roles in combinations(v,3):
            homes=[p for p in v if set(roles)<=ns[p]]
            need(len(homes)<=1,(d,roles,homes));triples+=1
        checks.append([d,triples])
    return checks

def convex_checks():
    # Exhaust all ordered z-branch actions for the grid u=(-1,m,+1).
    # Scores exclude the nonnegative penalties.
    u=0;w=0;z=0
    for g in sorted({F(i,j) for j in range(1,21) for i in range(j)}):
        a=(1+g)/2;b=(1-g)/2
        for r in range(8):
            x=F(r,14);y=1-x
            rows=((1,F(1)),(-1,1-2*x),(1,F(-1)))
            P=a*(1-x);Q=b*(1+x)
            best=[[],[]]
            for ((ap,rp),(am,rm)) in product(rows,repeat=2):
                U=(rp-rm)/2;D=F(ap-am,2)
                wp=U+D;wm=U-D
                best[0].append(P*a*(wp-1)+Q*b*(wm-1))
                best[1].append(P*b*(wp-1)+Q*a*(wm-1))
                if g>=F(2,3) and min(x,y)>g/2:
                    need(U+g*D<=g+x and U-g*D<=g+y,(g,x,U,D))
                u+=1
            top=sum(max(a) for a in best)
            need(top==max(0,g*x*(1-x)-2*b*b),(g,x,best))
            need(top<=(1-g*x)*(max(F(1),g+F(1,2))-1),(g,x,top))
            for pair in combinations(rows,2):
                for h in SIG:
                    branch=list(product(pair,repeat=2))
                    total=sum(max(h*(rp-rm)/2+c*F(ap-am,2) for (ap,rp),(am,rm) in branch) for c in SIG)
                    need(total<=2,(pair,h,total));z+=1
            if g>=F(2,3) and min(x,y)>g/2:
                upper=[2+2+x+y,2*(g+x+y)+2,2*g*(1+x)+2*(1+y),2*g*(1+y)+2*(1+x)]
                need(max(upper)<=4+2*g,(g,x,upper));w+=1
    return dict(local_vertices=u,two_successor_scores=z,carried_prior_checks=w)

if __name__=='__main__':
    print(json.dumps(dict(geometry=geometry(),fold=spectra(),curves=curves(),
        action_bounds=convex_checks(),actual=candidates()),indent=2,sort_keys=True))

