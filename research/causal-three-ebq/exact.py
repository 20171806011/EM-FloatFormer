"""Exact finite menu, physical kernel, and all 2-by-2-by-2 deterministic schedules."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
import json

H=tuple(range(3))
A=tuple(range(5))
B=(0,1)
S=(-1,1)
Q=S
Z=('100111','011100','001011','001110','011001')
AA=('A','B','C','D','E')
HARD=(0,0,0,1,1)
EASY=(0,1,1,0,0)
def check(ok):
    if not ok:raise ArithmeticError('three-cut certificate failed')
def active(a,h,b):
    return int(Z[a][2*h+b])
def armname(a):
    return ''.join(AA[i] for i in a)
def drive4(a,h,k):
    return 3*active(a,h,k)-active(a,h,1-k)

def menus():
    supp=[{i for i,v in enumerate(row) if v=='1'} for row in Z]
    for s,t in combinations(supp,2):check(bool(s-t) and bool(t-s))
    deg=[]
    for b in (HARD,EASY):
        counts=sorted((b[i],len(supp[i])) for i in A)
        loads=[[sum(active(a,h,t) for a in A if b[a]==i) for i in B] for h,t in product(H,B)]
        deg.append(dict(counts=counts,loads=loads))
    check(deg[0]==deg[1])
    check(max(map(len,supp))==4)
    return deg[0]

def physical():
    # Integer denominator of each joint atom (X,Y,k,b,t)|h,a is 8*4*8.
    # First likelihood 3/4 or 1/4, second between 1/8 and 7/8.
    posterior_checks=paths=0
    full=[]
    for colors in (HARD,EASY):
        hidden_arm=Counter()
        for h,a,b,t in product(H,A,B,S):
            joint=[]
            for x,y,k in product(S,S,B):
                p=(3 if k==b else 1)
                u=4+t*drive4(a,h,k)*(x,y)[colors[a]]
                check(1<=u<=7)
                joint.append((p*u,x,y))
                hidden_arm[h,x,y,k,b,t,colors[a]]+=p*u
                paths+=1
            total=sum(w for w,_,_ in joint)
            check(total==64)
            for q in Q:
                m1=sum(w*(x+q*y) for w,x,y in joint)
                m2=sum(w*(x+q*y)**2 for w,x,y in joint)
                check(2*m1==active(a,h,b)*(1,q)[colors[a]]*t*total)
                check(m2==2*total)
                check(F(m2,total)-F(m1,total)**2==2-F(active(a,h,b),4))
                posterior_checks+=1
        full.append(hidden_arm)
    check(full[0]==full[1])
    return dict(paths=paths,posteriors=posterior_checks,
                hidden_arm_equal_atoms=len(full[0]),denominator=8*4*8*5)

def pareto(colors):
    out=Counter()
    words={i:tuple(t*(1,q)[i] for t,q in product(S,Q)) for i in B}
    check(len(set(words.values()))==2)
    for g in product(A,repeat=6):
        if not all(active(a,k//2,k%2) for k,a in enumerate(g)):continue
        pre={g[2*i:2*i+2] for i in H}
        mid={(a,words[colors[a]]) for a in g}
        last={tuple(t*(1,q)[colors[a]] for q in Q) for t,a in product(S,g)}
        key=(len(pre),len(mid),len(last))
        check(len(mid)==len(set(g)) and len(last)==2*len(set(colors[a] for a in g)))
        out[key]+=1
    front=[x for x in out if not any(x!=y and all(u<=v for u,v in zip(y,x)) for y in out)]
    projections={str((i,j)):sorted({(x[i],x[j]) for x in out
              if not any(y[i]<=x[i] and y[j]<=x[j] and (y[i]<x[i] or y[j]<x[j]) for y in out)})
              for i,j in combinations(range(3),2)}
    return dict(raw=5**6,valid=sum(out.values()),frontier=sorted(front),projections=projections,
                size_histogram={str(t):out[t] for t in sorted(out)})

def mask(theta=3):
    # Focus history gets mass 14/48 under tilted tests; the two others 17/48.
    return [1 if theta==3 else (14 if h==theta else 17) for h in H]

def metrics(entries,weight):
    """Optimize the two real response vectors exactly by centering each occupied cell."""
    count=[0,0]
    acc=[[0,0],[0,0]]
    total=4*sum(weight)
    for h,yes,d,write in entries:
        for t,l in zip(S,write):
            count[l]+=weight[h]
            acc[l][d]+=weight[h]*t*yes
    check(sum(count)==total and all(a+b==0 for a,b in zip(*acc)))
    x,y=acc[0]
    n=count[0]
    num=x*x+y*y
    den=n*(total-n)
    if not den:check(num==0)
    # (1-gain)/4 = optimal risk.
    return num,den,n,x,y

def phi(p):return p/4-p*p/16
def all_schedules():
    masks=list(product(B,repeat=4))
    total=gold=opt=0
    m=Counter()
    badmin=None
    cross=zero_nonendpoint=0
    grouped={}
    centroids={}
    for e in product(B,repeat=3):
        misses=set()
        sol={}
        for f,c in product(masks,product(A,repeat=2)):
            slots=[f[2*e[h]+b] for h,b in product(H,B)]
            arms=[c[j] for j in slots]
            good_indices=[k for k,a in enumerate(arms) if active(a,k//2,k%2)]
            for w in masks:
                total+=1
                data=[(k//2,int(k in good_indices),HARD[a],w[2*j:2*j+2])
                          for k,(a,j) in enumerate(zip(arms,slots))]
                split=[int(u!=v) for _,_,_,(u,v) in data]
                counts=[sum(yes and s and d==i for s,(_,yes,d,_) in zip(split,data)) for i in B]
                num,den,n,x,y=metrics(data,mask())
                r=F(1,4)-(F(num,4*den) if den else 0)
                check(r>=F(11,144))
                opt+=int(r==F(11,144))
                event_f=(f[2*e[0]]==f[2*e[1]])
                event_c=all(not active(a,0,1) for a in c)
                if event_f and event_c:
                    check(len(good_indices)<=4)
                    cross+=1
                if max(counts)>=5:
                    gold+=1
                    check(len(good_indices)==5 and all(split) and HARD[c[0]]==HARD[c[1]])
                    i=(set(range(6))-set(good_indices)).pop()//2
                    misses.add(i)
                    m[i]+=1
                    if r==F(11,144):
                        check(n==6 and num==25)
                        for h,q in product(H,Q):
                            val=F()
                            for _,yes,d,write in data[2*h:2*h+2]:
                                for t,l in zip(S,write):
                                    v=F((x+q*y)*(-1 if l else 1),12)
                                    yhat=F(t*yes*(1,q)[d],2)
                                    val+=((v-yhat)**2+F(1-yes,4))/4
                            check(val==F(31 if h==i else 1,144))
                        sol[f,(c,w)]=i
                    if i==1: check(event_f and e[0]!=e[2])
                    if i==2: check(e[0]!=e[1])
                    if i==0 and e[1]==e[2]:check(event_c)
                    for j in H:
                        wx=mask(j)
                        num1,den1,n1,_,_=metrics(data,wx)
                        check(n1==96 and num1<=(96-wx[i])**2)
                        check(F(1,4)-F(num1,4*den1)>=phi(F(wx[i],48)))
                else:
                    check(9*num<=5*den and r>=F(1,9))
                    badmin=r if badmin is None else min(badmin,r)
                    if all(split):
                        check(n==6 and abs(x)<=4 and abs(y)<=4 and abs(x)+abs(y)<=6)
                    else:
                        s=sum(split)
                        if s==0:
                            check(num==0)
                            zero_nonendpoint+=int(0<n<12)
                        else:
                            check(n in (s,12-s) and num<=min(s*s,16))
        grouped[''.join(map(str,e))]=sorted(misses)
        if 1 in misses and 2 in misses:check(e[1]==e[2])
        # If a rectangular support sees three different misses, one witness
        # for each miss still lies inside and thus all nine cross-combinations do.
        tested=0
        for triple in product(*(tuple(pair for pair,i in sol.items() if i==k) for k in H)):
            check(any((left,right) not in sol for left,_ in triple for _,right in triple))
            tested+=1
        centroids[''.join(map(str,e))]=dict(count=len(sol),triples=tested)
    check(total==51200 and sum(m.values())==gold and opt==sum(row["count"] for row in centroids.values()))
    return dict(total=total,gold=gold,centroids=centroids,gold_by_miss=dict(sorted(m.items())),
                optimal_centroid_count=opt,ordinary_min=str(badmin),
                crossed=cross,unsplit_interior=zero_nonendpoint,possible_misses_by_encoding=grouped)

def seam(right):
    rows=[]
    for k in H:
        e=((0,1,1) if right else ((0,0,1) if k==1 else (0,1,0)))
        f=((0,0,1,0),(0,1,0,0),(0,1,1,0))[k]
        c=(0,2) if right and k==0 else (0,1)
        arms=tuple(c[f[2*e[h]+b]] for h,b in product(H,B))
        check(all(HARD[a]==0 for a in arms))
        expected=[]
        for h,q in product(H,Q):
            # Directly integrate the original latent distribution, not the slope reduction.
            val=F()
            for x,y,r,b,t in product(S,S,B,B,S):
                a=arms[2*h+b]
                numer=(3 if r==b else 1)*(4+t*drive4(a,h,r)*x)
                val+=F(numer,256)*(F(5*t,12)-(x+q*y))**2
            expected.append(val-F(7,4))
            check(expected[-1]==F(31 if h==k else 1,144))
        rows.append(dict(index=k,arms=armname(arms),per_hq=list(map(str,expected))))
    for j in range(6):check(sum(F(item['per_hq'][j]) for item in rows)/3==F(11,144))
    return rows

def local():
    public=phi(F(1,3))
    limit=public+F(1,1024)
    a,b=phi(F(7,24)),phi(F(17,48))
    check(F(7,8)*F(1,9)>b>a)
    ub=(limit-public)/(F(1,9)-public)
    lb=(b-limit)/(b-a)
    check(ub==F(9,320) and lb>F(1,4) and lb*lb>ub)
    return dict(public=str(public),limit=str(limit),low=str(a),high=str(b),
                bad_max=str(ub),each_miss_min=str(lb),cross_min=str(lb*lb))

def private_plus_common():
    out={}
    for right in (False,True):
        # One shared biased bit determines the two maps owning that seam;
        # only f uses a local fair bit. Check without conditioning final forecasts on seeds.
        avg=[F() for _ in range(6)]
        rows=[]
        for atom,p in ((0,F(1,3)),(1,F(2,3))):
            e=((0,1,1) if right else ((0,0,1) if atom==0 else (0,1,0)))
            c=((0,2) if right and atom==0 else (0,1))
            misses=[]
            for private in B:
                k=(0 if atom==0 else 1+private) if right else (1 if atom==0 else 2*private)
                f=((0,0,1,0),(0,1,0,0),(0,1,1,0))[k]
                actions=tuple(c[f[2*e[h]+b]] for h,b in product(H,B))
                check(all(HARD[a]==0 for a in actions))
                check([j//2 for j,a in enumerate(actions) if not active(a,j//2,j%2)]==[k])
                misses.append(k)
                for j,(h,q) in enumerate(product(H,Q)):
                    val=F()
                    for x,y,r,b,t in product(S,S,B,B,S):
                        a=actions[2*h+b]
                        numer=(3 if r==b else 1)*(4+t*drive4(a,h,r)*x)
                        val+=F(numer,256)*(F(5*t,12)-(x+q*y))**2
                    avg[j]+=p*(val-F(7,4))/2
            rows.append(dict(p=str(p),miss_by_local_bit=misses))
        check(all(v==F(11,144) for v in avg))
        out['second' if right else 'first']=dict(shared=rows,per_hq=list(map(str,avg)))
    # No shared seed; h=1 has row BB, h=0,2 share row A(fair A/B).
    localvals=[]
    for h,q in product(H,Q):
        val=F()
        for x,y,r,b,t,k in product(S,S,B,B,S,B):
            a=1 if h==1 else k*b
            numer=(3 if r==b else 1)*(4+t*drive4(a,h,r)*x)
            val+=F(numer,512)*(F(3*t,8)-(x+q*y))**2
        localvals.append(val-F(7,4))
    check(max(localvals)==F(7,64))
    out['private_only_example']=list(map(str,localvals))
    return out

def main():
    hard=pareto(HARD)
    easy=pareto(EASY)
    check(hard['frontier']==[(2,2,4),(2,3,2),(3,2,2)] and easy['frontier']==[(2,2,2)])
    check(hard['projections']==easy['projections'])
    print(json.dumps(dict(menus=menus(),physical=physical(),hard=hard,easy=easy,
                          schedules=all_schedules(),private=local(),
                          first=seam(False),second=seam(True),seeds=private_plus_common()),indent=2,sort_keys=True))

if __name__=='__main__':main()

