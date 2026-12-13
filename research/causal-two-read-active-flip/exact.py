"""Exact CPU replay, no numerical libraries. Python >= 3.10."""
from itertools import permutations, product
from fractions import Fraction as F
from math import perm
import json

def check(flag,w):
    if not flag: raise ValueError(w)

def step(x,y):
    return (x^y).bit_count()<=1
def bit(x):
    return int(x==1)
def sign(x):
    return 1 if x else -1
def dist(x,y):
    return (x^y).bit_count()

sg=(-1,1)
def physical(n,mode):
    # Anchored roles E++ E-- EX / R L M / Rp Rn Lp Ln [special].
    words=range(1<<n)
    starts=[x for x in words if step(0,x)]
    E=list(permutations(starts,3))
    nears={v:[w for w in words if step(v,w)] for v in words}
    count=[0]*4
    valid=[]
    for r,l,m in permutations(words,3):
        e1=[(a,b,c) for a,b,c in E if
            step(a,r) and step(b,r) and step(c,l) and all(step(k,m) for k in (a,b,c))]
        tx=0
        for a,b in permutations(nears[r],2):
            if not step(m,a): continue
            for c,d in permutations(nears[l],2):
                if len({a,b,c,d})!=4:continue
                if mode=='five':
                    tx+=len(set(nears[m])-{a,b,c,d})
                    continue
                if not (step(m,b) and step(m,d)): continue
                if mode=='both' and not step(m,c):continue
                tx+=1
                if n==3 and mode=='both':
                    check((r^l)==7,(r,l,m,a,b,c,d))
                    for e in e1:
                        check(m==0 and set(e[:2])=={a,b} and e[2] in (c,d),e)
        unrestricted=perm(1<<n,5 if mode=='five' else 4)
        for k,v in enumerate((len(E)*unrestricted,len(E)*tx,len(e1)*unrestricted,len(e1)*tx)):
            count[k]+=v
        if e1 and tx: valid.append((r,l,m))
    return dict(width=n,role=mode,placements=count,
                strict_middle_triples=len(valid),first_strict_triple=valid[:1])

def scan_cube():
    rows=[physical(n,mode) for n in (2,3) for mode in ('one','both','five')]
    check(rows[0]['placements'][3]>0,rows[0])
    check(rows[1]['placements'][1]==rows[1]['placements'][3]==0,rows[1])
    check(rows[1]['placements'][0]>0 and rows[1]['placements'][2]>0,rows[1])
    check(rows[2]['placements']==[0]*4,rows[2])
    check(all(t['placements'][3]>0 for t in rows[3:]),rows)
    check(rows[4]['strict_middle_triples']==6 and rows[4]['placements'][3]==96,rows[4])
    dims=[]
    for n in range(1,9):
        words=range(1<<n)
        near={a:{a}|{a^(1<<j) for j in range(n)} for a in words}
        maxcommon=max(len(near[a]&near[b]) for a,b in permutations(words,2))
        check(maxcommon==2,(n,maxcommon))
        dims.append(maxcommon)
    return dict(order='first,last: **, *1, 1*, 11; initial always <=1',
                roles=rows,max_intersection_in_dims_1_to_8=dims)

def exact_masks():
    # Mask bits i*2 and i*2+1, in increasing t order of the two roots.
    # Quadratic coefficient fixes p=popcount/14 before testing three points.
    basis=[]
    for k,s in product((1,2,3),(-3,-1,1,3)):
        b=[4*(2*i+1)+k*v for i in range(7) for v in sg]
        coeff=[56**2+3*a*a+56*s*a for a in b]
        check(min(coeff)>0,coeff)
        basis.append(coeff)
    feasible=[]
    for mask in range(1<<14):
        p=mask.bit_count()
        residual=[14*((mask>>i)&1)-p for i in range(14)]
        if all(sum(w*r for w,r in zip(row,residual))==0 for row in basis):
            feasible.append((mask,F(p,14)))
    two=sum(3<<(2*i) for i in (1,5))
    check(feasible==[(0,F(0)),(two,F(2,7)),(16383-two,F(5,7)),(16383,F(1))],feasible)
    ss=set()
    narrow=set()
    for (a,u),(b,v) in product(feasible,repeat=2):
        if 1<u+v<2:
            ss.add(u+v-1)
            if a in (0,16383) or b in (0,16383):
                narrow.add(u+v-1)
    check(ss=={F(2,7),F(3,7),F(5,7)} and ss-narrow=={F(3,7)},ss)
    return dict(tested=16384,accepted=[(format(m,'014b'),str(p)) for m,p in feasible],
                wide_levels=list(map(str,sorted(ss))),narrow_levels=list(map(str,sorted(narrow))))

def prices(g):
    base=max(F(1),F(1,2)+g)
    unconstrained=max(F(1),3*g/(1+g))
    levels={i:min((3-F(i,7))/2,g*(3+F(i,7))/2) for i in (2,3,5)}
    small=max(base,levels[2],levels[5])
    wide=max(small,levels[3])
    check((small<wide)==(F(7,10)<g<F(18,23)),g)
    check(base<=small<=wide<=unconstrained,g)
    check((wide-small)<=F(1,28) and ((wide-small)==F(1,28))==(g==F(3,4)),g)
    if g>F(1,2):
        check((small==unconstrained)==(g in (F(8,13),F(19,23))),g)
        check((wide==unconstrained)==(g in (F(8,13),F(3,4),F(19,23))),g)
    return [str(k) for k in (g,base,small,wide,unconstrained)]

def curves():
    vals=sorted({F(k,n) for n in range(1,65) for k in range(n)})
    aux={F(0),F(1,2),F(7,12),F(8,13),F(9,14),F(7,10),F(3,4),
         F(7,9),F(18,23),F(19,23),F(6,7),F(63,64)}
    rows=[prices(g) for g in vals]
    return dict(checked_gamma=len(rows),columns='gamma,A,narrow,wide,B',
                examples=[r for r in rows if F(r[0]) in aux])

def fA(t):return (t+t**3)/2
def fB(t):return t*t
def quart(p,s):return 3*s**4-8*s**3+4*s**2+p*p

def interval_controls():
    records=[]
    for p in [F(2,7),F(3,7),F(5,7)]:
        # Find rational endpoints straddling the root. No approximate sampling used
        # to deduce that an interval simulates a given joint law.
        lo=max(F(k,100) for k in range(1,100) if F(k,100)**2>p and quart(p,F(k,100))>0)
        hi=F(1)
        check(quart(p,hi)<0,p)
        for _ in range(20):
            s=(lo+hi)/2
            a,b=(s-p/s)/2,(s+p/s)/2
            check(0<a<b<1 and fB(b)-fB(a)==p and fA(b)-fA(a)-p==p*quart(p,s)/(8*s**3),s)
            if quart(p,s)>0: lo=s
            else:hi=s
        check(quart(p,lo)>0>=quart(p,hi) and lo**2>p and hi<1,(lo,hi))
        records.append([str(p),str(lo),str(hi)])
    return dict(columns='p,rational_left,rational_right',root_brackets=records)

# The following are concrete *word* tables at the three cuts. One controller
# per scenario. No histories or runtime receipt identities enter the decoder.
def controller(name,g):
    lim2=(1,1,1)
    if name=='HC_one_bit':
        return (1,lim2,lambda h,c:bit(c),lambda e,z,b:bit(sign(e)*z),
            lambda j:sign(j),lambda j,q:{bit(q):F(1)},lambda t:(0,sign(t)),F(1))
    if name=='hold_h':
        return (2,lim2,lambda h,c:bit(h),lambda e,z,b:bit(sign(e)*z),
            lambda j:1,lambda j,q:{j+2*bit(-q):F(1)},
            lambda t:(sign(t%2),sign(t<2)),F(1))
    if name in ['HC_unrestricted','HC_parity','H_free_first']:
        if name=='HC_unrestricted':
            init=lambda h,c:2*bit(h)+bit(-c)
            first=lambda e,z,b:2*bit(sign(e//2)*z)+bit(-sign(e%2)*z)
            goal=F(2)
            bound=(2,1,1)
        elif name=='HC_parity':
            init=lambda h,c:bit(h*c)
            first=lambda e,z,b:2*bit(sign(e)*b*z)+bit(b*z)
            goal=2*g
            bound=lim2
        else:
            init=lambda h,c:bit(h)
            first=lambda e,z,b:2*bit(sign(e)*z)+bit(b*z)
            goal=1+g
            bound=(1,2,1)
        return 2,bound,init,first,lambda j:sign(j%2),lambda j,q:{2*(j//2)+bit(q):F(1)}, \
               lambda t:(sign(t//2),sign(t%2)),goal
    if name=='H_extra_alias':
        return (2,lim2,lambda h,c:bit(-h),lambda e,z,b:(2+e if b*z<0 else bit(sign(e)*z)),
            lambda j:sign(j<2),
            lambda j,q:{((2 if q==1 else 0) if j==0 else (1 if q==1 else 3)
                         if j==1 else (2 if q==1 else 3)):F(1)},
            lambda t:((1,-1),(-1,1),(1,1),(-1,-1))[t],F(1,2)+g)
    n=2
    budget=lim2
    raw=3*(1-g)/(1+g)
    level=F(0)
    if name=='HC_split_h':
        init=lambda h,c:0 if h==1 else (1 if h*c==1 else 2)
        estimate=lambda e,b:(1,b) if e==0 else (-1,sign(e==2))
        goal=F(1,2)+g
    elif name=='H_3_free_first':
        init=lambda h,c:bit(-h)
        estimate=lambda e,b:(-sign(e),b)
        goal=F(1,2)+g
        budget=(1,2,1)
    elif name=='HC_product_3':
        init=lambda h,c:1 if h*c==1 else 2
        estimate=lambda e,b:(sign(e==1)*b,b)
        goal=3*g/2
    else:
        init=lambda h,c:0 if h==c==1 else 1 if h==c==-1 else 2
        estimate=lambda e,b:(-b,b) if e==2 else (-sign(e),-sign(e))
        if name in ('Q5','X4_interval'):
            check(0<raw<1,g)
            level=raw
        else:
            level={'F2':F(2,7),'F5':F(5,7),'F3_free_last':F(3,7),'F3_wide':F(3,7)}[name]
        goal=min((3-level)/2,g*(3+level)/2)
        if name in ('Q5','F3_wide'): n=3
        if name=='F3_free_last':budget=(1,1,2)
    l=2 if n==2 else 6
    def first(e,z,b):
        h,c=estimate(e,b)
        if c*z<0:return 0
        return 1 if h*z==1 else l
    act=lambda j:sign(j!=0)
    corners={(1,1):0,(1,-1):1,(-1,1):3 if n==2 else 4,
             (-1,-1):6 if name=='Q5' else 2}
    table={v:k for k,v in corners.items()}
    if name=='Q5':table[2]=(2*level-1,-1)
    def last(j,q):
        if j!=0:return {corners[(sign(j==1),q)]:F(1)}
        if name=='Q5':return {0 if q==1 else 2:F(1)}
        # The simulated probabilities are integrated joint masses given q;
        # a deterministic amplitude set implements them, not a private RNG.
        p=F(5,7) if name in ('F3_free_last','F3_wide') else F(1) if q==1 else level
        return {corners[(u,q)]:v for u,v in ((1,p),(-1,1-p)) if v}
    return n,budget,init,first,act,last,table.__getitem__,goal

def actual(name,g):
    n,budget,init,first,act,last,decode,goal=controller(name,g)
    use=[set() for _ in range(3)]
    cost=[0,0,0]
    issues={}
    count=0
    for h,c in product(sg,repeat=2):
        mass=loss=F(0)
        for t,v,z,b,q in product(sg,repeat=5):
            e=init(h,c)
            j=first(e,z,b)
            a=act(j)
            chance=F(1,4)*(1+F(t*z,2))/2*(1+g*b*c)/2
            s=v*(F(1,2)+F(c*a*t,4))
            amp=last(j,q)
            check(sum(amp.values())==1 and min(amp.values())>0,name)
            for d,w in amp.items():
                u,f=decode(d)
                check(-1<=u<=1 and f==q and a in sg,(name,d,u,f,q))
                pro=chance*(1+q*s)/2*w
                check(pro>0,pro)
                mass+=pro
                loss+=pro*(abs(h*t-u)+4*abs(v-f))/10
                for k,(old,new) in enumerate(((0,e),(e,j),(j,d))):
                    check(0<=new<2**n,new)
                    use[k].add(new)
                    cost[k]=max(cost[k],dist(old,new))
                count+=1
        check(mass==1,mass)
        issues[f'{h},{c}']=6-20*loss
    check(all(u<=b for u,b in zip(cost,budget)),(name,cost,budget))
    check(min(issues.values())==goal,(name,g,issues,goal))
    return count,dict(name=name,width=n,max_changes=cost,words=[sorted(u) for u in use],
                      gains={k:str(v) for k,v in issues.items()},guarantee=str(goal))

def collection():
    static=['HC_one_bit','hold_h','HC_unrestricted','HC_parity','H_free_first',
            'H_extra_alias','HC_split_h','H_3_free_first','HC_product_3','F2','F5',
            'F3_free_last','F3_wide']
    gammas=tuple(map(F,['0','1/2','7/12','8/13','7/10','3/4','18/23','19/23','63/64']))
    records=[]
    count=0
    for g in gammas:
        for name in static+(['Q5','X4_interval'] if g>F(1,2) else []):
            n,record=actual(name,g)
            count+=n
            if g==F(3,4):records.append(record)
    return dict(gammas=list(map(str,gammas)),physical_events=count,
                programs=len(static)*len(gammas)+2*sum(g>F(1,2) for g in gammas),
                details_at_3_over_4=records)

if __name__=='__main__':
    print(json.dumps(dict(geometry=scan_cube(),fold=exact_masks(),curves=curves(),
        intervals=interval_controls(),actual=collection()),indent=2,sort_keys=True))

