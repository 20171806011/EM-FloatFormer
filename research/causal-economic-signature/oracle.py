"""Exact CPU audit independent of the Lean files. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from collections import Counter
from functools import cache
import json

if not __debug__:
    raise RuntimeError("assertions required")

Z=F(0)
ONE=F(1)
HALF=F(1,2)
QUARTER=F(1,4)


def risk(p):
    return (1-p)*p*p+p*(1-p)*(1-p)


# Full depth-two trees: 2 paid actions per non-leaf and 2 receipts per action.
# A node is (current mean, ((q_of_0, (child0,child1)),...)).
# No immutable-bit assumption here: this stresses negative and zero gross gains.
def submarkets():
    rates=(QUARTER,HALF,1-QUARTER)
    def plan(m,pairs,q):
        return (m,tuple((q,tuple((p,()) for p in pair)) for pair in pairs))
    for a,b,q in product(rates,rates,(QUARTER,1-QUARTER)):
        bright=plan(HALF,((Z,ONE),(QUARTER,1-QUARTER)),q)
        soft=plan(HALF,((QUARTER,1-QUARTER),(HALF,HALF)),q)
        dormant=plan(QUARTER,((HALF,HALF),(QUARTER,QUARTER)),q)
        varying=plan(HALF,((Z,HALF),(QUARTER,1-QUARTER)),q)
        for name,p,c,d in [
            ("two_live",HALF,bright,soft),("zero_parent",Z,bright,bright),
            ("negative_parent",Z,soft,soft),("dead_children",HALF,dormant,dormant),
            ("mixed",HALF,bright,dormant),("child_cap",HALF,varying,varying)]:
            yield name,(p,((a,(c,d)),(b,(d,c))))


@cache
def zero(t):
    return tuple((Z,tuple(zero(z) for z in kids)) for q,kids in t[1])


@cache
def bills(t,P):
    """All action plans below this starting node. Forecast if stopping is the
    unique Bayes forecast: within each family it is identical at each word."""
    rows=[risk(t[0])]
    for (q,kids),(charge,tails) in zip(t[1],P,strict=True):
        assert 0<q<1 and charge>=0
        costs=[bills(k,v) for k,v in zip(kids,tails,strict=True)]
        rows.extend(charge+q*x+(1-q)*y for x,y in product(*costs))
    return tuple(rows)


@cache
def winners(t,P):
    values=bills(t,P)
    v=min(values)
    return sum(1<<i for i,x in enumerate(values) if x==v)


def buyfloor(t,P,a):
    costs=bills(t,P)
    size=(len(costs)-1)//2
    return min(costs[1+size*a:1+size*(a+1)])


@cache
def maximum(t):
    return risk(t[0])-min(bills(t,zero(t)))


@cache
def economic(t):
    data=[]
    for a,(q,kids) in enumerate(t[1]):
        limit=max(Z,risk(t[0])-buyfloor(t,zero(t),a))
        needed=tuple(w if limit and maximum(z) else Z for w,z in zip((q,1-q),kids))
        data.append((limit,needed,tuple(economic(k) for k in kids)))
    return t[0],tuple(data)


@cache
def compiled(E,P):
    values=[Z]
    for (b,probs,kids),(c,tails) in zip(E[1],P,strict=True):
        adjustment=Z
        for w,z,Q in zip(probs,kids,tails,strict=True):
            room=max([Z]+[r[0] for r in z[1]])
            adjustment+=w*(room-compiled(z,Q))
        values.append(b-c-adjustment)
    return max(values)


def quote(t,a,fee,o=None,bump=Z):
    tariff=[]
    for j,(v,tail) in enumerate(zero(t)):
        offer=[]
        for i,node in enumerate(tail):
            offer.append(tuple((bump if i==o else Z,nexts) for _,nexts in node))
        tariff.append((fee if j==a else ONE,tuple(offer)))
    return tuple(tariff)


@cache
def finite_trials(x,y):
    if x[0]!=y[0]:
        return False
    if not x[1]:
        return True
    ok=True
    for a,((_,xc),(_,yc)) in enumerate(zip(x[1],y[1],strict=True)):
        for u,v in zip(xc,yc,strict=True):
            ok &= finite_trials(u,v)
        lim=max(Z,risk(x[0])-buyfloor(x,zero(x),a))
        tests=[(None,Z)]+[(i,min(lim,maximum(u))/2) for i,u in enumerate(xc)]
        for i,tax in tests:
            probe=quote(x,a,Z,i,tax)
            mid=sum(max(Z,risk(t[0])-buyfloor(t,probe,a)) for t in (x,y))/2
            P=quote(x,a,mid,i,tax)
            ok &= bool(winners(x,P)&winners(y,P))
    return ok


def check_submarkets():
    families={}
    for name,t in submarkets():
        families.setdefault(name,[]).append(t)
    report={}
    for name,ts in families.items():
        assert all(len(bills(t,zero(t)))==19 for t in ts)
        for a,b in combinations_with_replacement(ts,2):
            assert finite_trials(a,b)==(economic(a)==economic(b))
        N=0
        active_ties=0
        # Additional off-basis prices, on genuine complete two-action programs.
        for ca,cb in product((Z,F(1,8),QUARTER,ONE),repeat=2):
            for bump_at in (None,)+tuple(product((0,1),repeat=2)):
                P=tuple((c,tuple(tuple((F(1,7) if bump_at==(j,i) else Z,nexts)
                              for _,nexts in node) for i,node in enumerate(tail)))
                          for j,(c,(_,tail)) in enumerate(zip((ca,cb),zero(ts[0]))))
                masks={}
                for t in ts:
                    v=bills(t,P)
                    mask=winners(t,P)
                    E=economic(t)
                    assert risk(t[0])-min(v)==compiled(E,P)
                    active_ties+=int((mask & 1)!=0 and mask!=1)
                    masks[E]=masks.get(E,mask)&mask
                    N+=1
                assert all(masks.values())
        report[name]=dict(histories=len(ts),profiles=len({economic(t) for t in ts}),
                          pairs=len(ts)*(len(ts)+1)//2,plans_per_history=19,
                          off_basis_value_checks=N,stop_purchase_ties=active_ties)
    assert report["zero_parent"]["profiles"]==report["negative_parent"]["profiles"]==1
    assert report["dead_children"]["profiles"]==1 and report["two_live"]["profiles"]==9
    return report

# Packet example. Generate Y first, then draw a two-component receipt given Y.
CELLS=list(product(range(3),repeat=2))
SLOPE=(1,-2,1)
CENTER=CELLS.index((1,1))


@cache
def packet(t):
    assert -1<=t<=1
    p=[F(3*i+j+1,10) for i,j in CELLS]
    w=[F(5+t*SLOPE[i]*SLOPE[j],45) for i,j in CELLS]
    channels=[[2*v*(f if y else 1-f) for v,f in zip(w,p)] for y in (0,1)]
    assert all(sum(c)==1 and min(c)>0 for c in channels)
    raw=tuple((HALF*x,HALF*y) for x,y in zip(*channels))
    assert [y/(x+y) for x,y in raw]==p and len(set(p))==9
    assert [x+y for x,y in raw]==w
    return raw


def projection(t,k):
    return tuple(sum(row[y] for cell,row in zip(CELLS,packet(t)) if cell[k]==i)
                 for i in range(3) for y in (0,1))


@cache
def account(t,call,local):
    # Parent stop or pay first quote and choose any subset for the live reference.
    # Extra terminal reports other than the common posterior can be discarded.
    rows=[]
    for i,(x,y) in enumerate(packet(t)):
        f=y/(x+y)
        skip=x*f*f+y*(1-f)*(1-f)
        live=(x+y)*(local if i==CENTER else 0)
        # Independent verification using all 9 possible reference tags:
        # the center tag means Y=1, the eight others split Y=0 uniformly.
        tags=[(x/8,Z)]*9
        tags[CENTER]=(Z,y)
        assert all(a+b>0 and (b/(a+b)) in (Z,ONE) for a,b in tags)
        assert sum((a+b)*risk(b/(a+b)) for a,b in tags)==0
        rows.append((skip,live))
    return (QUARTER,)+tuple(call+sum(row[(mask>>i)&1] for i,row in enumerate(rows))
                             for mask in range(512))


def packet_checks():
    ts=[F(t,2) for t in range(-2,3)]
    short={}
    for t in ts:
        for k in (0,1):
            assert projection(t,k)==projection(Z,k)
        short[t]=account(t,Z,Z)[1]
        assert short[t]==F(11,60)
    assert len({packet(t) for t in ts})==len(ts)
    # Binary alphabet lower check on scalar rows: total and first moment determine weights.
    axes=0
    for p,q in product((F(j,10) for j in range(1,10)),repeat=2):
        if p==q:
            continue
        values={(a+b,a*p+b*q) for a,b in product(range(1,10),repeat=2)}
        assert len(values)==81
        axes+=len(values)
    x,y=(account(F(t),F(17,72),F(1,8)) for t in (1,-1))
    assert len(x)==len(y)==513
    e=tuple((a-min(x),b-min(y)) for a,b in zip(x,y))
    pure=min(max(u) for u in e)
    lp_lower=min((a+b)/2 for a,b in e)
    # A fair coin between stop and the policy that buys at all receipts.
    pay=tuple((a+b)/2 for a,b in zip(e[0],e[-1]))
    assert pure==F(1,90) and lp_lower==F(1,180) and pay==(lp_lower,lp_lower)
    return dict(parameters=list(map(str,ts)),mean_Brier_after_packet=str(short[Z]),
                two_row_small_checks=axes,plans=len(e),
                individual_optima=[str(min(x)),str(min(y))],
                pure_regret=str(pure),half_sum_lower=str(lp_lower),fair_pay=list(map(str,pay)))


# Exact cover from actual late challenges, *not* the capacity formula.
@cache
def deletion_tests(d,b):
    masks=range(1<<d)
    universe=(1<<d)-1
    tests=[z for z in masks if z.bit_count()<=d-b-1]
    goods=[]
    for omitted in masks:
        feasible=True
        for deleted in tests:
            common=universe
            for i in range(d):
                if (omitted>>i)&1:
                    common&=universe^(1<<i)
            common&=universe^deleted
            if not common:
                feasible=False
                break
        assert feasible==(omitted.bit_count()<=b)
        if feasible:
            goods.append(omitted)
    return tests,goods


def integral_cover(H,offers):
    # Memoized pivot branching on actual service masks.
    all_rows=(1<<len(H))-1
    maximal=[u for u in offers if u and not any(u!=v and not u&~v for v in offers)]
    @cache
    def need(rows):
        if not rows:
            return 0
        pivot=rows&-rows
        return 1+min(need(rows&~u) for u in maximal if u&pivot)
    return need(all_rows),len(maximal),need.cache_info().currsize


def split_values(H,goods,labels,live):
    offers=set()
    for g in (labels if live else [None]):
        for om in goods:
            offers.add(sum(1<<k for k,(j,i) in enumerate(H)
                           if (g is None or j==g) and om&(1<<i)))
    return integral_cover(H,offers)


def archive(g,b):
    d=g*b
    labels=[F(2*i-(g-1),g-1) for i in range(g)]
    dense=list(product(labels,range(d)))
    sparse=[(labels[i//b],i) for i in range(d)]
    for j in (0,1):
        assert Counter(x[j] for x in dense)==Counter(x[j] for x in sparse for _ in labels)
    # Across all pairs, the direct program table with a pulsed center and
    # each pair's threshold midpoint gives disjoint optimal choices.
    for t,u in combinations_with_replacement(labels,2):
        if t==u:
            continue
        a=min(account(t,Z,F(1,8))[1:])
        b0=min(account(u,Z,F(1,8))[1:])
        quote=QUARTER-(a+b0)/2
        assert (a+quote-QUARTER)*(b0+quote-QUARTER)<0
        assert account(t,Z,Z)[1]==account(u,Z,Z)[1]
    tests,goods=deletion_tests(d,b)
    answers={}
    for name,H in [("dense",dense),("sparse",sparse)]:
        old=split_values(H,goods,labels,False)
        new=split_values(H,goods,labels,True)
        assert old[0]==g and new[0]==(g*g if name=="dense" else g)
        answers[name]=dict(histories=len(H),width=[old[0],new[0]],
                           maximal_service_sets=[old[1],new[1]],
                           dp_states=[old[2],new[2]])
    return dict(classes=g,block=b,addresses=d,deletion_tests=len(tests),
                witness_subsets=1<<d,counts=answers)


def main():
    output=dict(markets=check_submarkets(),packet=packet_checks(),
                archives=[archive(g,b) for g,b in ((2,2),(2,3),(3,2),(4,2))])
    print(json.dumps(output,sort_keys=True,indent=2))


if __name__=="__main__":
    main()
