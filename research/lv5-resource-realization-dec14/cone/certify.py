"""Exact primal/dual certificates for the appendix. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
import json


def variance(p):
    return p*(1-p)/(1-2*p)**2


def check(name, X, n, tag, noise, slope, offset, switch, flip, T, prior=None):
    """Unnormalized primal fluxes: after division by prior-average credit,
    the prior-average credit is one.
    The common weight drift and the nonlocal replacement flux are both zero
    in these witnesses, but all nonlocal dual inequalities are checked."""
    nested_case=prior is not None
    if prior is None:
        prior=[Q(1,len(X))]*len(X)
    assert min(prior)>0 and sum(prior)==1
    def E(f):
        return sum(q*f(x) for x,q in zip(X,prior))
    w = Q(1,n)
    J = range(n)
    U = (0,1)
    reports = list(product(J,U))
    elements = [(j,a,k,b) for j,a,k,b in product(J,U,J,U) if j!=k]
    for j,k in combinations(J,2):
        assert len({(x[j],x[k]) for x in X}) == (3 if nested_case else 4)
    for j in J:
        assert E(lambda x:offset(x,j)) == 0
    def mean_score(x,j,b):
        return offset(x,j) + slope(x,j)*(b!=x[j])
    for j,k in product(reports,repeat=2):
        # Minimum over every deterministic sender, for this decoder pair.
        assert E(lambda x:min(mean_score(x,*j),mean_score(x,*k))) >= 0
    active = 0
    for j,a,k,b in elements:
        mass = switch(j,a,k,b)
        assert mass >= 0
        dual_slack = E(lambda x:(mean_score(x,k,b) - offset(x,j) - 1)*(x[j]==a))
        assert dual_slack >= 0 and mass*dual_slack == 0
        active += mass>0
    costs,credits = {},{}
    for x in X:
        D = {r:Q() for r in reports}
        F = {}
        S = {}
        tau = Q()
        def send(j,b,r):
            p = noise(x,j)
            for y in U:
                D[j,y] += r * (p if b!=y else 1-p)
        for j in J:
            p = noise(x,j)
            assert 0 < p < Q(1,2)
            for y in U:
                F[j,y] = w*(p if x[j]!=y else 1-p)
                S[j,y] = offset(x,j)+slope(x,j)*((y!=x[j])-p)/(1-2*p)
            t = flip(x,j)
            assert t>=0 and slope(x,j)>=tag
            assert t*(slope(x,j)-tag)==0
            send(j,1-x[j],t)
            send(j,x[j],-t)
            tau += tag*t
        for j,a,k,b in elements:
            if x[j]==a:
                t = switch(j,a,k,b)
                send(j,a,-t)
                send(k,b,t)
                tau+=t
        # Exact physical channel tangent, not just a scalar match.
        assert all(D[r]==F[r]*S[r] for r in reports)
        assert sum(F.values())==1 and sum(D.values())==0
        costs[x]=sum(F[r]*S[r]**2 for r in reports)
        credits[x]=tau
        assert costs[x]==2*tau-T and tau>0
    assert E(lambda x:costs[x])==E(lambda x:credits[x])==T
    if nested_case:
        assert max(costs.values())>T>min(costs.values())
    else:
        assert min(credits.values())==max(credits.values())==T
    return dict(name=name, addresses=n, records=len(X), T=str(T),
                costs=sorted(str(v) for v in set(costs.values())),
                credits=sorted(str(v) for v in set(credits.values())),
                active_switches=active, checked_switches=len(elements),
                decoder_pairs=len(reports)**2, sender_maps_per_pair=2**len(X),
                physical_equalities=2*n*len(X))


def quality(pH,pL,keep):
    H,L = variance(pH),variance(pL)
    assert H>3*L
    TK,TR=(H+9*L)/2,8*H*L/(H+L)
    assert TK>TR and 2*(H+L)*(TK-TR)==(H-3*L)**2
    T=TK if keep else TR
    def slope(x,j):
        if keep:
            return Q(1) if x[2]==j else Q(3)
        return 4*(L if x[2]==j else H)/(H+L)
    return check("quality-"+("keep" if keep else "reset")+f"({pH},{pL})",
                 list(product((0,1),repeat=3)),2,int(keep),
                 lambda x,j:pH if x[2]==j else pL, slope,
                 lambda x,j:Q(),
                 lambda j,a,k,b:3*L/2 if keep else T/4,
                 lambda x,j: (H-3*L)/2 if keep and x[2]==j else Q(),T)


def sparse(n,p):
    X = [tuple(int(i in pair) for i in range(n)) for pair in combinations(range(n),2)]
    assert all(sum(x)==2 for x in X) and n>4
    v,A,B = variance(p),Q(n,2),Q(n,n-3)
    T = Q(n-2,2*n*n)+v*(Q(n,2)+Q(n*(n-2),(n-3)**2))
    u = v*A-v*B/(n-3)-Q(1,2*n)
    r = (n-1)*v*B/(n-3)
    s = u+r+Q(n-1,2*n)
    modes={(0,0):u,(0,1):r,(1,0):s,(1,1):Q()}
    return check(f"weight-two({n},{p})",X,n,1,lambda x,j:p,
                 lambda x,j:A if x[j] else B,
                 lambda x,j:-Q(n-2,2*n) if x[j] else Q(1,n),
                 lambda j,a,k,b:modes[a,b]/(n*(n-1)),lambda x,j:Q(),T)


def nested():
    X=[(0,0),(1,0),(1,1)]
    mu=[Q(1,4),Q(1,2),Q(1,4)]
    def kind(x,j):
        return "M" if x==(1,0) else ("U" if x[j]==j else "C")
    def lab(x,j):
        return {"M":Q(),"U":-Q(1,2),"C":Q(1,2)}[kind(x,j)]
    def gain(x,j):
        return {"M":Q(2),"U":Q(4),"C":Q(1)}[kind(x,j)]
    def noise(x,j):
        return {"M":Q(1,4),"U":Q(25,114),"C":Q(17,50)}[kind(x,j)]
    def motion(i,a,k,b):
        if a==i:
            return Q(4273,2048) if b==a else Q()
        return Q(2225,2048) if b==i else Q(3,4)
    def tags(x,j):
        return Q(561,512) if kind(x,j)=="C" else Q()
    # A separate uniform-prior inverse-mass sentinel check. Logical errors
    # are priced by their unbiased mean; the sheet correction uses addresses.
    rows=list(product(range(2),repeat=2))
    count=perfect=noncanonical_perfect=0
    for decoder in product(rows,repeat=2):
        for sender in product(range(2),repeat=3):
            real=[decoder[s] for s in sender]
            wrong=sum(x[j]!=b for x,(j,b) in zip(X,real))
            correction=sum(2-Q(3,sum(z[j]==x[j] for z in X))
                           for x,(j,b) in zip(X,real))/3
            sentinel=correction+12*Q(wrong,3)
            canonical=not wrong and decoder[0][0]==decoder[1][0]
            assert (sentinel==0) if canonical else (sentinel>0)
            count+=1
            perfect+=not wrong
            noncanonical_perfect+=not wrong and not canonical
    assert noncanonical_perfect>0
    return dict(check("nested-keep",X,2,1,noise,gain,lab,motion,tags,Q(2225,512),mu),
                sentinel_pairs=count,perfect=perfect,
                noncanonical_perfect=noncanonical_perfect)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("requires enabled assertions")
    results=[quality(p,q,keep)
             for p,q in [(Q(2,5),Q(1,5)),(Q(3,8),Q(1,4))]
             for keep in (True,False)]
    results.extend(sparse(n,Q(1,3)) for n in (5,6,7,9))
    results.append(nested())
    print(json.dumps(results,sort_keys=True,indent=2))
