"""Independent exact CPU checks. Costs are in units of U unless a physical Brier score is used."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
import json

def mask(n,r,j,b):
    return tuple(int((i==j)==(r==b)) for i in range(n))

def priors(n,d):
    if n==1:
        yield (d,)
    else:
        for a in range(d+1):
            for tail in priors(n-1,d-a):
                yield (a,)+tail

def dual_bills(n,r,d,schedules,probs):
    # Each atom has a fair observable sign bit. Reconstruct joint masses
    # with signal amplitude 1/4. Average over old types BEFORE fitting.
    game=[mask(n,r,j,b) for j,b in product(range(n),range(2))]
    values=[]
    for p in probs:
        row=[]
        for action in game:
            # Net information before fees, optimized by conditional means.
            raw=[[F(0),F(0)] for _ in range(2)]
            for k,hit in zip(p,action):
                for sign in (0,1):
                    y=F(1,2)+F(2*sign-1,4)*hit
                    raw[sign][0]+=F(k,2*d)*(1-y)
                    raw[sign][1]+=F(k,2*d)*y
            assert all(a>0 and b>0 and a+b==F(1,2) for a,b in raw)
            conditional=sum(a*b/(a+b) for a,b in raw)
            row.append((F(1,4)-conditional)*16*d*d)
        assert all(v.denominator==1 for v in row)
        values.append(list(map(int,row)))
    # Fees posted in quarters of U. Preserve d^2 as the integer scale.
    tables=[]
    for fees in schedules:
        table=[max([0]+[4*x-d*d*c for x,c in zip(v,fees)]) for v in values]
        tables.append(table)
    return tables

def exact_grid(n,grades,d):
    # Enumerate schedules AND dual priors. The sampled optimum is a lower
    # certificate, not an assumption that a grid always finds a saddle.
    schedules=list(product(grades,repeat=2*n))
    probs=list(priors(n,d))
    unit=[probs.index(tuple(d*int(i==j) for i in range(n))) for j in range(n)]
    L,R=[dual_bills(n,r,d,schedules,probs) for r in range(2)]
    peak=0; count=0; root=(0,1,3,5)
    for l,r in product(L,R):
        base=[x+y for x,y in zip(l,r)]
        for c in root:
            gain=[max(0,v-2*d*d*c) for v in base]
            informed=[gain[i] for i in unit]
            for p,common in zip(probs,gain):
                v=sum(a*b for a,b in zip(p,informed))-common*d
                peak=max(peak,v)
                count+=1
    ratio=F(peak,8*d**3)
    assert ratio==1-F(1,n*n)
    return dict(n=n,action_prices_quarters=grades,root_quarters=root,
                schedules=len(L)*len(R)*len(root),priors=len(probs),
                schedule_prior_pairs=count,worst_grid_certificate=str(ratio))

def pump_examples():
    counts=Counter()
    for n in range(2,11):
        keys=list(product(range(n),range(2)))
        allhit=[[mask(n,r,j,b) for j,b in keys] for r in range(2)]
        for l,r in zip(*allhit):
            assert all(x+y==1 for x,y in zip(l,r))
        for case in range(5):
            # Synthesize nonuniform rational optima with known filling
            # probabilities; include one-sided buys, slack and stopping.
            p=[F(1,n)]*n
            if case in (1,2,3,4):
                p[0]+=F(1,8*n);p[1]-=F(1,8*n)
            z=[(1,1)]*n
            if case in (2,3,4):
                z=[(1,0) if j%2 else (1,1) for j in range(n)]
            gate=F(1,8)
            if case in (3,4):
                p=[x/2 for x in p];gate=F(0)
            if case==4:
                z[-1]=(0,0);p[-1]=F(0)
            c=F(1,32)
            bills=[[F(2)]*(2*n) for _ in range(2)]
            for i,(f,flags) in enumerate(zip(p,z)):
                train=F(sum(flags),2)
                w=gate+2*train*f*f
                if train:
                    fee=(train-w-c)/train
                    assert fee>=0
                    for r,on in enumerate(flags):
                        if on:
                            bills[r][keys.index((i,r))]=fee
            informed=[]
            for h in range(n):
                branches=[max([F(0)]+[hit[h]-fee for hit,fee in zip(g,fs)])
                          for g,fs in zip(allhit,bills)]
                informed.append(max(0,sum(branches)/2-c))
            for h in range(n):
                common=F(0)
                for i,prob in enumerate(p):
                    value=-c
                    for r,on in enumerate(z[i]):
                        if not on:
                            continue
                        key=keys.index((i,r))
                        # Literal conditional Brier gain using the mixed-plan report.
                        payoff=F(0)
                        for sign in (-1,1):
                            truth=F(1,2)+F(sign*allhit[r][key][h],4)
                            report=F(1,2)+sign*prob/4
                            score=truth*(1-report)**2+(1-truth)*report**2
                            payoff+=(F(1,4)-score)*8
                        value+=(payoff-bills[r][key])/2
                    common+=prob*value
                assert informed[h]-common <= 1-F(1,n*n)
                counts["individual_checks"]+=1
            assert sum(p)<=1
            if sum(p)<1: counts["slack_entrances"]+=1
            counts["lotteries"]+=1
    return counts

def pure_search():
    # Brute-force all deterministic two-type schedules on a finite price grid.
    # Trial reports 0, ±u/2, ±u are only an upper certificate here.
    n=2
    menus=[]
    for r in (0,1):
        signals=[mask(n,r,j,b) for j,b in product(range(n),range(2))]
        rows=[]
        for fees in product((0,1,3,5),repeat=4):
            # Units U/4, so t=1,2 represent u/2,u.
            trials={(0,0)}
            for fee,H in zip(fees,signals):
                for t in (0,1,2):
                    trials.add(tuple((4*t*ok-t*t-fee) for ok in H))
            # Dominated actions cannot improve a monotone loss.
            front=[p for p in trials if not any(q!=p and q[0]>=p[0] and q[1]>=p[1]
                                                for q in trials)]
            rows.append((front,[max(p[i] for p in trials) for i in range(2)]))
        menus.append(rows)
    peak=count=0
    for (L,l),(R,r),p in product(*menus,(0,1,2,3,4,5)):
        W=[max(0,l[i]+r[i]-2*p) for i in (0,1)]
        answer=min(max(W),min(max(W[i]-(a[i]+b[i]-2*p) for i in range(2))
                              for a,b in product(L,R)))
        peak=max(answer,peak);count+=1
    assert F(peak,8)<=F(15,16)
    return dict(schedules=count,largest_trial_upper=str(F(peak,8)))

def private_quote():
    counts=Counter()
    for n in range(3,9):
        for m in range(1,(1<<n)):
            s=m.bit_count()
            eligible=tuple(i for i in range(n) if m>>i&1)
            r=1-F(1,s*s)
            if s>=3:
                for x,y in product(range(n),repeat=2):
                    assert any(i!=x and i!=y for i in eligible)
                    counts["missed_branch_choices"]+=1
            for h in eligible:
                # Uniformly choose a key for one eligible member after the gate.
                net=sum(F(2*int(i==h),s)-F(1,s*s) for i in eligible)/s
                assert 1-net==r
                counts["equalized_members"]+=1
            if s<n: assert r<=1-F(1,(n-1)**2)
            counts["subgames"]+=1
    return counts

def inverse(mat):
    n=len(mat)
    rows=[list(v)+[F(i==j) for j in range(n)] for i,v in enumerate(mat)]
    for i in range(n):
        j=next(j for j in range(i,n) if rows[j][i])
        rows[i],rows[j]=rows[j],rows[i]
        m=rows[i][i]
        rows[i]=[x/m for x in rows[i]]
        for j in range(n):
            if j!=i and rows[j][i]:
                z=rows[j][i]
                rows[j]=[x-z*y for x,y in zip(rows[j],rows[i])]
    return [v[n:] for v in rows]

def interval_root(x):
    # Strict rational enclosure. Only a proposed direction uses its left endpoint.
    n=(x*2**96).__floor__()
    a=isqrt(n)
    l=F(a,2**48)
    assert l*l<=x<(l+F(1,2**48))**2
    return l

def full_chain(H):
    # Integer prefixes in bit-revelation order.
    m=1<<(H-1)
    d=[F(1,2)]+[F(2,3)]*(m-1)
    B=F(7,72); delta=F(1,100*m*H)
    lam=[]; raw=[]
    for j,sign in product(range(m),(-1,1)):
        s=[x+B*(int(j==l)-F(1,m))/x for l,x in enumerate(d)]
        for z in ((-1,1) if (j,sign)==(0,1) else (0,)):
            pi=[F(1,m)]*m
            pi[0]+=z*delta
            pi[1]-=z*delta
            assert min(pi)>0 and sum(pi)==1
            assert all(F(2,5)<=t<=F(5,6) for t in s)
            raw.append((sign,s,pi))
            lam.append(F(1,4*m) if z else F(1,2*m))
    n=len(raw)
    assert n==2*m+1 and sum(lam)==1
    # Every occurrence of the same square root is grouped symbolically.
    D=F(5,9)+F(7,36*m)
    gradients=[]
    station=[defaultdict(F) for _ in d]
    for (sign,s,pi),w in zip(raw,lam):
        sums=[]; diff=[]; err=F(0)
        for l,(x,t,pr) in enumerate(zip(d,s,pi)):
            rad=1-t*t
            assert F(0)<rad<1
            lower=interval_root(rad)
            # Pair probabilities (1 ± sign*sqrt(rad))/2, forecast amplitudes
            # t/(1 ± sign*sqrt(rad)) = (1 ∓ sign*sqrt(rad))/t in units sqrt(U).
            assert F(1,16)*(1+lower+F(1,2**48))/t < F(1,2)
            # Direct second moment and linear terms after eliminating r^2.
            second=t*t/(1-rad)
            assert second==1
            E=second+x*x-2*x*t
            assert E>F(1,3)
            err+=pr*E
            station[l][rad]+=w*pr*x*sign
            sums.append(pr*x*sign*lower)
            diff.append(pr*(x-t))
        assert err==D
        gradients.append(sums+diff)
    assert not any(c for col in station for c in col.values())
    assert all(sum(w*v for w,v in zip(lam,col))==0 for col in list(zip(*gradients))[m:])
    # For each deletion independently produce a rational strict-descent certificate,
    # verifying it against all true radicals via intervals.
    aug=[g+[F(1)] for g in gradients]
    cols=list(zip(*inverse(aug)))
    assert len(cols)==n
    max_loss=F(0)
    for j,col in enumerate(cols):
        v=col[:-1]
        assert col[-1]==lam[j]
        size=sum(abs(x) for x in v)
        t=lam[j]/(100*(1+size)**2)
        assert 2*t*size<F(1,12)  # each conditional error remains above 1/4
        for i,g in enumerate(gradients):
            if i==j:continue
            slope=sum(a*b for a,b in zip(v,g))+size/2**48
            assert slope < -lam[j]/2
            # The quadratic coefficient for any row is bounded by ||v||_1^2.
            upper=D+2*t*slope+t*t*size*size
            assert upper<D
            max_loss=max(upper,max_loss)
    # Prefix binary rows: exact comparison at every non-terminal node.
    variation=F(0); nodes=0
    for h in range(H-1):
        w=m>>h
        for i in range(0,m,w):
            qs=[sum(pi[i:i+w//2])/sum(pi[i:i+w]) for _,_,pi in raw]
            variation=max(variation,max(qs)-min(qs));nodes+=1
    assert variation<=F(4,99*H) and variation*(H-1)<F(1,4)
    # Verify protection on deterministic price examples using literal Bellman recursion.
    tests=0
    errors=[[1+x*x-2*x*y for x,y in zip(d,s)] for _,s,_ in raw]
    def dp(i,w,fees):
        c=fees[(i,w)]
        if w==1:
            val=[max(0,1-c)]*n
            net=[1-c-e[i] if c<1 else F(0) for e in errors]
            return val,net
        L,lc=dp(i,w//2,fees);R,rc=dp(i+w//2,w//2,fees)
        q=[sum(pi[i:i+w//2])/sum(pi[i:i+w]) for _,_,pi in raw]
        val=[max(0,p*l+(1-p)*r-c) for p,l,r in zip(q,L,R)]
        net=([p*l+(1-p)*r-c for p,l,r in zip(q,lc,rc)] if min(val)>0 else [F(0)]*n)
        return val,net
    for seed in range(20):
        fees={}
        for h in range(H):
            w=m>>h
            for i in range(0,m,w):
                fees[i,w]=F((seed*(3*h+1+5*i))%13,4*H)
        informed,net=dp(0,m,fees)
        assert max(x-y for x,y in zip(informed,net))<=D
        tests+=1
    return dict(depth=H,histories=n,normalized_D=str(D),strict_deletions=n,
                max_prefix_TV=str(variation),prefix_nodes=nodes,
                threshold_verified=bool(max_loss<D),tariff_tests=tests)

def price_comparison():
    stats=Counter()
    for m in (2,4,8,16):
        q=[[F(1,2) if i==j else F(1,2*(m-1)) for j in range(m)] for i in range(m)]
        sign=[[2*int(i==j)-1 for j in range(m)] for i in range(m)]
        # Full enumeration for small alphabets; one representative per size at m=16.
        for s in range(1,m+1):
            sets=combinations(range(m),s) if m<=8 else [tuple(range(s))]
            for group in sets:
                f=[sum(q[i][j]*sign[i][j] for i in group)/sum(q[i][j] for i in group)
                   for j in range(m)]
                risks=[sum(q[i][j]*(sign[i][j]-f[j])**2 for j in range(m)) for i in group]
                assert max(risks)==min(risks)==F(2*(s-1),m+s-2)
                stats["stage_equalizers"]+=1
        for i,j in combinations(range(m),2):
            # At terminal branch i only, offer free; others at 1 in normalized units.
            x,y=q[i][i],q[j][i]
            price=(x+y)/2
            assert x-price==price-y==F(m-2,4*(m-1))
            stats["repriced_pairs"]+=1
    return stats

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(json.dumps(dict(dual=[exact_grid(2,(0,1,4),6),exact_grid(3,(0,4),6)],
                         pure=pure_search(),private=private_quote(),water=pump_examples(),
                         binary=[full_chain(h) for h in range(2,6)],
                         pricing=price_comparison()),sort_keys=True,indent=2))
