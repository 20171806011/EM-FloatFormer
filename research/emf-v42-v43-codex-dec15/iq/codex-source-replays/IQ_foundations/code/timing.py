#!/usr/bin/env python3
"""Exhaustive polynomial certificate for N=3, two names, three answers.

At each of two transitions an optional BSC(p) probe of *any* Boolean
predicate of the new state may be used before writing the next label.
Prices are per probe. The two tested prices are 0 and 1/3-p. Slopes and
nonnegativity imply the entire price envelope; see the written proof.
All polynomial coefficients are integers; there is no p-grid in the proof.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from hashlib import sha256
import json

S=range(3)
BITS=(0,1)
def first_channels(early):
    # w[x] is the initial binary label. If w[0]==w[1], the first
    # answer already costs 1/3, exceeding the whole no-read optimum.
    post={}
    for w in product(BITS,repeat=3):
        if w[0]==w[1]:continue
        choices=[]
        for g,m in product(BITS,repeat=2):
            cell=tuple(int(w[(x-g)%3]==m)for x in S)
            options={((0,0,0),(0,0,0),0),(cell,(0,0,0),0)}
            if early:
                for fn in product(BITS,repeat=3):
                    # On this cell, new label=1 has probability
                    # fn[x]+(1-2*fn[x])*p. Other maps are constants.
                    options.add((tuple(cell[x]*fn[x]for x in S),
                                 tuple(cell[x]*(1-2*fn[x])for x in S),
                                 2*sum(cell)))
            choices.append(options)
        for rows in product(*choices):
            a,b,c=zip(*rows)
            key=(tuple(map(sum,zip(*a))),tuple(map(sum,zip(*b))))
            # w'[x] = 2*Pr(new label = 1 | new state = x) = a[x]+p*b[x].
            # c is 12 times the first measurement probability. For equal
            # distributions it is sound to retain the cheaper rule.
            post[key]=min(post.get(key,100),sum(c))
    return post

def envelope(early,late,price):
    # price 0 means lambda=0. Price 1 means lambda=1/3-p, p<=1/3.
    # Coefficients below equal 36*(sum of three error probabilities
    # + lambda * expected number of paid probes).
    post=first_channels(early);polys=set()
    for (a,b),f in post.items():
        rows=[]
        for g,m in product(BITS,repeat=2):
            v=[a[(x-g)%3]if m else 2-a[(x-g)%3] for x in S]
            u=[b[(x-g)%3]if m else -b[(x-g)%3] for x in S]
            # constant final answer 0 or 1
            opts={(3*v[i],3*u[i],0) for i in range(2)}
            if late:
                # A noisy test can distinguish 0 from 1 with error p
                # on each. State 2 is indifferent, yet pays the read fee.
                opts.add((price*sum(v),
                    3*sum(v[:2])+price*(sum(u)-3*sum(v)),
                    3*sum(u[:2])-3*price*sum(u)))
            rows.append(opts)
        for z in (1,-1):
            # At answer 2, optimal loss over oriented labels is
            # (2-|w'[0]-w'[1]|)/6. Constant answers are weakly dominated.
            mid=(3*(4+2*z*(a[0]-a[1]))+f*price,6*z*(b[0]-b[1])-3*f*price,0)
            for r in product(*rows):polys.add(tuple(map(sum,zip(mid,*r))))
    slope=5 if early and not late else 3
    intervals=([(F(0),F(1,3),0,3)] if price else
               [(F(0),F(1,slope),slope*3,0),(F(1,slope),F(1,2),0,3)])
    interior=0; endpoint=0
    for l,u,s,r in intervals:
        assert (r,s,0) in polys, "claimed lower piece lacks an attaining rule"
        for c,d,e in sorted(polys):
            # Compare an arbitrary attainable polynomial with the target
            # line r+s*p. Test both ends plus its stationary point when convex.
            ys=[c-r+(d-s)*p+e*p*p for p in (l,u)]
            endpoint+=2
            if e>0 and l<F(s-d,2*e)<u:
                ys.append(F(4*e*(c-r)-(d-s)**2,4*e));interior+=1
            assert min(ys)>=0,(c,d,e,l,u)
    return dict(early=early,late=late,lambda_rule='1/3-p' if price else '0',
        first_channels=len(post),distinct_polynomials=len(polys),endpoints=endpoint,vertices=interior,
        coefficients_sha256=sha256(json.dumps(sorted(polys),separators=(',',':')).encode()).hexdigest(),
        envelope_in_units_36=[list(map(str,row))for row in intervals])

def replay(p,prob,early=False):
    # Exact independent replay of feasible witnesses, including the
    # randomized timing control. The test is whether the new state is 0.
    c=Counter()
    for x0,g0,g1,e0,e1,activate in product(S,BITS,BITS,BITS,BITS,BITS):
        mass=F(1,12)*(p if e0 else 1-p)*(p if e1 else 1-p)*(prob if activate else 1-prob)
        m=int(x0!=0)
        x1=(x0+g0)%3; x2=(x1+g1)%3
        c['first']+=mass*(x0<2 and m!=x0)
        early_read=early and g0==1 and m==1 and activate
        b=(int(x1!=0)^e0) if early_read else m^g0
        c['second']+=mass*(x1<2 and b!=x1)
        late_read=not early and g1==1 and b==0 and activate
        z=(int(x2!=0)^e1) if late_read else b^g1
        c['last']+=mass*(x2<2 and z!=x2)
        c['reads']+=mass*(early_read+late_read)
        c['mass']+=mass
    c['total']=c['first']+c['second']+c['last']
    c['mean']=c['total']/3
    assert c['mass']==1
    return {k:str(v) for k,v in sorted(c.items())}

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    cases=[envelope(a,b,c) for a,b,c in [(True,False,0),(False,True,0),(True,True,0),(True,True,1)]]
    p=F(1,8)
    direct={'no_read':replay(p,0),'early':replay(p,1,True),
            'late':replay(p,1),'target':replay(p,F(7,10))}
    assert [v['mean'] for v in direct.values()]==['1/36','5/288','1/96','1/64']
    assert direct['target']['reads']=='7/40'
    print(json.dumps(dict(polynomial_certificates=cases,direct_at_p_one_eighth=direct),indent=2,sort_keys=True))
