"""Independent exact checks. All physical fees are given in U units."""
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import product
import json

Z,O=F(0),F(1)
RATES=(F(1,2),F(1,3),F(1,4),F(1,5),F(2,5),F(2,7),F(3,8),F(1,11))

def cutoff(M,d,p):
    return 1/(d*(M-d+d/(p*(1-p)))) if p else Z

def formula(M,d,p,t):
    # Reciprocal objective A(t) at exactly t activated cells.
    assert 0<p<=F(1,2) and d<=t<=M
    l=1//p
    t=min(t,d*l)
    j,k=divmod(t,d)
    return M*(M-t+t/(1-p)+(d-k)/(j*p)+k/((j+1)*p))

def best(M,d,p,fee):
    return max([(Z,0)]+[(1/formula(M,d,p,t)-fee*t/M,t) for t in range(d,M+1)])

def loads(M,t,p):
    # Enumerate all unlabeled positive-load partitions with >M bins.
    # The retained subproblems contain no candidate optimum formula.
    n,b=p.numerator,p.denominator
    bags=[b]*(M-t)+[b-n]*t+[n]*t
    states={()}
    for j,w in enumerate(bags):
        new=set()
        for row in states:
            new.add(tuple(sorted(row+(w,))))
            if len(row)+len(bags)-1-j<=M:
                continue
            for i,x in enumerate(row):
                if i and row[i-1]==x:
                    continue
                new.add(tuple(sorted(row[:i]+(x+w,)+row[i+1:])))
        states=new
    assert all(len(r)>M and sum(r)==M*b for r in states)
    return states

def packing():
    counts=Counter()
    for M in range(2,11,2):
        for p in RATES:
            b=p.denominator
            inv={i:F(M*b,i) for i in range(1,M*b+1)}
            vals={}
            for t in range(1,M+1):
                rows=loads(M,t,p)
                counts["unlabeled_partitions"]+=len(rows)
                for row in rows:
                    key=(len(row)-M,t)
                    cost=sum(inv[x] for x in row)
                    if key not in vals or cost<vals[key]:
                        vals[key]=cost
                for d in range(1,t+1):
                    assert vals[d,t]==formula(M,d,p,t)
                    counts["exact_activation_values"]+=1
            for d in range(1,M+1):
                rate=max(F(M,t)/vals[d,t] for t in range(d,M+1))
                assert rate==cutoff(M,d,p)
                counts["cutoffs"]+=1
                for m in (Z,F(1,32),F(1,2),F(3,4),O,F(5,4)):
                    fee=m*rate
                    cand=[(1/vals[d,t]-fee*t/M,t) for t in range(d,M+1)]
                    trial=max([(Z,0)]+cand)[0]
                    assert trial==best(M,d,p,fee)[0]
                    assert (trial>0)==(m<1)
                    end=min(M,d*(1//p))
                    sparse=max([Z]+[v for v,t in cand if (t%d==0 and t<=end) or t==end])
                    assert trial==sparse
                    counts["fee_maxima"]+=1
    return counts

def labelled():
    counts=Counter()
    for M in (2,4):
        n=M+1
        for p in ((F(1,2),F(1,4),F(2,7)) if M==2 else (F(2,5),)):
            a,b=p.numerator,p.denominator
            opts=[(i,-1) for i in range(n)]+list(product(range(n),repeat=2))
            rows=set()
            for plans in product(opts,repeat=M):
                t=0
                load=[0]*n
                for i,j in plans:
                    if j<0:
                        load[i]+=b
                    else:
                        t+=1
                        load[i]+=b-a
                        load[j]+=a
                rows.add((t,tuple(sorted(load))))
                counts["assignments"]+=1
            vals={}
            for t,row in rows:
                if not row[0]:
                    continue
                q=[F(x,M*b) for x in row]
                info=1/sum(1/y for y in q)
                prior=[info/y for y in q]
                assert sum(prior)==1
                dual=sum(y*x*x for x,y in zip(prior,q))
                assert dual==info
                for i in range(n):
                    net=sum(q[j]*gross(i==j,x) for j,x in enumerate(prior))
                    assert net==info
                counts["equalized_partitions"]+=1
                vals[t]=max(vals.get(t,Z),info)
            assert all(vals[t]==1/formula(M,1,p,t) for t in range(1,M+1))
    return counts

@lru_cache(None)
def gross(hit,x):
    # Reconstruct the four truth-sign masses, not the reduced quadratic reward.
    u=F(1,4)
    x=min(x,O)
    loss=Z
    for y,z in product((0,1),(-1,1)):
        atom=(F(1,2)+z*(2*y-1)*u*hit)/2
        assert atom>0
        forecast=F(1,2)+z*u*x
        loss+=atom*(y-forecast)**2
    return (F(1,4)-loss)/(u*u)

def match(i,r,key):
    j,b=key
    return (i==j)==(r==b)

class Market:
    def __init__(self,M,d,p,fee,c,prices):
        self.M=M
        self.n=M+d
        self.p=p
        self.fee=fee
        self.c=c
        self.prices=prices
        self.actions=[]
        self.e=[]
        for i in range(self.n):
            row=[]
            value=Z
            for r in (0,1):
                choices=[(gross(match(i,r,key),O if match(i,r,key) else Z)-prices[r,key],key)
                         for key in product(range(self.n),range(2))]
                gain,key=max(choices)
                value+=max(Z,gain)/2
                row.append(key if gain>0 else None)
            self.actions.append(row)
            self.e.append(1-max(Z,value-c))

    def choice(self,slots,x):
        assert len(slots)==self.M
        def orient(reverse):
            out=[]
            for j,(u,v) in enumerate(slots):
                r=(j%2)^reverse
                # A paid slot observes the physical B. Conditional on r, B=r
                # uses u and B=1-r uses v. A bypassed slot cannot see B.
                parts=[(O,u)] if v is None else [(1-self.p,u),(self.p,v)]
                for prob,i in parts:
                    key=self.actions[i][r]
                    assert key is not None
                    out.append((prob/self.M,r,i,key))
            assert sum(m for m,_,_,_ in out)==1
            bill=sum(m*self.prices[r,key] for m,r,i,key in out)
            return bill,out
        charge,out=min([orient(0),orient(1)],key=lambda y:y[0])
        paid=sum(j is not None for _,j in slots)
        charge+=self.c+self.fee*paid/self.M
        improvement=min(self.e[i]+sum(m*gross(match(i,r,key),x[j])
                                      for m,r,j,key in out)-charge for i in range(self.n))
        return improvement,paid

def private_slots(M,d,p,t):
    # This realizes a maximizer with t <= d floor(1/p), not the plateau repacking.
    assert d<=t<=M and t<=d*(1//p)
    slots=[(j,M+j%d if j<t else None) for j in range(M)]
    q=[Z]*(M+d)
    for i,j in slots:
        if j is None:
            q[i]+=F(1,M)
        else:
            q[i]+=(1-p)/M
            q[j]+=p/M
    val=1/sum(1/x for x in q)
    assert val==1/formula(M,d,p,t)
    return slots,[val/x for x in q]

def bypass(g,u):
    es=g.e
    act=[i for i,x in enumerate(es) if x<u]
    assert 0<len(act)<=g.M
    ids=act+[es.index(min(es))]*(g.M-len(act))
    x=[g.M*max(Z,u-y)/2 for y in es]
    return g.choice([(j,None) for j in ids],x)

def all_price_checks():
    counts=Counter()
    for M in (2,4,6,8):
        for d in range(1,M+1):
            n=M+d
            for p in RATES:
                for rel in ((Z,F(5,6),F(999,1000)) if d==1 else (Z,F(1,32))):
                    fee=rel*cutoff(M,d,p)
                    P,t=best(M,d,p,fee)
                    assert P>0
                    u=P/4 if d==1 else 1/(4*formula(M,d,p,d))
                    for case in range(9):
                        c=Z if case==0 else (O if case==8 else u/9)
                        prices={}
                        for j in range(n):
                            for r in (0,1):
                                z=F((2*r+5*j+case)%10,36)
                                if case==0:
                                    z=Z
                                elif case==1 and j==n-1:
                                    z+=3
                                elif case==2 and j>=max(1,M//2):
                                    z+=3
                                elif case==3 and j>=M:
                                    z+=3
                                elif case==4 and j>M:
                                    z+=3
                                elif case==5 and j>=M:
                                    z+=F(5,4)
                                elif case==6 and j:
                                    z=2/u
                                elif case==7:
                                    z+=1
                                prices[r,(j,r)]=u*z
                                prices[r,(j,1-r)]=u/10 if case==5 and j==0 else 2+z
                        g=Market(M,d,p,fee,c,prices)
                        e=g.e
                        cheap=[i for i,y in enumerate(e) if y<u]
                        if min(e)>=u/2:
                            value=min(e)
                            counts["root_stop"]+=1
                        elif d==1:
                            if max(e)<2*u:
                                slots,x=private_slots(M,1,p,min(t,1//p))
                                value,paid=g.choice(slots,x)
                                counts["one_extra_paid"]+=1
                            else:
                                value,paid=bypass(g,u if len(cheap)<=M//2 else 2*u)
                                assert paid==0
                                counts["one_extra_bypass"]+=1
                        elif len(cheap)<=M:
                            value,paid=bypass(g,u)
                            assert paid==0
                            counts["many_extra_bypass"]+=1
                        else:
                            ids=sorted((i for i,y in enumerate(e) if y<2*u),key=lambda i:e[i])
                            k=len(ids)-M
                            assert 1<=k<=d
                            slots=[(ids[j],ids[M+j] if j<k else None) for j in range(M)]
                            x=[Z]*n
                            for j,i in enumerate(ids):
                                q=(1-p if j<k else (O if j<M else p))/M
                                x[i]=(2*u-e[i])/(2*q)
                            value,paid=g.choice(slots,x)
                            assert paid==k
                            counts["many_extra_paid"]+=1
                        if d==1:
                            assert value>=F(3,64)*P
                        else:
                            assert value>=min(u/(4*M),u/4-fee*d/M)
                        counts["checked"]+=1
    return counts

def contrast():
    out=[]
    for p in (Z,F(1,4),F(1,2)):
        for y,h in product((0,1),range(3)):
            joint={(r,z):(1-p if r==z else p)/2 for r,z in product((0,1),repeat=2)}
            assert sum(joint.values())==1
            for i in (0,1):
                assert sum(joint[i,z] for z in (0,1))==F(1,2)
                assert sum(joint[z,i] for z in (0,1))==F(1,2)
        fee=F(1,6)
        P,t=best(2,1,p,fee) if p else (Z,0)
        out.append(dict(rho=str(p),cutoff=str(cutoff(2,1,p)),fee=str(fee),
                        improvement_at_free_keys=str(P),activations=t))
    assert out[-1]["improvement_at_free_keys"]=="1/60"
    return out

def activation_table():
    return [dict(fee=str(f),profit=str(v),activations=t)
            for f in (Z,F(1,100),F(1,40),F(1,25),F(1,17),F(1,12))
            for v,t in [best(4,1,F(1,10),f)]]

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(json.dumps(dict(frontier=packing(),labelled=labelled(),
                          strategies=all_price_checks(),contrast=contrast(),
                          allocation=activation_table()),indent=2,sort_keys=True))
