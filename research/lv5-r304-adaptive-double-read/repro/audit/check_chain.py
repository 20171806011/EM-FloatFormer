"""R304 conditional projection certificate. Run from audit/, Python >=3.10."""
from verify_focus import I,Q,span,h,soft,lower_min,wt,classes,prove_coverage,masks,remain,logprob
from itertools import product,permutations
import json,sys
from pathlib import Path

# Parameters of the inequality are exact decimals.
NUM=list(map(Q,".044362734 .322152821 .985687090 1.564475885 1.650288291 .001139620 .000051515 .152407003".split()))
GOAL=Q(".06403")
def variants(k,M,n):
    # T records other tagged counts (cap 2), or omits unneeded counts.
    tagged=k=="AND" and M!=3
    fine=(k,M) in {("P",1),("andnot",1),("nor",3),("mux00",2),("mux00",3),("mux00",6),("mux01",3),("mux01",6)}
    dim=n.bit_length()-1
    flags="TB" if (k,M) in {("AND",1),("mux00",2),("mux00",6)} else "-"
    inds=range(dim)
    if tagged:counts=product(range(3),repeat=2)
    elif fine:counts=product(*[(0,1) if M>>j&1 else (0,) for j in inds])
    else:counts=[(-1,)*dim]
    for T in counts:
        for flag in flags:
            yield T,flag

def jobs():
    prove_coverage()
    for k,f in classes.items():
        if k=="0":continue
        for M in masks(k,len(f)):
            for T,flag in variants(k,M,len(f)):
                yield k,M,T,flag

def budgets(k,M,T):
    eta=NUM[-1]
    tag=k=="AND" and M!=3
    prices=[]
    for j,d in enumerate(T):
        if tag:
            share=eta if d<2 else Q(0)
            own=share/(1+d)
        else:
            share=eta if d else Q(0)
            own=Q(0)
        prices.append(own+(1-share)/3*((M>>j)&1))
    # Rebuild the terms by enumerating all permutations.
    a=min(prices)
    amounts={}
    full=(1<<len(T))-1
    if a:amounts[full,0]=a
    orders=list(permutations(range(len(T))))
    for seq in orders:
        prior=0
        for j in seq:
            b=1<<j
            if prices[j]>a:
                key=b,prior
                amounts[key]=amounts.get(key,0)+(prices[j]-a)/len(orders)
            prior+=b
    return amounts

def tables(f,M,T,flag):
    n=len(f)
    m=n.bit_length()-1
    o=[1,2,0] if m==3 else list(range(m))
    pairs=[(a,b) for a,b in product(range(n),repeat=2) if not (a^b)&~M]
    weights=[Q(1,2*i+1)-(Q(1,2*i+3) if i<m else Q(0)) for i in range(m+1)]
    groups={}
    rows=[[] for _ in pairs]
    seen=0
    for d in range(m+1):
        if d:seen+=1<<o[d-1]
        for ix,(a,b) in enumerate(pairs):
            rows[ix].append(groups.setdefault((seen,a&seen,b&seen),len(groups)))
    num=len(groups)
    if flag!="-":
        assert M>>o[0]&1 and flag in "TB"
        weights[:1]=[Q(1,2),Q(1,6)]
        for row,(a,b) in zip(rows,pairs):
            bit=((b if flag=="T" else a^b)>>o[0])&1
            row.insert(1,num+bit)
        num+=2
    assert sum(weights)==1
    return pairs,list(map(I,weights)),rows,num

def kl_logs(D,prefix,amt,n):
    out=[I(0) for y in range(n)]
    for (a,b),weight in amt.items():
        table=D[prefix+f"{a},{b}"]
        aa=sorted({y&a for y in range(n)})
        bb=sorted({y&b for y in range(n)})
        assert len(table)==len(bb)
        for row,z in zip(table,bb):
            assert len(row)==len(aa)
            logs=logprob(list(map(I,row)))
            for y in range(n):
                if y&b==z:out[y]+=I(weight)*logs[aa.index(y&a)]
    return out

def check(job,row):
    k,M,T,flag=job
    f=classes[k]
    n=len(f)
    m=len(T)
    assert n==1<<m and remain(f,0,0)==m
    A,B,l,p,r,b0,b1,eta=map(I,NUM)
    assert min(v.lo for v in (A,B,l,p,r,b1,eta))>0 and A+B<1 and b0>b1 and eta<1
    rho=1-A-B
    J=(1-A)*soft(-p/(1-A))+(1-B)*soft(-r/(1-B))
    def price(c):return [b0,b1,I(0),I(0)][c]
    base=price(m)
    test=[(S,w) for S in range(1,n) for w in range(n) if w&S==w]
    t=list(map(I,row["t"]))
    assert len(t)==len(test) and all(v>0 for v in t)
    total=sum(t)+base
    pre=[]
    for a,(S,w) in zip(t,test):
        other=max([0]+[h for j,h in enumerate(T) if (S&~w)>>j&1])
        diff=price(remain(f,S,w))-base+other*b0
        assert diff>=0
        pre.append(a*(1+rho)*(p*wt(w)+J*wt(S)+diff).exp())
    dc=[[a*(r*wt((g^w)&S)).exp() for a,(S,w) in zip(pre,test)] for g in range(n)]
    pairs,weights,groups,num=tables(f,M,T,flag)
    assert len(row["z"])==num and len(row["D"])==len(pairs)
    z=[]
    for e in row["z"]:
        assert len(e)==n+1
        z.append([(-soft(I(x)),-soft(-I(x))) for x in e])
    amt=budgets(k,M,T)
    h0=kl_logs(row["q0"],"",amt,n)
    terms=[]
    for j,ab in enumerate(pairs):
        assert len(row["D"][j])==2
        for x,g in enumerate(ab):
            h1=kl_logs(row["q1"],f"{j},{x},",amt,n)
            D=list(map(I,row["D"][j][x]))
            assert len(D)==len(test) and all(a>=0 for a in D)
            pen=sum(a*(a/v).power(1/rho) for a,v in zip(D,dc[g]))*rho/(1+rho)
            dx=[sum(w*z[num][y][x] for w,num in zip(weights,groups[j])) for y in range(n+1)]
            vals=[]
            for y in range(n):
                v=l*(x^f[y])+A*dx[n]+B*dx[y]+(1-A)*h0[y]+(1-B)*h1[y]
                v+=sum(I(w)*(p*wt(a&y)+r*wt(a&(y^g))+J*wt(a)) for (a,b),w in amt.items())
                v+=sum(a for a,(S,w) in zip(D,test) if y&S==w)
                vals.append(v)
            terms.append(lower_min(vals)-pen-total)
    return regret(lower_min(terms))

def regret(c):
    A,B,l,p,r,b0,b1,eta=map(I,NUM)
    J=(1-A)*soft(-p/(1-A))+(1-B)*soft(-r/(1-B))
    e=I(2).log()
    lo,hi=I(".11002786443835"),I(".11002786443837")
    assert h(lo)<e/2<h(hi)
    return (e+c-J-p*span(lo,hi))/(l+p+r)
def constant_bound():
    A,B,l,p,r,b0,b1,eta=map(I,NUM)
    return regret(-(A+B)*soft(-l/(A+B))-b0)
def verify(file):
    raw=json.loads(Path(file).read_text(),parse_float=Q)
    ans=[constant_bound()]
    for job in jobs():
        v=check(job,raw[str(job)])
        print(job,v,flush=True)
        ans.append(v)
    assert len(raw)==len(ans)-1
    v=lower_min(ans)
    print("including constant",len(ans),"minimum",v)
    assert v>GOAL
if __name__=="__main__":verify(sys.argv[1] if len(sys.argv)>1 else "chain.json")
