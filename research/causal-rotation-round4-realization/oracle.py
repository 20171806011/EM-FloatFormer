"""Independent direct-table and real-interval oracle. Reads the first
solver's JSON solely for the final comparison, not during enumeration.
Usage: python3 -B oracle.py EXACT.json
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json,sys

# Instance definitions repeated to avoid shared coordinate or solver code.
SPECS = {
    "Rplus": (4,4,3,35,16),
    "Rminus": (4,-4,-3,35,16),
    "original": (4,3,4,85,75),
    "negated": (4,-3,-4,85,75),
    "prior": (3,3,4,100,50),
}

def problem(spec):
    T,c,s,noise,tol=spec
    assert c*c+s*s==25
    xy=[(F(0),F(0))]
    for _ in range(T):
        xy=[((c*x-s*y)/5+bit,(s*x+c*y)/5) for x,y in xy for bit in [0,1]]
    xy=[(x/T,y/T) for x,y in xy]
    rad=F(noise,1000);err=F(tol,1000)
    # For closed intervals it suffices to visit each left endpoint:
    # every simultaneous set is still present at its greatest left endpoint.
    receipts=[sorted({p[a]-rad for p in xy}) for a in (0,1)]
    bags=[[sum(1<<j for j,p in enumerate(xy) if abs(r-p[a])<=rad) for r in receipts[a]]
          for a in (0,1)]
    @lru_cache(None)
    def span(mask,q):
        at=[p[q] for j,p in enumerate(xy) if mask>>j&1]
        return not at or max(v-err for v in at)<=min(v+err for v in at)
    @lru_cache(None)
    def allowed(mask,q,a):
        return all(span(mask&bag,q) for bag in bags[a])
    @lru_cache(None)
    def possible(mask):
        return all(any(allowed(mask,q,a) for a in (0,1)) for q in (0,1))
    return xy,allowed,possible

def step(values,row):
    return tuple(row[2*s+u] for s in values for u in (0,1))

def classes(values,k):
    buckets=[0]*k
    for i,m in enumerate(values):buckets[m]|=1<<i
    return buckets

def direct(spec):
    T=spec[0];xy,allowed,possible=problem(spec)
    result={}
    for stationary in [True,False]:
        trials=[];winner=None
        for k in range(1,5):
            success=0;tested=0
            options=list(product(range(k),repeat=2*k))
            # Complete enumeration through width k=2 for public, and 4 for autonomous.
            # At public k>=3 show existence; assign unused rows zero and stop at first fit.
            def public_chain(t,values,chain):
                if t==T:
                    yield (values,chain)
                    return
                active=sorted(set(values)); order={s:i for i,s in enumerate(active)}
                for compact in product(range(k),repeat=2*len(active)):
                    row=tuple(compact[2*order[j]+a] if j in order else 0
                              for j in range(k) for a in range(2))
                    yield from public_chain(t+1,step(values,row),chain+[row])
            def table_candidates():
                if not stationary and k>=3:
                    yield from public_chain(0,(0,),[])
                else:
                    for chain in product(options,repeat=1 if stationary else T):
                        vals=(0,)
                        for row in (chain*T if stationary else chain):vals=step(vals,row)
                        yield (vals,chain)
            for vals,chain in table_candidates():
                tested+=1
                if all(possible(m) for m in classes(vals,k)):
                    success+=1
                    if winner is None:
                        winner={"k":k,"rows":chain,"terminal":vals,
                                "probes":[[next(a for a in (0,1) if allowed(m,q,a))
                                           for q in (0,1)] for m in classes(vals,k)]}
                    if not stationary and k>=3:break
            trials.append({"width":k,"tested":tested,"passing":success,
                           "scope":"first fit, omit unused rows" if not stationary and k>=3
                                   else "all tables including unused rows"})
            if winner is not None:break
        assert winner
        result["stationary" if stationary else "public"]={"trials":trials,"witness":winner}
    return result

def replay(spec,table):
    _,allowed,_=problem(spec)
    values=(table["initial"],)
    allids=set(values); sizes=[1]
    assert allids==set(table["layers"][0])
    assert len(table["tables"])==(1 if table["clock"]=="stationary" else spec[0])
    for i in range(spec[0]):
        raw=table["tables"][i if table["clock"]=="public" else 0]
        values=step(values,tuple(sum(raw,[])))
        assert set(values)==set(table["layers"][i+1])
        allids.update(values);sizes.append(len(set(values)))
    assert table["peak"]==max(sizes) and table["union"]==len(allids)
    for s in set(values):
        cell=sum(1<<i for i,m in enumerate(values) if m==s)
        assert all(allowed(cell,q,a) for q,a in enumerate(table["terminal_probes"][str(s)]))

def negative():
    # Each tuple (i,j,k,l) says "i,j defeat probe x and k,l defeat y",
    # all for query x. Numbering is left-to-right binary, 0..15.
    F4=[(5,1,13,1),(15,12,15,3),(12,8,12,0),(6,2,14,2),(14,0,13,0),
        (7,4,13,1),(7,3,3,2),(6,2,15,2),(12,7,7,6),(8,3,3,2),
        (8,3,12,1),(4,0,1,0),(7,3,15,3),(11,4,12,1),(11,4,14,3),
        (14,0,7,6),(15,1,1,0)]
    _,allowed,_=problem(SPECS["Rminus"])
    for i,j,k,l in F4:
        assert not allowed((1<<i)|(1<<j),0,0)
        assert not allowed((1<<k)|(1<<l),0,1)
    cover=Counter()
    for row in product(range(3),repeat=6):
        vals=(0,)
        for _ in range(4):vals=step(vals,row)
        cover[next(j for j,p in enumerate(F4) if len({vals[i] for i in p})==1)]+=1
    assert sum(cover.values())==729
    return {"faults":F4,"first_hit_counts":[cover[i] for i in range(len(F4))]}

def main():
    result={k:direct(spec) for k,spec in SPECS.items()}
    result["negative_certificate"]=negative()
    # Only here do we load any result of the other solver.
    with open(sys.argv[1],encoding="utf-8") as f:primary=json.load(f)
    for name,spec in SPECS.items():
        for mode,charge in [("public","peak"),("stationary","union")]:
            candidate=primary[name][mode]
            replay(spec,candidate)
            assert candidate[charge]==result[name][mode]["witness"]["k"]
        for record in primary[name]["by_cap"].values():
            if table:=record["singleton_false_positive"]:replay(spec,table)
    for case in primary["two_traces"]:
        replay(SPECS["Rplus"],case["public"]);replay(SPECS["Rplus"],case["aut"])
    for pos,neg in [("Rplus","Rminus"),("original","negated")]:
        P,_,_=problem(SPECS[pos]);Q,_,_=problem(SPECS[neg])
        assert len({(P[i^10][0]-Q[i][0],P[i^10][1]-Q[i][1]) for i in range(16)})==1
    print(json.dumps(result,sort_keys=True,indent=2))

if __name__=="__main__":main()
