import itertools as I
from fractions import Fraction as F
import json

def dot(u,t): return (u&t).bit_count()&1
def score(q,k):
    # Direct truth-pattern distance for all possible archive symbols.
    ts=range(1<<k)
    words=list(I.product(range(2), ts))
    ok=0
    for b,w in words:
        errors=min(sum((b^dot(w,t))!=(c^dot(u,t)) for t in ts) for c,u in q)
        ok += len(ts)-errors
    return 1-F(ok,len(words)*len(ts))
def small_exhaustive():
    words=list(I.product(range(2),range(4)))
    pools={}
    classes={0:{0},1:{0,2},2:{0,2,3},3:set(range(4))}
    for mask in range(1,256):
        q=[word for i,word in enumerate(words) if (mask>>i)&1]
        ans=score(q,2)
        for h,us in classes.items():
            if set(u for _,u in q)<=us:
                for budget in (1,2,4,8):
                    if len(q)<=budget: pools[h,budget]=min(pools.get((h,budget),F(1)),ans)
    for h,us in classes.items():
        for budget in (1,2,4,8):
            expect=F(1,2) if budget==1 else (1-F(min(budget,2*len(us)),8))/2
            assert pools[h,budget]==expect
    return [[pools[h,b] for b in (1,2,4,8)] for h in classes]
def assay(selected,law,wrong_law=False,wrong_ref=False):
    a=F(3,4)
    risk=F(0)
    traces=set()
    for b,w,z,ucoin in I.product(range(2),range(8),range(2),range(2)):
        # Fixed enrollment of both signs for each authorized selected frequency.
        label=(w,b) if w in selected else (0,ucoin)
        address,sign=label
        truth=b^dot(w,law)^z
        normalized_ref_reply=z
        for ref_mass,ref in [(1-a,None)]+([(a/2,0),(a/2,1)] if wrong_ref else [(a,normalized_ref_reply)]):
            for law_mass,reply in ([(F(1,2),0),(F(1,2),1)] if wrong_law else [(F(1),dot(address,law))]):
                # Compiled wrong-root law control ignores the untrusted ticket.
                if wrong_law: reply=0
                pred=(sign^reply^ref) if ref is not None else 0
                traces.add(address)
                risk+=F(1,64)*ref_mass*law_mass*(pred!=truth)
    return risk,sorted(traces)
def main():
    exact=small_exhaustive()
    suites = dict(adaptive_w3=({0,1,2,3},False,False),static_w3=({0,1},False,False),
       two_nonzero_addresses=({0,1,2},False,False),wrong_law=({0},True,False),
       adaptive_w4=(set(range(8)),False,False),wrong_reference=(set(range(8)),False,True))
    expect=[F(5,16),F(13,32),F(23,64),F(29,64),F(1,8),F(1,2)]
    out={}
    for (key,args),e in zip(suites.items(),expect):
        selected,l,r=args
        scored=[assay(selected,t,l,r) for t in range(8)]
        assert all(v==e for v,_ in scored)
        out[key]=dict(risk_by_law=[v for v,_ in scored],addresses=scored[0][1])
    # Shared preassigned row 1: raw scored truth A XOR [row·l] remains fair for both laws
    # and for independent shuffled truth; enrolled pairing is what reveals row·l.
    q=[[sum((mask^dot(1,t))==y for mask in range(2)) for y in range(2)] for t in range(8)]
    assert q==[[1,1]]*8
    return dict(suites=out, exhaust_k2=exact,predictor_subsets=255,
                identical_truth_marginal_counts=q)
if __name__=='__main__': print(json.dumps(main(),default=str,indent=2,sort_keys=True))
