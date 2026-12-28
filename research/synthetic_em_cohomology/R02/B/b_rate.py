"""Finite abstract phase-coordinate coding, no physical signal processing.
Run python -B b_rate.py > b_results.json. Standard library only.
All losses are exact fractions; deterministic encoders exhaust 4140 partitions of an 8-element set.
"""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as F
from functools import lru_cache
import json, math
X=tuple(range(8)); A={"Q3":(1,2,4,3),"Q4":(1,2,4,7)}
LAMBDAS=[F(1),F(1,2),F(1,3),F(1,4)]
def par(a,x):return (a&x).bit_count()%2
def noise():
    return {
      "perfect":[1,0,0,0,0,0,0,0],
      "iid_1_8":[7**(3-n.bit_count()) for n in X],
      "iid_1_4":[3**(3-n.bit_count()) for n in X],
      "common_1_4":[3,0,0,0,0,0,0,1]}
def partition(mapping):
    d={}
    for v,s in enumerate(mapping):d.setdefault(s,0);d[s]|=1<<v
    return tuple(sorted(d.values()))
def partitions():
    def rec(clusters,x):
        if x==8:
            yield tuple(sorted(clusters));return
        for j in range(len(clusters)):
            c=list(clusters);c[j]|=1<<x
            yield from rec(c,x+1)
        yield from rec(clusters+[1<<x],x+1)
    return tuple(rec([],0))
PARTS=partitions()
assert len(PARTS)==len(set(PARTS))==4140
def span(cols):
    s={0}
    for c in cols:s|={v^c for v in list(s)}
    return s
def linear_sets(k,coords):
    out=set()
    for c in combinations(coords,k):
        if len(span(c))!=1<<k:continue
        out.add(partition(tuple(sum(par(a,x)<<i for i,a in enumerate(c)) for x in X)))
    return sorted(out)
def counts(q,weights):
    # Count (y,q_i(x)) with x uniform and noise weights; thus each y has sum D.
    D=sum(weights)
    return [[sum(weights[n] for n in X if par(a,y^n)==v)
           for a in q for v in (0,1)] for y in X]
def local(q,weights,lam):
    n=counts(q,weights);rows={}
    for S in range(1,256):
        t=[sum(n[y][j] for y in X if S>>y&1) for j in range(len(q)*2)]
        C=R=W=0;action=[]
        for a,b in zip(t[::2],t[1::2]):
            # lexical order on loss/rejection count/wrong count/action gives deterministic tie.
            loss,reject,err,act=min((b*lam.denominator,0,b,0),
               (a*lam.denominator,0,a,1),
               ((a+b)*lam.numerator,a+b,0,2))
            C+=loss;R+=reject;W+=err;action.append(act)
        rows[S]=(C,R,W,tuple(action))
    return rows
def evaluate(p,r):
    return tuple(sum(r[s][j] for s in p) for j in range(3))
def xstat(n,d):return str(F(n,d))
def best(candidates,r,weights,lam,q):
    score,p=min((evaluate(p,r),p) for p in candidates)
    C,R,W=score;D=8*len(q)*sum(weights)
    return {"loss":xstat(C,D*lam.denominator),"reject_prob":xstat(R,D),
      "wrong_prob":xstat(W,D),"conditional_wrong":xstat(W,D-R) if R<D else None,
      "cluster_count":len(p),"masks":p,"actions":[r[s][3] for s in p],
      "raw_wrong_mass":W,"raw_reject_mass":R,"mass_denominator":D}
def packed_bytes(maps,k):
    assert len(maps)==8
    states=0
    for c in maps:assert 0<=c<1<<k;states=(states<<k)|c
    raw=states.to_bytes(k,"big")
    unpack=tuple((int.from_bytes(raw,"big")>>((7-j)*k))&((1<<k)-1) for j in range(8))
    assert unpack==tuple(maps)
    return raw.hex()
def report():
    rows=[];linear={k:linear_sets(k,tuple(range(1,8))) for k in range(4)}
    direct={k:linear_sets(k,(1,2,4)) for k in range(4)}
    brute_cls=[p for p in PARTS if len(p)<=2]
    for nn,w in noise().items():
        for qn,q in A.items():
            for lam in LAMBDAS:
                r=local(q,w,lam)
                for k in range(4):
                    classes={"nonlinear":(p for p in PARTS if len(p)<=1<<k),
                             "linear":linear[k],"direct":direct[k]}
                    vals={}
                    for c,pc in classes.items():
                        b=best(pc,r,w,lam,q)
                        # Eight fixed-width source records, one representative of each observed value.
                        maps=[next(j for j,S in enumerate(b["masks"]) if S>>y&1) for y in X]
                        b["eight_record_bytes"]=k;b["eight_record_payload_hex"]=packed_bytes(maps,k)
                        vals[c]=b
                        rows.append({"noise":nn,"queries":qn,"reject_cost":str(lam),"k_bits":k,
                             "single_byte_aligned_width":(k+7)//8,"class":c,**b})
                    assert F(vals["nonlinear"]["loss"])<=F(vals["linear"]["loss"])<=F(vals["direct"]["loss"])
                    if k==3:
                        assert len({b["loss"] for b in vals.values()})==1
                # Independently check all Boolean assignments of one-bit messages, not partition generator.
                b0=min(evaluate(partition(tuple((s>>x)&1 for x in X)),r)
                         for s in range(256))
                assert b0==min(evaluate(p,r) for p in brute_cls)
    return rows,{"all_partitions":len(PARTS),"linear_partitions":{k:len(v) for k,v in linear.items()},
         "direct_partitions":{k:len(v) for k,v in direct.items()},"all_boolean_assignments_per_condition":256,
         "number_of_one_bit_crosscheck_conditions":len(noise())*len(A)*len(LAMBDAS)}

def fourier():
    out={}
    for nn,w in noise().items():
        for name,q in A.items():
            D=sum(w);g=[F(sum(z*(-1)**par(a,n) for n,z in enumerate(w)),D) for a in q]
            v=max(sum(abs(sum(sig[j]*g[j]*(-1)**par(a,y) for j,a in enumerate(q))) for y in X)
                  for sig in product([-1,1],repeat=len(q)))/len(X)/len(q)
            actual=best((p for p in PARTS if len(p)<=2),local(q,w,F(1)),w,F(1),q)
            predicted=(1-v)/2
            assert predicted==F(actual["loss"])
            out[nn+"/"+name]={"loss":str(predicted),"optimal_correlation":str(v),"query_noise_spectrum":list(map(str,g)),
                                "sign_patterns":2**len(q),"source_points_per_sign":8}
    return out

def consistent():
    out={}
    for name,q in A.items():
        C=[tuple(par(a,x) for a in q) for x in X]
        d=lambda x,y:sum(a!=b for a,b in zip(x,y))
        for M in (1,2,3,4,5,6,7,8):
            codes=list(combinations(C,M))
            score,center=min((sum(min(d(c,x) for c in code) for x in C),code) for code in codes)
            uncon=best((p for p in PARTS if len(p)<=M),local(q,noise()["perfect"],F(1)),noise()["perfect"],F(1),q)
            out[name+"/"+str(M)]={"free_loss":uncon["loss"],"consistent_loss":str(F(score,32)),
                           "center_sets_examined":len(codes),"centers":center}
        # Fixed legal center pairs, allowing equality.
        assert min(sum(min(d(c,x),d(z,x)) for x in C) for c,z in (tuple(sorted([c,z])) for c in C for z in C))==int(F(out[name+"/2"]["consistent_loss"])*32)
    return out
if __name__=="__main__":
    rows,meta=report()
    assert len(rows)==384
    print(json.dumps({"protocol":"R02-B-v1","rows":rows,"partition_evidence":meta,
      "fourier":fourier(),"consistent":consistent()},sort_keys=True,indent=2))
