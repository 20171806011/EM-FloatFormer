"""Rational/integer provenance fixtures and independent bounded enumerations."""
from itertools import combinations,product
from random import Random
import json
import planner as P

def spec(n,closure,eta=(0,0),all_=True,wrap=False):
    p=32
    old=[[(5*i+7)%p,(11*i+9)%p] for i in range(n)]
    for k in range(2):old[-1][k]=(closure[k]-sum(x[k] for x in old[:-1]))%p
    pairs=list(combinations(range(n),2)) if all_ else [(i,(i+1)%n) for i in range(n)]
    if wrap:pairs+= [(n-1,0)]
    def R(a,b,k):
        return {"id":f"{a}->{b}@{k}","a":a,"b":b,"tone":k,"eta_ticks":eta[k],"cost":1,
                "session":"certified-T","authenticated":True,"acquisition":"fresh"}
    jobs=[R(a,b,k) for a,b in pairs for k in range(2)]
    return {"modulus":p,"target_session":"certified-T","archive":old,"menu":jobs,
            "target":{"kind":"all_differences"}}

def test_fixed():
    counted=0
    for n in range(3,7):
        all_=list(combinations(range(n),2))
        masks=range(1,1<<(n-1)) # modulo complementary cut symmetry
        cross=[(S,list(P.crosses(S,i,(i+1)%n) for i in range(n)).count(True)) for S in masks]
        for f in range(0,n+2):
            bound=P.universal_formula(n,f)
            cert=P.new_edges(n,f)
            assert len(cert)==bound and P.ring_failcut(n,f,cert) is None
            if bound:
                # No need to enumerate smaller cardinalities: a feasible set
                # grows monotonically, so checking bound-1 already excludes all.
                for sel in combinations(all_,bound-1):
                    assert any(m<=2*f and not any(P.crosses(S,u,v) for u,v in sel)
                               for S,m in cross)
                    counted+=1
    for n in range(3,13):
        for f in (0,1,2,3,n,n+1):
            cert=P.new_edges(n,f); assert len(cert)==P.universal_formula(n,f)
            assert P.ring_failcut(n,f,cert) is None
    return counted

def test_adaptive():
    counts={}
    for n in range(3,12):
        s=spec(n,(0,1)); r=P.preread(s)
        fixed=r["fixed"][0] if r["fixed"] else "large"
        assert r["world_count"]==n
        assert r["adaptive_cost"]==(n-1).bit_length()
        if n<=7: assert fixed==(n+1)//2
        assert P.preread(spec(n,(0,1),all_=False))["adaptive_cost"]==n-1
        wk=P.preread(spec(n,(0,1),eta=(0,1)))
        assert wk["adaptive_cost"] is None and wk["no_plan_witness"] is not None
        counts[n]=[fixed,r["adaptive_cost"]]
    return counts

def test_arc_and_cut():
    rng=Random(62111); worlds_checked=0
    for n in range(3,12):
        for _ in range(15):
            p=32; old=[tuple(rng.randrange(p) for _ in range(2)) for i in range(n)]
            S,worlds=P.seal_states(old,p)
            if any(S): assert len({tuple(x) for x in worlds.values()})==n
            for e,x in worlds.items():
                stale=[i for i,r in enumerate(old) if r!=tuple((b-a)%p for a,b in zip(x[i],x[(i+1)%n]))]
                assert stale==([] if not any(S) else [e])
                for a,b in product(range(n),repeat=2):
                    if a==b:continue
                    C=P.arc(n,a,b)
                    f=tuple((sum(old[i][k] for i in C)-int(e in C)*S[k])%p for k in range(2))
                    assert f==tuple((b-a)%p for a,b in zip(x[a],x[b]))
                    worlds_checked+=1
    cnt=0
    for n in range(3,5):
        # independent verify graph-cut iff all compatible small worlds agree
        # whenever their whole archive records differ at <=2f and trust agrees.
        E=list(combinations(range(n),2));modes=2
        for f in (0,1,2):
            for j in range(12):
                archives=[tuple((rng.randrange(modes),*rng.choice(E)) for _ in range(rng.randrange(1,5)))
                          for _ in range(rng.randrange(2,6))]
                curr=[tuple((rng.randrange(modes),*rng.choice(E)) for _ in range(rng.randrange(1,4)))
                      for _ in range(rng.randrange(0,3))]
                key=rng.randrange(modes); u,v=rng.choice(E)
                demands=[(key,[(-1 if i==u else 1 if i==v else 0) for i in range(n)])]
                res=P.graph_cover(n,modes,archives,curr,[],demands,f)
                def crosses(ys,A):return any(ys[k][a]!=ys[k][b] for k,a,b in A)
                alias=any(ys[key][u]!=ys[key][v] and
                          not any(crosses(ys,A) for A in curr) and
                          sum(crosses(ys,A) for A in archives)<=2*f
                          for ys in product(list(product((0,1),repeat=n)),repeat=modes))
                assert ("unresolved_cut" in res)==alias
                cnt+=1
    return worlds_checked,cnt

def actual():
    s=spec(9,(4,12),eta=(4,4))
    s["target"]={"kind":"contrast","a":1,"b":6,"coeff":[-1,1]}
    s["menu"] +=[{"id":"outdated","a":1,"b":6,"tone":1,"eta_ticks":0,"cost":1,
                    "session":"other-T","authenticated":True,"acquisition":"fresh"}]
    r=P.preread(s);assert r["adaptive_cost"]==1 and r["adaptive"]["first"]=="1->6@1"
    for e,w in P.seal_states(s["archive"],32)[1].items():
        R=[R for R in s["menu"] if R["id"]==r["adaptive"]["first"]][0]
        act={R["id"]:P.outcomes(R,w,32)}
        rr=P.preread(dict(s,actual_returns=act))
        assert len(set(rr["compatible_after_reports"].values()))==1
        assert rr["compatible_after_reports"][e]==P.target_of(w,32,s["target"])
    s0=spec(9,(0,0)); assert P.preread(s0)["adaptive_cost"]==0
    sd=spec(9,(5,5)); sd["target"]=s["target"]; assert P.preread(sd)["adaptive_cost"]==0
    # Group reuse across two frequencies; neither unchecked duplicates nor
    # a one-tone good receipt can cover a two-tone relative target alone.
    foot=[((0,0,1),(0,0,2),(1,0,1),(1,0,2)),
          ((0,1,3),(1,1,3)),((0,2,3),(1,2,3))]
    target=[(0,[-1,0,0,1]),(1,[-1,0,0,1])]
    one_and_two=[("single0",1,((0,0,3),)),("single1",1,((1,0,3),)),("bundle",1,((0,0,3),(1,0,3)))]
    ans=P.graph_cover(4,2,foot,[],one_and_two,target,1)
    singles=P.graph_cover(4,2,foot,[],one_and_two[:2],target,1)
    reject=P.graph_cover(4,2,foot,[],one_and_two[:1],target,1)
    assert ans["minimum"]==(1,("bundle",)) and singles["minimum"]==(2,("single0","single1"))
    assert "unresolved_cut" in reject
    return {"single_query":{k:r[k] for k in ("closure_ticks","world_count","target_values","adaptive","fixed","untrusted_or_wrong_session_excluded")},
            "same_two_tone_closure_target_needs":0,"zero_closure_needs":0,
            "grouped":dict(bundle=ans["minimum"],separate=singles["minimum"],one_tone=reject)}

if __name__=="__main__":
    x,y=test_arc_and_cut()
    print(json.dumps(dict(exhaustive_fixed_ring_small_plans=test_fixed(),
                          fixed_and_adaptive=test_adaptive(),arc_world_checks=x,
                          grouped_cut_bit_world_fixtures=y,certificate=actual()),indent=2,sort_keys=True))
