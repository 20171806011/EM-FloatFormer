"""Cross-check operational paths, two compositional orders, pruning, and decoder certificates."""
from collections import Counter
from fractions import Fraction as Q
import hashlib
from itertools import product, combinations
import json
from math import prod
import engine as dp
import fixtures
import oracle
import pricing as lp
import late
import tiers
import routing
import binary_price
import crosscheck

if not __debug__:
    raise RuntimeError("Run without -O. Assertions are part of this checker.")


def stable(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, default=str, separators=(",",":"))


def digest(obj):
    return hashlib.sha256(stable(obj).encode()).hexdigest()


def check_gate():
    independent = oracle.analytic_gate()
    results = {}
    for aligned in (False,True):
        stages = fixtures.gate(aligned)
        initial = dp.local(stages[0])
        assert [dp.optimum(initial,(c,)) for c in (0,1,2)] == [None,0,0]
        assert len(initial) == 3
        for (a,) in initial:
            assert a.p == (Q(1,2),Q(1,2)) and set(a.peak) == {(0,),(1,)}
        raw,n = dp.compile_chain(stages)
        trimmed,_ = dp.compile_chain(stages,prune=True)
        assert set(raw) == oracle.all_traces(stages)
        assert all(oracle.trace(stages,p.choices()) == a for a,p in raw.items())
        assert dp.minima(trimmed,[0]) == oracle.direct_region(raw,[0])
        for cap in range(3):
            actual = dp.optimum(raw,(cap,))
            assert actual == dp.optimum(trimmed,(cap,)) == independent[int(aligned),cap]
            assert actual == (None if cap == 0 else Q(int(aligned and cap==1),4))
        results["aligned" if aligned else "opposed"] = {
            "controllers":oracle.count_rules(stages), "products":n, "raw":len(raw),
            "isolated":dp.minima(initial,[0]), "joint":dp.minima(trimmed,[0])}
    # Exhaust all two-exit deterministic binary bills with the same marginal.
    distinct = []
    for a,b,d in product(product((0,1), repeat=2), repeat=3):
        if sorted(a) != sorted(b):
            continue
        optimal = [max(x+y for x,y in zip(z,d)) for z in (a,b)]
        if optimal[0] != optimal[1]:
            distinct.append([a,b,d,optimal])
    assert len(distinct) == 4 and all(sorted(t[3]) == [1,2] for t in distinct)
    results["exhaustive_binary_bill_separations_ordered"] = distinct
    return results


def check_active():
    out = []
    for related,k in product((False,True),(1,2)):
        stages = fixtures.evidence(related,k)
        joint,n = dp.compile_chain(stages)
        pruned,count = dp.compile_chain(stages,prune=True)
        assert dp.minima(joint,[0]) == dp.minima(pruned,[0])
        mid,_ = dp.compile_chain(stages[:2])
        assert all(a[0].loss == Q(1,2) and max(a[0].peak)==(0,) for a in mid)
        for a,w in joint.items():
            assert oracle.trace(stages,w.choices()) == a
        without,with_read = [dp.optimum(pruned,(b,))-Q(1,2) for b in (0,1)]
        assert without == Q(1,2)
        assert with_read == oracle.active_bayes(related,k) == Q(1 if related and k==2 else 2,8)
        best = next(p.choices() for a,p in pruned.items()
                    if a[0].loss == Q(1,2)+with_read and a[0].peak == ((1,),))
        commands = [[law.index(1) for law in policies] for _,policies in best]
        out.append({"informative":related,"width":k, "stage_loss":Q(1,2), "no_read":without,
                    "late_loss":with_read,"possible_controllers":oracle.count_rules(stages),
                    "products_raw":n,"products_pruning":count,"witness_command_indices":commands})
    return out


def check_blind():
    ans = {}
    for remember in (False,True):
        stages = fixtures.blind(remember)
        tables,_ = dp.compile_chain(stages,prune=False)
        all_traces = oracle.all_traces(stages)
        assert all_traces == set(tables)
        trimmed,_ = dp.compile_chain(stages,prune=True)
        assert dp.minima(trimmed,[0,1]) == oracle.direct_region(all_traces,[0,1])
        points = {(a.loss,b.loss) for a,b in tables}
        lo = min(max(x,y) for x,y in points)
        assert {(0,1),(1,0)} <= points and ((Q(1,2),Q(1,2)) in points) == remember
        assert lo == (Q(1,2) if remember else Q(3,4))
        if not remember:
            expected = {(1-(1-a)*(1-b),1-a*b) for a,b in product((Q(i,8) for i in range(9)),repeat=2)}
            assert points == expected
        ans["two_cells" if remember else "one_cell"] = {
            "risk_pairs":len(points),"midpoint":remember,"minimax":lo,
            "pareto":[t[:2] for t in dp.minima(trimmed,[0,1])]}
    return ans


def check_programs():
    counter = Counter()
    records = []
    for seed in range(36):
        chain = fixtures.tiny(seed)
        raw,n = dp.compile_chain(chain)
        reduced,m = dp.compile_chain(chain,prune=True)
        other,o = dp.compile_chain(chain,prune=False,balanced=True)
        direct = oracle.all_traces(chain)
        assert set(raw) == set(other) == direct
        assert set(reduced) <= direct
        assert all(any(dp.refines(a,b) for a in reduced) for b in raw)
        assert all(oracle.trace(chain,p.choices()) == a for a,p in reduced.items())
        count = 0
        regions = []
        for size in range(1,4):
            for starts in combinations(range(3),size):
                base = oracle.direct_region(direct,starts)
                assert dp.minima(reduced,starts) == base
                regions.append(base)
                count += 1
        counter.update(games=1,controllers=oracle.count_rules(chain),products=n,balanced_products=o,
                       pruned_products=m,raw=len(raw),reduced=len(reduced),subsets=count,
                       partial=sum(0 < sum(x.ok for x in p) < 3 for p in raw))
        records.append((len(raw),len(reduced),digest(sorted(raw)),digest(regions)))
    assert counter["partial"] > 0 and counter["reduced"] < counter["raw"]
    return {"totals":dict(counter),"per_game_checksums":records}


def check_size():
    chain = fixtures.toggles(96)
    raw,products = dp.compile_chain(chain,balanced=True)
    assert len(raw) == 97
    counts = set()
    for (a,b),proof in raw.items():
        k = sum(choices[0][1] for _,choices in proof.choices())
        assert k.denominator == 1
        k = int(k)
        p = (1-Q(1,3**k))/2
        assert a.p == (1-p,p) and b.p == (p,1-p)
        for entry in (a,b):
            assert all(peak == ((k,96-k) if mass else (0,0))
                       for peak,mass in zip(entry.peak,entry.p,strict=True))
        counts.add(k)
    assert counts == set(range(97)) and len(dp.minima(raw,[0,1])) == 97
    large = fixtures.dyadic(12)
    separate,products2 = dp.compile_chain(large,balanced=True)
    assert {s[0].p[1] for s in separate} == {Q(x,2**12) for x in range(2**12)}
    for s,w in separate.items():
        n = sum(int(law[0][1])<<j for j,(_,law) in enumerate(w.choices()))
        assert s[0].p[1] == Q(n,2**12) and s[1].p[1] == Q(n+1,2**12)
    return {"toggle_steps":96,"toggle_programs":oracle.count_rules(chain),
            "toggle_profiles":len(raw),"toggle_pair_products":products,
            "growth_steps":12, "growth_profiles":len(separate),"growth_pair_products":products2}


def verify_bounds(k, c, F, cert):
    """Check overlap and jump bounds without reference to the optimization tableau."""
    oracle.audit_exact(k,c,F,cert)
    sig, w = lp.signatures(k,c)
    reverse,collision = lp.reconstruct(k,c,F)
    assert (cert["value"] == 0) == (collision is None)
    if reverse is not None:
        for i, outer in enumerate(k):
            for x, row in enumerate(outer):
                for s in range(len(w)):
                    mass = sum(row[j]*F[j][a]*reverse[a][s] for j in range(len(w))
                               for a in range(len(reverse)))
                    assert mass == row[s]
                    for j in range(len(w)):
                        if row[j] and any(F[j][a]*reverse[a][s] for a in range(len(reverse))):
                            assert c[i][x][j] == c[i][x][s]
    if cert["value"] is None:
        return None
    lower = Q(0)
    for r,t in combinations(range(len(w)),2):
        share = sum(min(x,y) for x,y in zip(F[r],F[t],strict=True))
        evidence = sum(abs(x-y) for x,y in zip(sig[r][0],sig[t][0],strict=True))/2
        bound = share*w[r]*w[t]*evidence**2/(w[r]+w[t])/len(k)
        lower = max(lower, bound)
        for i, outer in enumerate(k):
            for x, row in enumerate(outer):
                for u,v in ((r,t),(t,r)):
                    if row[v] and any(a < b for a,b in zip(c[i][x][u],c[i][x][v],strict=True)):
                        # Conditional on an input u, every path routed through a code
                        # accessible from v must clear the higher charge of v.
                        cross = sum(p for p,q in zip(F[u],F[v],strict=True) if q > 0)
                        lower = max(lower, row[u]*cross)
    assert lower <= cert["value"]
    return lower


def binary_lp():
    totals, results = Counter(), []
    for x,y in product((Q(j,4) for j in range(5)),repeat=2):
        # Discard the two cases in which an entire column is dormant.
        if x == y and x in (0,1):
            continue
        k = [[[x,1-x]],[[y,1-y]]]
        positions = [(i,j) for i in range(2) for j in range(2) if k[i][0][j]]
        for bits in product((0,1),repeat=len(positions)):
            tags = dict(zip(positions,bits,strict=True))
            c = [[[(tags.get((i,j),0),) for j in range(2)]] for i in range(2)]
            for index,F in enumerate((lp.deterministic([0,0]),lp.deterministic([0,1]),
                            ((Q(1,3),Q(2,3)),(Q(0),Q(1))), ((Q(1,2),Q(1,2)),(Q(1,2),Q(1,2))))):
                cert = lp.solve(k,c,F)
                lower = verify_bounds(k,c,F,cert)
                front, test = binary_price.verify(k,c,F,cert)
                totals["binary_active_probes"] += test.get("test_count", 0)
                totals["binary_sweep_segments"] += len(front.get("bounds",[]))
                probes = oracle.binary_probes(k,c,F)
                totals["bet_tests"] += probes["bets"]
                totals["fee_tests"] += probes["fees"]
                bets_bad = probes["max_bet_increase"] > 0
                fees_bad = probes["max_fee_increase"] > 0
                totals["both_fail" if bets_bad and fees_bad else
                       "only_bets" if bets_bad else "only_fees" if fees_bad else "pass_probes"] += 1
                assert (not bets_bad and not fees_bad) == (cert["value"]==0)
                if not index:
                    # Independent one-dimensional solution. The allowed endpoint must
                    # be present and carry the largest original bill for both entrances.
                    opts = [j for j in range(2) if all(k[i][0][j] and c[i][0][j] == max(c[i][0])
                                                     for i in range(2))]
                    if len(opts)==2:
                        direct = abs(x-y)/2
                    elif opts:
                        direct = max(1-k[i][0][opts[0]] for i in range(2))
                    else:
                        direct = None
                    assert cert["value"] == direct
                    totals["analytic_subset"] += 1
                totals["instances"] += 1
                if cert["value"] is None:
                    totals["infeasible"] += 1
                else:
                    totals["primal_dual"] += 1
                    totals["lossless"] += int(cert["value"] == 0)
                    totals["positive_tight_bound"] += int(0 < lower == cert["value"])
                    totals["pivots"] += cert["pivots"]
                results.append([x,y,bits,index,cert["value"],lower])
    return {"counts":dict(totals),"result_digest":digest(results)}


def ledger_examples():
    out = {}
    collapse = lp.deterministic([0,0])
    def record(name,k,c,F,expected=None):
        cert = lp.solve(k,c,F)
        lower = verify_bounds(k,c,F,cert)
        if expected is not None:
            assert cert["value"] == expected
        out[name] = {"k":k,"c":c,"F":F,"signatures":lp.codebook(k,c),
                     "lower":lower,"certificate":cert,
                     "scalar_witness":oracle.service_game(k,c,F,cert) if cert["value"] is not None else None}
    rare = [[[Q(1023,1024),Q(1,1024)]]]
    record("rare_free",rare,[[[(0,),(0,)]]],collapse,0)
    record("rare_billed",rare,[[[(0,),(1,)]]],collapse,Q(1023,1024))
    record("crossed_support",[[[1,0]],[[0,1]]],[[[(0,),(0,)]]]*2,collapse)
    assert out["crossed_support"]["certificate"]["value"] is None
    record("crossed_costs",[[[Q(1,2),Q(1,2)]]]*2,
           [[[(0,),(1,)]],[[(1,),(0,)]]],collapse)
    assert out["crossed_costs"]["certificate"]["value"] is None
    record("external_correlation",[[[Q(3,8),Q(1,8)],[Q(1,8),Q(3,8)]]],
           [[[(0,),(0,)],[(0,),(0,)]]],collapse,Q(1,4))
    # Same total law of the signal. One hidden entrance, two external marks.
    record("external_independent",[[[Q(1,4),Q(1,4)],[Q(1,4),Q(1,4)]]],
           [[[(0,),(0,)],[(0,),(0,)]]],collapse,0)
    # Four signal columns, two latent states per entrance, two independently capped bills.
    k = [[[Q(q,21) for q in row] for row in ((1,2,1,2),(2,4,3,6))],
         [[Q(q,18) for q in row] for row in ((2,4,1,2),(1,2,2,4))]]
    c = [[[(int(i==1 and x==0 and j==1),int(j>1))
           for j in range(4)] for x in range(2)] for i in range(2)]
    sig,w = lp.signatures(k,c)
    assert lp.codebook(k,c)==(0,1,2,2)
    record("three_needed",k,c,lp.deterministic([0,1,2,2]),0)
    record("two_test",k,c,lp.deterministic([0,0,1,1]))
    record("stochastic_split",k,c,((Q(1),Q(0),Q(0)),(Q(1,3),Q(2,3),Q(0)),
                                    (Q(0),Q(0),Q(1)),(Q(0),Q(0),Q(1))))
    # Check every deterministic first writer of width two through an exact decoder LP.
    prices = {}
    for labels in product((0,1),repeat=4):
        F = lp.deterministic(labels,2)
        score = lp.solve(k,c,F)
        verify_bounds(k,c,F,score)
        prices["".join(map(str,labels))] = score["value"]
    assert min(v for v in prices.values() if v is not None) == out["two_test"]["certificate"]["value"]
    out["two_label_prices"] = prices
    return out, sig


def permission_check(sig):
    # Compare independent assignment enumeration to the mask DP for all 4x3 edge patterns.
    allowed_writers = [f for f in product(range(3),repeat=4)
                       if all(f[r] != f[s] or sig[r] == sig[s] for r,s in combinations(range(4),2))]
    ok, verdicts = 0, []
    for bits in product(range(8),repeat=4):
        allowed = [[bool(mask & (1<<m)) for m in range(3)] for mask in bits]
        choice = lp.assign(sig,allowed)
        brute = any(all(allowed[r][z] for r,z in enumerate(f)) for f in allowed_writers)
        assert brute == (choice is not None)
        if choice is not None:
            assert choice in allowed_writers and all(allowed[r][z] for r,z in enumerate(choice))
            ok += 1
        verdicts.append(brute)
    return {"graphs":len(verdicts),"feasible":ok,"verdict_checksum":digest(verdicts)}


def main():
    examples, sig = ledger_examples()
    checks = {"hard_gate":check_gate(),"active":check_active(),"nonconvex":check_blind(),
              "raw_vs_unrolled":check_programs(),"size":check_size(),"price_examples":examples,
              "permission_graphs":permission_check(sig),"binary_lp":binary_lp(),"late":late.run(),
              "tiers":tiers.run(),"routing":routing.run(),"binary_price":binary_price.run(),
              "crosscheck":crosscheck.run()}
    print(json.dumps(checks, sort_keys=True, indent=2, default=str))


if __name__ == "__main__":
    main()
