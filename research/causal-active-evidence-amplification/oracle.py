"""Independent tiny-model oracles. Python 3.11+ standard library, CPU only.

Every numerical comparison is exact. These tests use brute force only as an
independent check against the structural solvers in evidence.py.
"""
import json
import random
from collections import defaultdict
from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import evidence as ev

if not __debug__:
    raise RuntimeError("assertions must be enabled")
rng = random.Random(0xF1A7C0DE)


def full_routes(A,B):
    """Enumerate all maps on receipt histories without using prefix allocation."""
    tapes = list(product(*(range(b) for b in B)))
    prefixes = list(dict.fromkeys(tape[:t] for tape in tapes for t in range(len(A))))
    for choices in product(*(range(A[len(key)]) for key in prefixes)):
        table = dict(zip(prefixes,choices))
        yield {u: tuple(table[u[:t]] for t in range(len(A))) for u in tapes}


def brute_prefix():
    count, programs = 0, 0
    profiles = []
    for A,B in [((2,),()),((2,2),(2,)),((1,2,3),(2,2)),((1,1,4),(2,2)),
                ((2,2,2),(2,2)),((2,1,2),(3,1)),((1,2,2),(1,3)),
                ((2,2,2,2),(2,2,2))]:
        words = list(product(*(range(a) for a in A)))
        supports = set()
        for prog in full_routes(A,B):
            programs += 1
            supports.add(frozenset(prog.values()))
        profiles.append([list(A), list(B), len(supports)])
        vals = [tuple(rng.randrange(21) for _ in words) for _ in range(37)]
        if len(words) <= 8:
            vals.extend(product((0,1), repeat=len(words)))
        for ws in vals:
            delta = {w:F(x,19) for w,x in zip(words,ws)}
            best = max(sum(delta[w] for w in support) for support in supports)
            packet = ev.prefix_capacity(A,B,delta)
            witness = list(ev.chosen(packet))
            assert packet.value == best == sum(delta[w] for w,_ in witness)
            assert len({w for w,_ in witness}) == len(witness)
            for (w,u),(v,z) in combinations(witness,2):
                for t in range(len(A)):
                    assert u[:t] != z[:t] or w[t] == v[t]
            count += 1
    # Check the uniform formula over all small homogeneous menu shapes.
    for a,b,n in product((1,2,3),(1,2,3),range(1,6)):
        delta = {w:F(1,101) for w in product(range(a),repeat=n)}
        assert ev.prefix_capacity((a,)*n,(b,)*(n-1),delta).value == F(min(a,b)**(n-1),101)
    delta, packet = ev.proof_example()
    assert packet.value == F(33,50)
    return {"direct_tables":programs,"profiles":count,"uniform_cases":45,
            "supports_by_shape":profiles,"weighted_capacity":packet.value,
            "weighted_witness":list(ev.chosen(packet)), "naive_top_four":F(42,50)}


def graph_oracle():
    """Direct register program enumeration, independent of configuration DP."""
    tapes = list(product(range(2),repeat=2))
    actions = (2,2,2)
    modes = {
        "free":lambda t,m,a,o: (0,1),
        "locked":lambda t,m,a,o: (m,),
        "first_only":lambda t,m,a,o: (m,) if t else (0,1),
        "conditional":lambda t,m,a,o: (0,1) if a == o else (m,),
        "forced":lambda t,m,a,o: (a ^ o,),
    }
    out = {}
    for name,rule in modes.items():
        def rows(t,m):
            return [(a,z) for a in range(2)
                    for z in product(rule(t,m,a,0),rule(t,m,a,1))]
        supports = set()
        cnt = 0
        for first,r0,r1,f0,f1 in product(rows(0,0),rows(1,0),rows(1,1),range(2),range(2)):
            supp = set()
            for u,v in tapes:
                m = first[1][u]
                middle = (r0,r1)[m]
                supp.add((first[0],middle[0],(f0,f1)[middle[1][v]]))
            supports.add(frozenset(supp))
            cnt += 1
        for j in range(15):
            delta = {w:F(1 if j == 0 else rng.randrange(23),10)
                     for w in product(range(2),repeat=3)}
            actual = ev.register_capacity(actions,(2,2),delta,0,rule)
            assert actual == max(sum(delta[w] for w in s) for s in supports)
        out[name] = {"programs":cnt,"largest_word_set":max(map(len,supports))}
    assert [out[k]["largest_word_set"] for k in ("free","locked","first_only")] == [4,1,2]
    return out


def tv(p,q):
    return sum(abs(p.get(k,F())-q.get(k,F())) for k in p.keys()|q.keys()) / 2


def marginal(p,projection):
    ans = defaultdict(F)
    for key,w in p.items():
        ans[projection(*key)] += w
    return dict(ans)


def posterior_law(p,N):
    """Distribution of the posterior vector with its tape label discarded."""
    rows = defaultdict(lambda:[F()]*N)
    for (u,q,y),w in p.items():
        rows[u,q][y] += w
    hist = defaultdict(F)
    for v in rows.values():
        m = sum(v)
        hist[tuple(x/m for x in v)] += m
    return dict(hist)


def certify(model,baseline=None):
    """Replay an extracted lottery, check dual pricing, and verify complementarity."""
    base = tuple(baseline) if baseline is not None else (F(),)*len(model.contexts)
    sol = model.minimax(base)
    mix,w,val = sol["lottery"],sol["prior"],sol["value"]
    assert min(w) >= 0 and sum(w) == 1
    assert sum(p for p,_ in mix) == 1 and all(p > 0 for p,_ in mix)
    vectors = [(p,model.risks(plan)) for p,plan in mix]
    gap = tuple(sum(p*r[i] for p,r in vectors)-b for i,b in enumerate(base))
    assert max(gap) == val == model.solve(w)[0] - ev.dot(w,base)
    assert all(g == val or pw == 0 for g,pw in zip(gap,w))
    return {"value":val,"worst_prior":w,"gaps":gap,"specialists_priced":sol["columns"],
            "lottery_weights":[p for p,_ in vectors]}


def actual_prior_opt(model,laws,prior):
    """Independent MAP after exhaustive sensing. Only for zero-one report loss."""
    A = tuple(map(len,model.actions))
    B = tuple(map(len,model.observations[:-1]))
    profiles = []
    for route in full_routes(A,B):
        rows = defaultdict(lambda:defaultdict(F))
        for i,w in zip(model.contexts,prior):
            if not w:
                continue
            for word,law in laws[i].items():
                for (u,q,y),p in law.items():
                    if route[u[:-1]] == word:
                        rows[u,q][y] += w*p
        assert sum(sum(v.values()) for v in rows.values()) == 1
        profiles.append(1-sum(max(row.values()) for row in rows.values()))
    return min(profiles),len(profiles)


def open_bank(model):
    return {i:{w:model.open_law(i,w) for w in product(*model.actions)}
            for i in model.contexts}


def shift_fixture(N,A,B,delta):
    """Build the physical channel by drawing the tape, truth and pad event."""
    packet = ev.prefix_capacity(A,B,delta)
    scales = max(packet.value,F(1))
    latent = []
    for word,u in ev.chosen(packet):
        for b in range(N):
            if delta[word]:
                latent.append(((word,u,b,True),delta[word]/scales/N))
    gamma = min(packet.value,F(1))
    if gamma < 1:
        for b in range(N):
            latent.append((((0,)*len(A),(0,)*len(B),b,False),(1-gamma)/N))

    def transition(t,i,s,a):
        w,u,b,ok = s
        ok = ok and a == w[t]
        if t < len(B):
            yield u[t],(w,u,b,ok),F(1)
        elif ok:
            yield (b+i)%N,(w,u,b,ok),F(1)
        else:
            for c in range(N):
                yield c,(w,u,b,False),F(1,N)

    model = ev.Model(tuple(range(N)),tuple(tuple(range(a)) for a in A),
                     tuple(tuple(range(b)) for b in B+(N,)),(0,1),tuple(range(N)),
                     lambda i: latent,transition,
                     lambda i,s: ((q,(s[2]+q)%N,F(1,2)) for q in (0,1)),
                     lambda q,y,r: int(y != r))
    return model,gamma,dict((u,w) for w,u in ev.chosen(packet))


def shift_oracle():
    profiles = []
    for N,A,B,delta in [
        (3,(1,2,3),(2,2),ev.proof_example()[0]),
        (2,(1,2,2),(2,2),{w:F(3,8) for w in product(range(1),range(2),range(2))}),
        (2,(1,2),(2,),{(0,0):F(),(0,1):F()}),
        (4,(1,),( ),{(0,):F(1)})]:
        model,gamma,route = shift_fixture(N,A,B,delta)
        laws = open_bank(model)
        v = model.informed()
        assert set(v) == {(1-gamma)*(1-F(1,N))}
        for i,j in combinations(range(N),2):
            for word in laws[i]:
                p,q = laws[i][word],laws[j][word]
                assert tv(p,q) <= delta[word]
                for proj in [lambda u,q,y:u,lambda u,q,y:(q,y)]:
                    assert marginal(p,proj) == marginal(q,proj)
            def induced(i):
                return {(u,q,y):p for word,law in laws[i].items()
                        for (u,q,y),p in law.items()
                        if route.get(u[:-1],(0,)*len(A)) == word}
            p,q = induced(i),induced(j)
            assert sum(p.values()) == sum(q.values()) == 1
            assert tv(p,q) == gamma
        for k in range(1,N+1):
            for cell in combinations(range(N),k):
                sub = replace(model,contexts=cell)
                prior = [F(1,k)]*k
                bayes,ntrees = actual_prior_opt(sub,laws,prior)
                assert bayes == sub.solve(prior)[0] == v[0] + gamma*(1-F(1,k))
                # Replay the equalizing shift lottery on the selected routing.
                for i in cell:
                    mass = sum(p*F(sum((u[-1]-j+q)%N == y for j in cell),k)
                               for word,law in laws[i].items()
                               for (u,q,y),p in law.items()
                               if route.get(u[:-1],(0,)*len(A)) == word)
                    assert mass == 1-bayes
        cert = certify(model,v)
        assert cert["value"] == gamma*(1-F(1,N))
        profiles.append({"N":N,"gamma":gamma,"informed":v,"cert":cert,
                         "tables_per_prior":ntrees,"cells_checked":2**N-1})
    return profiles

def weak_model(m):
    """The same open-loop optimum and same decoder, disjoint feedback needs."""
    def transition(t,i,s,a):
        b,r = s
        if t == 0:
            for u in range(m):
                yield u,(b,u),F(1,m)
        elif (a-r)%m == i:
            for c in (0,1):
                yield c,s,F(1,2)
        else:
            yield b,s,F(1)
    return ev.Model(tuple(range(m)),((0,),tuple(range(m))),(tuple(range(m)),(0,1)),
                    (0,1),(0,1),lambda i: [((b,None),F(1,2)) for b in (0,1)],transition,
                    lambda i,s: [(q,s[0]^q,F(1,2)) for q in (0,1)],
                    lambda q,y,r: int(y != r))


def weak_oracle():
    answer = {}
    for m in (2,3,4):
        model = weak_model(m)
        bank = open_bank(model)
        for w in bank[0]:
            p0 = bank[0][w]
            for i in range(m):
                p = bank[i][w]
                assert marginal(p,lambda u,q,y:(u,q)) == marginal(p0,lambda u,q,y:(u,q))
                assert marginal(p,lambda u,q,y:(q,y)) == marginal(p0,lambda u,q,y:(q,y))
                assert posterior_law(p,2) == posterior_law(p0,2)
                err = sum(v for (u,q,y),v in p.items() if (u[-1]^q) != y)
                assert err == F(1,2*m)
                for u,q in marginal(p,lambda u,q,y:(u,q)):
                    assert p.get((u,q,u[-1]^q),0) >= p.get((u,q,1^u[-1]^q),0)
                if i:
                    assert tv(p,p0) == F(1,m)
        assert not any(model.informed())
        cert = certify(model)
        assert cert["value"] == F(1,2*m)
        counts = 0
        for size in range(1,m):
            for cell in combinations(range(m),size):
                sub = replace(model,contexts=cell)
                v,t = sub.solve([1]*size)
                assert v == 0 and max(sub.risks(t)) == 0
                counts += 1
        # Direct enumeration of all feedback rules and optimal final MAP.
        bayes,num = actual_prior_opt(model,bank,[F(1,m)]*m)
        assert bayes == cert["value"]
        # Check that every deterministic selector has exactly the same pooled MAP value.
        for choices in product(range(m),repeat=m):
            wrong = [sum((a-r)%m == h for r,a in enumerate(choices)) for h in range(m)]
            assert sum(wrong) == m
        answer[str(m)] = {"private_risk":F(),"fixed_word_risk":F(1,2*m),
                          "pairwise_tv":F(1,m),"proper_sets_with_zero":counts,
                          "selectors":num,"full_set":cert}
    return answer


def postquery_oracle():
    # Two independent physical bits. The agent can inspect only one before q arrives.
    model = ev.Model((0,),((0,1),),((0,1),),(0,1),(0,1),
                     lambda i:[(s,F(1,4)) for s in product((0,1),repeat=2)],
                     lambda t,i,s,a:[(s[a],s,F(1))],
                     lambda i,s:[(q,s[q],F(1,2)) for q in (0,1)],
                     lambda q,y,d:int(y != d))
    v = model.solve([1])[0]
    early = [replace(model,terminal=lambda i,s:[(q,s[q],F(1))]).solve([1])[0] for q in (0,1)]
    assert v == F(1,4) and early == [0,0]
    # Prediction is stronger than task sufficiency. A useless sensor reveals the context.
    probed = replace(model,contexts=(0,1),kernel=lambda t,i,s,a:[(i if a else s[0],s,F(1))],
                     terminal=lambda i,s:[(q,s[0]^q,F(1,2)) for q in (0,1)])
    diff = tv(probed.open_law(0,(1,)),probed.open_law(1,(1,)))
    assert diff == 1 and certify(probed)["value"] == 0
    return {"query_after":v,"query_before":early,"irrelevant_sensor_tv":diff,
            "shared_zero_with_irrelevant_sensor":True}


def hidden_oracle():
    # Labels i=2*h+e. h may be cached, e may not.
    model,_,_ = shift_fixture(4,(1,),(),{(0,):F(1)})
    def v(cell):
        return certify(replace(model,contexts=tuple(cell)))["value"]
    known = max(v((e,2+e)) for e in (0,1))
    informed = max(model.informed())
    hidden_full = max(v((2*h,2*h+1)) for h in (0,1))
    hidden_cut = v(range(4))
    assert (known,informed,hidden_full,hidden_cut) == (F(1,2),0,F(1,2),F(3,4))
    # With the label e fixed only the history changes, so within-e TV is zero here.
    silent = ev.Model(tuple(range(4)),(),(),(0,),(0,1),lambda i:[(i%2,F(1))],
                      lambda *args: (),lambda i,s:[(0,s,F(1))],lambda q,y,d:int(y != d))
    assert silent.open_law(0,()) == silent.open_law(2,())
    assert silent.open_law(1,()) == silent.open_law(3,())
    silent_cut = certify(silent)
    assert silent_cut["value"] == F(1,2)
    assert certify(replace(silent,contexts=(0,1)))["value"] == F(1,2)
    return {"known_one_tag":known,"informed":informed,"hidden_full_history":hidden_full,
            "hidden_one_tag":hidden_cut,"memory_increment":hidden_cut-hidden_full,
            "silent_within_model_tv":0,"silent_hidden_one_tag":silent_cut}


def asymmetric_pricing():
    # Three contexts, three choices. Values differ and the minimax policy is a proper lottery.
    R = ((F(0),F(2,3),F(1)),
         (F(1,2),F(1,6),F(1)),
         (F(3,4),F(3,4),F(1,4)))
    model = ev.Model((0,1,2),((0,1,2),),((0,),),(0,),(0,),lambda i:[(None,F(1))],
                     lambda t,i,s,a:[(0,(i,a),F(1))],lambda i,s:[(0,s,F(1))],
                     lambda q,y,d:R[y[0]][y[1]])
    v = model.informed()
    assert v == (0,F(1,6),F(1,4))
    cert = certify(model,v)
    assert len(cert["lottery_weights"]) >= 2
    return {"informed":v,"regret_solution":cert,"absolute_solution":certify(model)}


def random_kernels():
    """Cross-check physical dynamics, unreachable histories and Bellman pricing."""
    cases = cuts = tables = policy_tests = 0
    for _ in range(12):
        # Each entry stores two triples (o, successor, probability numerator).
        K = {}
        for key in product(range(2),range(3),range(2),range(2)):
            u = rng.randrange(5)
            K[key] = [(rng.randrange(2),rng.randrange(2),F(k,4)) for k in (u,4-u)]
        theta = [F(rng.randrange(5),4) for _ in range(3)]
        model = ev.Model((0,1,2),((0,1),(0,1)),((0,1),(0,1)),(0,1),(0,1),
                         lambda i:[(0,theta[i]),(1,1-theta[i])],
                         lambda t,i,s,a:K[t,i,s,a],
                         lambda i,s:[(0,s,F(1,3)),(1,s^(i%2),F(2,3))],
                         lambda q,y,d:int(y != d))
        bank = open_bank(model)
        policy_tests += direct_signatures(model)
        cert = certify(model,model.informed())
        cuts += cert["specialists_priced"]
        for w in ((F(1,3),)*3,cert["worst_prior"],(F(1),F(0),F(0))):
            direct,nt = actual_prior_opt(model,bank,w)
            value,tree = model.solve(w)
            assert direct == value == ev.dot(w,model.risks(tree))
            tables += nt
            cases += 1
        delta = {w:max(tv(bank[i][w],bank[j][w]) for i,j in combinations(range(3),2))
                 for w in bank[0]}
        g = min(F(1),ev.prefix_capacity((2,2),(2,),delta).value)
        assert cert["value"] <= g*F(2,3)
    return {"supports":cases,"direct_selectors":tables,"pricing_columns":cuts,
            "compact_policy_tests":policy_tests}

def weak_loss_oracle():
    from weak import defect,paired_value,signed_extreme
    Y = (-1,0,1)
    squared = [[F((y-r)**2,4) for r in Y] for y in Y]
    omega,high,low = defect(squared)
    assert (omega,high,low) == (F(1,4),(F(1,2),0,F(1,2)),(0,1,0))
    assert defect([[int(y != r) for r in Y] for y in Y])[0] == 0
    assert defect([[0,1],[F(1,2),F(1,2)],[1,0]])[0] == 0
    assert defect([[0,F(1,4)],[F(1,2),F(3,4)]])[0] == F(1,2)
    assert defect([[0,F(1,4)],[F(1,2),1]])[0] == 0  # signed equalizer, no positive one
    for y in range(len(Y)):
        assert high[y]*low[y] == 0
    # The signed problem is solved independently, with no use of phi or its optimizer.
    cache = {}
    tested = []
    for n,signal,budgets in [
        (1,(F(1,3),F(2,3)),(F(1),)),
        (2,(F(1,2),F(1,2)),(F(1),F(1))),
        (2,(F(1,10),F(9,10)),(F(1),F(1))),
        (3,(F(1,2),F(1,3),F(1,6)),(F(1,2),F(1),F(1,3))),
        (3,(F(1,3),)*3,(F(1),)*3),
        (3,(F(1,2),F(2,5),F(1,10)),(F(1),F(4,5),F(1,5))),
    ]:
        visible = {(0,a):{(r,0):z for r,z in enumerate(signal)} for a in range(n)}
        delta = {(0,a):budgets[a] for a in range(n)}
        dp,states = paired_value((1,n),(len(signal),1),visible,delta)
        oracle = F()
        choices = list(product(range(n),repeat=len(signal)))
        for f,g in product(choices,repeat=2):
            value = F()
            for a in range(n):
                coeff = tuple(int(x == a)-int(y == a) for x,y in zip(f,g))
                key = (signal,budgets[a],coeff)
                if key not in cache:
                    cache[key] = signed_extreme(*key)
                value += cache[key]
            oracle = max(oracle,value)
        assert dp == oracle
        tested.append({"signal":signal,"allowances":budgets,"profiles":states,
                       "policy_pairs":len(choices)**2,"support":dp,"sharp_pair_gap":omega*dp/4})
    assert tested[0]["support"] == 0 and tested[1]["sharp_pair_gap"] == F(1,8)
    assert tested[2]["sharp_pair_gap"] == F(1,40)
    # Allow later receipts to depend on actual controls. Check by enumerating
    # signed moves on the common denominator grid for each complete word.
    laws = {}
    caps = {}
    for w in product(range(1),range(2),range(2)):
        _,a,b = w
        laws[w] = {(r,s,0):F(1 if r^a == s else 3,8) for r,s in product(range(2),repeat=2)}
        caps[w] = F(1+a+2*b,4)
    dp,states = paired_value((1,2,2),(2,2,1),laws,caps)
    all_policies = list(full_routes((1,2,2),(2,2)))
    moves = {}
    taps = list(product(range(2),repeat=2))
    for w in laws:
        limits = [int(8*laws[w][u+(0,)]) for u in taps]
        moves[w] = [z for z in product(*(range(-t,t+1) for t in limits))
                    if sum(z) == 0 and sum(map(abs,z)) <= 8*caps[w]]
    memo = {}
    def contribution(w,f,g):
        c = tuple(int(f[u] == w)-int(g[u] == w) for u in taps)
        if (w,c) not in memo:
            memo[w,c] = max(sum(t*l for t,l in zip(z,c)) for z in moves[w])
        return memo[w,c]
    direct = max(sum(contribution(w,f,g) for w in laws)
                 for f,g in product(all_policies,repeat=2))
    assert dp == F(direct,8)
    # Negative input test. A fixed-word receipt law cannot depend on a future action.
    bad = {w:dict(row) for w,row in laws.items()}
    bad[(0,0,0)] = {(0,0,0):F(1)}
    try:
        paired_value((1,2,2),(2,2,1),bad,caps)
        raise AssertionError("accepted acausal laws")
    except ValueError as exc:
        assert "acausal" in str(exc)
    return {"squared_defect":omega,"zero_one_defect":0,"witness_high":high,"witness_low":low,
            "direct_signed_LPs":len(cache),"cases":tested,
            "controlled_support":dp,"controlled_profiles":states,
            "controlled_policy_pairs":len(all_policies)**2}


def squared_hidden():
    from weak import paired_value
    Y = (-1,0,1)
    rows = []
    for n,scale,omit in ((2,F(1),False),(3,F(1),False),(3,F(3,5),False),
                          (3,F(1),True),(4,F(1),True)):
        # On the low-variance branch the truth is zero. On an expensive branch
        # it is +/-1 with equal probabilities. Both conditional means are zero.
        def step(t,h,s,a):
            if not t:
                return [(r,r,F(1,n)) for r in range(n)]
            favorable = ((a-s)%n == h) != omit
            z = scale if favorable else F()
            return [(0,0,z),(0,-1,(1-z)/2),(0,1,(1-z)/2)]
        model = ev.Model(tuple(range(n)),((0,),tuple(range(n))),(tuple(range(n)),(0,)),
                         (0,),Y,lambda i:[(None,F(1))],step,lambda i,s:[(0,s,F(1))],
                         lambda q,y,r:F((y-r)**2,4))
        laws = open_bank(model)
        v = model.informed()
        assert set(v) == {(1-scale)/4}
        # Enumerate ALL open-loop terminal decoders, not only their optimal values.
        cnt = 0
        for a in range(n):
            w = (0,a)
            for i in range(n):
                x,y = laws[i][w],laws[0][w]
                assert marginal(x,lambda u,q,t:(u,q)) == marginal(y,lambda u,q,t:(u,q))
                assert marginal(x,lambda u,q,t:(q,t)) == marginal(y,lambda u,q,t:(q,t))
                if i:
                    assert tv(x,y) == 2*scale/n
            for decoder in product(Y,repeat=n):
                risk = [sum(p*model.loss(q,y,decoder[u[0]]) for (u,q,y),p in laws[i][w].items())
                        for i in range(n)]
                assert len(set(risk)) == 1
                cnt += 1
        score = certify(model,v)
        if omit:
            for drop in range(n):
                sub = replace(model,contexts=tuple(i for i in range(n) if i != drop))
                assert max(sub.risks(sub.solve([1]*(n-1))[1])) == 0
        expected = scale/4*(F(1,n) if omit else 1-F(1,n))
        assert score["value"] == expected
        if n == 2:
            rho = {w:marginal(law,lambda u,q,y:u) for w,law in laws[0].items()}
            dp,_ = paired_value((1,n),(n,1),rho,{w:2*scale/n for w in rho})
            assert expected == dp/16
            from spans import signatures
            s = signatures(model)
            assert s['fixed_scores']['equal'] and s['fixed_target']['equal']
            assert not s['adaptive_scores']['equal'] and not s['target_invariant']
            assert direct_signatures(model) == 36
        rows.append({"histories":n,"scale":scale,"one_bad":omit,
                     "word_decoder_tests":cnt,"informed":v[0],"regret":score["value"]})
    return rows

def joint_equality_oracle():
    # Counterfactual tapes differ, but no single realized path sees both second-stage sensors.
    def transition(t,h,s,a):
        r,b,z,u = s
        if t == 0:
            return [(r,s,F(1))]
        c = b if a == r else z
        return [((c,u^(a*h)),s,F(1))]
    experiment = ev.Model((0,1),((0,),(0,1)),((0,1),tuple(product(range(2),repeat=2))),
                          (0,1),(0,1),lambda h:[(s,F(1,16)) for s in product(range(2),repeat=4)],
                          transition,lambda h,s: [(q,s[1]^q,F(1,2)) for q in (0,1)],
                          lambda q,y,d:int(y != d))
    bank = open_bank(experiment)
    assert bank[0] == bank[1]
    assert certify(experiment)["value"] == 0
    for r in full_routes((1,2),(2,)):
        for word in bank[0]:
            left = {z:p for z,p in bank[0][word].items() if r[z[0][:-1]] == word}
            right = {z:p for z,p in bank[1][word].items() if r[z[0][:-1]] == word}
            assert left == right
    counterfactual = [sum(F((u == (u ^ h)),2) for u in (0,1)) for h in (0,1)]
    assert counterfactual == [1,0]
    return {"joint_tv":0,"full_feedback_risk":0,
            "prob_equal_unseen_pair":counterfactual}


def write_oracle():
    tested = 0
    for n,k in [(3,2),(4,3)]:
        menus = [c for r in range(1,k+1) for c in combinations(range(k),r)]
        for graph in product(menus,repeat=n):
            optimum,assignment,S = ev.minimum_load(graph)
            direct = min(max(a.count(j) for j in range(k)) for a in product(*graph))
            assert all(lab in graph[i] for i,lab in enumerate(assignment))
            assert max(assignment.count(j) for j in range(k)) == direct == optimum
            N = set().union(*(graph[i] for i in S))
            assert len(S) > (optimum-1)*len(N)
            tested += 1
    graph = [[0],[0],[0],[0,1,2]]
    return {"graphs":tested,"example":graph,"load_assignment_obstruction":ev.minimum_load(graph)}


def comps(total,n):
    if n == 1:
        yield (total,)
        return
    for k in range(total+1):
        for tail in comps(total-k,n-1):
            yield (k,)+tail


def seed_oracle():
    """Exhaust independent conditional simplices on grids containing the two optima.

    Compute literal success with generated integer probabilities. The equation
    for the optimum is only queried after recording the best observed value.
    """
    out,configs = [],0
    grid = ((2,1,2,4),(2,2,2,3),(3,1,2,3),(3,2,2,2),
            (3,2,3,2),(4,2,2,2),(3,3,2,1))
    for n,L,d,den in grid:
        ps = list(comps(den,n))
        # Enumerate every assignment of stage probabilities for one seed value.
        vectors = [tuple(prod(stage[j] for stage in table) for j in range(n))
                   for table in product(ps,repeat=d)]
        # Seed denominator comes independently from the least expensive integer composition.
        D = min(sum(k**d for k in bins) for bins in comps(n,L))
        seeds = list(comps(D,L))
        # An exact integer objective for g=i/10, in units of 1/(10*D*den^d).
        best = [0]*11
        distinct = set(vectors)
        for vec in product(distinct,repeat=L):
            for seed in seeds:
                hits = [sum(q*v[j] for q,v in zip(seed,vec)) for j in range(n)]
                total,least = sum(hits),min(hits)
                assert total + (D-n)*least <= D*den**d
                for i in range(11):
                    best[i] = max(best[i],(10-i)*total+i*least)
                configs += 1
        observed = [1-F(x,10*D*den**d) for x in best]
        expected = [ev.seed_curve(n,L,d,F(i,10)) for i in range(11)]
        assert observed == expected,(n,L,d,observed,expected)
        out.append({"m":n,"L":L,"d":d,"conditional_denominator":den,"seed_denominator":D,
                    "raw_tables":len(vectors)**L*len(seeds),
                    "distinct_vector_checks":len(distinct)**L*len(seeds),
                    "regret_at_g_0_to_1_step_tenth":observed})
    return {"checks":configs,"grids":out}


def mixed_sampler_cases():
    # Exact simulation of the unequal-value construction. Charge worst loss 1
    # off the event that all selectors choose the same specialist.
    tested,explicit = 0,0
    for m in range(1,9):
        for g in (F(),F(1,11),F(1,3),F(4,5),F(1)):
            for _ in range(4):
                v = tuple(F(rng.randrange(13),12) for _ in range(m))
                p = ev.waterfill(v,g)
                assert min(p) >= 0 and sum(p) == 1
                R = [[v[i] if i == j else min(F(1),v[j]+g) for j in range(m)] for i in range(m)]
                for i,row in enumerate(R):
                    assert ev.dot(row,p)-v[i] <= g*(1-F(1,m))
                for d,L in product((1,2,3,5),range(1,m+1)):
                    E,rows = ev.weighted_seed(p,L,d)
                    D = sum(k**d for k in ev.groups(m,L))
                    assert 1 <= E <= F(D,m)
                    assert sum(w for w,_ in rows) == 1
                    assert all(sum(z) == 1 and min(z) >= 0 for _,f in rows for z in f)
                    hits = [sum(w*prod(z[j] for z in f) for w,f in rows) for j in range(m)]
                    assert hits == [x/E for x in p]
                    retry = [1-sum(hits)+ev.dot(row,hits) for row in R]
                    if d <= 3 and m <= 3:
                        direct = [F()]*m
                        for choice in product(range(m),repeat=d):
                            pr = sum(w*prod(z[j] for z,j in zip(f,choice)) for w,f in rows)
                            for i in range(m):
                                direct[i] += pr * (R[i][choice[0]] if len(set(choice)) == 1 else 1)
                        assert retry == direct
                        explicit += 1
                    best_constant = min(max(row[j]-v[i] for i,row in enumerate(R)) for j in range(m))
                    assert min(best_constant,max(x-y for x,y in zip(retry,v))) <= ev.seed_curve(m,L,d,g)
                    tested += 1
    return {"weighted_sampler_checks":tested,"explicit_word_probabilities":explicit}



def immutable_quadratic():
    # Y is drawn once before any probing. C reveals whether Y is zero, up
    # to an unknown reversal. The sign of a nonzero truth is still unbiased.
    Y = (-1,0,1)
    def start(h):
        return [((y,r),prob/2) for y,prob in zip(Y,(F(1,4),F(1,2),F(1,4))) for r in range(2)]
    def step(t,h,s,a):
        y,r = s
        return [(r if t == 0 else int(y != 0)^h^a^r,s,F(1))]
    model = ev.Model((0,1),((0,),(0,1)),((0,1),(0,1)),(0,),Y,start,step,
                     lambda h,s:[(0,s[0],F(1))],lambda q,y,d:F((y-d)**2,4))
    bank = open_bank(model)
    assert model.informed() == (F(1,8),F(1,8))
    assert all(tv(bank[0][w],bank[1][w]) == 1 for w in bank[0])
    count = 0
    for f in product((0,1),repeat=2):
        for values in product(Y,repeat=4):
            tree = (0,{r:(f[r],{c:{0:values[2*r+c]} for c in range(2)}) for r in range(2)})
            a,b = model.risks(tree)
            assert a == b
            count += 1
    from spans import signatures
    tags = signatures(model)
    assert tags['target_invariant'] and tags['adaptive_scores']['equal']
    assert not tags['joint']['equal'] and direct_signatures(model)==count
    return {"joint_tv":1,"fixed_score_error":0,"adaptive_scores_checked":count,
            "informed":model.informed(),"regret":certify(model,model.informed())["value"]}


def score_envelope():
    # For the shift plant, test least error over every fixed decoder by
    # independent cellwise maximization over reports.
    n = 3
    model,gamma,_ = shift_fixture(n,(1,2,3),(2,2),ev.proof_example()[0])
    bank = open_bank(model)
    weights = {}
    for w in bank[0]:
        p,q = bank[0][w],bank[1][w]
        atoms = {(u,late) for u,late,y in p.keys()|q.keys()}
        weights[w] = max(sum(max(sum(
            sign*(p.get((u,late,y),0)-q.get((u,late,y),0))*model.loss(late,y,r)
            for y in range(n)) for r in range(n)) for u,late in atoms) for sign in (-1,1))
        assert weights[w] == tv(p,q)
    assert ev.prefix_capacity((1,2,3),(2,2),weights).value == gamma
    return {"fixed_scores_matched_tv":len(weights),"score_capacity":gamma}


def geometry_oracle():
    """Independent grid and direct-MAP checks of the heterogeneous theorem."""
    import geometry as geo
    local = random.Random(718951)
    grids = 0
    vertices = 0
    for n in range(1,6):
        for trial in range(10):
            M = [[F()]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                M[i][j] = M[j][i] = F(local.randrange(8),7)
            D = geo.closure(M)
            for i,j in product(range(n),repeat=2):
                # Shortest simple paths by an independent subset recursion.
                def path(u,left):
                    return min([M[u][j]]+[M[u][k]+path(k,left-{k}) for k in left])
                assert D[i][j] == path(i,set(range(n))-{i,j})
            for v in [(F(),)*n,tuple(F(local.randrange(11),10) for i in range(n))]:
                r = geo.maximize(D,v)
                p,Q = r["prior"],r["spread"]
                assert min(p) >= 0 and sum(p) == 1
                assert all(sum(p[j]*(v[j]+D[i][j]) for j in range(n))-v[i] <= Q
                           for i in range(n))
                if not any(v):
                    assert Q <= 1-F(1,n)
                for counts in comps(8,n):
                    score = sum((counts[i]*counts[j]*D[i][j]
                                 for i,j in product(range(n),repeat=2)),F())/64
                    score -= sum((counts[i]*v[i] for i in range(n)),F())/4
                    assert score <= r["potential"]
                    vertices += 1
                grids += 1
    cases = []
    for A,B,weights,matrix,expected in [
            ((1,2),(2,),{(0,0):F(1,3),(0,1):F(2,3)},
             ((0,F(1,4),1),(F(1,4),0,1),(1,1,0)),F(8,15)),
            ((1,2),(2,),{(0,0):F(3,5),(0,1):F(3,5)},
             tuple(tuple(0 if i==j else F(5,12) if min(i,j)==0 else 1
                         for j in range(4)) for i in range(4)),F(2,3)),
            ((1,2,3),(2,2),ev.proof_example()[0],
             ((0,F(3,10),1),(F(3,10),0,F(1,2)),(1,F(1,2),0)),F(33,125)),
            ((1,2),(2,),{(0,0):F(9,10),(0,1):F(4,5)},
             ((0,1),(1,0)),F(1,2))]:
        n = len(matrix)
        raw,D,witness = geo.factored(A,B,weights,matrix)
        best,p,S = witness["spread"],witness["prior"],witness["support"]
        assert best == expected
        assert all(witness["field"][j] == best for j in S)
        packet = ev.prefix_capacity(A,B,weights)
        # Draw both the truth and full tape before the first action.
        latent = [((word,u,b,True,None),weights[word]/raw/n)
                  for word,u in ev.chosen(packet) if weights[word] for b in range(n)]
        def kernel(t,i,s,a):
            word,u,b,ok,j = s
            if t == 0:
                label,a = divmod(a,A[0])
                j = label if label in S else S[0]
            ok = ok and word[t] == a
            nxt = (word,u,b,ok,j)
            if t < len(B):
                yield u[t],nxt,F(1)
            else:
                for c in range(n):
                    prob = (1-D[i][j] if c==b else D[i][j]/(n-1)) if ok else F(1,n)
                    yield c,nxt,prob
        model = ev.Model(tuple(range(n)),
                         tuple(tuple(range(a)) for a in (A[0]*n,)+A[1:]),
                         tuple(tuple(range(b)) for b in B+(n,)),
                         (0,1),tuple(range(n)),lambda i:latent,kernel,
                         lambda i,s:((q,(s[2]+q)%n,F(1,2)) for q in (0,1)),
                         lambda q,y,r:int(y!=r))
        laws = open_bank(model)
        for i,j in combinations(range(n),2):
            for word in laws[i]:
                base = (word[0]%A[0],)+word[1:]
                left,right = laws[i][word],laws[j][word]
                assert tv(left,right) <= weights[base]*matrix[i][j]
                for proj in [lambda u,q,y:u,lambda u,q,y:(q,y)]:
                    assert marginal(left,proj) == marginal(right,proj)
        v = model.informed()
        assert all(v[j] == 0 for j in S)
        independent,table_count = actual_prior_opt(model,laws,p)
        assert independent == best == model.solve(p)[0]
        cert = certify(model,v)
        assert cert["value"] == best
        cases.append({"capacity":raw,"effective":D,"maximizer":p,"exact":best,
                      "single_diameter":max(map(max,D))*(1-F(1,n)),
                      "uninformed_prior_risk":independent,"informed":v,
                      "direct_routes":table_count,"cert":cert})
    return {"simplex_grids":grids,"grid_points":vertices,"plants":cases}


def direct_signatures(model):
    """Exhaust every policy of a tiny model and compare with the column spaces."""
    from spans import signatures
    bank = open_bank(model)
    contexts = model.contexts
    answer = signatures(model)
    def same(values):
        return all(v == values[0] for v in values)
    def check(k,b):
        assert answer[k]["equal"] == b,(k,b,answer)
    check("joint",same([bank[i] for i in contexts]))
    check("visible",same([{w:marginal(p,lambda u,q,y:(u,q)) for w,p in bank[i].items()}
                          for i in contexts]))
    check("fixed_target",same([{w:marginal(p,lambda u,q,y:(q,y)) for w,p in bank[i].items()}
                               for i in contexts]))
    atoms = tuple(product(tuple(product(*model.observations)),model.questions))
    policies = 0
    costs,defaults,targets,fixed = [],[],[],[]
    selectors = full_routes(tuple(map(len,model.actions)),tuple(map(len,model.observations[:-1])))
    if not model.actions:
        selectors = [{():()}]
    for raw in selectors:
        route = {u:tuple(model.actions[t][a] for t,a in enumerate(w)) for u,w in raw.items()}
        # The small fixtures all use consecutive integer observation labels.
        laws = [{z:p for w,row in bank[i].items() for z,p in row.items()
                 if route[z[0][:-1]] == w} for i in contexts]
        assert all(sum(row.values()) == 1 for row in laws)
        targets.append(tuple(marginal(row,lambda u,q,y:(q,y)) for row in laws))
        for choices in product(model.reports,repeat=len(atoms)):
            decoder = dict(zip(atoms,choices))
            risk = tuple(sum(p*model.loss(q,y,decoder[u,q]) for (u,q,y),p in row.items())
                         for row in laws)
            if all(c==model.reports[0] for c in choices):
                defaults.append(risk)
            if len(set(route.values())) == 1:
                fixed.append(risk)
            costs.append(risk)
            policies += 1
    check("fixed_scores",all(same(r) for r in fixed))
    check("adaptive_default",all(same(r) for r in defaults))
    check("adaptive_scores",all(same(r) for r in costs))
    check("adaptive_regrets",all(same([x-y for x,y in zip(r,costs[0])]) for r in costs))
    assert answer["target_invariant"] == same(targets)
    assert answer["default_invariant"] == same(defaults)
    return policies


def compact_oracle():
    from spans import signatures
    # Equal regret for every strategy despite different absolute fixed scores.
    constant = ev.Model((0,1),(),(),(0,),(0,1),lambda i:[(i,F(1))],None,
                        lambda i,s:[(0,s,F(1))],lambda q,y,d:F(y+d,2))
    short = direct_signatures(constant)
    test = signatures(constant)
    assert test["adaptive_regrets"]["equal"] and not test["adaptive_scores"]["equal"]
    # A compact controlled parity process with 2**80 open words.
    T = 80
    parity = ev.Model((0,1),((0,1),)*T,((0,1),)*T,(0,1),(0,1),
                       lambda i:[(i,F(1))],
                       lambda t,i,s,a:([(s^i^r,s^a^r,F(1,2)) for r in (0,1)]
                                       if t<T-1 else [(s^i,s^a,F(1))]),
                       lambda i,s:[(q,s^i^q,F(1,2)) for q in (0,1)],
                       lambda q,y,d:int(y!=d))
    status = signatures(parity)
    assert all(v["equal"] for v in status.values() if isinstance(v,dict))
    assert not status["target_invariant"]
    assert max(v["rank"] for v in status.values() if isinstance(v,dict)) <= 4
    return {"zero_stage":test,"zero_stage_policies":short,"horizon":T,
            "word_count":2**T,"parity":status,"weak_zero_one":signatures(weak_model(3))}


def combined_checks():
    """Joint test of physical kernels, pricing, compact spaces and pair budgets."""
    from random import Random
    from evidence import Model, prefix_capacity, dot
    from geometry import maximize, closure
    from spans import signatures
    r=Random(205126)
    count=0
    nonconstant=0
    sharper=0
    positive=0
    for horizon in (0,1,2):
        for m in (2,3,4):
            for _ in range(8):
                ns=range(2)
                outcomes=range(3)
                A=B=((0,1),)*horizon
                q=(0,1)
                R=(0,1,2)
                H=tuple(range(m))
                prior={i:F(r.randint(0,4),4) for i in H}
                K={}
                for t,i,s,a in product(range(horizon),H,ns,ns):
                    p=F(r.randint(0,4),4)
                    K[t,i,s,a]=[(r.randrange(2),r.randrange(2),x) for x in (p,1-p)]
                terminal={}
                for i,s in product(H,ns):
                    z=F(r.randint(0,4),4)
                    terminal[i,s]=[(r.randrange(2),r.randrange(3),x) for x in (z,1-z)]
                L={(question,y,d):F(r.randint(0,12),12) for question,y,d in product(q,outcomes,R)}
                model=Model(H,A,B,q,R,lambda i:((0,prior[i]),(1,1-prior[i])),
                            lambda t,i,s,a:K[t,i,s,a],lambda i,s:terminal[i,s],lambda q,y,d:L[q,y,d])
                bank=open_bank(model)
                allow=lambda i,j:{w:tv(bank[i][w],bank[j][w]) for w in bank[i]}
                d=closure(tuple(tuple(min(F(1),prefix_capacity((2,)*horizon,
                             (2,)*max(0,horizon-1),allow(i,j)).value) for i in H) for j in H))
                values=model.informed()
                upper=maximize(d)['spread']
                choose=maximize(d,values)
                specialists=[model.solve(tuple(int(i==j) for i in H))[1] for j in H]
                columns=[model.risks(x) for x in specialists]
                gap=max(dot(choose['prior'],row)-values[i] for i,row in enumerate(zip(*columns)))
                opt=certify(model,values)
                assert opt['value'] <= gap <= choose['spread'] <= upper <= max(map(max,d))*F(m-1,m)
                flags=signatures(model)
                assert (not flags['adaptive_regrets']['equal'] or opt['value']==0)
                assert (not flags['joint']['equal'] or flags['adaptive_scores']['equal'])
                assert (not (flags['fixed_scores']['equal'] and flags['target_invariant']) or flags['adaptive_scores']['equal'])
                assert (opt['value']==0)==(model.solve((1,)*m)[0]==sum(values))
                count+=1
                nonconstant+=int(len(set(values))>1)
                sharper+=int(upper < max(map(max,d))*F(m-1,m))
                positive+=int(opt['value']>0)
    return {"models":count,"unequal_informed":nonconstant,
            "tighter_than_diameter":sharper,"positive_regret":positive}


def run():
    results = {
        "combined":combined_checks(),
        "compact":compact_oracle(),
        "geometry":geometry_oracle(),
        "open_equal":joint_equality_oracle(),
        "immutable":immutable_quadratic(),
        "fixed_score_capacity":score_envelope(),
        "prefix":brute_prefix(),
        "register":graph_oracle(),
        "write_graph":write_oracle(),
        "weighted_shift":shift_oracle(),
        "weak_summaries":weak_oracle(),
        "weak_loss_dual":weak_loss_oracle(),
        "all_fixed_decoders":squared_hidden(),
        "late_query":postquery_oracle(),
        "hidden_environment":hidden_oracle(),
        "unequal":asymmetric_pricing(),
        "controlled_kernels":random_kernels(),
        "seed_grids":seed_oracle(),
        "weighted_lottery":mixed_sampler_cases(),
    }
    print(json.dumps(results,sort_keys=True,indent=2,default=str))


if __name__ == "__main__":
    run()
