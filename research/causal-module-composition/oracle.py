"""Independent checks. This module imports neither the DP nor the pricing solver."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def rules(stage):
    for design, options in enumerate(stage.menu):
        for table in product(*options):
            yield design, table


def count_rules(stages):
    return prod(sum(prod(len(each) for each in g) for g in stage.menu) for stage in stages)


def trace(stages, policy):
    """Enumerate complete positive physical paths, keeping invalid paths intact.
    At no point is a distribution or a worst bill folded at an internal interface.
    """
    assert len(stages) == len(policy)
    out = []
    dimensions = len(stages[0].world[0][0][0][0].bill)
    for start in range(len(stages[0].view)):
        paths = [(start, Q(1), (0,)*dimensions, Q(0), True)]
        for stage, (design, table) in zip(stages, policy, strict=True):
            assert 0 <= design < len(stage.menu)
            assert len(table) == len(stage.menu[design])
            assert all(law in opt for law, opt in zip(table, stage.menu[design], strict=True))
            new = []
            for state, prob, cost, loss, valid in paths:
                actions = table[stage.view[state]]
                for a, chance in enumerate(actions):
                    if not chance:
                        continue
                    for transition, dest, bill, penalty, permitted in stage.world[design][state][a]:
                        if transition:
                            new.append((dest, prob*chance*transition,
                                        tuple(cost[d]+bill[d] for d in range(dimensions)),
                                        loss+penalty, valid and permitted))
            paths = new
        assert sum(path[1] for path in paths) == 1
        legal = all(path[-1] for path in paths)
        expected = sum(path[1]*path[3] for path in paths)
        mass, maxima = [], []
        for j in range(stages[-1].nout):
            selected = [path for path in paths if path[0] == j]
            mass.append(sum((path[1] for path in selected), Q(0)))
            maxima.append(tuple(max((path[2][d] for path in selected), default=0)
                                for d in range(dimensions)))
        out.append((legal, expected, tuple(mass), tuple(maxima)))
    return tuple(out)


def all_traces(stages):
    return {trace(stages, p) for p in product(*(rules(s) for s in stages))}


def direct_region(raw, starts):
    points = set()
    for profile in raw:
        selected = [profile[i] for i in starts]
        if any(not r[0] for r in selected):
            continue
        expenses = [v for r in selected for v in r[3]]
        points.add(tuple(r[1] for r in selected) + tuple(map(max, zip(*expenses, strict=True))))
    return sorted(u for u in points if not any(v != u and all(b <= a for b, a in zip(v, u))
                                               for v in points))


def audit_exact(original, charge, code, cert):
    """Verify an independent primal/dual pair with weak duality and exact equality.
    The solver stores decoder and dual witness only. Rebuild all constraints here.
    """
    n, ell, r = len(original), len(original[0]), len(original[0][0])
    m = len(code[0])
    entries = list(product(range(n), range(ell), range(r)))
    assert all(sum(sum(row) for row in item) == 1 for item in original)
    assert all(sum(row) == 1 and min(row) >= 0 for row in code)
    allowed = {}
    for a, b in product(range(m), range(r)):
        forbidden = [(i, x, j) for i, x, j in entries if original[i][x][j] * code[j][a] > 0 and
                     (not original[i][x][b] or
                      any(u > v for u, v in zip(charge[i][x][j], charge[i][x][b], strict=True)))]
        allowed[a, b] = not forbidden
    if cert["value"] is None:
        assert cert["empty"] in range(m)
        assert all(not allowed[cert["empty"], b] for b in range(r))
        return
    dec = cert["decoder"]
    assert len(dec) == m and all(len(row) == r and min(row) >= 0 and sum(row) == 1 for row in dec)
    assert all(allowed[a, b] or dec[a][b] == 0 for a in range(m) for b in range(r))
    delivered = {}
    for i, x, b in entries:
        delivered[i, x, b] = sum(original[i][x][j]*code[j][a]*dec[a][b]
                                 for j in range(r) for a in range(m))
    tv = [sum(abs(delivered[i, x, j]-original[i][x][j]) for x in range(ell)
              for j in range(r))/2 for i in range(n)]
    assert max(tv) == cert["value"] and tv == cert["tv"]
    # Independent dual, indexed by cell and actual entrance/external-mark/output triples.
    alpha, beta, gamma, price = cert["dual"]
    assert list(map(len, (alpha, beta, gamma, price))) == [m, len(entries), len(entries), n]
    assert min(alpha + beta + gamma + price) >= 0 and sum(price) >= 1
    for pos, (i, _, _) in enumerate(entries):
        assert beta[pos]+gamma[pos] >= price[i]
    for a in range(m):
        for s in range(r):
            if allowed[a, s]:
                need = 0
                for pos, (i, x, j) in enumerate(entries):
                    if j == s:
                        need += sum(gamma[pos]*original[i][x][u]*code[u][a] for u in range(r))
                assert alpha[a] >= need
    upper_hit = sum(alpha) + sum(beta[t]*original[i][x][b] for t, (i, x, b) in enumerate(entries))
    assert upper_hit == 1 - cert["value"]
    # Decode a scalar service game from dual prices. The prior is hidden and the
    # tariff legality still applies on all starts, even those of zero prior.
    game = service_game(original, charge, code, cert)
    assert game["excess"] == cert["value"]
    # Explicitly test every event, independent of the LP and of the abs formula.
    if ell*r <= 8:
        for i in range(n):
            gaps = [delivered[i, x, b]-original[i][x][b] for x in range(ell) for b in range(r)]
            assert tv[i] == max(sum(q for j, q in enumerate(gaps) if mask >> j & 1)
                                for mask in range(2**len(gaps)))


def analytic_gate():
    """Enumerate both physical fair bits and all deterministic stage reports and readers."""
    best = {}
    actions = list(product(range(2), repeat=4))
    for align in range(2):
        for r0, r1 in product(range(2), repeat=2):
            for action in product(actions, repeat=2):
                bills, errors = [], []
                for q, truth in product(range(2), repeat=2):
                    paid, guess, dec0, dec1 = action[q]
                    y = (dec0, dec1)[truth] if paid else guess
                    errors.append(int((r0, r1)[q] != q) + int(y != q*truth))
                    bills.append((q if align else 1-q) + paid)
                for b in range(max(bills), 3):
                    best[align,b] = min(best.get((align,b), 5), Q(sum(errors),4))
    return {(align,b):best.get((align,b)) for align in range(2) for b in range(3)}


def active_bayes(related, k):
    """Optimize the reader from its joint event counts. It never gets z or a debit log."""
    best = Q(1)
    for write in product(range(k), repeat=2):
        for probe in product(range(2), repeat=2*k):
            amounts = {}
            for z, old, question, answer, observed in product(range(2), repeat=5):
                if related and old != z:
                    continue
                a = probe[2*write[old]+question]
                crossover = Q(1 if a == (z ^ question) else 3,8)
                mass = (crossover if observed != answer else 1-crossover) / (8 if related else 16)
                key = write[old], question, observed
                amounts.setdefault(key, [Q(0),Q(0)])[answer ^ question] += mass
            assert sum(sum(pair) for pair in amounts.values()) == 1
            best = min(best, sum(min(pair) for pair in amounts.values()))
    return best


def service_game(original, charge, code, cert):
    """Use a saturated dual to produce a hidden scalar loss with the exact same gap.
    Independently pick a deterministic cheapest legal service per observed code.
    """
    n, ell, r = len(original), len(original[0]), len(original[0][0])
    dim = len(charge[0][0][0])
    _, _, gamma, w = cert["dual"]
    prior = [x/sum(w) for x in w]
    assert sum(prior)==1
    games = [[[max(Q(0), 1-gamma[(i*ell+x)*r+s]/w[i]) if w[i] else Q(0)
               for s in range(r)] for x in range(ell)] for i in range(n)]
    assert all(0<=z<=1 for row in games for col in row for z in col)
    caps = [max(b[d] for entr in charge for row in entr for b in row) for d in range(dim)]
    def best_service(enc):
        risk,actions = Q(0),[]
        for m in range(len(enc[0])):
            sources = [(i,x,t) for i,x,t in product(range(n),range(ell),range(r))
                       if original[i][x][t] and enc[t][m]]
            choices = []
            for s in range(r):
                if any(not original[i][x][s] or
                       any(charge[i][x][t][d]+caps[d]-charge[i][x][s][d]>caps[d]
                           for d in range(dim)) for i,x,t in sources):
                    continue
                loss = sum(prior[i]*original[i][x][t]*enc[t][m]*games[i][x][s]
                           for i,x,t in sources)
                choices.append((loss,s))
            value,item = min(choices)
            risk += value
            actions.append(item)
        return {"loss":risk,"actions":actions}
    identity = [[Q(i==j) for j in range(r)] for i in range(r)]
    full,small = best_service(identity),best_service(code)
    return {"prior":prior,"cell_loss":games,"full":full,"compressed":small,
            "excess":small["loss"]-full["loss"]}


def binary_probes(k,c,F):
    """Exhaust the finite probe basis by unrolling the latent loss and the actual meter.
    Optimization over the second stage is per visible symbol, independent of the LP.
    """
    n,nx,nr,nm = len(k),len(k[0]),len(k[0][0]),len(F[0])
    vlist = list(product(range(n),range(nx)))
    joint = {(i,x,r,m):k[i][x][r]*F[r][m] for i,x in vlist
             for r in range(nr) for m in range(nm)}
    old = [sum(k[i][x][r] for i,x in vlist) for r in range(nr)]
    assert min(old)>0
    news = [sum(joint[i,x,r,m] for i,x in vlist for r in range(nr)) for m in range(nm)]
    bets,fees = 0,0
    peak_bet,peak_fee = Q(0),Q(0)
    for i,x in vlist:
        columns = k[i][x]
        prices = [Q(columns[r])/old[r] for r in range(nr)]
        event = [sum(joint[i,x,r,m] for r in range(nr)) for m in range(nm)]
        for a,b in product(prices,repeat=2):
            z = (a+b)/2
            direct = sum(min(columns[r],z*old[r]) for r in range(nr))
            actual = sum(min(event[m],z*news[m]) for m in range(nm))
            assert actual>=direct
            peak_bet = max(peak_bet,(actual-direct)/n)
            bets += 1
        for d in range(len(c[0][0][0])):
            cap = max(c[j][y][r][d] for j,y in vlist for r in range(nr))
            for s in range(nr):
                level = c[i][x][s][d]
                if level:
                    bad = [r for r in range(nr) if columns[r] and
                           c[i][x][r][d]+cap+1-level>cap]
                    forced = [m for m in range(nm) if any(F[r][m] for r in bad)]
                    lost = sum(news[m] for m in forced) - sum(old[r] for r in bad)
                    assert lost>=0
                    peak_fee = max(peak_fee,lost/(2*n))
                    fees += 1
    return {"bets":bets,"fees":fees,"max_bet_increase":peak_bet,"max_fee_increase":peak_fee}
