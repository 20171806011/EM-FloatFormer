"""Finite active evidence. Exact arithmetic and no runtime dependencies outside Python.

The solver operates on physical kernels and on a prefix tree of wordwise TV
allowances. Tables of all algorithms are used only by the separate tiny oracle.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from heapq import merge
from itertools import combinations, product
from collections import defaultdict
from typing import Callable


@dataclass(frozen=True)
class Packet:
    value: F
    action: int | None = None
    children: tuple = ()


def prefix_capacity(actions, branching, delta):
    """Return the largest weighted set of words reachable by ONE feedback tree.

    actions[t] is the number of legal actions at stage t. branching[t] gives
    receipts after this stage and before the next. The final receipt never
    affects the word. Unlisted words have weight zero.
    """
    actions, branching = tuple(actions), tuple(branching)
    if len(branching) != max(0, len(actions) - 1) or min(actions + branching, default=1) < 1:
        raise ValueError("empty menu or incorrect horizon")
    for word, w in delta.items():
        if (len(word) != len(actions) or w < 0 or
                any(not 0 <= a < r for a, r in zip(word, actions))):
            raise ValueError("invalid word or negative allowance")

    def pack(prefix):
        t = len(prefix)
        if t == len(actions):
            return [Packet(F(delta.get(prefix, 0)))]
        b = branching[t] if t < len(branching) else 1
        runs = []
        for a in range(actions[t]):
            children = pack(prefix + (a,))
            run = []
            for j in range(0, len(children), b):
                block = tuple(children[j:j+b])
                run.append(Packet(sum((x.value for x in block), F()), a, block))
            runs.append(run)
        # Each list is already in nonincreasing order of marginal contribution.
        return list(merge(*runs, key=lambda e: e.value, reverse=True))

    return pack(())[0]


def chosen(packet):
    """A partial witness. Output pairs (word, receipt prefix before last action)."""
    if packet.action is None:
        yield (), ()
        return
    for b, child in enumerate(packet.children):
        for word, obs in chosen(child):
            yield (packet.action,) + word, ((b,) + obs if word else ())


def register_capacity(actions, branching, delta, initial, transitions):
    """Exact DP with an explicit physical write graph. No probability pruning.

    transitions(t, old, action, receipt) lists allowable successor labels.
    The tuple of sets of action prefixes carries reachability information
    only for the offline test. It is never given to the hardware.
    """
    if len(branching) != len(actions)-1 or min(actions + branching) < 1:
        raise ValueError("need a positive measurement horizon")
    # A configuration is a set of (physical memory, action prefix).
    layer = {frozenset({(initial, ())})}
    for t, n in enumerate(actions):
        last = t + 1 == len(actions)
        new = set()
        for config in layer:
            fibers = defaultdict(set)
            for state, prefix in config:
                fibers[state].add(prefix)
            local = []
            for old, prefixes in fibers.items():
                options = set()
                for a in range(n):
                    if last:
                        images = {frozenset({None})}
                    else:
                        images = {frozenset()}
                        for receipt in range(branching[t]):
                            dest = tuple(transitions(t, old, a, receipt))
                            images = {s | {j} for s in images for j in dest}
                    for image in images:
                        options.add(frozenset((j, p+(a,)) for j in image for p in prefixes))
                local.append(options)
            for assignment in product(*local):
                new.add(frozenset().union(*assignment))
        if not new:
            raise ValueError("no legal measurement table")
        layer = new
    return max(sum((F(delta.get(w, 0)) for _, w in cfg), F()) for cfg in layer)


@dataclass(frozen=True)
class Model:
    """All outcomes have exact nonnegative rational weights.

    initial(i) yields (hidden state, probability).
    kernel(t,i,state,action) yields (receipt,new state,probability).
    terminal(i,state) yields (late question,truth,probability).
    loss(q,y,report) is common, with values in [0,1].
    """
    contexts: tuple
    actions: tuple
    observations: tuple
    questions: tuple
    reports: tuple
    initial: Callable
    kernel: Callable
    terminal: Callable
    loss: Callable

    def __post_init__(self):
        alphabets = (self.contexts, self.questions, self.reports, *self.actions, *self.observations)
        if len(self.actions) != len(self.observations) or any(
                len(x) != len(set(x)) or not x for x in alphabets):
            raise ValueError("empty, duplicate, or mismatched alphabet")

    @staticmethod
    def _row(row):
        row = tuple(row)
        if any(F(v[-1]) < 0 for v in row) or sum(F(v[-1]) for v in row) != 1:
            raise ValueError("not a probability row")
        return row

    def start(self, weights):
        if len(weights) != len(self.contexts) or any(w < 0 for w in weights):
            raise ValueError("invalid component prices")
        x = defaultdict(F)
        for i, weight in zip(self.contexts, weights):
            for s, p in self._row(self.initial(i)):
                if p and weight:
                    x[i,s] += F(p) * F(weight)
        return x

    def step(self, t, x, a):
        out = {o: defaultdict(F) for o in self.observations[t]}
        for (i, s), mass in x.items():
            for o, y, p in self._row(self.kernel(t, i, s, a)):
                if o not in out:
                    raise ValueError("undeclared receipt")
                if p:
                    out[o][i,y] += mass * F(p)
        return out

    def terminal_rows(self, x):
        for (i,s), mass in x.items():
            for q,y,p in self._row(self.terminal(i,s)):
                if q not in self.questions:
                    raise ValueError("undeclared question")
                if p:
                    yield q,y,mass*F(p)

    def solve(self, weights):
        """Bellman support query. Unreachable receipts get a legal default subtree."""
        def rec(t, x):
            if t == len(self.actions):
                costs = {q: {r: F() for r in self.reports} for q in self.questions}
                for q,y,mass in self.terminal_rows(x):
                    for r in self.reports:
                        loss = F(self.loss(q,y,r))
                        if not 0 <= loss <= 1:
                            raise ValueError("loss outside [0,1]")
                        costs[q][r] += mass * loss
                replies = {q: min(self.reports, key=row.get) for q,row in costs.items()}
                return sum(costs[q][r] for q,r in replies.items()), replies
            best = None
            for a in self.actions[t]:
                kids = {o: rec(t+1, y) for o,y in self.step(t,x,a).items()}
                value = sum(v for v,_ in kids.values())
                if best is None or value < best[0]:
                    best = value, (a, {o: kid for o,(_,kid) in kids.items()})
            return best
        return rec(0, self.start(weights))

    def risks(self, plan):
        def score(t, x, tree):
            if t == len(self.actions):
                return sum((m*F(self.loss(q,y,tree[q])) for q,y,m in self.terminal_rows(x)), F())
            a, kids = tree
            return sum(score(t+1, y, kids[o]) for o,y in self.step(t,x,a).items())
        return tuple(score(0,self.start([i == j for j in self.contexts]),plan)
                     for i in self.contexts)

    def open_law(self, i, word):
        if len(word) != len(self.actions) or any(a not in r for a,r in zip(word,self.actions)):
            raise ValueError("bad action word")
        x = self.start([i == j for j in self.contexts])
        traces = {(): x}
        for t,a in enumerate(word):
            traces = {u+(o,): new for u,old in traces.items()
                      for o,new in self.step(t,old,a).items() if new}
        out = defaultdict(F)
        for u,row in traces.items():
            for q,y,m in self.terminal_rows(row):
                out[u,q,y] += m
        if sum(out.values()) != 1:
            raise ArithmeticError("invalid trace mass")
        return dict(out)

    def informed(self):
        return tuple(self.solve([i == j for j in self.contexts])[0] for i in self.contexts)

    def minimax(self, baselines=None):
        """Minimize max_i(R_i-b_i). Return exact primal and dual certificates.

        The restricted game is solved in context dimension by rational vertex
        enumeration. Only improving columns found by Bellman pricing are added.
        """
        m = len(self.contexts)
        b = tuple(F(x) for x in (baselines if baselines is not None else [0]*m))
        if len(b) != m:
            raise ValueError("wrong number of components")
        def price(w):
            value, tree = self.solve(w)
            c = tuple(x-y for x,y in zip(self.risks(tree),b))
            if value - dot(w,b) != dot(w,c):
                raise ArithmeticError("Bellman and plan replay disagree")
            return c, tree
        col, tree = price([F(1,m)]*m)
        columns = {col: tree}
        while True:
            prior, upper = restricted_dual(tuple(columns))
            new, tree = price(prior)
            lower = dot(prior, new)
            if lower == upper:
                active = [c for c in columns if dot(prior,c) == upper]
                mix = primal_support(active, upper)
                return {"value": upper, "prior": prior, "columns": len(columns),
                        "lottery": tuple((p, columns[c]) for c,p in mix)}
            if not lower < upper or new in columns:
                raise ArithmeticError("invalid support cut")
            columns[new] = tree


def dot(x, y):
    return sum((F(a)*F(b) for a,b in zip(x,y,strict=True)), F())


def square_solve(rows):
    """Solve rational square systems from augmented rows. None denotes singularity."""
    z = [list(map(F, r)) for r in rows]
    n = len(z)
    for k in range(n):
        i = next((i for i in range(k,n) if z[i][k]), None)
        if i is None:
            return None
        z[k],z[i] = z[i],z[k]
        z[k] = [v/z[k][k] for v in z[k]]
        for i in range(n):
            if i != k and z[i][k]:
                z[i] = [a-z[i][k]*b for a,b in zip(z[i],z[k])]
    return tuple(row[-1] for row in z)


def restricted_dual(columns):
    m = len(columns[0])
    unit = [(1,)*m+(0,1)]
    boundaries = [tuple(int(i == j) for i in range(m))+(0,0) for j in range(m)]
    boundaries.extend(tuple(c)+(-1,0) for c in columns)
    best = None
    for basis in combinations(boundaries,m):
        sol = square_solve(unit+list(basis))
        if sol is None or min(sol[:-1]) < 0:
            continue
        w,t = sol[:-1],sol[-1]
        if all(dot(w,c) >= t for c in columns) and (best is None or t > best[1]):
            best = w,t
    if best is None:
        raise ArithmeticError("no dual vertex")
    return best


def primal_support(columns, value):
    m = len(columns[0])
    for n in range(1,min(m,len(columns))+1):
        for picked in combinations(columns,n):
            for tight in combinations(range(m),n-1):
                p = square_solve([(1,)*n+(1,)]+[tuple(c[i] for c in picked)+(value,) for i in tight])
                if p is not None and min(p) >= 0 and all(
                        dot(p,[c[i] for c in picked]) <= value for i in range(m)):
                    return tuple((c,w) for c,w in zip(picked,p) if w)
    raise ArithmeticError("no matching primal witness")

def waterfill(v,g):
    """Construct the specialist lottery with non-identical informed risks."""
    v,g = tuple(map(F,v)),F(g)
    if not v or g < 0:
        raise ValueError("empty family or negative allowance")
    if not g:
        j = min(range(len(v)),key=v.__getitem__)
        return tuple(F(i == j) for i in range(len(v)))
    h = g
    level = None
    for k,x in enumerate(sorted(v),1):
        h += x
        candidate = h/k
        level = candidate if level is None else min(level,candidate)
    return tuple(max(F(),level-x)/g for x in v)


def groups(m,L):
    if m < 1 or L < 1:
        raise ValueError("positive cardinalities required")
    L = min(L,m)
    k,r = divmod(m,L)
    return (k,)*(L-r)+(k+1,)*r


def seed_curve(m,L,d,g):
    """Universal bound for d rectangular decision stages, exact on blind experiments."""
    if d < 1 or not 0 <= g <= 1:
        raise ValueError("invalid decision count or TV bound")
    D = sum(n**d for n in groups(m,L))
    return min(F(g),1-(m-(m-1)*F(g))/D)


def weighted_seed(p,L,d):
    """Synthesize a retained seed and conditional selectors; returns E and rows.

    Row format is (seed probability, tuple of d distributions over specialists).
    The seed is drawn after the common cell has been fixed.
    """
    p = tuple(map(F,p))
    if d < 1 or min(p) < 0 or sum(p) != 1:
        raise ValueError("invalid lottery")
    m = len(p)
    order = sorted(range(m),key=p.__getitem__,reverse=True)
    chunks = []
    for k in groups(m,L):
        indices,order = order[:k],order[k:]
        P = sum(p[j] for j in indices)
        uniform = tuple(F(int(i in indices),k) for i in range(m))
        first = tuple(p[j]/P if j in indices else F() for j in range(m)) if P else uniform
        chunks.append((P*k**(d-1),(first,)+(uniform,)*(d-1)))
    E = sum(q for q,_ in chunks)
    return E,tuple((q/E,t) for q,t in chunks)


def minimum_load(allowed):
    """Minimize the largest number of old histories forced onto one label.

    allowed[h] lists the physical labels to which h can be written at the cut.
    Return optimum, one assignment, and a Hall witness for the next smaller cap.
    """
    allowed = [tuple(dict.fromkeys(row)) for row in allowed]
    if not allowed or any(not row for row in allowed):
        raise ValueError("nonempty family and at least one legal write per history required")
    n = len(allowed)

    def attempt(limit):
        slots = {}
        for i in range(n):
            seen,visited = set(),set()
            def move(j):
                if j in visited:
                    return False
                visited.add(j)
                for label in allowed[j]:
                    for k in range(limit):
                        token = label,k
                        if token in seen:
                            continue
                        seen.add(token)
                        if token not in slots or move(slots[token]):
                            slots[token] = j
                            return True
                return False
            if not move(i):
                return None,tuple(sorted(visited))
        assignment = {j:lab for (lab,_),j in slots.items()}
        return tuple(assignment[j] for j in range(n)),None

    lo,hi = 0,n
    while hi-lo > 1:
        mid = (lo+hi)//2
        if attempt(mid)[0] is not None:
            hi = mid
        else:
            lo = mid
    return hi,attempt(hi)[0],attempt(lo)[1]


def proof_example():
    """An asymmetric prefix example whose answer is recomputable from the DP."""
    weights = [F(k,50) for k in (12,11,10,9,0,0)]
    delta = dict(zip(product(range(1),range(2),range(3)),weights))
    packet = prefix_capacity((1,2,3),(2,2),delta)
    return delta,packet


if __name__ == "__main__":
    _,result = proof_example()
    print("raw capacity",result.value)
    print("covered words and tapes",list(chosen(result)))
    print("3 histories, 2 old tags, perfect recall",result.value/2)
    print("3 histories, 2 seeds, 2 blind choices, g=4/5",seed_curve(3,2,2,F(4,5)))
