"""Exact tests for equal open-loop decision losses. All arithmetic is rational."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from evidence import dot, square_solve


def defect(loss):
    """One late question. loss[y][report]. Return omega and two attaining laws.

    This finite LP enumerates bases in the dimension of the loss table only.
    It has no experiment trajectories or policies among its variables.
    """
    n = len(loss)
    m = len(loss[0])
    if not n or not m or any(len(row) != m for row in loss):
        raise ValueError("empty or ragged loss table")
    equalities = [(1,)*n+(0,)*n+(1,), (0,)*n+(1,)*n+(1,)]
    for a in range(1,m):
        col = tuple(F(row[a])-F(row[0]) for row in loss)
        equalities.append(col+tuple(-x for x in col)+(0,))
    # Independent constraints by Gauss elimination, including dependent contrasts.
    bases = {}
    for row in equalities:
        x = tuple(map(F,row))
        for j,b in bases.items():
            if x[j]:
                x = tuple(t-x[j]*u for t,u in zip(x,b))
        j = next((i for i,v in enumerate(x[:-1]) if v),None)
        if j is None:
            if x[-1]:
                raise ArithmeticError("empty posterior pair polytope")
            continue
        bases[j] = tuple(t/x[j] for t in x)
    k = len(bases)
    best = None
    for pivots in combinations(range(2*n),k):
        solution = square_solve([tuple(row[j] for j in pivots)+(row[-1],)
                                 for row in bases.values()])
        if solution is None or min(solution) < 0:
            continue
        x = [F()]*(2*n)
        for j,v in zip(pivots,solution):
            x[j] = v
        high,low = tuple(x[:n]),tuple(x[n:])
        for row in equalities:
            if dot(x,row[:-1]) != row[-1]:
                raise ArithmeticError("infeasible defect witness")
        value = sum((high[j]-low[j])*F(loss[j][0]) for j in range(n))
        best = max(best,(value,high,low)) if best is not None else (value,high,low)
    if best is None:
        raise ArithmeticError("no defect witness")
    return best


def phi(e,x):
    return min(e/2,x,1-x)


def paired_value(actions,receipts,visible,delta):
    """Maximize the two-route support expression by a finite profile recursion.

    Input keys are full action words. visible[word] maps full physical receipt
    strings to probabilities. These are causal open-loop marginals. The final
    observation may be a singleton. The common question is fixed here.
    """
    A,B = tuple(actions),tuple(receipts)
    if len(A) != len(B) or min(A+B,default=1) < 1:
        raise ValueError("invalid horizons")
    words = list(product(*(range(a) for a in A)))
    obs = tuple(product(*(range(b) for b in B)))
    for w in words:
        if any(u not in obs or F(p) < 0 for u,p in visible[w].items()) or sum(
                F(p) for p in visible[w].values()) != 1 or not 0 <= delta[w] <= 1:
            raise ValueError("bad marginal or TV budget")
    # Prefix masses must not depend on future controls.
    mass = {}
    for w in words:
        for t in range(len(A)+1):
            values = defaultdict(F)
            for u in obs:
                values[u[:t]] += F(visible[w].get(u,0))
            key = w[:t]
            if key in mass and values != mass[key]:
                raise ValueError("acausal visible laws")
            mass[key] = values
    pos = {w:i for i,w in enumerate(words)}
    n = len(words)
    zero = (F(),)*(2*n)
    def plus(X,Y):
        return {tuple(a+b for a,b in zip(x,y)) for x in X for y in Y}
    def rec(u,w,v):
        t = len(u)
        if t == len(A):
            if w == v:
                return {zero}
            z = list(zero)
            z[pos[w]] = F(visible[w].get(u,0))
            z[n+pos[v]] = F(visible[v].get(u,0))
            return {tuple(z)}
        profiles = set()
        for a,b in product(range(A[t]),repeat=2):
            current = {zero}
            for o in range(B[t]):
                current = plus(current,rec(u+(o,),w+(a,),v+(b,)))
            profiles.update(current)
        return profiles
    full = rec((),(),())
    def total(z):
        return sum(phi(F(delta[w]),z[i])+phi(F(delta[w]),z[n+i]) for i,w in enumerate(words))
    best = max(full,key=total)
    return total(best),len(full)


def signed_extreme(mass,delta,coeff):
    """Independent LP by small vertex enumeration, valid for any coefficients.

    Set signed changes z subject to sum z=0, |z_i|<=mass_i, sum |z_i|<=delta.
    All sign inequalities are imposed. This is for the tiny oracle only.
    """
    n = len(mass)
    boundaries = [tuple(F(int(j == i)*s) for j in range(n))+(F(mass[i]),)
                  for i in range(n) for s in (-1,1)]
    boundaries += [z+(F(delta),) for z in product((-1,1),repeat=n)]
    eq = (1,)*n+(0,)
    best = None
    for tight in combinations(boundaries,n-1):
        z = square_solve((eq,)+tight)
        if z is None or any(abs(t) > r for t,r in zip(z,mass)) or sum(map(abs,z)) > delta:
            continue
        value = dot(z,coeff)
        if best is None or value > best:
            best = value
    return best
