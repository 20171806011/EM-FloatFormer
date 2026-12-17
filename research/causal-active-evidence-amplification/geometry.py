"""Pair-dependent control of common regret. Rational algebra, no policy tree search."""

from fractions import Fraction as F
from itertools import combinations
from evidence import dot, square_solve, prefix_capacity


def matrix(M, unit=False):
    D = tuple(tuple(map(F,row)) for row in M)
    n = len(D)
    if not n or any(len(row) != n for row in D):
        raise ValueError("nonempty square table required")
    for i in range(n):
        if D[i][i] or any(x < 0 or x != D[j][i] or (unit and x > 1)
                          for j,x in enumerate(D[i])):
            raise ValueError("budget must be symmetric, nonnegative and zero-diagonal")
    return D


def closure(B):
    """Tighten a symmetric nonnegative matrix by all shortest paths."""
    B = [list(row) for row in matrix(B)]
    for k in range(len(B)):
        for i,row in enumerate(B):
            for j in range(len(B)):
                row[j] = min(row[j],row[k]+B[k][j])
    return tuple(tuple(row) for row in B)


def factored(actions,branching,c,B):
    """Root has parallel copies of the same menus, one for each index.

    c gives nonnegative base-word weights, B gives pairwise multipliers.
    Returns raw capacity, effective distances and sharp one-cell regret.
    """
    raw = prefix_capacity(actions,branching,c).value
    D = tuple(tuple(min(F(1),raw*x) for x in row) for row in closure(B))
    return raw,D,maximize(D)


def maximize(D,values=None):
    """Global maximizer of p^T D p - 2 v^T p on the simplex.

    Enumerate faces of the index simplex, not strategy trees. A minimal-support
    maximizer has an invertible bordered system, even for a singular D. See
    GEOMETRY.md. With v=0 the value returned is the sharp bound.
    """
    D = matrix(D,unit=True)
    n = len(D)
    v = (F(),)*n if values is None else tuple(map(F,values))
    if len(v) != n:
        raise ValueError("wrong number of informed values")
    best = None
    for k in range(1,n+1):
        for S in combinations(range(n),k):
            rows = [tuple(D[i][j] for j in S)+(-1,v[i]) for i in S]
            result = square_solve(rows+[(1,)*k+(0,1)])
            if result is None or min(result[:-1]) <= 0:
                continue
            p = [F()]*n
            for i,prob in zip(S,result[:-1]):
                p[i] = prob
            p = tuple(p)
            field = tuple(dot(row,p) for row in D)
            if any(z-b > result[-1] for z,b in zip(field,v)):
                continue
            objective = dot(field,p)-2*dot(v,p)
            # Ties prefer small support, then lexicographic order of S.
            if best is None or objective > best["potential"]:
                best = {"potential":objective,"prior":p,"spread":dot(field,p),
                        "field":field,"support":S}
    if best is None:
        raise ArithmeticError("no maximizing face found")
    return best


if __name__ == "__main__":
    costs = ((0,F(1,4),1),(F(1,4),0,1),(1,1,0))
    c = {(0,0):F(1,3),(0,1):F(2,3)}
    raw,D,w = factored((1,2),(2,),c,costs)
    print("capacity",raw)
    print("maximizing distribution",tuple(map(str,w["prior"])))
    print("exact regret",w["spread"])
