"""Compact controlled-kernel tests. No list of words, decoders, or controllers.

The public function signatures(model) works on an evidence.Model. It returns
the dimension of each initial column space and whether the initial distributions
agree on it. Its relevance is explained in MODEL.md, Section 6.
"""
from fractions import Fraction as F
from evidence import dot


def basis(vectors):
    """Keep original independent columns. Echelon copies are for testing only."""
    kept = []
    pivots = {}
    for v in vectors:
        w = tuple(map(F,v))
        for k,b in pivots.items():
            if w[k]:
                w = tuple(x-w[k]*y for x,y in zip(w,b,strict=True))
        k = next((k for k,x in enumerate(w) if x),None)
        if k is not None:
            pivots[k] = tuple(x/w[k] for x in w)
            kept.append(v)
    return tuple(kept)


def add(vectors):
    return tuple(sum(col,F()) for col in zip(*vectors,strict=True))


def diff(x,y):
    return tuple(a-b for a,b in zip(x,y,strict=True))


def signatures(model):
    """Compare all contexts in one cell. Alphabets are common at each date."""
    mu = [model.start([i == j for j in model.contexts]) for i in model.contexts]
    layer = tuple(dict.fromkeys(k for row in mu for k in row))
    initial = [tuple(row.get(k,F()) for k in layer) for row in mu]
    # Time-unrolled reachable hidden blocks. Each sparse operator is a tuple
    # of rows indexed by context-state pairs, with entries (destination, mass).
    layers = []
    for t,actions in enumerate(model.actions):
        dest,ops = {},{}
        for a in actions:
            sparse = {o:[[] for _ in layer] for o in model.observations[t]}
            for row,(i,s) in enumerate(layer):
                for o,u,p in model._row(model.kernel(t,i,s,a)):
                    if o not in sparse:
                        raise ValueError("undeclared observation")
                    if p:
                        k = dest.setdefault((i,u),len(dest))
                        sparse[o][row].append((k,F(p)))
            ops[a] = tuple(sparse.values())
        layers.append(ops)
        layer = tuple(dest)

    laws = [tuple(model.terminal_rows({z:F(1)})) for z in layer]
    atoms = tuple(dict.fromkeys((q,y) for law in laws for q,y,p in law))
    def terminal(fn):
        return tuple(sum((p*F(fn(q,y)) for q,y,p in law),F()) for law in laws)
    joint = basis(terminal(lambda q,y:(q,y)==atom) for atom in atoms)
    visible = basis(terminal(lambda q,y:q==key) for key in model.questions)
    default = model.reports[0]
    base = terminal(lambda q,y:model.loss(q,y,default))
    contrasts = basis(terminal(lambda q,y:
        (F(model.loss(q,y,d))-F(model.loss(q,y,default))) if q==key else F())
        for key in model.questions for d in model.reports[1:])

    def pull(row,v):
        return tuple(sum((p*v[j] for j,p in src),F()) for src in row)

    def traces(cols,observe=True):
        for ops in reversed(layers):
            if observe:
                cols = basis(pull(row,v) for rows in ops.values() for row in rows for v in cols)
            else:
                cols = basis(add(pull(row,v) for row in rows)
                             for rows in ops.values() for v in cols)
        return cols

    def adaptive(anchor,cols):
        for ops in reversed(layers):
            roots = [add(pull(row,anchor) for row in rows) for rows in ops.values()]
            anchor = roots[0]
            candidates = [diff(r,anchor) for r in roots[1:]]
            candidates.extend(pull(row,v) for rows in ops.values() for row in rows for v in cols)
            cols = basis(candidates)
        return anchor,cols

    # Fixed absolute scores decompose into the unconditioned default on
    # the word and one independently variable contrast at every visible atom.
    fixed = basis(traces((base,),False)+traces(contrasts))
    anchor,gaps = adaptive(base,contrasts)
    base_anchor,base_gaps = adaptive(base,())
    def summary(cols):
        images = [tuple(dot(row,v) for v in cols) for row in initial]
        return {"rank":len(cols),"equal":len(set(images)) == 1}
    def invariant(cols):
        return all(dot(row,v)==0 for row in initial for v in cols)
    return {"joint":summary(traces(joint)),
            "visible":summary(traces(visible)),
            "fixed_target":summary(traces(joint,False)),
            "fixed_scores":summary(fixed),
            "adaptive_default":summary(basis((base_anchor,)+base_gaps)),
            "adaptive_scores":summary(basis((anchor,)+gaps)),
            "adaptive_regrets":summary(gaps),
            "target_invariant":all(invariant(adaptive(col,())[1]) for col in joint),
            "default_invariant":invariant(base_gaps)}
