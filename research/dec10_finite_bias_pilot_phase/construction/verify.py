"""Independent exact collision oracle for 5 sign bits with bounded common offsets.
No optimization, sign monotonicity or threshold criterion is used in the oracle.
Python 3.8+, standard library. All inputs are integer multiples of the chosen unit.
"""
import itertools, json

def oracle(e, B, xs, count_all):
    ws = list(itertools.product((-1, 1), repeat=len(xs)))
    centers = [[s*t for s,t in zip(w,xs)] for w in ws]
    # Intersect all local-error inequalities. col[a][b] bounds off[b]-off[a].
    col = [[min(2*e+aa-bb for aa,bb in zip(a,b)) for b in centers] for a in centers]
    n = 0
    for a,b,c in itertools.combinations(range(len(ws)), 3):
        # Eliminate zero-reference vertex: all off[j]-off[i] are bounded by
        # 2B (equivalently the offsets can be translated into [-B,B]).
        # A three-vertex difference graph is feasible iff all two- and
        # three-cycles are nonnegative. Integer weights give integer offsets.
        ab,ba,ac,ca,bc,cb = (min(2*B,col[i][j]) for i,j in
                               ((a,b),(b,a),(a,c),(c,a),(b,c),(c,b)))
        if min(ab+ba,ac+ca,bc+cb,ab+bc+ca,ac+cb+ba) >= 0:
            if not count_all:
                return 1
            n += 1
    return n

def theorem(e,B,xs):
    u = sorted(x-e for x in xs)
    assert u[0] > 0
    return (u[0]+u[1] <= min(e,B)) or (u[-1] <= e and u[0]+u[-1] <= B)

if __name__ == '__main__':
    cases = [(75,[138]*5,0),(100,[151]*5,0),(140,[151]*4+[191],0),
             (100,[150]*5,570),(140,[151]*4+[189],30)]
    facts = []
    for B,xs,expected in cases:
        count = oracle(100,B,xs,True)
        assert count == expected and bool(count)==theorem(100,B,xs)
        facts.append(dict(B=B,eta=100,half_gaps=xs,compatible_unordered_triples=count))
    print(json.dumps(facts, indent=2))
    tests = 0
    for xs in itertools.combinations_with_replacement((5,6,8,9),5):
        for B in (0,1,2,3,4,5,6,7,8,11):
            assert bool(oracle(4,B,xs,False)) == theorem(4,B,xs), (B,xs)
            tests += 1
    print(f'{tests} additional exact parameter cases passed (eta=4).')
