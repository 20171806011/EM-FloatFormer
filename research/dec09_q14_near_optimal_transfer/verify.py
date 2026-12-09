"""Deterministic rational replay. No models, recordings or private data."""
from fractions import Fraction as F
from itertools import product

states = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
verts = list(product((0, 1), repeat=4))


def direct(q, views):
    # Compute actual joint masses, then the majority and Brier Bayes heads.
    true = [[F(0), F(0)] for _ in range(2)]
    losses = []
    for a, b, weight in views:
        tables = [[F(0), F(0)] for _ in range(2)]
        for i, (u, v) in enumerate(states):
            P = (1 + a*u + b*v) / 2
            assert 0 < P < 1
            for c, wc in enumerate((1-q[i], q[i])):
                tables[c][0] += wc*(1-P)/4
                tables[c][1] += wc*P/4
                true[c][int(u > 0)] += wc/4
        oracle = sum(2*x*y/(x+y) for x, y in tables if x+y)
        losses.append(weight*oracle)
    return sum(losses), 1-sum(max(x) for x in true)/len(views)


def gram(views):
    return tuple(sum(w*z for a, b, w in views for z in [term(a, b)])
                 for term in [lambda a, b: a*a, lambda a, b: b*b, lambda a,b: a*b])


def summary(q):
    P = sum(q)
    d = q[0]+q[1]-q[2]-q[3]
    v = q[0]+q[2]-q[1]-q[3]
    return P, d, v


def capture_from_summary(H, P, d, v):
    a,b,c = H
    return (a*d*d+2*c*d*v+b*v*v)/(P*(4-P)) if 0 < P < 4 else 0


def capture(H, q):
    return capture_from_summary(H, *summary(q))


def recapture(H, z):
    a,b,c = H
    h = abs(c)
    singleton = (a+b+2*h)/3
    if z == 0:
        return b
    if z <= 1:
        return max(b, (a+b+2*h)*z/(4-z),
                   (a*z*z+2*h*z*(2-z)+b*(2-z)**2)/(4-z*z))
    return max(b, singleton,
               (a*z*z+2*h*z*(2-z)+b*(2-z)**2)/(z*(4-z)))


def clipped_vertices(z):
    seen = {tuple(map(F,q)) for q in verts if abs(summary(q)[1]) <= z}
    for q in verts:
        for i in range(4):
            if q[i]:
                continue
            d0=summary(q)[1]
            step=1 if i < 2 else -1
            for d1 in (-z, z):
                v=(d1-d0)/step
                if 0 <= v <= 1:
                    out = list(map(F,q))
                    out[i]=v
                    seen.add(tuple(out))
    return seen


def viewset(weights, cs):
    return [(a,b,w) for (a,b),w in zip(cs,weights) if w]


def check_shapes():
    rows = [(F(a,8), F(b,8)) for a,b in product(range(-3,4),repeat=2)
            if a or b]
    scenarios = []
    for i, (a,b) in enumerate(rows):
        d,e = rows[(5*i+7) % len(rows)]
        for w in (F(1,7), F(1,2), F(5,7), F(1)):
            scenarios.append(viewset((w,1-w), ((a,b),(d,e))))
    panels = direct_cases = 0
    for views in scenarios:
        H=gram(views)
        C=max(capture(H, tuple(map(F,q))) for q in verts)
        a,b,c=H
        assert C == max(a,b,(a+b+2*abs(c))/3)
        for q in verts + [(F(1,3), F(3,4), F(2,5), F(0)),
                          (F(1,4), F(4,5), F(1,5), F(1,2))]:
            p,d,v=summary(q)
            loss, held=direct(tuple(map(F,q)),views)
            assert loss == (1-capture(H, tuple(map(F,q))))/F(2)
            assert held == F(1,2)-abs(d)/F(4)
            direct_cases += 1
        for i in range(33):
            z=F(i,16)
            qs=clipped_vertices(z)
            assert max(capture(H, q) for q in qs) == recapture(H,z)
            panels += 1
    # Different verifier path: entire hidden randomized encoders over a
    # fixed probability grid, independent of the edge candidates above.
    total=0
    for views in scenarios[::9]:
        H=gram(views)
        max_by_abs_d=[F(-1)]*9
        for nums in product(range(5),repeat=4):
            n,d,v=summary(nums)
            val = F(0) if n in (0,16) else (
                 H[0]*d*d+2*H[2]*d*v+H[1]*v*v)/(n*(16-n))
            idx=abs(d)
            max_by_abs_d[idx] = max(max_by_abs_d[idx], val)
            assert val <= recapture(H,F(idx,4))
            total += 1
        for k in range(9):
            assert max(max_by_abs_d[:k+1]) == recapture(H,F(k,4))
    print(f'PASS hidden-coin closed form: {panels} clipped polytopes, {total} grid kernels')
    print(f'PASS physical Bernoulli/optimal Brier and sign heads: {direct_cases} comparisons')
    return


A=F(2,3); B=F(1,6)
D=A*A-B*B


def oriented(g,w):
    a0,b0=(A,B) if g==0 else (B,A)
    return [(a0,b0,w/2),(a0,-b0,w/2),
            (b0,a0,(1-w)/2),(b0,-a0,(1-w)/2)]


def check_design():
    test=0
    for n in range(2,33):
        for j in range(1,n):
            m0,m1 = F(j,n), F(n-j,n)
            for t in range(n+1):
                quota=F(t,n)
                # Scaling: objective min(d0,d1) where beneficial allocation
                # x0=setting 0 in g0, x1=setting 1 in g1.
                best=None
                for k in range(j+1):
                    mass0=F(k,n)
                    mass1=mass0 + m1 - quota
                    if not 0 <= mass1 <= m1:
                        continue
                    x0,x1=mass0/m0,mass1/m1
                    H0,H1=gram(oriented(0,x0)),gram(oriented(1,1-x1))
                    assert H0[2]==H1[2]==0
                    assert min(*H0[:2],*H1[:2]) >= B*B
                    val=min(m0*(H0[0]-H0[1])/2,m1*(H1[0]-H1[1])/2)
                    best=val if best is None else max(best,val)
                off=D*(quota-F(1,2))
                bound=min(D*m1/2,D*m0/2-off)+min(off,0)
                assert best==bound
                assert (best>0) == (-D*m1/2 < off < D*m0/2)
                test+=1
    H=gram(oriented(0,F(1,2)))
    assert H==gram(oriented(1,F(1,2)))
    naive=(1-H[0])/2
    aligned=(1-A*A)/2
    full=(1-A*A-B*B)/2
    assert (naive,aligned,full,D/4)==(F(55,144),F(5,18),F(19,72),F(5,48))
    Hmatched=gram(oriented(0,F(1)))
    assert (A*A-recapture(Hmatched,F(8,5)))/4 == F(127,3456)
    # Full-support example: enumerate two independently selected deterministic encoders;
    # prove both arms have exact capacity optima and only the matched allocation rules
    # out chance in each stratum at score slack below D/4.
    policies=[(F(1,2),F(1,2)),(F(1),F(0)),(F(0),F(1))]
    optimum_loss_distributions=[]
    for trial,(w0,w1) in enumerate(policies):
        v0,v1=oriented(0,w0),oriented(1,w1)
        code_pairs = [(a,b) for a,b in product(verts,repeat=2)]
        vals=[]
        for q,r in code_pairs:
            a,ea=direct(tuple(map(F,q)),v0)
            b,eb=direct(tuple(map(F,r)),v1)
            vals.append(((a+b)/2,max(ea,eb)))
        minloss=min(s for s,e in vals)
        minbad=min(s for s,e in vals if e==F(1,2))
        expected = [(naive,0),(aligned,D/4),(aligned,0)][trial]
        assert (minloss,minbad-minloss)==expected
        if trial:
            # Same entire Brier score law for the optimal matched/anti-matched arms.
            # Compute from independently-enumerated realized instrument reports.
            is_u=(trial==1)
            scorelaw={}
            for g,vs in enumerate((v0,v1)):
                for a,b,weight in vs:
                    s=a if is_u else b
                    for u,v in states:
                        hat=(1+s*(u if is_u else v))/2
                        observed=(1+a*u+b*v)/2
                        for y,p in ((0,1-observed),(1,observed)):
                            loss=2*(hat-y)**2
                            scorelaw[loss]=scorelaw.get(loss,0)+weight*p/8
            optimum_loss_distributions.append({k:v for k,v in scorelaw.items() if v})
    assert len(optimum_loss_distributions)==2 and optimum_loss_distributions[0]==optimum_loss_distributions[1]
    print(f'PASS same-probe-quota orientation: {test} exact designs, 768 codec pairs')
    print('PASS matched and anti-matched exact optimum Brier score distributions coincide')
    print(f'Balanced independent: loss={naive}, hidden chance-error gap=0; matched: loss={aligned}, gap={D/4}')
    print(f'Common full-record loss={full}; all laws have full support')


if __name__=='__main__':
    check_shapes()
    check_design()
