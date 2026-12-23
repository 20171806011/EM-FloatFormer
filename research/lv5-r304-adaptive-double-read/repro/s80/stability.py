"""R304 Supplement 80. Uniform stability under fixing physical positions.
Integer/rational checks. Python 3.10+ standard library, assertions enabled.
"""
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('enable assertions')
DIR = Path(__file__).resolve().parent.parent/'s79'
sys.path.insert(0,str(DIR))
import lemmas as L
import verify as primary
import compare

XI = 1+Q(1,10**11)
ERR = Q(1,10**7)


def small_mass():
    # One list per proof of a structural restriction. Charge every row
    # (even if its validity does not require the approximate optimality).
    def total(group):
        s = 0
        for row in group:
            for op,w in row:
                assert type(w)==int and w>0
                s += w
        return Q(s,L.S)

    pvals = []
    for page in L.witness('edges','HULL').values():
        if len(page)==1:
            pvals.append(total(page))
        else:
            for b,term in page:
                pvals.append(total([term]))
    assert len(pvals)==56 and max(pvals)<182
    rest = []
    for module,name in [('edges','ROWS'),('edges','EXTRA'),('xor','CASES'),
                        ('xor','INC'),('xor','LINKS'),('ands','DATA'),
                        ('negative','DATA'),('negative','INC'),
                        ('low_degree','DATA')]:
        for item in L.witness(module,name):
            terms = item[-1]
            rest.append(total([terms] if name=='ROWS' else terms))
    ports = L.witness('ports','CERT')
    rest += [total([ports[t]]) for t in ('HH','HL','LL')]
    assert len(rest)==496 and max(rest)<2
    print('structural multiplier counts and maxima',
          len(pvals),max(pvals),len(rest),max(rest))
    for name,(n,slack) in L.STATS.items():
        tolerance = (182 if name=='projection' else 2)*ERR
        assert slack>tolerance*L.D*L.S,(name,slack)
    assert len(L.STATS)==11
    print('PASS structural rows at tolerance',ERR)


def range_checks():
    (q0,q1),(r0,r1),(c0,c1) = L.BOX
    assert L.BOX==((primary.QL,primary.QH),(primary.RL,primary.RH),(primary.CL,primary.CH))
    assert c0**2<=1+q0**2+2*q0*r0**2
    assert c1**2>=1+q1**2+2*q1*r1**2
    assert c1**4>=1+4*q1*r1+4*q1**2*r1**2+2*q1**2*r1**4+4*q1**3*r1**3+q1**4
    assert (1+q1*r1)*(1+ERR)<c0
    assert Q('.993021')*XI**4<1 and Q('.984406')*XI**5<1
    assert XI**28<1+ERR<Q('1.00073')
    # Each normalized summand in the closed P and A blocks.
    piso = Q('.0008')
    mass = []
    for d in (1,2):
        pp = []
        for z in L.vectors(2*d):
            g = (int(all(z[d:])),)*d+(int(all(z[:d])),)*d
            pp.append(L.mon(sum(z),sum(i^j for i,j in zip(z,g)),-2*d))
        assert min(pp)>piso
        mass.append(min(pp)*10**12//1)
    loss = 1-(XI**4-1)/piso
    assert 0<loss<=1 and XI**32/loss < 1+ERR
    print('lower masses in units of 1e-12',mass)
    print('conditional error, upper in units of 1e-12',
          -((1-XI**32/loss)*10**12//1))
    # One or both members of a mutually marked pair use a constant input.
    top = Q(0)
    for f,g in product((0,2,3),repeat=2):
        if f==g==2:
            continue
        v = sum(L.mon(x+y,(x^L.bit(f,y))+(y^L.bit(g,x)),-2,True)
                for x,y in L.vectors(2))
        top = max(top,v)
    assert top<Q('.999') and 1+Q('.115')*(1/Q('.999')-1)>XI**2
    print('noncopy pair upper in units of 1e-12',-((-top*10**12)//1))
    print('PASS fixed blocks and two private main inputs')

def sink_users():
    # Classify an outside gate under every restriction of the inputs from
    # a closed optimal block. The surviving bits need not all be essential.
    good = []
    for s,(d,m) in L.GATES.items():
        if s=='O':
            continue
        for mask in range(1,1<<d):
            def okay(t):
                vals = [L.bit(m,(y&~mask)|(t&mask)) for y in range(1<<d)]
                if vals[0] or len(set(vals))==1:
                    return False
                deps = [j for j in range(d)
                        if any(v!=vals[y^(1<<j)] for y,v in enumerate(vals))]
                return not (len(deps)==2 and
                            all(v==int(any(L.bit(y,j) for j in deps))
                                for y,v in enumerate(vals)))
            if all(okay(t) for t in range(1<<d)):
                good.append((s,mask))
    assert good==[('T',1)]
    assert all(L.is_excluded('P',s,0) for s in L.GATES)
    left = [s for s in L.ALL if not L.is_excluded('P',s,1)]
    assert left==list('PBM')
    assert all(L.is_excluded(s,'P',0) for s in left)
    print('PASS closed-block users',good,left)


def after_fixing():
    # Enumerate depth-two functions with up to three essential inputs.
    # Coordinates before cut are kept. The values of the others are fixed.
    h1,h2 = {1:set(),2:set()},set()
    for n in (2,3):
        gate = L.trees(n)
        for m in gate:
            for d in range(1,n):
                def reduced(t):
                    return L.enc(L.bit(m,(t<<d)+j) for j in range(1<<d))
                # Relabel/flip fixed input bits so the witnessing pattern
                # is all zero. Essential dependence on input zero for P.
                standard = (2,10)[d-1]
                if reduced(0)==standard:
                    h1[d].update(reduced(t) for t in range(1<<(n-d)))
                if d==2 and reduced(0)==8:
                    h2.update(reduced(t) for t in range(1<<(n-d)))
    assert h1=={1:{0,1,2,3},2:{0,5,10,3,12,15}} and h2=={8,11,13}
    q,r,c = primary.QH,primary.RH,primary.CL
    top = Q(0)
    count = 0
    for masks in product(h2,repeat=4):
        if masks==(8,)*4:
            continue
        count += 1
        total = Q()
        for x,y in product(range(4),repeat=2):
            z = x+4*y
            v = L.enc(L.bit(m,y if j<2 else x) for j,m in enumerate(masks))
            total += q**z.bit_count()*r**(z^v).bit_count()/c**4
        top = max(top,total)
    assert count==80 and top<Q('.742')
    # Frobenius and operator norms of the two unary transfer matrices.
    z = Q('.94')
    assert 2*q+(1+q*q)*r*r < z*z*c*c
    assert z*c>1 and (z*c-1)*(z*c-q)>q*r*r
    t = Q('.9997')
    assert (1+q*r)/c < t**5 and z<t**2 and top<t**4
    print('restricted masks P, A',sorted(h1[1]),sorted(h1[2]),sorted(h2))
    print('altered A configurations and upper in units of 1e-12',
          count,-((-top*10**12)//1))
    print('PASS actual assignments, loss factor',t)


def structure():
    L.run()
    small_mass()
    range_checks()
    sink_users()
    after_fixing()

def verify_stability(proof,rows):
    # The proofs at both ends are upper bounds. Use the worse of the two.
    denom = primary.S+proof['master'][1702]
    assert len(rows)==17782 and {r[0] for r in rows}==set(proof['cases'])
    error = XI**28-1
    best = None
    for name,p,t,n,k,h,mass in rows:
        assert mass>=0 and mass==sum(u for _,u in proof['cases'][name][1])
        val = max(p,t)+error*mass/denom
        best = max(best or (val,name),(val,name))
    value,name = best
    print('pressure after row errors',name)
    print('upper bound in units of 1e-14',-((-value*10**14)//1))
    assert value<1-XI
    print('PASS stability with base',XI)


if __name__=='__main__':
    structure()
    if sys.argv[1:]==['--structure']:
        sys.exit(0)
    src = Path(sys.argv[1]) if len(sys.argv)>1 else DIR
    workers = int(sys.argv[2]) if len(sys.argv)>2 else 1
    proof = primary.open_proof(src)
    compare.canonical(proof)
    rows = compare.run_both(proof,workers,500)
    compare.report(proof,rows)
    verify_stability(proof,rows)
