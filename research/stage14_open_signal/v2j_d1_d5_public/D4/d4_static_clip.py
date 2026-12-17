"""No I/O, no fit. V2-J D4: ideal common fixed-aperture projection audit.

Two true intervals have centers 0 and G>0 and half-width h. Clip both
endpoints with the same scalar projection to [a,b], a<=b, fixed within the
pair. Nothing else perturbs the endpoints. Let D,C be sums over the twin
of absolute half-width and absolute center errors, respectively.

Analytic: D <= max(2, 2*h/G) C. A member covering [a,b] has D_i<=h;
a member not covering it has C_i>=D_i (at worst one endpoint is
moved inward, or both move in the same direction). If both cover, the
reported centers coincide, C>=G. If exactly one covers, reflect to let it
be first. Its right overhang is >=D_1-C_1. The other member misses the
left edge, so both its endpoint errors are nonpositive and its right
overhang is at least G+D_1-C_1. Thus 2C>=G+D_1, D<=C+D_1,
D/C<=1+2h/(h+G)<=max(2,2h/G). Equality at a boundary is harmless.

Independent complete polyhedral check for support-level constants:
rescale G=1, let 0<=h<=H. It suffices to project a,b themselves into
[-h,1+h]: the member outputs are unchanged unless the entire aperture
lies outside, when D is unchanged and C can only decrease. The box and
a<=b give a bounded polytope. Cut with planes where each endpoint hits
a or b. The only extra center-sign cuts needed are a+b=0 or a+b=2
(when both true endpoints cover the aperture); elsewhere the center error
has fixed sign. D is linear per cell by nonexpansiveness. So checking
D-K*C<=0 at every vertex, including zeros of C, suffices for ALL real
positions and widths in this enlarged support. Every vertex is an
intersection of three independent planes. The exact max D/C found need
not be attained on a given finite empirical dataset. No threshold or
model is changed by this check.
"""
from fractions import Fraction as F
from itertools import combinations

def totals(h, g, a, b):
    D = C = 0
    for t in (0, g):
        l, r = t-h, t+h
        x, y = max(a, min(l, b))-l, max(a, min(r, b))-r
        D += abs(y-x)
        C += abs(y+x)
    return D, C  # doubled; ratios unchanged

def intersect(rows):
    m = [list(map(F, row)) for row in rows]
    for k in range(3):
        p = next((j for j in range(k,3) if m[j][k]), None)
        if p is None:
            return None
        m[k],m[p] = m[p],m[k]
        m[k] = [x / m[k][k] for x in m[k]]
        for j in range(3):
            if j != k:
                m[j] = [x - m[j][k]*v for x,v in zip(m[j],m[k])]
    return tuple(row[3] for row in m)

def vertices(H):
    planes = [(1,0,0,0),(1,0,0,H),(0,1,-1,0),(0,1,1,0),(0,1,1,2)]
    planes += [(s,x,1-x,t) for s in (-1,1) for x in (0,1) for t in (0,1)]
    V = set()
    for triple in combinations(planes, 3):
        v = intersect(triple)
        if v is not None:
            h,a,b = v
            if 0 <= h <= H and -h <= a <= b <= 1+h:
                V.add(v)
    return sorted(V)

def complete():
    for label, H, sharp in [('P',F(11,8),F(11,4)),('H',F(4,5),F(7,4)),('ID',F(5,8),F(7,5))]:
        V = vertices(H)
        ratios = []
        for h,a,b in V:
            D,C = totals(h,1,a,b)
            assert D <= sharp*C
            if C:
                ratios.append((D/C,(h,a,b)))
        result,witness=max(ratios)
        assert result == sharp
        print(label, 'vertices',len(V),'sharp ratio',str(result),'witness h,a,b',*[str(v) for v in witness])

def grid():
    count = 0
    for h in range(0,15):
        for g in range(1,32):
            for a in range(-h-2,g+h+3):
                for b in range(a,g+h+3):
                    d,c = totals(h,g,a,b)
                    assert d*g <= max(2*g,2*h)*c
                    count+=1
    print('integer cases incl. zero radius, degenerate, disjoint, and ties:', count)
    # At both sample-support boundaries, nontrivial clipping attains K exactly.
    assert totals(1408,1024,512,512) == (5632,2048)
    assert totals(1280,1600,-320,320) == (4480,2560)
    # A distinct translated aperture following each member breaks the premise:
    # h=1000, G=1600, clip each to center +/- 800 -> D=400, C=0.
    print('boundary checks: OK')

if __name__ == '__main__':
    assert __debug__
    complete()
    grid()
