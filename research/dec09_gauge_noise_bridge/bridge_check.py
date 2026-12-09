"""Exact bounded affine-phase bridge checks. All angles are in units of pi."""
from fractions import Fraction as F
from itertools import combinations

def floor(x): return x.numerator // x.denominator
def ceil(x): return -floor(-x)

def feasible_intervals(q,d,b,eta,k):
    """All lifted target intervals, given readouts 0,q and integer d>0."""
    q,b,eta,k,d=map(F,(q,b,eta,k,d))
    assert d>0 and b>=0 and 0<=eta<F(1,2)
    S=d*b+2*eta
    for n in range(ceil((-S-q)/2),floor((S-q)/2)+1):
        t=q+2*n
        # Variables x,y are the true lifted phases at the two endpoints.
        # Find polygon vertices by intersecting pairs of its six boundaries.
        lines=[(1,0,-eta),(1,0,eta),(0,1,t-eta),(0,1,t+eta),(-1,1,-d*b),(-1,1,d*b)]
        val=[]
        for (a1,c1,r1),(a2,c2,r2) in combinations(lines,2):
            det=a1*c2-a2*c1
            if not det: continue
            x=(r1*c2-r2*c1)/det
            y=(a1*r2-a2*r1)/det
            if abs(x)<=eta and abs(y-t)<=eta and abs(y-x)<=d*b:
                val.append(x+(y-x)*k/d)
        assert val
        yield min(val), max(val)

def circular_radius(intervals):
    """Minimax circular error for a union of closed intervals, in pi units."""
    arcs=[]
    for l,h in intervals:
        assert l<=h
        if h-l>=2: return F(1)
        p=l%2; r=p+h-l
        if r>2: arcs += [(p,F(2)),(F(0),r-2)]
        else: arcs.append((p,r))
    if not arcs: return None
    merged=[]
    for l,h in sorted(arcs):
        if merged and l<=merged[-1][1]: merged[-1][1]=max(h,merged[-1][1])
        else: merged.append([l,h])
    gaps=[merged[0][0]+2-merged[-1][1]]
    gaps += [l-prev_h for (_,prev_h),(l,_) in zip(merged,merged[1:])]
    return 1-max(gaps)/2

def predicted_safe(d,b,eta,k):
    return min(1,eta+min(b,2*eta/d)*max(-k,0,k-d))

def run():
    checks=0
    for eta,b,d in [(F(0),F(1,7),3),(F(1,16),F(1,8),2),
                    (F(1,16),F(7,16),1),(F(1,8),F(1,40),12),
                    (F(1,10),F(1,4),3),(F(1,4),F(1,8),3)]:
        assert d*b+2*eta<1
        S=d*b+2*eta
        for k in sorted(set([-30,-3,-1,0,1,d//2,d-1,d,d+1,d+3,d+30])):
            R=predicted_safe(d,b,eta,k)
            assert circular_radius(feasible_intervals(0,d,b,eta,k))==R
            for j in range(-16,17):
                rq=circular_radius(feasible_intervals(F(j,16)*S,d,b,eta,k))
                assert rq is not None and rq<=R,(eta,b,d,j,k,rq,R)
                checks+=1
    # Strict safe gap and jump at the exact boundary.
    eta,b=F(1,16),F(7,16)
    adj=predicted_safe(1,b,eta,2)
    alias=circular_radius(feasible_intervals(F(1),2,b,eta,1))
    assert adj==F(3,16) and alias==F(1,2)
    # Both are safe in the narrow-prior example; wider gap is better.
    small=F(1,8)
    assert predicted_safe(1,small,eta,2)==F(3,16)
    assert predicted_safe(2,small,eta,1)==F(1,16)
    # Aliased lift alone need not ruin targets on the anchor sublattice.
    assert circular_radius(feasible_intervals(F(1),2,b,eta,4))==3*eta
    print('safe-chart exact feasible-observation/target checks:',checks)
    print('safe trial prior B=pi/8: adjacent grid radius 3*pi/16, edge grid radius pi/16')
    print('alias boundary prior B=7*pi/16: adjacent grid radius 3*pi/16, edge grid radius at least pi/2')
    print('same boundary readout: exact midpoint radius pi/2, exact radius at k=4 is 3*pi/16')

if __name__=='__main__':
    run()
