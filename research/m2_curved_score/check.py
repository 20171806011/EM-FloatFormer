"""Exact finite tests. These do not replace the continuous Fourier/Gaussian proof."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

def posterior_check():
    # Deliberately finite audit: F=s+s² and centered Rademacher noises.
    # Projection and cross-term identities need orthogonality, not Gaussian scores.
    # Q, the source bin and the true G are *not* arguments to the toy readout.
    vals = [Q(x, 4) for x in range(5)]
    qs = [Q(x, 4) for x in range(5)]
    sig, ell = Q(1, 4), Q(1, 4)
    cond = defaultdict(lambda: [0, Q(0)])
    rows = []
    for si,vi,zi,ti,n1,n2 in product(range(5), range(5), range(5), range(5), [-1,1],[-1,1]):
        s,v,z,t = vals[si],vals[vi],vals[zi],qs[ti]
        m = (si+zi+vi)%3
        k,b = [(Q(1),Q(0)),(Q(-1),Q(1)),(Q(1,2),Q(1,4))][m]
        i = si//2
        di = 1+Q(2*(2*i),4)
        g = di/k
        x = v-(b+k*t)*s
        T = z-t*(s+s*s)
        y = x+sig*n1
        q = T-g*x+ell*n2
        # intentionally nonlinear, bounded, and not Bayes-optimal
        f = Q(m,8)+y-t/4+(y-t)**2/10
        e = f-T-g*sig*n1
        u = f-g*y-q
        key=(i,m,t,y,q)
        cond[key][0]+=1
        cond[key][1]+=n1
        rows.append((g,n1,n2,e,u,f,T,key))
    score = {k: s/n for k,(n,s) in cond.items()}
    count = len(rows)
    def avg(f): return sum(f(*r) for r in rows)/count
    risk = avg(lambda g,G,H,e,u,f,T,k: (f-T)**2)
    noise = avg(lambda g,G,H,e,u,f,T,k: sig**2*g**2)
    residual=avg(lambda g,G,H,e,u,f,T,k:e*e)
    cross=avg(lambda g,G,H,e,u,f,T,k:g*G*e)
    projected=avg(lambda g,G,H,e,u,f,T,k:g*score[k]*u)
    assert risk==noise+residual+2*sig*cross
    assert cross==projected
    assert avg(lambda g,G,H,e,u,f,T,k:u*u)==residual+ell**2
    ambiguous=sum(0 < abs(s) < 1 for s in score.values())
    assert ambiguous>0 and cross!=0
    print(f"Finite risk audit: {count} equiprobable source/query/noise states; {len(cond)} conditioning fibers, {ambiguous} with strictly intermediate absolute score.")
    print(f"Signed gain-error interaction = projected interaction = {cross}.")
    print(f"Original risk = {risk}; side-noise squared increment = {ell**2}.")

def exponent_check():
    r,h,ell,n=Q(1),Q(7,25),Q(26,25),Q(39,25)
    # exponents x of r^x, n positive in N=r^-n
    assert 2*h-Q(3,2)*ell == -1
    assert 2-h-n==Q(4,25)
    assert (2-h-n+ell-1)/5==ell-1
    assert Q(4,3)*n == 2+2*(ell-1)
    assert 4*Q(15,16)==3*Q(5,4)
    delta,a=Q(1,320),Q(1,40)
    q=(a/2-delta)/2
    z=(Q(1,4)-delta-3*a)/5-a
    assert z>q>Q(4,3)*delta
    print(f"Uniform-slope exponent check: resonant derivative -1; tube {2-h-n}; bias {2+2*(ell-1)}; normalized cache {n/2}.")
    print(f"All-affine check: low mass exponent {q}, score/slope {z}, needed bias gain {Q(4,3)*delta}; normalized cache {(Q(3,2)+delta)/2}.")
    for j in range(101):
        a=Q(j,100)
        assert (Q(3)+a)/4 >= (1+a)/2
    assert (3+Q(3,7))/4==Q(6,7)
    print("101 near-collision width checks; matching 6/7 forces maximum concentration exponent 3/7.")

if __name__=='__main__':
    posterior_check()
    exponent_check()
