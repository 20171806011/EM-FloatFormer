"""Independent standard-library replay for the continuum Bayesian label construction."""
from cmath import exp as cexp
from fractions import Fraction as F
from functools import lru_cache
from math import exp, expm1, pi, sin, sqrt


def rows(n):
    p, q = [1], [1]
    while len(p) < n:
        p, q = p + q, p + [-c for c in q]
    assert len(p) == n
    return p, q


def exact_checks():
    """Integer coefficients of P(z)P(1/z)+Q(z)Q(1/z), independent of phase."""
    count = 0
    for k in range(11):
        n = 2**k
        p, q = rows(n)
        for lag in range(n):
            corr = sum(p[i]*p[i+lag]+q[i]*q[i+lag] for i in range(n-lag))
            assert corr == (2*n if lag == 0 else 0)
            count += 1
    print(f"Integer certificate: {count} autocorrelation coefficients, n=1..1024 (powers of two).")

    # Rational checks of exact residue interval lengths and first moments.
    for cut in (F(3,8), F(1,2), F(5,8)):
        for u, v in zip((F(0),cut), (cut,F(1))):
            a, b = u/2, v/2
            length = (b-a)+((-a)-(-b))
            first_moment = (b*b-a*a+(-a)**2-(-b)**2)/2
            assert length == v-u and first_moment == 0
    print("Rational certificate: six symmetric rank bands preserve their stated lengths and zero first moments.")


def density(x):
    return exp(-x*x/2)/sqrt(2*pi)


@lru_cache(maxsize=4096)
def noise_moments(lo, hi, steps):
    """Midpoint integration of noise density, first moment and their carriers."""
    if lo >= hi:
        return 0., 0., 0j, 0j
    width = (hi-lo)/steps
    m0 = m1 = 0.
    c0 = c1 = 0j
    for i in range(steps):
        z = lo+(i+.5)*width
        w = density(z)*width
        carrier = cexp(1j*z)*w
        m0 += w
        m1 += z*w
        c0 += carrier
        c1 += z*carrier
    return m0, m1, c0, c1


PHASES = (1, -1, 1j, -1j)
BETA = .25


def source_parameters(n):
    # 4h/sigma=n exactly. The old bulk uses h=r^(4/7)/4 and Delta=r^(8/7)/4.
    D = sqrt(19/3)
    r = (D/n)**(7/3)
    sigma = r/D
    h = n*sigma/4
    delta = r**(8/7)/4
    # Choose a genuine complete old anchor and residual quantization cell.
    s0 = (int(.28/h))*h
    Q = (int(.09/delta)+.5)*delta
    d = 1+exp(s0)
    s, v = s0+(13/29)*h, .19
    p, q = rows(n)
    cell = min(n-1,int((s-s0)/(h/n)))
    carrier = cexp(1j*v/sigma)
    active_mass = exp(-s-v)  # lambda=1, the exponential V option
    weights = [active_mass*(1+BETA*sign*(phase*carrier).real)/8
               for sign in (p[cell],q[cell]) for phase in PHASES]
    cumulative=0.
    residuals=[]
    for prob in weights:
        residuals.append(delta*(cumulative+prob/2)/2)
        cumulative+=prob
    assert abs(cumulative-active_mass)<1e-12 and all(0<e<delta/2 for e in residuals)
    assert all(r**(2/7)<Q+d*v+e<1 for e in residuals)
    return sigma, h, delta, s0, d, s, v, residuals


def direct_posterior(y, t, params, samples, steps):
    """Eight finite-window posterior corrections (g(y)-Q+t*c_i-d_i*y)/sigma.

    Integrate over the actual flattened (s,v) rectangle and a single reading.
    The rank-band residual has zero conditional mean at each s,v. The formula
    here integrates the target against the label probability and likelihood.
    """
    sigma, _, _, _, d, _, _, _ = params
    raw_den = raw_num = 0.
    den = [0j,0j]
    num = [0j,0j]
    for s, rem, p, q in samples:
        center = y+t*s
        left = max(-8.,(.125-center)/sigma)
        right = min(8.,(.25-center)/sigma)
        m0, m1, c0, c1 = noise_moments(left,right,steps)
        phase = cexp(1j*center/sigma)
        raw_den += m0
        raw_num += d*m1 - t*rem/sigma*m0
        den_term = phase*c0
        num_term = phase*(d*c1 - t*rem/sigma*c0)
        for row, sign in enumerate((p,q)):
            den[row] += sign*den_term
            num[row] += sign*num_term
    return [(raw_num+BETA*(phase*num[row]).real)/(raw_den+BETA*(phase*den[row]).real)
            for row in range(2) for phase in PHASES]


def finite_check(n, queries, steps, layers):
    params=source_parameters(n)
    sigma, h, delta, s0, d, s, v, residuals=params
    p, q=rows(n)
    samples=[]
    for k in range(n):
        for j in range(layers):
            offset=h*(k+(j+.5)/layers)/n
            rem=exp(s0)*(expm1(offset)-offset)
            samples.append((s0+offset,rem,p[k],q[k]))
    worst_best=float('inf')
    max_bias=max_error=0.
    gains_by_query=[]
    for t in queries:
        x=v-t*s
        mean=[0.]*8
        score=[0.]*8
        for i in range(steps):
            z=-8+(i+.5)*16/steps
            w=density(z)*16/steps
            post=direct_posterior(x+sigma*z,t,params,samples,steps)
            for j,corr in enumerate(post):
                mean[j]+=w*corr
                score[j]+=w*z*corr
        gains=[-sc/d for sc in score]
        gains_by_query.extend(gains)
        worst_best=min(worst_best,max(gains)*sqrt(n))
        rem=exp(s0)*(expm1(s-s0)-(s-s0))
        for j in range(8):
            max_bias=max(max_bias,abs(sigma*mean[j]+t*rem-residuals[j])/delta)
        omega=t*h/(sigma*n)
        sinc=sin(omega/2)/(omega/2) if omega else 1.
        for j in range(8):
            row=(p,q)[j//4]
            projection=sum(sign*cexp(1j*omega*(k+.5)) for k,sign in enumerate(row))*sinc/n
            expected=BETA/exp(1)*(PHASES[j%4]*cexp(1j*(x+t*s0)/sigma)*projection).real
            max_error=max(max_error,abs(gains[j]-expected)*sqrt(n))
    return worst_best,max_bias,max_error,gains_by_query


def diagnostic():
    queries=(0.,.125,.25,.375,.5,.625,.75,.875,1.)
    print("Floating diagnostic: direct finite-window source posterior and outer Gaussian score.")
    print("n   min_t max_label sqrt(n)*(1-q'/d_i)   max |bias|/Delta   max scaled leading-term error")
    for n in (16,32,128):
        a,b,c,_=finite_check(n,queries,64,3)
        print(f"{n:3d} {a:34.6f} {b:18.6f} {c:30.6f}")
        assert a>.04 and b<.8 and c<.05
    _,_,_,v1=finite_check(32,(.5,),64,3)
    _,_,_,v2=finite_check(32,(.5,),128,6)
    err=max(abs(x-y) for x,y in zip(v1,v2))
    print(f"Mesh doubling: maximum change among eight derivative ratios at n=32, t=1/2: {err:.8f}")
    assert err<.0001


if __name__ == "__main__":
    exact_checks()
    diagnostic()
