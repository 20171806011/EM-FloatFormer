import json, math
from fractions import Fraction as F
def var_res(s):
    n=s+1
    # Full covariance of (Y, anchors); cross Cov(X,. )=(1,0,...).
    M=[[F(9,4) if i==j==0 else F(2) if i==j else F(1) for j in range(n)]
       + [F(i==0)] for i in range(n)]
    for j in range(n):
        r=next(i for i in range(j,n) if M[i][j])
        M[j],M[r]=M[r],M[j]
        M[j]=[x/M[j][j] for x in M[j]]
        for i in range(n):
            if i!=j:
                M[i]=[x-M[i][j]*y for x,y in zip(M[i],M[j])]
    return 1-M[0][-1]
def phase_g(t):
    phi=math.exp(-t*t/2)/math.sqrt(2*math.pi)
    return phi*phi/(math.erfc(t/math.sqrt(2))/2*math.erfc(-t/math.sqrt(2))/2)
def phase_int(s,m):
    v=1.25+1/(1+s)
    c=math.sqrt((1-1/(1+s))/v)
    def f(u): return phase_g(c*u)*math.exp(-u*u/2)/math.sqrt(2*math.pi)
    h=8/m
    return 2*h/3*(f(0)+f(8)+sum((4 if i%2 else 2)*f(i*h) for i in range(1,m)))
def phase_midpoint(s,m):
    v=1.25+1/(1+s)
    c=math.sqrt((1-1/(1+s))/v)
    h=8/m
    return 2*h*sum(phase_g(c*(i+.5)*h)*math.exp(-((i+.5)*h)**2/2)/math.sqrt(2*math.pi)
                   for i in range(m))
def ratio(D,s):
    u=var_res(s)
    return None if D<=u else (1-u)/(D-u)
rows=[]
for s in (0,1,3):
    V=F(5,4)+F(1,1+s)
    floor=var_res(s)
    assert floor==1-1/V
    low=phase_int(s,2048)
    hi=phase_int(s,4096)
    assert abs(low-hi)<1e-11
    assert abs(phase_midpoint(s,4096)-hi)<1e-11
    early=1-(2/math.pi)/float(V)
    late=1-hi/float(V)
    assert abs(late-early)<1e-10 if not s else late>early
    rows.append(dict(s=s,oracle_floor=str(floor),
                     optimal_bits_at_3_5=round(math.log2(float(ratio(F(3,5),s)))/2,9),
                     optimal_bits_at_9_20=None if ratio(F(9,20),s) is None else
                       round(math.log2(float(ratio(F(9,20),s)))/2,9),
                     early_centered_sign_mse=round(early,9),late_raw_sign_mse=round(late,9)))
assert [x['oracle_floor'] for x in rows]==['5/9','3/7','1/3']
assert [ratio(F(3,5),s) for s in (0,1,3)]==[10,F(10,3),F(5,2)]
print(json.dumps({'scope':'signed Gaussian synthetic exact moments and numeric quadrature',
                  'rows':rows,'latched_3_floor':str(var_res(1)),
                  'latched_3_bits_at_3_5':rows[1]['optimal_bits_at_3_5']},indent=2))
