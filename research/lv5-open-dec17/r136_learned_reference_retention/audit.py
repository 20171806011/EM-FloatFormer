from fractions import Fraction as F
from math import comb,sqrt,pi,sin,exp,erfc
import json

def tails(n,threshold):
    # Exact integer arithmetic with common denominators for each binomial.
    upper=[comb(n,k) for k in range(n+1)]
    plus=[comb(n,k)*5**k*3**(n-k) for k in range(n+1)]
    return F(2*sum(upper[threshold:]),2**n),F(sum(plus[:threshold]),8**n)
def search(limit):
    for n in range(1,limit+1):
        for t in range(n//2+1,n+1):
            q,p=tails(n,t)
            if max(q,p)<=F(1,20): return n,t,q,p
    raise AssertionError('no legal cutoff')
first=search(256)
p512=tails(512,288)
assert max(p512)<=F(1,20)
assert F(1,2)*(F(5,8)+F(3,8))==F(1,2)
assert (2*F(5,8)-1)**2==F(1,16)
rho=sin(pi/8)
r=.5; k=2/pi; B=k*r*r; R=B/sqrt(1-rho**4)
L=B/(1-k*rho*rho)
safe=(L+R)/2
cdf=lambda t:erfc(-t/sqrt(2))/2
phi=lambda z:exp(-z*z/2)/sqrt(2*pi)
def integ(total,rule):
    h=16/total
    out=0.
    for i in range(total if rule=='mid' else total+1):
        z=-8+h*(i+.5 if rule=='mid' else i)
        v=rho*z/sqrt(1-rho*rho)
        w=h if rule=='mid' else h/3*(1 if i in (0,total) else (4 if i%2 else 2))
        out+=w*phi(z)*phi(v)**2/(cdf(v)*cdf(-v))
    return r*r/(1-rho*rho)*out
S=integ(4096,'simpson')
assert abs(S-integ(8192,'mid'))<1e-12
assert R<safe<L<=S<B/(1-rho*rho)
assert L-R>=B*(k-.25)*rho*rho
print(json.dumps({'paired_score_bias':'1/4','two_root_product_stable_reset':['1/16','0'],
                  'smallest_symmetric_score_threshold':['n','positive_count_cutoff',
                  'reset_false_install','stable_wrong_or_missed_install'],
                  'exact_threshold_values':[*first[:2],*[round(float(q),10) for q in first[2:]]],
                  'fixed_512_errors':[round(float(p),10) for p in p512],
                  'gains':{n:round(x,9) for n,x in dict(reset_routed=R,safe=safe,stable_linear=L,stable_Bayes=S).items()}},indent=2))
