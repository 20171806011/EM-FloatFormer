import random,math,json
from fractions import Fraction as F
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def main():
    w=[F(1,20),F(3,100)]
    ss=dot(w,w)
    u=[(1-ss)/(1+ss)]+[2*x/(1+ss) for x in w]
    assert dot(u,u)==1 and sum(x*x for x in u[1:])<F(1,16)
    assert [x*x for x in u]==[x*x for x in [u[0],-u[1],u[2]]]
    v=lambda j,sg:1+(u[0]+sg*u[j])**2/2
    assert all(v(j,1)-v(j,-1)==2*u[0]*u[j] for j in (1,2))
    rng=random.Random(221);N=32768
    estimates=[]
    for j in (1,2):
        m=[sum(rng.gauss(0,math.sqrt(v(j,sg)))**2 for _ in range(N))/N for sg in (1,-1)]
        estimates.append((m[0]-m[1])/2)
    a=sum(x*x for x in estimates)
    c2=(1+math.sqrt(1-4*a))/2
    fit=[math.sqrt(c2)]+[x/math.sqrt(c2) for x in estimates]
    e=math.sqrt(sum((x-float(y))**2 for x,y in zip(fit,u)))
    assert e<.04
    return dict(norm_exact=str(dot(u,u)), exact_signed_cross=[str(v(j,1)-v(j,-1)) for j in (1,2)],
                fit=fit, error=e, paid_scalar_roots=4*N)
if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
