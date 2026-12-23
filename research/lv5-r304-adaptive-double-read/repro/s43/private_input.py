"""R304 private negative input. Exact rational verification, Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
if not __debug__: raise RuntimeError("assertions required")
ql,qh=map(Q,(".452635694306432",".452635694308432"))
rl,rh=map(Q,(".283617917258245",".283617917258445"))
cl,ch=map(Q,("1.1303531785","1.1303531790"))
assert cl**2<1+ql**2+2*ql*rl**2<1+qh**2+2*qh*rh**2<ch**2
def w(x,b,h,g,q,r,c,inhibit):
    # x, b truth. h prediction for t, g prediction for b.
    return sum(q**t*r**((x^(b&(t^inhibit)))+(b^g)+(t^h)) for t in (0,1))/c
def row(x,b,h,g,k,coeffs):
    old=w(x,b,h,g,qh,rh,cl,1)
    v=[rl**(x+b),rl**(x+(b^k)),rl**(2*(1-(x^b))),
       rl**((x^b)+(b^g)),w(x,b,g,g,ql,rl,ch,0)]
    assert sum(coeffs)==10**6 and min(coeffs)>=0
    return sum(a*t for a,t in zip(coeffs,v))/(10**6*old)
base=[0,42480,0,876950,80570]
second=[6197,42451,690,880963,69699]
good=[];bad=[]
for x,b,h,g in product((0,1),repeat=4):
    r=row(x,b,h,g,h,base)
    clash=(x,b,g)==(0,1,1)
    A=(not b and h)
    B=(x and b and h)
    J=(not b and g and not h)
    a=Q("1.0016")+Q(".486")*A+Q("1.54")*B+Q(".079")*J-Q(".322")*clash
    assert r>a,(x,b,h,g,float(r),float(a))
    (bad if clash else good).append(r)
small=[row(x,b,h,x,k,second) for x,b,h in product((0,1),repeat=3)
       for k in ((0,1) if x else (h,))]
assert min(small)>Q("1.00099")
def lower(t):return int(t*10**10)
print("without clash",len(good),lower(min(good)))
print("clash",len(bad),lower(min(bad)))
print("one read at x=0",len(small),lower(min(small)))
# Extra charges for a limited number of new exceptional groups.
T=Q("1.0075")
cost_a=(1+Q("0.04248")*(T**2-1))/Q("1.0016")
cost_b=(1+Q("0.042451")*(T-1))/Q("1.00099")
assert cost_a<Q(".99905") and cost_b<Q(".99933")
assert T*Q(".99905")**8<1 and T*Q(".99933")**12<1
assert T**3*Q(".973")<1 and T**7*Q(".947")<1 and T*Q(".9988")**7<1
print("charges rounded up e10", -((-cost_a*10**10)//1),
      -((-cost_b*10**10)//1))
