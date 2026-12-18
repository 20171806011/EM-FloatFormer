from fractions import Fraction as F
from itertools import product
import json
def step(x,a,b):return a+(1-a-b)*x
def spectral(x,a,b,n):
    if n%2:x=step(x,a,b)
    r=1-a-b
    if not a+b:return x
    w=1-r**(n-n%2)
    return (1-w)*x+w*a/(a+b)
def main():
    grid=[F(0),F(1,100),F(1,2),F(99,100),F(1)]
    checks=0; lo=F(1)
    for p0,p1,q0,q1 in product(grid,repeat=4):
        for s in (F(1,16),F(1,100)):
            params=[(p0*(1-u)+p1*u,q0*(1-u)+q1*u) for u in (s,3*s)]
            for x in (F(0),F(1,3),F(1)):
                states=[x,x]
                for n in range(13):
                    assert states==[spectral(x,a,b,n) for a,b in params]
                    risk=(1-abs(states[0]-states[1]))/2
                    assert risk>=F(1,4*3**6)
                    lo=min(lo,risk);checks+=1
                    states=[step(y,a,b) for y,(a,b) in zip(states,params)]
    assert spectral(0,F(1),F(1),101)==1
    return dict(checks=checks, min_grid_risk=str(lo), universal_example_bound=str(F(1,2916)))
if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
