"""Exact integer checks for BSC local threshold cases."""
from itertools import product
import json

CORNERS=((0,0),(0,1),(1,0),(1,1))
PARITY=tuple(a^b for a,b in CORNERS)
ALL=list(product((0,1),repeat=4))
AFF={tuple(int(a*x+b*y+c>0) for x,y in CORNERS)
     for a,b,c in product(range(-3,4),repeat=3)}
ONE={tuple((a,b)[k[i]] for k in CORNERS)
     for i,a,b in product((0,1),repeat=3)}
assert AFF==set(ALL)-{PARITY,tuple(1-b for b in PARITY)}
assert len(ONE)==6

def risk(rule,p,n):
    weights=((n-p)**2,p*(n-p),p*p)
    return [sum(weights[(x^a)+(y^b)] for (a,b),d in zip(CORNERS,rule) if d!=(x^y))
            for x,y in CORNERS]

def run():
    samples={}
    checked=0
    for k in range(101):
        n=200
        p=k
        A=(n-p)**2;B=p*(n-p);C=p*p
        tables={kind:[risk(f,p,n) for f in funcs]
            for kind,funcs in (("any",ALL),("affine",AFF),("one",ONE))}
        limits={kind:[min(sorted(z)[i] for z in tab) for i in range(4)] for kind,tab in tables.items()}
        assert limits["any"]==[0,0,2*B,2*B]
        assert limits["one"]==[0,0,A+B,A+B]
        assert limits["affine"]==[0,0,min(2*B+C,A+B),A+B]
        relaxed=list(tuple(v^(k==j) for k,v in enumerate(PARITY)) for j in range(4))
        assert all(f in AFF for f in relaxed)
        total=[sum(risk(f,p,n)[i] for f in relaxed) for i in range(4)]
        assert total==[A+C+6*B]*4
        assert min(sum(r) for r in tables["affine"])==A+C+6*B
        checked+=sum(len(t)*4 for t in tables.values())
        if k in (0,10,20,40,60,80,100):
            samples[str(k)]={"channel_denominator":n,"risk_denominator":n*n,"kth_corner_minima":limits,
                "randomized_affine_risk_numerator":total[0],"randomized_denominator":4*n*n}
    return dict(p_points=101,rule_corner_risks_checked=checked,samples=samples)

if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True,indent=2))
