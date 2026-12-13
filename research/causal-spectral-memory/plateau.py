"""Exact plateau at theta=1/4, including the one-bit constraint.
The field element a+b*sqrt(37) has a decidable sign by rational operations.
The second square root is positive and eliminated only after checking signs.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import json


@dataclass(frozen=True)
class Field:
    u: F=F()
    v: F=F()

    def __add__(self,x):
        if not isinstance(x,Field):
            x=Field(x)
        return Field(self.u+x.u,self.v+x.v)
    __radd__=__add__

    def __neg__(self):
        return Field(-self.u,-self.v)

    def __sub__(self,x):
        return self+(-x)

    def __rsub__(self,x):
        return -self+x

    def __mul__(self,x):
        if not isinstance(x,Field):
            x=Field(x)
        return Field(self.u*x.u+37*self.v*x.v,self.u*x.v+self.v*x.u)
    __rmul__=__mul__

    def sign(self):
        if self.v==0:
            return (self.u>0)-(self.u<0)
        if self.v<0:
            return -(-self).sign()
        return 1 if self.u>=0 or 37*self.v*self.v>self.u*self.u else -1


A = Field(v=F(1,6))
ALPHA = (1+A)*F(1,2)
RHO = (A-1)*F(1,2)
H = F(1,6)
LAM = F(1,32)
Q = F(3,5),F(4,5)


def build(m):
    assert m in (11,13)
    # coordinate X=128c; rational center is in the normalized c units.
    half = [(64,72,F(17,32)),(76,80,F(39,64)),(96,96,F(3,4)),
            (112,120,F(71,78))]
    half += [(124,126,F(63,64)),(127,128,F(1))] if m==13 else [(124,128,F(63,64))]
    cells = [(0,0,F())]+half+[(-hi,-lo,-u) for lo,hi,u in half]
    pre = []
    for lo,hi,u in cells:
        edges = []
        for shift in (-384,384):
            matches = [i for i,(l,r,_) in enumerate(cells) if 4*l<=lo+shift<=hi+shift<=4*r]
            assert len(matches)==1
            edges.append(matches[0])
        plus = 2 if m==11 and (lo==124 or hi==-124) else 1
        pre.append({"range128":[lo,hi],"slope":str(H*u),"step":edges,
                    "on_receipt":[0,plus]})
    return {"initial":0,"pre":pre, "post":["-alpha","alpha"]+(["A"] if m==11 else []),
            "A":"sqrt(37)/6", "alpha":"(1+A)/2",
            "probe":"(1,slope)/sqrt(1+slope^2)",
            "estimate":"post*(3/5,4/5)[query]/4"}


def raw(y,r,minus,plus):
    # Split into u+v/sqrt(1+r^2), sum all physical outcomes independently.
    u=v=Field()
    p=(1+y)/2
    for hidden,t1,t2,z,j in product((0,1),(-1,1),(-1,1),(-1,1),(0,1)):
        state=p if hidden else 1-p
        t=(t1,t2)
        bias=z*(1+r*(2*hidden-1))*(Q[0]*t1+Q[1]*t2)/4
        assert abs(bias)<1
        quote=minus if z<0 else plus
        err=quote*(Q[j]/4)-t[j]
        base=state*(err*err)*F(1,16)
        u+=base
        v+=base*bias
    return u,v


def verify(table):
    rows=table["pre"]
    labels={"-alpha":-ALPHA,"alpha":ALPHA,"A":A}
    post=[labels[t] for t in table["post"]]
    assert table["initial"]==0 and rows[0]["range128"]==[0,0]
    hit={0}
    for _ in rows:
        hit |= {n for i in hit for n in rows[i]["step"]}
    assert len(hit)==len(rows)
    tight=[]
    for i,row in enumerate(rows):
        lo,hi=row["range128"]
        for shift,j in zip((-384,384),row["step"]):
            l,u=rows[j]["range128"]
            assert 4*l<=lo+shift<=hi+shift<=4*u
        r=F(row["slope"])
        minus,plus=[post[j] for j in row["on_receipt"]]
        for endpoint in set([lo,hi]):
            y=H*F(endpoint,128)
            u,v=raw(y,r,minus,plus)
            assert u==1+LAM*F(1,2)*(minus*minus+plus*plus)
            assert -v==LAM*(plus-minus)*(1+y*r)
            left=u-(1-LAM*(1+y*y))-LAM*RHO*RHO
            right=-v
            assert left.sign()>0 and right.sign()>0
            slack=right*right-left*left*(1+r*r)
            assert slack.sign()>=0
            if slack.sign()==0:
                tight.append([i,endpoint])
    assert {z for i,z in tight}==({0} if len(rows)==11 else {-128,0,128})
    return sorted(tight)


def packing():
    # Every pair except the two edges {+/-124,+/-128} is separated by
    # the ordinary radius. Endpoints are taken in the reachable closure.
    reps=[0,64,76,96,112,124,128,-64,-76,-96,-112,-124,-128]
    compatible = []
    for i,a in enumerate(reps):
        for b in reps[i+1:]:
            if (4*RHO*RHO-H*H*F(a-b,128)**2).sign()>=0:
                compatible.append(sorted((a,b)))
    assert compatible==[[124,128],[-128,-124]]
    assert (A*F(1,32)-2*RHO).sign()>0
    return compatible


def check():
    out={"budget":"(sqrt(37)/6-1)^2/128","unresolved_pairs_by_radius_alone":packing()}
    for m in (11,13):
        t=build(m)
        out[str(m)]={"controller":t,"tight_endpoints":verify(t)}
    return out


if __name__=="__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
