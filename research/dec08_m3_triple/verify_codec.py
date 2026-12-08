"""Finite entry-point verification of the curved {0,sigma,1} direct encoder.

Python 3 standard library. Guard endpoints are exercised deterministically.
The finite test does not integrate a Gaussian tail or prove asymptotics.
"""
from bisect import bisect_left
from collections import Counter
from decimal import Decimal as R, ROUND_FLOOR, getcontext
from itertools import product
from fractions import Fraction
import json
getcontext().prec = 90
ZERO, ONE, TWO = R(0), R(1), R(2)


def floor(x):
    return int(x.to_integral_value(rounding=ROUND_FLOOR))


def mod(x, t):
    return x - t*floor(x/t)


def inverse_f(u):
    s = R("0.25")
    for _ in range(14):
        es = s.exp()
        s -= (s+es-u)/(1+es)
    return s


class Codec:
    """The word has only two anchor numbers, three quotients and three remainders."""
    def __init__(self, exponent):
        self.r = TWO**(-exponent)
        self.sigma = self.r.sqrt()
        self.B = self.sigma*(8*(-self.r.ln())).sqrt()
        self.K = floor((-self.B.ln()/3).exp()/2048)
        assert self.K >= 2
        self.d = ONE/(100*self.K)
        self.delta = 96*self.B/self.d
        self.H = 4*self.K*self.delta
        self.T = 16*self.H
        self.fine = self.r/64
        self.coarse = self.B/16
        self.g = self.delta*(1-self.sigma)
        self.b = self.delta*(self.d-self.sigma)
        assert self.d/2 <= self.d-self.sigma
        assert self.H**2 < self.delta/128
        self.anchors = {}
        self.tables = {}

    def anchor(self, i):
        if i not in self.anchors:
            u = ONE+i*self.H
            s = inverse_f(u)
            self.anchors[i] = (u,s,ONE+s.exp())
        return self.anchors[i]

    def encode(self, s, v, z):
        u = s+s.exp()
        i = floor((u-ONE)/self.H)
        j = floor(z/self.H)
        au,_,slope = self.anchor(i)
        uu,zz = u-au,z-j*self.H
        y = mod(slope*v,self.T) - zz
        x = uu-zz
        L,P = floor(x/self.g),floor(y/self.b)
        p = P % self.K
        W = floor(zz/self.delta-self.sigma*p)
        # Each remainder is nonnegative. Divmod semantics apply to negative quotients.
        rx = floor((x-L*self.g)/self.fine)
        ry = floor((y-P*self.b)/self.coarse)
        rz = floor((zz-(W+self.sigma*p)*self.delta)/self.fine)
        return i,j,L//self.K,P//self.K,W//self.K,rx,ry,rz

    def table(self, idx):
        if idx in self.tables:
            return self.tables[idx]
        D,d,h,K = self.delta,self.d,self.sigma,self.K
        if idx == 0:
            points = [(D*(w+d*p),D*(w+h*p)) for w,p in product(range(K),repeat=2)]
        elif idx == 1:
            points = [(D*((1-d)*w+d*(1-h)*m),D*(1-h)*(w+h*m))
                      for w,m in product(range(K),range(1-K,K))]
        else:
            points = [(-D*(1-h)*l,-D*(1-h)*l) for l in range(K)]
        pairs = sorted((mod(x,self.T),y) for x,y in points)
        pos,out = zip(*pairs)
        gaps = [v-u for u,v in zip(pos,pos[1:])] + [self.T+pos[0]-pos[-1]]
        assert min(gaps) > (self.delta/2 if idx==2 else 40*self.B)
        self.tables[idx] = pos,out
        return pos,out

    def decode(self, word, idx, observe):
        i,j,qx,qy,qz,rx,ry,rz = word
        au,as_,slope = self.anchor(i)
        tz = qz*self.K*self.delta + rz*self.fine
        tx = qx*self.K*self.g + rx*self.fine
        ty = qy*self.K*self.b + ry*self.coarse
        tu,tv = tx+tz,ty+tz
        a = (ZERO,self.d,ONE)[idx]
        q = (ZERO,self.sigma,ONE)[idx]
        observed = observe(a)
        y = mod(slope*(observed+a*as_) + a*tu - tv, self.T)
        pos,out = self.table(idx)
        k = bisect_left(pos,y)
        candidates = [(k-1)%len(pos), k%len(pos)]
        def dist(t):
            e = abs(y-pos[t])
            return min(e,self.T-e)
        projected = out[min(candidates,key=dist)]
        return max(R(-3),min(ONE, j*self.H+tz-q*(au+tu)+projected))


def run(exponent):
    c = Codec(exponent)
    counts = Counter()
    max_err = ZERO
    cases = 0
    signs = [set(),set(),set()]
    def check(state):
        nonlocal max_err,cases
        s,v,z = state
        assert 0 <= s <= TWO.ln() and 0 <= v <= TWO.ln() and 0 <= z <= ONE
        u = s+s.exp()
        word = c.encode(s,v,z)
        counts[word] += 1
        for bits,quot in zip(signs,word[2:5]):
            bits.add((quot>0)-(quot<0))
        for idx,t in enumerate((ZERO,c.sigma,ONE)):
            for g in (-c.B,ZERO,c.B):
                actions = []
                def observe(a):
                    actions.append(a)
                    return v-a*s+g
                out = c.decode(word,idx,observe)
                assert actions == [(ZERO,c.d,ONE)[idx]]
                error = abs(out-(z-t*u))/c.r
                assert error <= ONE/64, (word,idx,error)
                max_err = max(error,max_err)
                cases += 1
        return word

    # Deterministic physical source mesh, chosen independently of the code's centers.
    for n,m,k in product(range(7),range(6),range(5)):
        check((min(TWO.ln(), TWO.ln()*n/6),min(TWO.ln(),TWO.ln()*m/5),R(k)/4))

    # Distinct actual source states whose integer quotient and quantized residual
    # fields all agree. Interior offsets avoid Decimal tie effects. Includes
    # many positive repeats in the physical v-coordinate.
    i = floor(R("0.4")/c.H)
    j = floor(R("0.3")/c.H)
    au,_,slope = c.anchor(i)
    base_z = c.delta/4+c.fine/R(3)
    base_x = c.g/4+c.fine/R(3)
    base_y = c.b/4+c.coarse/R(3)
    words = set()
    for l,p,w in product(range(c.K),repeat=3):
        zz = base_z+c.delta*(w+c.sigma*p)
        uu = base_x+c.g*l+zz
        vv = base_y+c.b*p+zz
        for wrap in (0,3):
            words.add(check((inverse_f(au+uu),(vv+wrap*c.T)/slope,j*c.H+zz)))
    assert len(words)==1
    return {"r":f"2^-{exponent}","K":c.K,"arbitrary_box_mesh_states":210,
            "states_encoded_to_one_word_in_structured_family":2*c.K**3,
            "observed_query_cases":cases,"max_abs_error_over_r":format(max_err,".12f"),
            "quotient_signs":[sorted(s) for s in signs],
            "observed_word_count":len(counts)}


if __name__ == "__main__":
    assert 1-Fraction(1,3)/4 == Fraction(11,12)
    print(json.dumps({"tests":[run(i) for i in (88,96)],"formal_power":"11/12"},
                     indent=2,sort_keys=True))
