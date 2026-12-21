"""Integer checker for the control-cycle obstruction, from the research directory.
The witness files contain nonnegative multipliers, not numerical local laws.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
import os

if not __debug__:
    raise RuntimeError("assertions required")
ROOT = os.path.dirname(os.path.abspath(__file__))
ql, qh = map(Q, (".452635694306432", ".452635694308432"))
rl, rh = map(Q, (".283617917258245", ".283617917258445"))
cl, ch = map(Q, ("1.1303531785", "1.1303531790"))
assert cl**2 < 1 + ql**2 + 2*ql*rl**2 < 1 + qh**2 + 2*qh*rh**2 < ch**2
S = 10**13
D = 10**16
BD = {
    "P": (188,203,133,190,56,113,476),
    "B": (126,201,23,169,0,113,469),
    "T": (128,236,26,227,0,113,566),
    "U": (184,280,115,310,0,113,690),
    "Z": (126,280,23,310,0,113,690),
    "*": (126,280,23,310,0,113,690),
}
FEATURES = {"P": (0,), "B": (0,1), "Z": (0,1,2), "*": (0,1,2), "T": (0,1,2), "U": (0,1,2)}

@lru_cache(None)
def weight(i, j, k=0, upper=False):
    # multiply q^i r^j c^k by D and round down or up
    w = Q(D)
    for n, a, b in ((i,ql,qh), (j,rl,rh), (k,cl,ch)):
        w *= (b if (n >= 0) == upper else a)**n
    return -(-w//1) if upper else w//1

def shapes(code):
    return product((0,1), (0,1), FEATURES[code[0]], FEATURES[code[1]],
                   range(1 if code[2]=="B" else 2), range(1 if code[3]=="B" else 2))

def rewrite(code, z, f, p, guard, branch, op, alias):
    # z=(x,u,y,v). p contains the raw external controls and the two signed data.
    assert len(op)>=4
    dead = {i for i in range(4) if op[i][0] in ("d","J")}
    dq = dr = dc = 0
    ok = True
    for j in range(4):
        tag, *a = op[j]
        same = p[2:] if j<2 else p[:2]
        ports = z[2:]+p[:2] if j<2 else z[:2]+p[2:]
        dr -= z[j] ^ f[j]
        if j in dead:
            if tag=="d":
                h, = a
                assert h in range(4)
                if h >= 2:
                    assert j^1 not in dead
                t = h if h < 2 else z[j^1] ^ (h-2)
            else:
                s, b = a
                assert s in (0,1) and b in (0,1)
                t = same[s] ^ b
            ok &= z[j] == t
            dq -= z[j]
            dc += 1
            continue
        assert all(t in range(4) for t in a)
        if tag=="f":
            assert not a
            t = f[j]
        elif tag=="z":
            assert not a
            t = 0
        elif tag=="r":
            i, = a
            t = ports[i]
        elif tag=="k":
            i, = a
            assert j<2 and i<2
            t = branch[j] if guard[j] else ports[i]
        else:
            i, h = a
            t = {"a": ports[i] & ports[h], "b": ports[i]*(1-ports[h]),
                 "x": ports[i] ^ ports[h]}[tag]
        dr += z[j] ^ t
    for side in (0,2):
        actions = []
        for row in op[4:]:
            assert row[1] in (0,2)
            if row[1] == side:
                actions.append(row)
        if not actions:
            continue
        assert len(actions) <= 2
        if len(actions) == 2:
            assert alias and not alias[side//2]
            assert all(m[0] == "out" for m in actions)
            assert {m[2] for m in actions} == {0,1}
        for row in actions:
            tag, _, h, *rest = row
            if tag == "ex":
                assert alias==(0,0) and code=="BBTT"
                plan = (h,*rest)
                assert len(plan)==2
                for k,t in enumerate(plan):
                    assert t in range(-2,8)
                    p0 = 2-side+k
                    if t<0:
                        if t==-2:
                            dq+=1-2*p[p0]
                        continue
                    if t<2:
                        dest = t
                    elif t<4:
                        assert plan[1-k]<0
                        dest = p[p0^1] ^ (t&1)
                    else:
                        j = side+(t-4)//2
                        assert j not in dead
                        dest = z[j] ^ (t&1)
                    ok &= p[p0]==dest
                    dq -= p[p0]
                    dc += 1
                continue
            if tag == "flip":
                assert alias and code == "BBTT" and not rest and h in (1,2,3)
                assert h!=3 or not alias[side//2]
                for k in (0,1):
                    if not (h>>k)&1:
                        continue
                    dq += 1-2*p[2-side+k]
                continue
            val, = rest
            assert h in (0,1)
            i = 2-side+h
            assert code[i] in ("T","U") if side==0 else code[i] in ("B","T","U","Z")
            bit = p[i] ^ int(i>=2 and code[i]=="U")
            if tag == "out":
                assert val in (0,1)
                target = val
            elif tag == "alias":
                assert val in (0,1) and alias and not alias[side//2]
                target = p[i^1] ^ val
            else:
                assert tag == "peer" and code == "BBTT" and val in range(4) and alias
                assert side+val//2 not in dead
                target = z[side+val//2] ^ (val&1)
            ok &= bit == target
            dq -= bit
            dc += 1
    return weight(dq, dr, dc) - D if ok else -D

def score(code, rows, x, u, fixed, alias):
    y, v, j, k, a, b = fixed
    z = (x,u,y,v)
    guard = (int(j>0),int(k>0))
    branch = (int(j==2),int(k==2))
    f = (y if not j else branch[0], v if not k else branch[1],
         a if u else x, b if x else u)
    p = guard+(a,b)
    error = tuple(s^t for s,t in zip(z,f))
    val = 0
    for coeff, recipe in rows:
        assert type(coeff) is int and coeff>0
        typ, *args = recipe
        if typ=="op":
            r = rewrite(code,z,f,p,guard,branch,args,alias)
        elif typ=="m":
            i,h = args
            assert i in range(4) and h in range(7)
            bnd = BD[code[i]][h]
            w = (z[i],f[i],error[i])
            delta = sum(w)*1000-bnd if h==6 else (w[h//2]*1000-bnd)*(1 if h%2 else -1)
            r = delta*(D//1000)
        else:
            assert typ=="p"
            i,h = args
            assert i in range(4) and h in (0,1)
            assert code[i] not in ("P","*") and (i<2 or code[i]!="B")
            t = p[i]^int(i>=2 and code[i]=="U")
            r = (115-1000*t if not h else 1000*t-280)*(D//1000)
        val += coeff*r
    return val, sum(error)

def rays(h,k):
    out = []
    for u,v in product(range(2 if h else 1),range(2 if k else 1)):
        out.append(tuple(0 if (not h or u==i) and (not k or v==j) else None
                         for i,j in product((0,1),repeat=2)))
    return out

def check_one(code,deg,rows,alias=None):
    assert len(code)==4 and set(code[:2])<=set("PBTUZ*") and set(code[2:])<=set("BTU")
    h,k = deg
    assert h in (0,-1) and k in (0,-1)
    if alias is not None:
        assert code in ("ZBTT","BBTT") and len(alias)==2 and set(alias)<={0,1}
    directions = rays(h,k)
    assert directions and rows and D%1000==0
    worst = None
    n = 0
    for fixed in shapes(code):
        if alias:
            _,_,j,k0,a,b = fixed
            if alias[0] and a!=b or alias[1] and (j>0)!=(k0>0):
                continue
        table = [score(code,rows,x,u,fixed,alias) for x,u in product((0,1),repeat=2)]
        for ray in directions:
            cost = 0
            for i,j in enumerate(ray):
                if j is None:
                    continue
                v,err = table[i]
                cost += v * weight(i.bit_count(),err+j,0,v<0)
            assert cost>0,(code,deg,fixed,ray,cost)
            if worst is None or cost<worst:
                worst = cost
            n += 1
    return n, worst

def fits(code,pt):
    for x,w in zip(pt[:2],code[:2]):
        if w!="*" and not (w=="Z" and x!="P") and x!=w:
            return False
    if pt[2:]!=code[2:]:
        return False
    return True

def covered(cases,pt,deg):
    for u in range(2):
        z = pt if not u else pt[1]+pt[0]+pt[3]+pt[2]
        h,k = deg if not u else deg[::-1]
        for code,b,_ in cases:
            if all(v==-1 or 0<=a<=v for a,v in zip((h,k),b)) and fits(code,z):
                return True
    return False

def verify(cases):
    nn = nr = np = 0
    low = None
    for code, deg, batch in cases:
        if len(batch) == 1:
            assert batch[0][0] is None
        else:
            assert sorted(tuple(a) for a,_ in batch)==list(product((0,1),repeat=2))
        for al,rows in batch:
            n,t = check_one(code,deg,rows,None if al is None else tuple(al))
            np += 1
            nn += n
            nr += len(rows)
            low = min(low,t) if low is not None else t
    n = 0
    for p in map("".join,product("PBTU","PBTU","BTU","BTU")):
        for d in product(*[(0,-1) if p[i] in "PB" or p[i+2]=="U" else (0,) for i in (0,1)]):
            assert covered(cases,p,d), (p,d)
            n += 1
    assert n==400
    print("type/degree combinations", n)
    print("families, proofs, multipliers, checks", len(cases),np,nr,nn)
    print("minimum weighted sum",low,"/",D**2*S)
    assert low>0
    print("PASS")

if __name__ == "__main__":
    import sys
    with open(sys.argv[1] if len(sys.argv)>1 else os.path.join(ROOT,"cycles.json"),"rb") as f:
        verify(json.load(f))
