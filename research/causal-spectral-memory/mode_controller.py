"""Integer-state transducers for the three observation timings in GEOMETRY.md.

Task-policy interface
    n            number of stored base-four digits per free scalar
    profile      'hidden', 'late' or 'early'
    m            the sole persistent pre-measurement nonnegative integer
    i            (xbit, ychoice, wbit, pairchoice, zbit)
                 ychoice is a tuple of two bits or None (shift).
                 pairchoice is ('U' or 'V', bit).
    z            noisy final measurement in {-1,+1}
    mode         (j,s) with j=1 or 2 and s=-1 or +1
    ell          the sole persistent post-measurement integer
    query        coordinate in range(5)

The mode argument is rejected whenever it should be hidden. The program,
input, arithmetic workspace and constants are separate from persistent names.
"""
from fractions import Fraction as F
from itertools import product
import json


def size(n):
    return (n+2)*(1<<n)//2


def rank_pair(n,u,v):
    assert 0<=u<1<<n and 0<=v<1<<n
    assert not v or u < (v & -v)
    code = 0
    while n:
        m = size(n-1)
        if v&1:
            return code + 2*m + (v>>1)
        code += (u&1)*m
        n,u,v = n-1,u>>1,v>>1
    return code


def pair(n,code):
    assert 0<=code<size(n)
    u = 0
    for i in range(n):
        m = size(n-i-1)
        if code>=2*m:
            return u, (1+2*(code-2*m))<<i
        bit,code = divmod(code,m)
        u |= bit<<i
    return u,0


def names(n,profile):
    assert n>=0 and profile in ("hidden","late","early")
    k = 1<<n
    return {"hidden":(k,2), "late":(k**3,2*k),
            "early":(k**3*size(n),2*k+2)}[profile]


def unpack(n,profile,m):
    assert 0<=m<names(n,profile)[0]
    if profile=="hidden":
        return m,0,0,0,0,0
    k = 1<<n
    h,w = divmod(m,k)
    h,b = divmod(h,k)
    r,a = divmod(h,k)
    u,v = pair(n,r)
    return 0,a,b,w,u,v


def step(n,profile,m,i):
    x,a,b,w,u,v = unpack(n,profile,m)
    ix,y,iw,(kind,digit),_ = i
    k = 1<<n
    shift = lambda h,bit:(2*h+bit)%k
    if profile=="hidden":
        return shift(x,ix)
    if y is None:
        a,b = shift(b,0),0
    else:
        a,b = shift(a,y[0]),shift(b,y[1])
    w = shift(w,iw)
    r = 0
    if profile=="early":
        if kind=="U":
            u,v = shift(u,digit),shift(v,0)
        else:
            assert kind=="V"
            u,v = 0,shift(v,digit)
        r = rank_pair(n,u,v)
    return ((r*k+a)*k+b)*k+w


def coord(n,j):
    return sum((F(3,4**(i+1)) for i in range(n) if j>>i&1),F())


def sphere(*t):
    t = [F(x)/4 for x in t]
    d = sum(x*x for x in t)
    return [(1-d)/(1+d)]+[2*x/(1+d) for x in t]


def block(j,vec):
    return [F()]*j + vec + [F()]*(9-j-len(vec))


def check_mode(profile,when,mode):
    if profile==when:
        if mode not in ((1,1),(1,-1),(2,1),(2,-1)):
            raise ValueError("Execution mode required")
    elif mode is not None:
        raise ValueError("Execution mode unavailable")


def command(n,profile,m,mode=None):
    check_mode(profile,"early",mode)
    x,y,_,_,u,v = unpack(n,profile,m)
    if profile=="hidden":
        return block(0,sphere(coord(n,x)))
    if profile=="late" or mode[0]==1:
        return block(2,sphere(coord(n,y)))
    return block(4,sphere(coord(n,u),coord(n,v)))


def rewrite(n,profile,m,z,mode=None):
    check_mode(profile,"early",mode)
    assert z in (-1,1)
    w = unpack(n,profile,m)[3]
    if profile=="early":
        j,s = mode
        z *= s
        if j==2:
            w = 1<<n
    return 2*w+int(z==1)


def answer(n,profile,ell,query,mode=None):
    check_mode(profile,"late",mode)
    assert 0<=ell<names(n,profile)[1] and 0<=query<5
    w,bit = divmod(ell,2)
    z = 2*bit-1
    if profile=="hidden":
        return F(z*(query==0),8)
    if profile=="late":
        j,s = mode
        if j==2:
            return F()
        z *= s
    if w==1<<n:
        return F(3*z*(query==3),16)
    if query in (1,2):
        return z*sphere(coord(n,w))[query-1]/4
    return F()


def all_inputs():
    return product(range(2),[None,*product(range(2),repeat=2)],range(2),
                   product(("U","V"),range(2)),range(2))


def example():
    n=3
    history=[(1,(1,0),0,("V",1),1),(0,(0,1),1,("U",1),0),
             (0,None,1,("U",0),1),(1,(1,1),0,("U",1),0)]
    mode = (1,-1)
    data = {}
    for profile in ("hidden","late","early"):
        m = 0
        for i in history:
            m = step(n,profile,m,i)
        early = mode if profile=="early" else None
        late = mode if profile=="late" else None
        a = command(n,profile,m,early)
        ell = rewrite(n,profile,m,1,early)
        replies = [answer(n,profile,ell,q,late) for q in range(5)]
        data[profile] = {"capacity":list(names(n,profile)),"pre":m,"post":ell,
                         "command":list(map(str,a)),"answers":list(map(str,replies))}
    return {"n":n,"word":history,"mode":mode,"receipt":1,"results":data}


if __name__=="__main__":
    print(json.dumps(example(),indent=2,sort_keys=True))
