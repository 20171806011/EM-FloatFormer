"""Independent integer checks; standard Python only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from json import dumps


def trace(T, p, seed, fresh, word):
    # Public rows on 7 labels.  A seed lookup uses the recovered full date.
    # No simulated row has access to 't' to perform that lookup.
    m, L = min(T, p), (T+p-1)//p
    def key(day):
        return 0 if seed is None else (day*day+day*seed+3*seed) % 13
    def public(day, z, x, r):
        return (3*z+key(day)+r*x+day*x+1) % 7
    def constrained(tag, pair, x, r):
        b,z = pair
        day = p*b+((tag-1)%p)+1
        return ((b+(tag==0))%L,public(day,z,x,r))
    def no_label(pair, x, r):
        c, payload = pair
        return ((c+1)%m,constrained((c+1)%p,payload,x,r))
    z = ((seed or 0)+fresh[0]) % 7
    e = (0,z)
    u = (0,e)
    for t,(x,r) in enumerate(zip(word,fresh[1:]),1):
        z = public(t,z,x,r)
        e = constrained(t%p,e,x,r)
        u = no_label(u,x,r)
        assert e == ((t//p)%L,z) and u == (t%m,e)
    assert m*L <= 2*T and L == 1+(T-1)//p and t == T


def paths():
    calls = writes = 0
    for T in range(1,38):
        for p in range(1,2*T+3):
            for s,r in [(3,0),(None,11),(7,19)]:
                for z in range(5):
                    trace(T,p,s,[(r*(i*i+z*i+5))%23 for i in range(T+1)],
                          [(z+i+i*i)%5 for i in range(T)])
                    calls += 1
                    writes += T
    return dict(paths=calls,writes=writes,models=['seed','fresh','combined'])


def pulse(T,j):
    a = b = 0
    den = 1
    for i in range(T):
        den *= 5
        a,b = 3*a-4*b + den*(i==j), 4*a+3*b
    return a,b,T*den


def echo(e):
    T = len(e)
    return next(d for d in range(1,T+1) if any(e[d:]==e[i:i+T-d] for i in range(d)))


def test_clock(T):
    x,y = pulse(T,0), pulse(T,2)
    D = x[2]
    assert D == y[2]
    dx,dy = x[0]-y[0], x[1]-y[1]
    assert (dx*dx+dy*dy)*25*T*T == 64*D*D
    assert T**3 * max(dx*dx,dy*dy) > 4*D*D
    assert all(T*a*a <= D*D for a in x[:2]+y[:2])
    e,f = (tuple(int(i%6==c) for i in range(T)) for c in [3,2])
    assert Counter(e)==Counter(f)
    de,df = echo(e),echo(f)
    if T == 6:
        assert (de,df)==(4,4)
    elif T >= 12:
        assert (de,df)==(6,6)
    for j in [0,2]:
        for tag in [e,f]:
            z = None
            for i in range(T):
                if z is None:
                    z = (i != j)
            assert z == (j==2)
        z = False
        for i,a in enumerate(f):
            z = z or (a == 1 and i == j)
        assert z == (j==2)
    return dict(T=T,ones=sum(e),F=T-sum(e),D=[de,df],larger_axis='x' if abs(dx)>abs(dy) else 'y')


def records():
    # sin(pi*distance-to-integer) is strictly increasing on [0,1/2].
    re,im,scale = 1,0,1
    best = 2
    data = []
    for q in range(1,394):
        re,im,scale = 3*re-4*im,4*re+3*im,5*scale
        now = Q(abs(im),scale)
        if now < best:
            best = now
            if q != 1:
                data.append(test_clock(2*q))
    assert [d['T'] for d in data] == [6,14,20,34,88,122,332,786]
    return data


def det():
    result = {}
    for e in ['000100','001000']:
        def out(table, w):
            z = 0
            for a,x in zip(e,w):
                z = table[4*int(a)+2*int(x)+z]
            return z
        result[e] = sum(out(table,'100000') != out(table,'001000')
                        for table in product(range(2), repeat=8))
    assert result['000100'] == 0 < result['001000']
    return result


def grid(Q0=4):
    # Rational Markov paths from a 1/Q0 grid. Independent of polynomial proof.
    rows = list(product(range(Q0+1),repeat=2))
    cnt = best = 0
    for f,g,h in product(rows,repeat=3):
        for x in range(Q0+1):
            def feed(r):
                den,z = Q0,x
                for a,b in r:
                    den,z = den*Q0,a*(den-z)+b*z
                return z
            a = feed([g,f,f,h,f,f])
            b = feed([f,f,g,h,f,f])
            den = Q0**7
            assert 4*abs(a-b) <= den
            best = max(best,abs(a-b))
            cnt += 1
    return dict(grid=Q0,paths=cnt,max_TV=str(Q(best,Q0**7)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(dumps(dict(compilers=paths(),clocks=records(),separating_tables_out_of_256=det(),
                     stochastic=grid(),six_scaled_targets=[pulse(6,j) for j in [0,2]]),
                indent=2,sort_keys=True))
