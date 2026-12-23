"""Secondary arithmetic replay of R304 Supplement 79.

Shares the serialized case/operation names and the discrete gate catalogue
with verify.py. Independently builds the loss layers, round weights,
linear-operation values, reciprocal charges, posterior and tail bounds.
Uses Python 3.10+ standard library. Run with assertions enabled.
"""
import json
import sys
from decimal import Decimal, localcontext
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product, combinations
from math import comb, factorial
from pathlib import Path
import verify as base

if not __debug__:
    raise RuntimeError("enable assertions")

# Independent scales for rank weights, logarithms, and averaged costs.
S = 10**11
R = factorial(20)
D = 10**17
N = 2 * R * S * 10**6
H = N * D
F = H // S
W = 10**18
Q0, Q1 = Fr('.452635694306432'), Fr('.452635694308432')
R0, R1 = Fr('.283617917258245'), Fr('.283617917258445')
C0 = Fr('1.1303531785')
CLOCK = (100, 35, 8, 0)
ROLES = 'PBRAXTUMNDI'
GATES = {(1,2):'P',(2,2):'BR',(2,6):'XX',(2,8):'AA',
         (3,228):'TMD',(3,78):'UNI'}


def bit(n,j):
    return (n >> j) & 1


def bvec(d,n):
    return tuple(bit(n,j) for j in range(d))


def number(y):
    return sum(i<<j for j,i in enumerate(y))


def ceil(x):
    return -((-x)//1)


def div(a,b):
    assert a % b == 0
    return a//b


def tag(m,j,y):
    return bit(y,j)+2*bit(m,y&~(1<<j))+4*bit(m,y|1<<j)


def kind(w):
    if w in 'TU':
        return 1
    return 2 if w in 'PBXMN' else 0


def hint(w,l,r):
    if w in 'TU':
        return l
    if w in 'PBXMN':
        return int(l >= r)
    return l^r


def quick(w,l,r):
    return l if w in 'TU' else (1+2*l)*(l^r)


def rate_den(k):
    return div(R,k+1)


def rate_half(k):
    return div(R,(k+1)*2**(k+1))


@lru_cache(None)
def interval(n,k):
    all_mass = div(R,(n+1)*comb(n,k))
    half = sum((-1)**j*comb(n-k,j)*rate_half(k+j) for j in range(n-k+1))
    assert 0 <= half <= all_mass
    return all_mass,half


@lru_cache(None)
def joint(n,b):
    t = min(Fr((2+i+j)*R,(1+i)*(1+j)*(2*n+2+b-i-j))
            for i,j in product(range(n+1),repeat=2))
    assert t.denominator == 1
    return int(t)


# Reduce to a dyadic point rounded to nearest. Decimal.ln is correctly
# rounded. At precision 48 the error after scaling by D is below one.
GRID = 65536


@lru_cache(None)
def grid(j):
    assert GRID <= j <= 2*GRID
    with localcontext() as ctx:
        ctx.prec = 48
        return int((Decimal(j)/Decimal(GRID)).ln()*D)


L2 = grid(2*GRID)


def upper(a,b):
    assert a>0 and b>0
    if a >= b:
        k = (a//b).bit_length()-1
        b <<= k
    else:
        k = -((b-1)//a).bit_length()
        a <<= -k
    t = a*GRID
    j = (2*t+b)//(2*b)
    u = j*b
    # ln(x) <= ln(j/GRID) + (x*GRID-j)/j.
    return k*L2+2*abs(k)+grid(j)+2-(D*(u-t)//u)


def log_ratio(fr):
    return upper(fr.numerator,fr.denominator)


def odds(i):
    return min(Q0*R0**i,Q0*R1**i),max(Q1*R0**i,Q1*R1**i)


def decode(u):
    assert type(u) is int and 0 < u < 255*2**23
    exponent, mantissa = divmod(u,2**23)
    if not exponent:
        return mantissa
    return (2**23+mantissa)*2**(exponent-1)


def tangent(a,b,stage):
    # Clamp the probability of a one to the same public denominator.
    u,v = divmod(W*b,a+b)
    u += (v*2>a+b or (v*2==a+b and u%2==1))
    p = min(W-1,max(1,u))
    if stage == 2:
        return upper(W,W-p), upper(W,p)
    old, new = CLOCK[stage:stage+2]
    x = (W-p)*new
    y = x+p*old
    return upper(W,W-p) - ((-new*upper(x,y))//old), upper(old*W,y)


class Account:
    def __init__(self,masses):
        self.masses = masses
        self.groups = [{},{},{}]
        self.terms = [[] for _ in masses]

    def start(self,i):
        self.events = self.terms[i]
        self.mass = self.masses[i]

    def add(self,ctx,b,w,stage=2):
        assert w >= 0
        if w:
            pool = self.groups[stage]
            item = pool.get(ctx)
            if item is None:
                item = pool[ctx] = [0,0]
            item[b] += w*self.mass
            self.events.append((item,b,w))

    def settle(self):
        for h,bank in enumerate(self.groups):
            for ab in bank.values():
                ab[:] = tangent(*ab,h)
        return [sum(ab[b]*w for ab,b,w in terms) for terms in self.terms]


class Coefficients:
    """Index transfers directly by (letter, label, round, rank half)."""
    def __init__(self,z):
        self.z = z
        assert z[0] == z[1599] == 0
        self.A = {}
        self.B = {}
        for i,s in enumerate(ROLES):
            a = z[1+kind(s)]+z[1603+9*i]
            self.A[s] = (a,a+z[1891+i])
            for h in range(8):
                b = z[4+8*kind(s)+h]+z[1604+9*i+h]
                self.B[s,h] = self.rounds(b,4+8*i+h)
        for sole in (0,1):
            a = z[28]+sole*z[1600]
            self.A[sole] = (a,a+z[1889]+sole*z[1890])
            for y in (0,1):
                b = z[29+y]
                row = self.rounds(b,y)
                if sole:
                    row = tuple(a+d for a,d in zip(row,self.rounds(z[1601+y],2+y)))
                self.B[sole,y] = row

    def rounds(self,b,j):
        u = [b+self.z[1705+j+92*s] if s < 2 else b for s in range(3)]
        return tuple(u+[u[s]+self.z[1902+j+92*s] for s in range(3)])

    def outgoing(self,key,rc,mode,y):
        d,m,u = key[:3]
        a = [S,S]
        b = [S]*6
        destinations = [(mode,bit(m,y))] if rc else []
        destinations += [(s,tag(m,j,y)) for j,s in enumerate(GATES[d,m]) if bit(u,j)]
        for s,h in destinations:
            for p,w in enumerate(self.A[s]):
                assert w>=0
                a[p] -= w
            for p,w in enumerate(self.B[s,h]):
                assert w>=0
                b[p] -= w
        assert min(a+b)>=0
        return tuple(a),tuple(b)



def weighted(rate,p,e):
    return (p-e)*rate[0]+e*rate[1]


def marginal(add,x,b,e,order,rev,var,share):
    cost = 0
    prefix = ()
    for q,j in enumerate(order):
        s = rev[j]
        width = 1 if s not in '-TU' and b[j]!=e[j] else 2
        first = cost+(2 if s == '-' else 1)
        w = rate_den(cost)-rate_den(first)
        w0 = rate_half(cost)-rate_half(first)
        if q == 0 and var == 1:
            k = order[1]
            a1,d1 = interval(2,1)
            add(('A',q,'hint',quick(rev[k],b[k],e[k])),
                x,weighted(share,a1,d1)*10**6)
            w -= a1
            w0 -= d1
        add(('A',q,prefix),x,weighted(share,w,w0)*10**6)
        if width == 2 and s != '-':
            v = b[j] if s in 'TU' else (b[j]^e[j])
            p = rate_den(first)-rate_den(first+1)
            h = rate_half(first)-rate_half(first+1)
            add(('AH',q,prefix,v),x,weighted(share,p,h)*10**6)
        prefix += ((b[j],e[j]),)
        cost += width
    add(('A',len(order),prefix),x,
        weighted(share,rate_den(cost),rate_half(cost))*10**6)


def crossing_layers(add,x,yi,y,b,e,key,rev,host,delayed,blocked,mode):
    d,m = key[:2]
    priority = sorted(range(d),key=lambda j:(d==3 and j!=1,j))
    mutual = [j for j in priority if rev[j]!='-']
    single = [j for j in priority if rev[j]=='-']
    hints = [(quick(rev[j],b[j],e[j]),1) for j in mutual]
    first_selector = [(e[j],1) for j,s in enumerate(rev) if s in 'TU']
    unmarked_cost = 0

    def push(ctx,seq,rate,prev,axis,bonus=0,finish=0,b0=0):
        tests = 0
        for a,(item,width) in enumerate(seq):
            tests += width
            remain = joint(tests,b0) if axis else rate_den(tests)
            add(('joint',full,axis,a,ctx),x,(prev-remain)*rate*10**6)
            ctx += (item,)
            prev = remain
        add(('joint',full,axis,len(seq),ctx),x,(prev-finish)*rate*10**6)
        if bonus:
            add(('extra',full,hints[0][0]),x,bonus*rate*10**6)

    for full,rate in enumerate((Z[1702]-Z[2178],Z[2178])):
        if not full and delayed:
            unmarked_cost += 2*rate*R*10**6
            continue
        omit = host and not full
        xb = []
        yb = []
        for j,s in enumerate(rev):
            if s in 'TU':
                xb.append((e[j],1))
                yb.append((e[j],1))
            elif s in 'MN':
                inactive = b[j]==e[j] and not omit
                xb.append(((b[j],y[j] if inactive else 0),1))
                yb.append((b[j],1))
        if full:
            for j,s in enumerate(rev):
                if s in 'DI':
                    xb.append(((b[j],y[j]) if b[j]==e[j] else (0,0),1))
                    yb.append((b[j],1))
        x0 = [((y[j],b[j] if full else 0),2) for j in single]
        bonus = R//6 if single and hints else 0
        push((),x0+hints+xb,rate,R-bonus,0,bonus=bonus)
        extra = int(d==3 and not omit)
        start = joint(0,extra)
        obs = yi if not omit else yi & ~(1<<int(d==3))
        if extra:
            add(('unused',full,y[0],bit(m,yi)),x,(R-start)*rate*10**6)
        if mode and (full or not (host or blocked)):
            seq = hints+first_selector
            finish = joint(len(seq)+2,1+extra)
            unmarked_cost += finish*rate*10**6
        else:
            seq = hints+yb
            if full:
                seq += [(b[j],2) for j in single]
            finish = 0
        push((obs,),seq,rate,start,1,finish=finish,b0=extra)
    return unmarked_cost


def observations(indices,rev,b,e,var):
    primary = [hint(rev[j],b[j],e[j]) for j in indices]
    tail = [e[j]^int(rev[j]=='U') for j in indices if rev[j] in 'TU']
    if var == 2:
        assert primary[0] == primary[1]
        primary.pop(1)
        u = 1
    elif var == 1 or len(primary)==1 and tail:
        u = 2
    else:
        u = 1
    all_obs = tuple(primary+tail)
    return all_obs[:u],all_obs[u:]


@lru_cache(None)
def reveal(main,aux,precise):
    k = len(main)
    assert 0<=k<=2
    result = []
    for h,(old,new) in enumerate(zip(CLOCK,CLOCK[1:])):
        for before in product((0,1),repeat=k):
            p,early = interval(k,sum(before))
            if h == 2 and all(before):
                history = main
                for a in aux:
                    u,w = rate_den(len(history)+1),rate_half(len(history)+1)
                    result.append((h,(before,history),100**k,p-u,early-w))
                    p,early = u,w
                    history += (a,)
                if precise:
                    p -= rate_den(len(history)+2)
                    early -= rate_half(len(history)+2)
                result.append((h,(before,history),100**k,p,early))
                continue
            for seen in product((0,1),repeat=k):
                m = 1
                for v,prior,flag in zip(main,before,seen):
                    silent = 100 if v else new if prior else old
                    m *= 100-silent if flag else silent
                if m:
                    result.append((h,(before,seen),m,p,early))
    return tuple(result)


def report(add,who,ctx,x,share,main,aux=(),precise=False):
    k = len(main)
    for h,history,z,p,early in reveal(main,aux,precise):
        gain = share[h]*(p-early)+share[3+h]*early
        gain *= z*(100 if x else CLOCK[h])*100**(2-k)
        if gain:
            add(('C',who,ctx,history),x,gain,h)
    if not precise:
        return 0
    n = 2+len(main)+len(aux)
    return weighted((share[2],share[5]),rate_den(n),rate_half(n))*10**6


def losses(job,cols,w):
    key,name,rc,tagset,_,var,mask,inc,mode,rev,host,blocked = job
    d,m,u = key[:3]
    delay = bool(not rc and d>1 and u.bit_count()==1 and mask)
    skip = int(d==3) if host else -1
    precise = bool(mode and not blocked)
    order = sorted(range(d),key=lambda j:(rev[j]=='-',d==3 and j!=1,j))
    mutual = [j for j in order if rev[j]!='-']
    ledger = Account(w)
    add = ledger.add
    rates = [TRANS.outgoing(key,rc,mode,y) for y in range(1<<d)]
    post = []
    for i,(x,yi,y,b,e) in enumerate(cols):
        ledger.start(i)
        a,c = rates[yi]
        marginal(add,x,b,e,order,rev,var,a)
        exact = crossing_layers(add,x,yi,y,b,e,key,rev,host,delay,blocked,mode)
        marked = 0
        if delay:
            exact += c[2]*R*10**6
        else:
            main,aux = observations(mutual,rev,b,e,var)
            marked = report(add,-1,yi,x,c,main,aux,precise)
        if i%2==0:
            post.append((exact,marked))
        else:
            assert post[-1] == (exact,marked)
        for j,s in enumerate(rev):
            if s!='-':
                a = TRANS.A[s]
                c = TRANS.B[s,x+2*b[j]+4*e[j]]
            elif bit(tagset,j):
                sole = bit(inc,j)
                divr = 2-sole
                a = TRANS.A[sole]
                c = TRANS.B[sole,b[j]]
            else:
                continue
            # Keep factor 2 explicit for half shares, without rounding
            # the fixed-point coefficients at odd integer entries.
            frac = divr if s=='-' else 1
            others = [l for l in range(d) if j!=l]
            for J in range(1<<(d-1)):
                v = tuple(y[t] for l,t in enumerate(others) if bit(J,l))
                p0,p1 = interval(d-1,len(v))
                add(('recv',j,J,v),y[j],div(weighted(a,p0,p1)*10**6,frac))
            rest = tuple(y[t] for t in others if t!=skip)
            if j==skip:
                add(('late',j,x,b,e,rest),y[j],c[2]*R*10**6)
            else:
                if frac == 1:
                    report(add,j,(x,b,e),y[j],c,rest)
                else:
                    for h,history,z,p,early in reveal(rest,(),False):
                        w0 = c[h]*(p-early)+c[3+h]*early
                        w0 *= z*(100 if y[j] else CLOCK[h])*100**(2-len(rest))
                        if w0:
                            add(('C',j,(x,b,e),history),y[j],div(w0,2),h)
    return ledger.settle(),post


@lru_cache(None)
def branches(s):
    if s=='-':
        return {(0,0),(1,1)}
    (d,m),types = next(item for item in GATES.items() if s in item[1])
    j = types.index(s)
    return {(bit(m,y&~(1<<j)), bit(m,y|1<<j)) for y in range(1<<d)}


@lru_cache(200)
def allcols(key):
    d,m,u = key[:3]
    return tuple((x,y,bvec(d,y),bvec(d,p),bvec(d,q))
                 for y,p,q in product(range(1<<d),repeat=3)
                 if (p^q)&~u==0 for x in (0,1))


def select(job):
    key,name,_,_,_,var,_,_,_,rev,_,_ = job
    priority = sorted([j for j,t in enumerate(rev) if t!='-'],
                      key=lambda j:(len(rev)==3 and j!=1,j))
    good,cols = [],[]
    options = [branches(t) for t in rev]
    for i,col in enumerate(allcols(key)):
        x,yi,y,b,e = col
        if not all((p,q) in u for p,q,u in zip(b,e,options)):
            continue
        if var==2 and len({hint(rev[j],b[j],e[j]) for j in priority[:2]})!=1:
            continue
        good.append(i)
        cols.append(col)
    return good,cols


def catalog(job):
    key,name,_,_,_,var,mask,_,_,rev,host,_ = job
    # Names of admissible operations, in the order used by the archive.
    items = list(base.book(key))
    if var==2:
        items.append(('common',))
    items.extend(base.extend(key,mask))
    items.extend(base.twin_table(key,var,mask))
    items.extend(base.margin_recipes(key,rev))
    if host:
        items.extend(base.helper_recipes(key,rev,var))
    return items


# Scores represent F times a row, rounded down.
@lru_cache(None)
def monomial(i,k,t,err):
    v = C0**i*Fr('1.13035')**k/Q1**t*min(R0**err,R1**err)
    return (v*F)//1


def row_value(key,col,op):
    d,m,mu,sel,hi,split = key
    x,yi,y,b,e = col
    A = (x,)+y
    G = (bit(m,yi),)+(e if x else b)
    def physical(j):
        if bit(sel,j):
            return b[j]
        if bit(hi,j):
            return int(b[j]>=e[j])
        return b[j]^e[j]
    typ,*ops = op
    if typ=='common':
        return -(F//10**6)
    if typ=='inhibit':
        return F*(115-1000*physical(ops[0]))//1000
    if typ=='constant':
        return F*b[ops[0]]-F//10**6
    if typ=='pr':
        if not ops[0]:
            return (207-1000*x)*(1 if split==-1 else -1)*(F//1000)
        j = min([i for i in range(d) if bit(mu,i)],
                key=lambda i:(d==3 and i!=1,not bit(hi,i),i))
        return (207-1000*physical(j))*(1 if split==1 else -1)*(F//1000)
    if typ=='box':
        j,t,limit = ops
        a,g = A[j+1],G[j+1]
        err = a^g
        v = (a,a,g,g,err,err,a+g+err)[t]
        return (1000*v-limit)*(1 if t%2 or t==6 else -1)*(F//1000)
    if typ=='wire':
        j,s,upper_side = ops
        if s in 'DI':
            return (115-1000*max(b[j],e[j]) if upper_side else 1000*min(b[j],e[j])-283)*(F//1000)
        obs = (e[j]^int(s=='U')) if s in 'TU' else physical(j)
        return (1000*obs-283 if upper_side else 115-1000*obs)*(F//1000)
    if typ=='marg':
        t,i = ops
        a,g = A[i],G[i]
        return (1000*a-285,1000*g-318,1000*(a+g+(a^g))-697,115-1000*a)[t]*(F//1000)
    if typ=='role':
        t,i = ops
        h = b[i]^e[i]
        return (1000*b[i]-285,115-1000*b[i],
                1000*int(b[i]>=e[i])-285,1000*h-285,115-1000*h)[t]*(F//1000)
    if typ=='helper':
        j,given,sign = ops
        key0 = number((x,)+tuple(v if i!=j else 0 for i,v in enumerate(y))+b+e)
        if key0!=given:
            return -(F//200000000)
        t = 1-2*G[j+1]+(x^bit(m,yi | 1<<j))-(x^bit(m,yi&~(1<<j)))
        a = odds(t)[int(sign==-1)]
        return (sign*F*(a/(1+a)-y[j]))//1-F//200000000
    if typ=='twin':
        conditions,idx,vals = ops
        i,j,*fields = conditions
        if i==0:
            if (b[j],e[j])!=tuple(fields):
                return -F
            n = b[j]
        elif i==1:
            if (b[j],e[j])!=(1,1):
                return -F
            n = 1
        else:
            k,p,q = fields
            if (physical(j),physical(k))!=(p,q):
                return -F
            n = p+q
        if any(A[u]!=s for u,s in zip(idx,vals)):
            return -F
        return monomial(len(idx),2,n+sum(vals),-sum(A[u]^G[u] for u in idx))-F
    if typ in ('star_del','two_del'):
        if typ=='two_del':
            j,k,z = ops
            if physical(j)!=z or y[k]!=z:
                return -F
            return monomial(0,2,2*z,-(z^G[k+1]))-F
        j,z,idx,vals = ops
        if physical(j)!=z or any(A[t]!=a for t,a in zip(idx,vals)):
            return -F
        return monomial(len(idx),1,z+sum(vals),-sum(A[t]^G[t] for t in idx))-F

    def literal(pos):
        return pos if pos<2 else A[pos//2]^(pos%2)
    def remove(pairs):
        if any(A[i]!=literal(z) for i,z in pairs):
            return None
        return (len(pairs),sum(A[i] for i,z in pairs),-sum(A[i]^G[i] for i,z in pairs))

    if typ=='base':
        pairs,j,h = ops[0]
        res = remove(pairs)
        if res is None:
            return -F
        count,n,err = res
        if j==0:
            slots,mask = h
            after = bit(mask,number(tuple(A[t] for t in slots)))
        elif j>0:
            after = (0,1,b[j-1],e[j-1],x,1-x)[h]
        if j>=0:
            err += (A[j]^after)-(A[j]^G[j])
        return monomial(count,0,n,err)-F

    args = [x]
    for j in range(d):
        if bit(mu,j):
            if bit(sel,j):
                args.extend((b[j],e[j]))
            else:
                args.append(b[j]^e[j])

    def read(f):
        return args[f//2]^(f%2)
    f,j = ops[:2]
    if typ=='sub':
        if read(f)!=x:
            return -F
        res = remove(j)
        if res is None:
            return -F
        count,n,err = res
        return monomial(1+count,0,n+x,err-(x^G[0]))-F
    deletions = n = err = 0
    if typ=='both':
        if x!=read(ops[2]):
            return -F
        deletions,n,err = 1,x,-(x^G[0])
    if typ=='gate':
        after = bit(f,number(args))
    elif typ=='quiet':
        if b[j-1]!=e[j-1]:
            return 0
        after = f if f<=1 else read(f-2)
    else:
        assert typ in ('copy','both')
        after = read(f)
    return monomial(deletions,0,n,err+(A[j]^after)-(A[j]^G[j]))-F


@lru_cache(1800)
def column_row(key,item):
    return tuple(row_value(key,c,item) for c in allcols(key))


def correction(job,ids,dual):
    book = catalog(job)
    total = [0]*len(ids)
    for i,t in dual:
        assert type(t) is int and t>0 and 0<=i<len(book)
        row = column_row(job[0],book[i])
        for p,k in enumerate(ids):
            total[p] += t*row[k]
    return total


# Directed pairs.  Build the interpolation numerators from their public
# reference parameters, and divide by lower/upper conditional kernels.
def kern(a,b,x,y,q,r):
    return q**(x+y)*r**((x^bit(a,y))+(y^bit(b,x)))


def pair_grid(keys):
    global POT, KNOTS
    q,r = Fr('.452635694307432'),Fr('.283617917258345')
    KNOTS = [Fr(1)]+[1/(1+R1**(-a)) for a in range(-2,3)]+[Fr(0)]
    POT = {}
    keys = sorted({tuple(pair) for k in keys for pair in (k,k[::-1])})
    assert len(keys)==11
    for k,(a,b) in enumerate(keys):
        for y in (0,1):
            l,h = (kern(a,b,x,y,q,r) for x in (0,1))
            POT[a,b,y] = [((1-p)*l+p*h)*Z[319+14*k+7*y+i]/S
                          for i,p in enumerate(KNOTS)]
    for a,b in keys:
        for i,j in product(range(7),repeat=2):
            t = POT[a,b,0][i]*(1-KNOTS[j])+POT[a,b,1][i]*KNOTS[j]
            t += POT[b,a,0][j]*(1-KNOTS[i])+POT[b,a,1][j]*KNOTS[i]
            assert t>=0
    charge.cache_clear()


@lru_cache(None)
def charge(a,b,y,t):
    if (a,b,y) not in POT:
        return 0
    if t is None:
        points = [Fr(0)]
    elif t=='left':
        points = [Fr(1)]
    else:
        p,q = sorted(1/(1+r**(-t)) for r in (R0,R1))
        points = [p,q]+[x for x in KNOTS if p<x<q]
    v = POT[a,b,y]
    result = []
    for p in points:
        k = next(i for i in range(6) if KNOTS[i+1]<=p<=KNOTS[i])
        ratio = (p-KNOTS[k+1])/(KNOTS[k]-KNOTS[k+1])
        numer = ratio*v[k]+(1-ratio)*v[k+1]
        for q,r in ((Q0,R0),(Q1,R1)):
            d = (1-p)*kern(a,b,0,y,q,r)+p*kern(a,b,1,y,q,r)
            result.append(ceil(H*numer/d))
    return max(result)


def mask_fees(src,dst,l,h):
    f = 64
    amount = 0
    for idx,(a,b) in enumerate((('S','*'),('S','S'),('D','*'),('S','D'),('D','D'))):
        pos = 473+idx*f
        if src==a and (dst==b or b=='*'):
            amount += Z[pos+8*l+h]
        if dst==a and (src==b or b=='*'):
            amount -= Z[pos+8*h+l]
    return amount


def graph(job):
    key,name,rc,_,_,var,mask,inc,mode,rev,host,blocked = job
    d,m,u = key[:3]
    a = b = 0
    if (d,m)==(2,8):
        if var==2 and rev=='AA':
            a = rc-2
        elif 'A' in rev and u.bit_count()+2*rc-mode>=2:
            a = 1
    if (d,m)==(2,2):
        if not rc and rev=='BR' and mask%2==0:
            b = -1
        elif rev[0]=='B' and '-' not in rev:
            b = 1
        if rc and rev[1]=='R':
            b += 2
    delayed = (not rc and d>1 and u.bit_count()==1 and mask!=0)
    return (Z[1703]*a+Z[1704]*b)*F+(int(delayed)-host)*(Z[1702]-Z[2178])*112*(F//1000)


def raw_fee(job,col):
    key,_,rc,tagset,_,var,mask,inc,mode,rev,host,blocked = job
    d,m,u,sel,hi,_ = key
    roles = GATES[d,m]
    x,yi,y,b,e = col
    delayed = (not rc and d>1 and u.bit_count()==1 and mask!=0)
    value = -2*rc*Z[307+2*x+bit(m,yi)]
    for j,s in enumerate(roles):
        g0,g1 = bit(m,yi&~(1<<j)),bit(m,yi|1<<j)
        t = rev[j]
        if t=='-':
            g = b[j]
            assert g==e[j]
            lab = 2*y[j]+g
            delta = (x^g1)-(x^g0)
            if bit(tagset,j):
                value += (1+bit(inc,j))*Z[307+lab]
                if bit(inc,j):
                    value += 2*Z[793+3*lab+1+delta]
                    if delayed or (host and j==int(d==2)):
                        value += 2*Z[1587+3*lab+1+delta]
            if delta:
                a0,a1 = Z[311+2*lab:313+2*lab]
                value += 2*(a0 if x==bit(m,yi) else a1-a0)
            continue
        l = x+2*g0+4*g1
        h = y[j]+2*b[j]+4*e[j]
        value += 2*FLOW[8*kind(s)+l,8*kind(t)+h]
        if (s,l)!=(t,h):
            low,up = sorted(((s,l),(t,h)))
            value += (2 if (s,l)==low else -2)*Z[PAIR[low,up]]
        if delayed:
            value += 2*Z[1523+8*l+h]
        if host and j==int(d==3):
            value -= 2*Z[1523+8*h+l]
        if kind(s)==kind(t)==2:
            src = 'S' if (d,m,u)==(2,2,1) else 'D' if d==3 and not u&1 else '-'
            dst = 'S' if bit(mask,j) else 'D' if bit(mask,j+3) else '-'
            value += 2*mask_fees(src,dst,l,h)
    return value*(F//2)


def side_pairs(job,col):
    key,_,_,_,_,_,_,_,_,rev,_,_ = job
    x,yi,y,b,e = col
    d,m = key[:2]
    own = GATES[d,m]
    delta = [(u^v)-(u^w) for u,v,w in zip(y,e,b)]
    total = sum(delta)
    pairs = []
    for j,k in enumerate(rev):
        if k=='-':
            continue
        a = 4*kind(own[j])+tag(m,j,yi)//2
        h = 4*kind(k)+b[j]+2*e[j]
        pairs.append((a,h,y[j],total-delta[j]))
    return total,pairs


@lru_cache(None)
def posterior(i):
    rmin,rmax = odds(i)
    a = Fr(2,25)
    return (rmin,rmax,log_ratio(1+rmax),log_ratio(1+1/rmin),
            ceil(a*log_ratio(1+rmax/a)),log_ratio(1+a/rmin))


def maximize(job,col,pair_scores,post):
    key,name,rc,tagset,_,var,mask,inc,mode,rev,host,blocked = job
    d,m = key[:2]
    f = bit(m,col[1])
    a,b = (Z[i]*F for i in (311+2*f,312+2*f))
    c,e = (Z[i]*F for i in (315+2*f,316+2*f))
    v,w = pair_scores
    exact,marked = post
    delta,links = side_pairs(job,col)
    T = 1-2*f+delta
    limit = 1 if mode else 4 if rc else 0
    values = []
    for t in range(-limit,limit+1):
        u0,u1,u2,u3,u4,u5 = posterior(T+t)
        left = v-a*t-b*max(0,-t)+exact*u2+marked*u4
        right = w+c*t-e*max(0,t)+exact*u3+marked*u5
        if mode:
            i = 793+3*f+1+t
            left -= F*(Z[i]+blocked*Z[i+794])
            right -= F*(Z[i+6]+blocked*Z[i+800])
        balance = sum(charge(p,q,y,t+h) for p,q,y,h in links)
        for r in (u0,u1):
            den,nu = r.denominator,r.numerator
            values.append(balance-((-left*den-right*nu)//(den+nu)))
    if rc and not mode:
        assert not exact and not marked
        assert all(abs(h)<=2 for p,q,y,h in links)
        lo,hi = odds(T)
        U = R1**5/(1-R1)
        aplus = sum(charge(p,q,y,None) for p,q,y,h in links)
        aminus = sum(charge(p,q,y,'left') for p,q,y,h in links)
        values.extend([v+aplus-4*a+ceil(hi*c*U),
                       w+aminus-4*c+ceil(a*U/lo)])
    return max(values)


def init(config):
    global Z, TRANS, FLOW, PAIR, ENERGY
    Z = config['master']
    assert len(Z) == 2179 and all(type(i)==int for i in Z)
    assert Z[1702]>=Z[2178]>=0 and min(Z[1703:1705])>=0
    assert min(Z[311:319])>=0
    TRANS = Coefficients(Z)
    FLOW = {(i,i):0 for i in range(24)}
    for k,(i,j) in enumerate(combinations(range(24),2)):
        FLOW[i,j],FLOW[j,i] = Z[k+31],-Z[k+31]
    labels = sorted((s,x+2*a+4*b) for s in ROLES for a,b in branches(s) for x in (0,1))
    PAIR = {pair:k+805 for k,pair in enumerate(
            (p for p in combinations(labels,2) if base.legal(p[0][0],p[1][0])))}
    assert len(PAIR)==718
    pair_grid(config['pairs'])
    ENERGY = {(x,f):log_ratio(Q1**x*R1**(f^x)/C0)*div(N,S)*(S+Z[1702])
              for x,f in product((0,1),repeat=2)}


def replay(job):
    key,nm,_,_,data,*_ = job
    ids,cols = select(job)
    weights,dual = data
    assert len(cols)==len(weights)>0
    losses0,exact = losses(job,cols,list(map(decode,weights)))
    compensation = correction(job,ids,dual)
    constant = graph(job)
    totals = []
    for i,col in enumerate(cols):
        energy = ENERGY[col[0],bit(key[1],col[1])]
        totals.append(energy+losses0[i]-compensation[i]+constant+raw_fee(job,col))
    assert len(totals)==2*len(exact)
    peak = max(maximize(job,cols[2*i],totals[2*i:2*i+2],u) for i,u in enumerate(exact))
    return nm,Fr(peak*S,H*(S+Z[1702])),len(ids)


def check(proof,n=1):
    config = {k:v for k,v in proof.items() if k!='cases'}
    tasks = list(base.jobs(set(proof['groups']),set(proof['layout']),proof['cases']))
    assert len(tasks)==len(proof['cases'])==len({t[1] for t in tasks})==17782
    if n==1:
        init(config)
        results = list(map(replay,tasks))
    else:
        import multiprocessing as mp
        with mp.Pool(n,initializer=init,initargs=(config,)) as pool:
            results = pool.map(replay,tasks,chunksize=28)
    nm,peak,_ = max(results,key=lambda x:x[1])
    print('secondary cases and states',len(results),sum(x[2] for x in results))
    print('secondary peak',nm,peak,float(peak))
    assert peak<0
    print('PASS secondary arithmetic')


if __name__=='__main__':
    p = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent
    check(base.open_proof(p),int(sys.argv[2]) if len(sys.argv)>2 else 1)
