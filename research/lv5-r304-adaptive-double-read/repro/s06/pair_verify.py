"""Two adaptive reads.  Proof checker, Python >=3.10, standard library only."""
from itertools import product,permutations,combinations
from functools import lru_cache
from fractions import Fraction as Q
import sys,json,hashlib
if not __debug__:raise RuntimeError('enable assertions')
S=10**11
D=10**16
P0=10**10
dplus=Q(110027865,10**9)

# Upper integer log bounds.  z=(t-1)/(t+1) lies in [0,1/3] for 1<=t<=2.
def core(a,b):
    assert 0<b<=a<=2*b
    u,v=a-b,a+b
    x=D*u//v
    l=0
    for i in range(1,48,2):
        l+=2*x//i
        x=x*(u*u)//(v*v)
    # loss in each x < 9/8, each summand < 4 units, tail < 1 unit
    assert 18*D < 8*49*3**49
    return l,l+97
L2,U2=core(2,1)
@lru_cache(None)
def lu(t):
    assert t>0
    a,b=t.numerator,t.denominator
    k=a.bit_length()-b.bit_length()
    if k>=0:b<<=k
    else:a<<=-k
    if a<b:a*=2;k-=1
    return Q(core(a,b)[1]+k*(U2 if k>=0 else L2),D)
def ld(t):return -lu(1/Q(t))

def bits(i,j):return (i>>j)&1
def table(v):return sum(z<<i for i,z in enumerate(v))
@lru_cache(None)
def gates(d):
    n=1<<d
    b=[tuple(bits(i,j) for i in range(n)) for j in range(d)]
    w=[(0,)*n,(1,)*n]+b+[tuple(1-z for z in a) for a in b]
    h=set(w)
    for a,x,y in product(b,w,w):
        h.add(tuple(y[i] if a[i] else x[i] for i in range(n)))
    return [table(v) for v in sorted(h)]
ms=[(1,2),(2,2),(2,8),(2,6),(2,14),(3,228),(3,78)]
def labels():
    result=[]
    for d in (1,2,3):
        allpairs=set()
        n=1<<d
        for j,g in ms:
            if j!=d:continue
            for u in range(n):
                if g in (6,8,14) and u==2:continue
                result.append((d,g,u))
                for p in permutations(range(d)):
                    def perm(y):return sum(bits(y,p[i])<<i for i in range(d))
                    f=table(bits(g,perm(y)) for y in range(n))
                    allpairs.add((f,next(y for y in range(n) if perm(y)==u)))
        target={(m,u) for m in gates(d) if not m&1 and
                all(any(bits(m,y)!=bits(m,y^(1<<i)) for y in range(n)) for i in range(d))
                for u in range(n)}
        assert target==allpairs
    assert len(result)==31
    return result

def delete(d,live,dead):
    # labels 0,1 are constants, labels 2*i and 2*i+1 copy/negate live i>0
    choices=[(0,1)+tuple(2*i+k for i in live if i*j for k in (0,1)) for j in dead]
    yield from product(*choices)
@lru_cache(None)
def recipes(d):
    result=[]
    for s in range(2<<(d)):
        dead=[i for i in range(d+1) if bits(s,i)]
        live=[i for i in range(d+1) if i not in dead]
        choices=list(delete(d,live,dead))
        for v in choices:
            result.append((tuple(zip(dead,v)),-1,None))
        if 0 in live:
            for v in choices:
                for h in gates(len(live)-1):
                    result.append((tuple(zip(dead,v)),0,(tuple(live[1:]),h)))
        for j in live:
            if j:
                for v in choices:
                    for h in range(6 if 0 in live else 4):
                        result.append((tuple(zip(dead,v)),j,h))
    return result
def read(v,a):return v if v<2 else a[v>>1]^(v&1)

# Exclusion of a gate that outputs 1 at the origin.
def zero_rows(d,q,c):
    for s in range(1<<d):
        dead=[i+1 for i in range(d) if bits(s,i)]
        live=[i+1 for i in range(d) if not bits(s,i)]
        for v in delete(d,live,dead):
            for flips in product((0,1),repeat=len(live)):
                row=[]
                for y in range(1<<d):
                    a=[0]+[bits(y,i) for i in range(d)]
                    if not all(a[i]==read(w,a) for i,w in zip(dead,v)):row.append(Q(0));continue
                    t=sum((1-2*a[i])*k for i,k in zip(live,flips))-sum(a[i] for i in dead)
                    row.append(c**len(dead)*q**t)
                yield row
def zero(q,r,c,proof):
    mx=Q(0)
    for d,m in ms:
        rows=list(zero_rows(d,q,c))
        score=Q(0)
        for x in range(2):
            a=proof[f'{d}.{m}.{x}']
            coeff=[(i,Q(t,S)) for i,t in a]
            assert all(0<=i<len(rows) and t>=0 for i,t in coeff)
            for y in range(1<<d):
                assert sum(rows[i][y]*t for i,t in coeff)>=r**(x^1^bits(m,y))
            score+=q**x*sum(t for _,t in coeff)
        mx=max(mx,score)
    assert mx<c
    return mx

def layers(key,z,pars):
    d,m,u=key
    x,y,b,e=z
    th,A,B=pars
    mut=[j for j in range(d) if bits(u,j)]
    k=len(mut)
    f=bits(m,y)
    piv=sum(f^bits(m,y^(1<<j)) for j in mut)
    # Right-bank site. Unknown selector is possible only in the small event.
    if d==3:
        small=(u&1)*int(f==bits(m,y^1))
        if u&1:yield x,f,th*small/6
        yield x,2*(y&1)+f,th*(3-piv-small)/6
    else:yield x,y if m==6 else f,th*(3-piv)/6
    def p(i):return Q(1,2*i+1) if i<=d else Q(0)
    # Left-bank, explicit order, including active partners and extra calls.
    cycle=sorted(range(d),key=lambda j:(bits(u,j),d==3 and j!=1))
    pref=0
    for t in range(d+1):
        wt=th*(p(t)-p(t+1))/2
        yield x,pref,wt
        hist=2*pref+x
        for j in cycle[:t]:
            if j in mut:
                act=bits(b^e,j)
                v=bits(y,j)
                yield v,hist*act,wt*act
                hist=2*hist+v
        if t<d:
            j=cycle[t]
            pref=8*pref+2*bits(b,j)+4*bits(e,j)+(1-bits(b^e,j))*bits(y,j)
    for i,j in enumerate(cycle):
        if j in mut and i:
            act=bits(b^e,j)
            yield bits(y,j),act*(4*x+2*bits(b,j)+bits(e,j)),th*act*(p(1)-p(i+1))/2
    # Bank chain with mutual-neighbour transfers.
    cycle=sorted(range(d),key=lambda j:(1-bits(u,j),d==3 and j!=1))
    pref=0
    for t in range(d+1):
        wt=(p(t)-p(t+1))/2
        yield x,pref,(1-th-k*A)*wt
        yield x,y+(pref<<d),(1-th-k*B)*wt
        if t<d:
            j=cycle[t]
            pref|=(2*bits(b,j)+bits(e,j))<<(2*j)
    hist=0
    for j in mut:
        yield bits(y,j),hist,A/2
        yield bits(y,j),hist+(x<<d)+(b<<(d+1))+(e<<(2*d+1)),B/2
        hist|=y&(1<<j)
def states(key):
    d,m,u=key
    for y,b,e in product(range(1<<d),repeat=3):
        if (b^e)&~u:continue
        for x in range(2):yield x,y,b,e

def ratio(recipe,a,fg,b,e,W,r):
    removed,j,h=recipe
    val=Q(1)
    for i,v in removed:
        if a[i]!=read(v,a):return Q(0)
        val/=W[a[i],fg[i]]
    if j==-1:return val
    if j==0:
        live,table=h
        new=bits(table,sum(a[i]<<t for t,i in enumerate(live)))
    else:new=(0,1,bits(b,j-1),bits(e,j-1),a[0],1-a[0])[h]
    return val*r**((a[j]^new)-(a[j]^fg[j]))

def verify_case(key,data,master,q,r,c,M):
    d,m,u=key
    rates=master[:3]
    fee=master[31:39]
    assert min(fee)>=0 and min(rates)>=0
    assert rates[0]+3*max(rates[1:])<=1
    flow={}
    for i,(t,v) in enumerate(combinations(range(8),2)):
        flow[t,t]=flow[v,v]=Q(0)
        flow[t,v]=master[3+i]
        flow[v,t]=-master[3+i]
    W={(a,g):q**a*r**(a^g)/c for a,g in product((0,1),repeat=2)}
    logW={k:lu(t) for k,t in W.items()}
    ks,dual=data
    terms=[]
    for i,t in dual:
        assert t>=0 and 0<=i<len(recipes(d))
        terms.append((recipes(d)[i],Q(t,S)))
    state=list(states(key))
    layers0=[list(layers(key,z,rates)) for z in state]
    assert all(len(group)==len(ks) for group in layers0)
    K=[]
    for group,probs in zip(zip(*layers0),ks):
        cs=sorted({ctx for _,ctx,_ in group})
        assert len(cs)==len(probs)
        row={}
        for ctx,p in zip(cs,probs):
            assert type(p)==int and 0<p<P0
            row[ctx]=(lu(Q(P0,P0-p)),lu(Q(P0,p)))
        K.append(row)
    vals=[]
    for z,group in zip(state,layers0):
        x,y,b,e=z
        f=bits(m,y)
        a=(x,)+tuple(bits(y,j) for j in range(d))
        fg=(f,)+tuple(bits(e if x else b,j) for j in range(d))
        V=logW[x,f]
        for (v,ctx,t),row in zip(group,K):
            assert t>=0
            V+=t*row[ctx][v]
        for j in range(d):
            yj=a[j+1]
            if bits(u,j):
                l=x+2*bits(m,y&~(1<<j))+4*bits(m,y|(1<<j))
                h=yj+2*bits(b,j)+4*bits(e,j)
                V+=flow[l,h]
            elif f!=bits(m,y^(1<<j)):
                i=4*yj+2*fg[j+1]
                V+=fee[i] if x==f else fee[i+1]-fee[i]
        for recipe,t in terms:
            V-=t*(ratio(recipe,a,fg,b,e,W,r)-1)
        vals.append(V)
    peak=-100
    for i in range(0,len(state),2):
        x,y,b,e=state[i]
        assert not x and state[i+1]==(1,y,b,e)
        f=bits(m,y)
        T=q*r**(1-2*f+(e^y).bit_count()-(b^y).bit_count())
        A,B=fee[2*f:2*f+2]
        C,E=fee[4+2*f:6+2*f]
        v,w=vals[i:i+2]
        for t in range(-M,M+1):
            R=T*r**t
            peak=max(peak,((v-A*t-B*max(0,-t))+R*(w+C*t-E*max(0,t)))/(1+R))
        extra=r**(M+1)/(1-r)
        peak=max(peak,v-A*M+T*C*extra,w-C*M+A*extra/T)
    assert peak<0,(key,float(peak))
    return peak,len(state),sum(map(len,ks)),len(terms)

def verify(proof):
    q,r,c,goal=map(Q,proof['params'])
    assert (q,r,c,goal)==tuple(map(Q,('0.458','0.269','1.133349139','0.0647')))
    assert 0<q<1 and 0<r<Q(1,2) and c>1+q*r and goal>0
    assert -dplus*lu(dplus)-(1-dplus)*lu(1-dplus)>lu(Q(2))/2
    bound=ld(Q(2))/2+(dplus+goal)*ld(q)+goal*ld(r)
    assert lu(c)<bound
    print('goal',goal,'cost slack >',float(bound-lu(c)))
    mx=zero(q,r,c,proof['zero'])
    print('nonzero at origin, max ratio',float(mx/c))
    M=proof['M']
    assert type(M)==int and M>0
    master=[Q(i,S) for i in proof['master']]
    assert len(master)==39
    count=states_n=probs=coeffs=0
    peak=-100
    for k in labels():
        key='.'.join(map(str,k))
        t,n,h,coef=verify_case(k,proof[key],master,q,r,c,M)
        count+=1
        states_n+=n
        probs+=h
        coeffs+=coef
        if t>peak:top=key;peak=t
    print('cases, states, probabilities, multipliers:',count,states_n,probs,coeffs)
    print('maximum',top,float(peak),'exact fraction',peak)
    return peak
if __name__=='__main__':
    raw=open(sys.argv[1],'rb').read()
    print(len(raw),hashlib.sha256(raw).hexdigest())
    verify(json.loads(raw))
