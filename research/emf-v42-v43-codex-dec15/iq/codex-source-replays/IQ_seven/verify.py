#!/usr/bin/env python3
'''Exact primal certificates for simultaneous seven-contact capacity.
No external solver or input files. Python >=3.10. Keep assertions enabled.
'''
from itertools import combinations, combinations_with_replacement
from math import factorial
import json, sys
if not __debug__:raise RuntimeError("Run without -O")
from math import comb, lcm
from fractions import Fraction as F
from functools import lru_cache
n=192
G=tuple((i,j)for i in range(n+1) for j in range(n+1-i))
cut={(1,0):655046,(0,1):224150,(3,0):3456,(2,1):2192,(1,2):232,(0,3):-1392,(4,0):54,(3,1):18,(2,2):-2,(1,3):6,(0,4):6}
obj={(1,2):1,(2,1):2,(3,0):3}
den=2048
base=[(0,0),(0,1),(1,0),(0,2),(1,1),(2,0)]
def cap(x):
    u,v=x
    return (1<<u)*comb(n,u)*comb(n-u,v)
@lru_cache(None)
def kraw(N,x,k):
    if k>N-k:return (-1)**x*kraw(N,x,N-k)
    return sum((-1)**a*comb(x,a)*comb(N-x,k-a) for a in range(k+1))

def lam(q,x):
    u,v=q
    i,j=x
    if i+u>n:return 0
    return (kraw(n-i,j,u)<<u)*kraw(n-u,i,v)

def Kraw(N,x):
    a,b=1,N-2*x
    yield a
    for k in range(1,N+1):
        yield b
        z=(N-2*x)*b-(N-k+1)*a
        assert z%(k+1)==0
        a,b=b,z//(k+1)
def shells(p):
    # p has been scaled to integer weights.
    result=[[0]*(n+1-u) for u in range(n+1)]
    for (i,j),w in p.items():
        for u,z in enumerate(Kraw(n-i,j)):
            t=w*(z<<u)
            if t:
                for v,k in enumerate(Kraw(n-u,i)):
                    result[u][v]+=t*k
    return {(u,v):a for u,row in enumerate(result)for v,a in enumerate(row)}
def gaussian(M,d):
    m=len(M);h=[list(map(F,row))+[F(b)] for row,b in zip(M,d)]
    assert all(len(row)==m+1 for row in h)
    for k in range(m):
        i=next(i for i in range(k,m)if h[i][k])
        h[k],h[i]=h[i],h[k]
        c=h[k][k];h[k]=[t/c for t in h[k]]
        for i in range(m):
            if k==i:continue
            c=h[i][k];h[i]=[v-c*t for v,t in zip(h[i],h[k])]
    return [row[-1]for row in h]
def integerize(mapping):
    h=lcm(*(v.denominator for v in mapping.values()))
    return h,{x:int(h*v)for x,v in mapping.items()}


primary=[
    (0,0),(14,97),(20,94),(86,101),(92,51),
    (94,49),(98,46),(102,88),(106,84),(114,75),
    (122,35),(132,13),(140,3),(142,1),(144,48),
    (1,0,0,0,0,0,0),(1,0,0,39,0,0,0),(1,0,0,79,0,0,0),
    (2,0,39,1,0,0,0),(2,0,41,11,0,0,0),(2,0,47,0,0,0,0),
    (3,36,58,2,0,0,0),(3,45,55,0,0,0,8),(3,59,36,16,0,24,6),
    (3,59,46,14,46,0,0),(3,63,30,18,15,15,0),(3,64,32,16,32,0,0),
]

secondary=[
    (0,0),(18,96),(20,95),(92,51),(94,49),
    (98,46),(106,83),(108,81),(122,67),(124,65),
    (128,18),(134,11),(136,9),(140,52),
    (1,0,0,1,0,0,0),(1,0,0,6,0,0,0),(1,0,0,94,0,0,0),
    (2,0,39,1,0,0,0),(2,0,40,21,0,0,0),(2,0,41,2,0,0,0),
    (3,36,58,2,0,0,0),(3,39,58,0,0,0,2),(3,58,34,21,31,3,0),
    (3,58,36,20,0,36,0),(3,62,24,22,14,10,0),(3,62,34,17,34,0,0),
    (3,63,30,18,15,15,0),
]

# Local column names are (g,u,v,w,x,y,d). In ordinary columns x,y,d
# denote the three final contact counts. The extra R column is special.
rich=(3,8,20,2,4,2,6)
extra=[(1,3,2,0,0,0,0),(2,1,0,0,0,0,0),rich]
order=list(combinations_with_replacement(range(3),2))
rhs=([F(1,2048),1,0,0,0,0,0]+[384,192,1471]+[0]*6+
     [73344,73344,18336]+[0]*6+[0]*7)
rows=[i for i in range(25)if i!=13]+[29,30,31]
assert len(rows)==27 and len(rhs)==32
def contacts(k):
    return ([2,2,6,2] if k==rich else [0]*4)+list(k[4:])
def pairproducts(z):
    return [z[i]*z[j]for i,j in order]
def col(k):
    if len(k)==2:
        a,b,c,d=[lam((i,3-i),k)for i in range(4)]
        z=[lam(t,k)for t in [(2,0),(1,1),(0,2)]]
        return ([int(k==(0,0))]+[lam(q,k)for q in base]+[0]*3
                +[3*d,2*c,b,c,2*b,3*a]+[0]*3+pairproducts(z)
                +[2*c,2*c,6*d,2*c,4*b,2*b,6*a])
    g=k[0];z=list(k[1:4])
    return ([0]*7+[int(g==j)for j in (1,2,3)]+[-t*(g==j)for j in (1,2)for t in z]
            +z+[-t for t in pairproducts(z)]+[-t for t in contacts(k)])

def solve(supp,eps):
    # Fix all three extra weights, then solve only the 27 old columns.
    E={k:eps for k in extra}if eps else {}
    L={k:col(k)for k in supp+extra}
    M=[[L[k][i]for k in supp]for i in rows]
    b=[rhs[i]-sum(w*L[k][i]for k,w in E.items())for i in rows]
    vals=gaussian(M,b)
    setweights=dict(zip(supp,vals))
    assert len(setweights)==27 and min(vals)>0
    setweights.update(E)
    # Include every row, even those not needed for the elimination.
    assert [sum(L[k][i]*w for k,w in setweights.items())for i in range(32)]==rhs
    return setweights

def star(k):
    # Emit actual radius-two words as sorted (position, XOR change) pairs.
    g,u,v,w,x,y,d=k
    N=n-(g!=3)
    slots=[[]for _ in range(N)]
    U=list(range(u)); V=list(range(u,u+v)); W=list(range(u+v,u+v+w))
    if k==rich:
        pairs=[]
        def meet(l,a,r,b):pairs.append([(l,a),(r,b)])
        meet(U[0],1,U[1],2);meet(U[2],1,U[3],2)
        meet(U[0],1,W[0],3);meet(U[2],1,W[1],3)
        for j,l in enumerate([1,3,4,5,6,7]):meet(U[l],1,V[j],3)
        for j in (0,1):
            meet(V[j],1,V[6+j],3)
            meet(V[2+j],1,W[j],3)
        for j in range(4):meet(U[4+j],1,V[6+j],2)
        for j in (4,10,12,14,16,18):meet(V[j],1,V[j+1],2)
        assert len(pairs)==24
        for j in range(8,20):pairs.append([(V[j],3)])
        slots[:len(pairs)]=pairs
    else:
        # Disjoint U ends, D ends of V, both ends of W. Then place V_B.
        L=2*u+v+2*w
        assert L<=N and x<=2*u and y<=2*w and v>=x+y+2*d
        assert L+v-x-y-d<=N and min(k)>=0
        for i in range(2*u):slots[i].append((U[i//2],1))
        for i in range(v):slots[2*u+i].append((V[i],3))
        for i in range(2*w):slots[2*u+v+i].append((W[i//2],3))
        j=0
        for i in range(x):slots[i].append((V[j],2));j+=1
        for i in range(y):slots[2*u+v+i].append((V[j],1));j+=1
        for i in range(d):
            slots[L+i].extend([(V[j],1),(V[j+1],2)])
            j+=2
        i=L+d
        while j<v:
            slots[i].append((V[j],1));j+=1;i+=1
    words=[[]for _ in range(u+v+w)]
    pairs=set()
    actual=[0]*7
    for i,local in enumerate(slots):
        assert len({s for j,s in local})==len(local)
        for j,s in local:words[j].append((i,s))
        for (l,a),(r,b)in combinations(local,2):
            pair=tuple(sorted([l,r]))
            assert l!=r and pair not in pairs
            pairs.add(pair)
            def tag(j,h):
                if j<u:return 'U'
                if j>=u+v:return 'W'
                return 'D'if h==3 else 'B'
            typ=''.join(sorted([tag(l,a),tag(r,b)]))
            actual[['UU','UW','DU','BD','BU','BW','BB'].index(typ)]+=1
    assert actual==contacts(k)
    assert all(len(z)==2 and z[0][0]!=z[1][0] and
               sum(h==3 for i,h in z)==(j>=u)+(j>=u+v)for j,z in enumerate(words))
    if g!=3:words.append([(n-1,1 if g==1 else 3)])
    return words

def degree(k):
    g,u,v,w=k[:4]
    # Number of neighbors in each class along the n double-flip moves.
    if g==0:return [0,0,n,0]
    p,q,r=(g==2),v+(g==1),2*w
    return [int(p),q,r,n-p-q-r]

def transport(A,H,p):
    # Necessary for gluing. This is NOT a constraint in the fitted LP.
    C=2274*A[0,3]+30*A[0,5]
    assert C==sum(t*lam((0,1),q)*lam((0,2),q)**2 for q,t in p.items())
    root=(0,0,0,0,0,0,0)
    H=H|{root:F(1)}
    for g in range(4):
        for j in range(4):
            assert (sum(t*degree(k)[j]for k,t in H.items()if k[0]==g)==
                    sum(t*degree(k)[g]for k,t in H.items()if k[0]==j))
    def bound(k):
        g,u,v,w=k[:4]
        d=degree(k)
        return (d[g]*w*w+190*(g==2)*d[1]*w+44*(g in (1,2))*d[3]*w+
                190*(g==3)*(d[1]+d[2])*max(w-22,0))
    M=sum(bound(k)*t for k,t in H.items())
    assert C>M
    return dict(spectral=str(C),cap=str(M),violation=str(C-M))

def tail(x):
    # pi lower bound from Machin's identity and alternating series.
    lo=16*sum(F((-1)**i,(2*i+1)*5**(2*i+1)) for i in range(4))-F(4,239)
    assert 2*lo*F(399,1000)**2>1 and F(8944,1000)**2<80
    phi=F(399,1000)/sum((x*x/2)**i/factorial(i)for i in range(50))
    return phi*(1/x-1/x**3+3/x**5)
def hbound(w):
    if not w:return F(0)
    a=F({5:430,39:406,79:398,1:447,6:427,94:396}[w],100)
    return tail(a)+w*tail(F(8944,1000)-a)

def key(q):return ','.join(map(str,q))
def audit(supp,eps):
    x=solve(supp,eps)
    p={k:w for k,w in x.items()if len(k)==2}
    H={k:w for k,w in x.items()if len(k)==7}
    h,pint=integerize(p)
    assert sum(pint.values())==h and pint[0,0]*den==h
    assert all(0<v*den<=cap(k)*h for k,v in pint.items())
    S=shells(pint)
    assert len(S)==len(G)==18721 and all(0<=S[k]<=cap(k)*h for k in G)
    assert sum(S.values())*den==4**n*h and S[0,0]==h
    assert not any(S[k]for k in base[1:])
    A={k:F(v,h)for k,v in S.items()if sum(k)<=5}
    T=sum(w*A[q]for q,w in obj.items())
    A3=sum(A[i,3-i]for i in range(4))
    assert A3==3968+13*eps and A[2,1]==A[3,0]==eps
    assert T<4608
    delta=sum(w*A[q]for q,w in cut.items())-50288612
    slack=delta-8*T+32*A[2,1]+96*A[3,0]+6144
    J=sum(k[2]*k[3]*t for k,t in H.items()if k[0]==2)
    sq=sum((3*k[1]+k[2]-k[3]-190*(k[0]==3))**2*t for k,t in H.items())
    assert min(delta,slack)>0 and J<=2*A[1,2]+3*A[1,3]
    assert 4*J>=88*(2*A[1,2]+3*A[0,3])-192*44**2-264*A[2,1]-sq
    assert all(2*k[1]+k[2]+2*k[3]<=n-(k[0]!=3) for k in H)
    assert all(2*k[1]+3*k[2]<=2*(n-(k[0]!=3))for k in H)
    tallies=[sum(t*contacts(k)[j]for k,t in H.items())for j in range(7)]
    assert sum(tallies)==6*A3
    if eps:assert min(tallies)>0 and min(contacts(rich))>0
    words={key(k):star(k)for k in H}
    gb=sum(t*hbound(sum(k[1:4])) for k,t in H.items()if k[0]==1)
    assert gb<(F(3331,10**6)if supp==primary else F(675,10**5))
    record=dict(T=str(T),A3=str(A3),eps=str(eps),J=str(J),Q_slack=str(delta),X_slack=str(slack),
                contacts=[str(v)for v in tallies],transport=transport(A,H,p),
                gauss_upper_trillionths=int(gb*10**12)+1,
                weights={key(k):str(v)for k,v in x.items()},
                shells={key(k):str(v)for k,v in A.items()})
    return record,words

def run():
    result={'words':{},'cases':{}}
    for name,supp,eps,expect in [
            ('primary',primary,F(1,32),F(1761213684459,452523968)),
            ('secondary',secondary,F(1,16),F(183431414750803828292920118133,47763639057307302258083776)),
            ('base',primary,F(0),F(27513595062,7070687))]:
        rec,words=audit(supp,eps)
        assert F(rec['T'])==expect
        for k,z in words.items():
            assert result['words'].setdefault(k,z)==z
        result['cases'][name]=rec
    T0=F(result['cases']['base']['T'])
    T1=F(result['cases']['primary']['T'])
    assert 32*(T1-T0)==F(26430807,1087798)
    if '--json' in sys.argv:
        print(json.dumps(result,sort_keys=True,separators=(',',':')))
        return
    for name,rec in result['cases'].items():
        print(name,'T',rec['T'],'=',format(float(F(rec['T'])),'.10f'),'A3',rec['A3'])
        print('contacts',*rec['contacts'])
        print('gluing obstruction, spectral value vs upper bound',
              *[format(float(F(rec['transport'][k])),'.6f')for k in ('spectral','cap')])
        print('single-bit h sum below',rec['gauss_upper_trillionths'],'/ 10^12')
    print('PASS all 18721 shell bounds for each case, 32 equalities, 7 simultaneous contacts.')
    print('Feasible local moments only. No global code is asserted.')
if __name__=='__main__':run()
