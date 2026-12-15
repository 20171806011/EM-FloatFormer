#!/usr/bin/env python3
'''Exact certificates for the conditional d>=3, rho=1/2048 problem.
Standalone standard Python 3.10+. No LP solver and no data files are read.
Run python3 -I -B verify.py [--json]. Keep assertions on.
'''
from itertools import combinations_with_replacement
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
def rhs(x):
    if x=='X':return F(50288612-6144)
    if x=='rho':return F(1,den)
    if x=='cut':return F(50288612)
    return F(int(x==(0,0)))
def cap(x):
    u,v=x
    return (1<<u)*comb(n,u)*comb(n-u,v)
@lru_cache(None)
def kraw(N,x,k):
    if k>N-k:return (-1)**x*kraw(N,x,N-k)
    return sum((-1)**a*comb(x,a)*comb(N-x,k-a) for a in range(k+1))
def lam(q,x):
    if q=='X':return lam('cut',x)-8*lam((1,2),x)+16*lam((2,1),x)+72*lam((3,0),x)
    if q=='cut':return sum(a*lam(g,x)for g,a in cut.items())
    if q=='obj':return sum(a*lam(g,x)for g,a in obj.items())
    if q=='rho':return int(x==(0,0))
    u,v=q;i,j=x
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
def lift(supp,ineq):
    rows=['rho']+base+ineq
    a=[[lam(r,x)for x in supp]for r in rows]
    assert len(rows)==len(supp)
    z=gaussian(a,[rhs(r)for r in rows])
    w=gaussian(list(zip(*a)),[lam('obj',x)for x in supp])
    return dict(zip(supp,z)),dict(zip(rows,w))

def integerize(mapping):
    h=lcm(*(v.denominator for v in mapping.values()))
    return h,{x:int(h*v)for x,v in mapping.items()}


# x-only optimum basis (replace the previous active Q by X).
xsupp=[(0,0),(2,116),(8,112),(91,52),(92,51),(97,47),(98,46),
       (118,74),(119,73),(120,72),(142,0),(142,1),(143,0)]
xineq=[(2,1),(3,0),'X',(2,190),(0,190),(1,191)]
# A frequency is (i,j). A local count vector is (class,u,v,w).
# The labels 1,2,3 respectively stand for X,Y,R.
main=[
    (0,0),(60,77),(64,74),(90,53),(91,52),
    (92,51),(98,46),(99,45),(100,44),(120,72),
    (121,71),(122,70),(143,0),
    (1,0,0,5),(1,0,0,6),(1,0,1,4),(2,0,1,37),(2,0,11,23),
    (2,0,13,20),(2,0,23,6),(2,0,26,2),(2,18,0,77),(3,39,62,0),
    (3,39,63,0),(3,40,62,0),(3,60,32,20),(3,60,34,19),(3,61,32,19),
    (3,146,0,96),
]
control=[
    (0,0),(2,115),(2,116),(38,93),(92,0),
    (92,51),(96,48),(98,46),(118,74),(120,72),
    (140,3),(142,0),
    (1,0,0,4),(1,0,0,5),(2,0,2,51),(2,0,3,49),(2,0,15,29),
    (2,0,27,9),(2,0,31,2),(3,82,0,52),(3,30,74,0),(3,39,57,0),
    (3,46,55,0),(3,37,68,0),
]
# Two failed primal candidates during separation of the original shells.
failed0=[
    (0,0),(1,0),(56,80),(60,77),(61,76),
    (91,52),(92,51),(99,45),(121,71),(122,70),
    (143,0),
    (1,0,0,5),(1,0,0,6),(2,0,0,47),(2,0,1,45),(2,0,23,6),
    (2,0,24,4),(2,0,26,1),(3,39,62,0),(3,39,63,0),(3,40,62,0),
    (3,60,32,20),(3,60,34,19),(3,61,32,19),
]
failed1=[
    (0,0),(60,77),(65,73),(91,52),(92,51),
    (98,46),(99,45),(100,44),(121,71),(122,70),
    (143,0),
    (1,0,0,5),(1,0,0,6),(1,0,1,4),(2,0,1,39),(2,0,2,38),
    (2,0,23,6),(2,0,26,2),(2,0,27,0),(2,18,0,77),(3,39,62,0),
    (3,39,63,0),(3,40,62,0),(3,60,32,20),(3,60,34,19),(3,61,32,19),
    (3,135,0,96),
]

mom=list(combinations_with_replacement(range(3),2))
second=[(2,0),(1,1),(0,2)]
high=[(0,192),(0,191),(2,190)]
rhs29=([F(1,2048),1,0,0,0,0,0]+[384,192,1471]+[0]*6
       +list(map(cap,second))+[0]*6+[0]*4)
assert len(rhs29)==29 and len(G)==18721

def column(z):
    if len(z)==2:
        b,c,d,e=[lam((u,3-u),z)for u in range(4)]
        k=[lam(pair,z)for pair in second]
        return ([int(z==(0,0))]+[lam(pair,z)for pair in base]+[0]*3
                +[3*e,2*d,c,d,2*c,3*b]+[0]*3
                +[k[i]*k[j]for i,j in mom]+[4*d+6*e]+[lam(pair,z)for pair in high])
    g,u,v,w=z
    N=n-int(g!=3)
    assert g in (1,2,3) and min(u,v,w)>=0 and 2*u+v<=2*N and v+2*w<=N
    k=(u,v,w)
    return ([0]*7+[int(g==s)for s in (1,2,3)]+[-t*int(g==s)for s in (1,2) for t in k]
            +list(k)+[-k[i]*k[j] for i,j in mom]+[-max(0,2*u+v+2*w-N)]+[0]*3)

def cost(z):
    return lam('obj',z) if len(z)==2 else 0

def scalar(x,y):
    assert len(x)==len(y)
    return sum(u*v for u,v in zip(x,y))

def solution(supp,rows):
    K=[column(z)for z in supp]
    bound=[rhs29[i]for i in rows]
    B=[[c[i]for c in K]for i in rows]
    assert len(set(supp))==len(supp)==len(rows)
    z=gaussian(B,bound)
    assert min(z)>0
    residual=[scalar(row,z)-val for row,val in zip(zip(*K),rhs29)]
    assert residual[:25]==[0]*25
    return dict(zip(supp,z)),residual,B

def verify_shells(p,failed=None):
    h,f=integerize(p)
    assert sum(f.values())==h and 2048*f[0,0]==h
    assert all(0<2048*w<=cap(q)*h for q,w in f.items())
    a=shells(f)
    assert a[0,0]==h and sum(a.values())*2048==4**n*h
    assert len(a)==len(G) and all(a[q]==0 for q in base[1:])
    negative={q for q,w in a.items()if w<0}
    assert all(w<=cap(q)*h for q,w in a.items())
    assert negative==set(failed or ())
    A={q:F(w,h)for q,w in a.items() if sum(q)<=4 or q in negative or q in high or q in xineq}
    t=sum(w*A[q] for q,w in obj.items())
    assert t==sum(lam('obj',z)*w for z,w in p.items())
    delta=sum(w*A[q]for q,w in cut.items())-rhs('cut')
    dx=delta-8*t+32*A[2,1]+96*A[3,0]+6144
    assert delta>=0 and dx>=0
    return A,t,delta,dx

def encode(x):
    return ','.join(map(str,x)) if isinstance(x,tuple) else str(x)

def encmap(z):
    return {encode(k):str(v) for k,v in z.items()}

def xtest():
    p,d=lift(xsupp,xineq)
    A,t,delta,dx=verify_shells(p)
    assert dx==0 and delta>0 and all(d[q]>0 for q in xineq)
    assert A[3,0]==A[2,1]==0 and all(A[q]==0 for q in xineq if q!='X')
    l,y=integerize(d)
    gaps={z:l*cost(z)-sum(lam(q,z)*u for q,u in y.items()) for z in G}
    assert min(gaps.values())==0 and {z for z,w in gaps.items() if w==0}==set(xsupp)
    assert t==sum(rhs(q)*v for q,v in d.items())
    assert t==F(574867725174814348265517,339236204544162215648)
    prev=F(575332832362486508384301,339841812861443674136)
    assert F(1651,1000)<t-prev<F(1652,1000)
    return dict(objective=str(t),primal=encmap(p),dual=encmap(d),
                delta=str(delta),X_slack=str(dx),improvement=str(t-prev))

def local_audit(z):
    p={k:w for k,w in z.items() if len(k)==2}
    local={k:w for k,w in z.items() if len(k)==4}
    A,t,delta,dx=verify_shells(p)
    # Optional original three-point check, using the actual Y moment.
    J=sum(w*v*m for (g,u,v,w),m in local.items() if g==2)
    upper=2*A[1,2]+3*A[1,3]
    assert J<=upper
    P2=sum((3*u+v-w-190*(g==3))**2*m for (g,u,v,w),m in local.items())
    assert 4*J>=88*(2*A[1,2]+3*A[0,3]-3*A[2,1])-192*44**2-P2
    charge=sum(max(0,2*u+v+2*w-n+(g!=3))*m for (g,u,v,w),m in local.items())
    # Secondary endpoint count, also loose at both exhibited local tables.
    assert sum(max(0,2*u+3*v-2*(n-(g!=3)))*m for (g,u,v,w),m in local.items())==0
    assert sum((u+v+w)*m for (g,u,v,w),m in local.items()if g==1)==t
    z3=sum(A[u,3-u]for u in range(4))
    return dict(primal=encmap(z),objective=str(t),delta=str(delta),X_slack=str(dx),
                J=str(J),J_upper=str(upper),charge=str(charge),A3=str(z3),
                charge_limit=str(4*A[2,1]+6*A[3,0]),shells=encmap(A))

def failed_audit():
    out=[]
    for s,indices,negative in [
        (failed0,[i for i in range(25) if i!=13],[(0,192),(1,191)]),
        (failed1,range(27),[(0,190),(0,191),(2,190)])]:
        z,res,B=solution(s,indices)
        assert res[25]==0
        A,t,_,_=verify_shells({q:w for q,w in z.items()if len(q)==2},negative)
        out.append(dict(negative=encmap({q:A[q]for q in negative}),objective=str(t)))
    return out

def control_audit():
    z,r,B=solution(control,[k for k in range(25) if k!=13])
    d=local_audit(z)
    assert F(d['objective'])==F(19304815789851519194365831481374311,11121959795910609291851501305018)
    assert F(d['charge_limit'])==0 and r[25]==-F(d['charge'])<0
    return d

def all_atoms(y):
    # Exact reduced cost, including every integer triple in the capacity box.
    # Only the dual variables are scaled to integers. The test is for cost=0.
    tight=[]
    counts=[]
    for g in (1,2,3):
        N=n-(g!=3)
        a,b,c,d,e,f=y[19:25]
        offsets=y[10+3*(g-1):13+3*(g-1)] if g!=3 else (0,0,0)
        hu,hv,hw=[v-w for v,w in zip(offsets,y[16:19])]
        r0=y[6+g]
        charge=y[25]
        count=0
        for v in range(N+1):
            for w in range((N-v)//2+1):
                t=d*v*v+e*v*w+f*w*w+hv*v+hw*w-r0
                s=b*v+c*w+hu
                l=v+2*w-N
                for u in range((2*N-v)//2+1):
                    value=t+u*(s+u*a)+charge*max(0,2*u+l)
                    count+=1
                    assert value>=0
                    if value==0:
                        key=(g,u,v,w)
                        assert scalar(column(key),y)==0
                        tight.append(key)
        counts.append(count)
    assert counts==[1488368,1488368,1511745] and len(tight)==22
    return tight,counts

def density(d,t):
    alpha,beta=d[0],-d[9]
    c=t-alpha/2048+2048*beta
    assert alpha>0 and beta>0
    den0=6180950628457621895249369
    assert [alpha*den0,beta*den0,c*den0]==[
        278526187606791072523224331862784,27906674055195510847815480,
        -65271813695984868382416309732]
    def bound(M):return alpha*M/2048+c-2048*beta/M
    a=bound(F(9912,10000))
    b=bound(F(99,100))
    assert bound(F(1))==t and a>1920>b
    return dict(alpha=str(alpha),beta=str(beta),C=str(c),
                conditional_9912=str(a),conditional_9900=str(b))

def third(x):
    return sum(lam((u,3-u),x) for u in range(4)) if len(x)==2 else 0

def main_audit():
    z,r,B=solution(main,range(29))
    assert r==[0]*29
    rec=local_audit(z)
    t=F(rec['objective'])
    assert t==F(108595463050825430253905744163,49447605027660975161994952)
    assert 1920<t<2304
    dual=gaussian(list(zip(*B)),list(map(cost,main)))
    assert min(dual[25:])>0 and scalar(dual,rhs29)==t
    h,yy=integerize(dict(enumerate(dual)))
    y=[yy[i]for i in range(29)]
    gap={q:h*cost(q)-scalar(column(q),y) for q in G}
    assert min(gap.values())==0
    tight=[q for q,w in gap.items()if w==0]
    assert set(tight)=={q for q in main if len(q)==2}
    atoms,counts=all_atoms(y)
    assert set(main)<=set(tight+atoms)
    # ALL optimal solutions use only tight columns. Since all four
    # multipliers are positive, the corresponding rows are equalities.
    # On those 35 columns B^T v = A3 has this same solution, even
    # on the six columns outside our 29-column primal basis.
    v=gaussian(list(zip(*B)),list(map(third,main)))
    assert all(scalar(column(q),v)==third(q)for q in tight+atoms)
    a3=scalar(rhs29,v)
    assert a3==F(rec['A3'])==F(128525008172673813160117020091,49447605027660975161994952)
    raw=2*sum(map(cap,second))-n*rhs29[9]
    assert raw==47616 and a3<F(raw,12)==3968
    rec.update(denominator=h,integer_dual=y,tight_frequencies=tight,tight_atoms=atoms,
               columns_per_class=counts,all_optima_A3_dual=[str(w)for w in v],
               density=density(dual,t))
    return rec

def gaussian_limit():
    # Pi via Machin's identity and alternating series. Three integrations
    # by parts give Q(x) < phi(x)*(x^-1 - x^-3 + 3 x^-5).
    lo=16*sum(F((-1)**k,(2*k+1)*5**(2*k+1)) for k in range(4))-F(4,239)
    assert 2*lo*F(399,1000)**2>1
    def upper(x):
        D=sum((x*x/2)**i/factorial(i)for i in range(50))
        return F(399,1000)*(1/x-1/x**3+3/x**5)/D
    a,b=F(42,10),F(4744,1000)
    assert (a+b)**2<80
    bound=384*(upper(a)+12*upper(b))
    assert bound<F(997,100000)
    return int(bound*10**12)+1

def verify():
    result=dict(x=xtest(),control=control_audit(),rejected=failed_audit(),
                combined=main_audit(),gaussian_h12_upper_trillionths=gaussian_limit())
    if '--json' in sys.argv:
        print(json.dumps(result,indent=2,sort_keys=True))
        return
    for name in ('x','control','combined'):
        d=result[name]
        print(name,'T',d['objective'],format(float(F(d['objective'])),'.12f'))
    for d in result['rejected']:
        print('rejected T',d['objective'],'negative shells',list(d['negative']))
    c=result['combined']
    print('Dual gap zero. Checked',len(G),'frequencies and shells,',sum(c['columns_per_class']),'local triples.')
    print('Tight columns',len(c['tight_frequencies']),len(c['tight_atoms']))
    print('Every optimum has A3 =',c['A3'],'< 3968, impossible for an actual set.')
    print('Density envelope alpha, beta, C:',*[float(F(c['density'][k]))for k in ('alpha','beta','C')])
    print('384 h(12) below',result['gaussian_h12_upper_trillionths'],'/ 10^12')
    print('PASS. Fixed-density relaxation only. No general (11,5) verdict.')

if __name__=='__main__':verify()
