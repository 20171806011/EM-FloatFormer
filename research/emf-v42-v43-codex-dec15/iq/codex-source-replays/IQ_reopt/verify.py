#!/usr/bin/env python3
"""Standalone exact primal + dual certificates, fixed density 1/2048, d>=3.
Python standard library only. No LP package, no other file is required.
Default: verify and print. --json: exact sparse primal and dual data.
"""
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
    if x=='rho':return F(1,den)
    if x=='cut':return F(124221412-36100*den)
    return F(int(x==(0,0)))
def cap(x):
    u,v=x
    return (1<<u)*comb(n,u)*comb(n-u,v)
@lru_cache(None)
def kraw(N,x,k):
    if k>N-k:return (-1)**x*kraw(N,x,N-k)
    return sum((-1)**a*comb(x,a)*comb(N-x,k-a) for a in range(k+1))
def lam(q,x):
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

# The reference witness was chosen with an extra mirror symmetry and no
# (0,j>0) character. Those are sensitivity checks, not general constraints.
head=[(0,0)]
tail=[(91,52),(92,51),(97,47),(98,46),(118,74),(119,73),(120,72),(142,0),(142,1),(143,0)]
mirror_tail=[(98,46),(118,74),(120,72),(142,0),(142,1)]
anchor=head+[(2,116),(6,113),(92,51),(96,48)]+mirror_tail
s0=[(2,1),(3,0)]
cases={
 'before':(head+[(0,117),(3,115),(4,114),(6,113)]+tail,
           s0+[(1,3),(0,190),(2,190),(1,190),(1,191),(192,0)],'full'),
 'after':(head+[(2,116),(8,112)]+tail,s0+['cut',(2,190),(0,190),(1,191)],'full'),
 'mirror_before':(head+[(0,117)]+anchor[1:],s0+[(1,3),(192,0)],'mirror'),
 'mirror_after':(head+[(2,116),(8,112),(90,53),(92,51)]+mirror_tail,s0+['cut'],'mirror'),
 'old_filter_before':(anchor,s0+[(1,3)],'old_filter')
}
def allowed(mode,x):
    return mode=='full' or (x[0]%2==0 and (mode=='mirror' or x[0]>0 or x==(0,0)))
def label(x):return x if isinstance(x,str) else '%d,%d'%x
def dec(x,nd=12):
    return ('-' if x<0 else '')+str(int(abs(x)))+'.'+str(int(abs(x)%1*10**nd)).zfill(nd)
def integerize(mapping):
    h=lcm(*(v.denominator for v in mapping.values()))
    return h,{x:int(h*v)for x,v in mapping.items()}

def certify(case):
    supp,ineq,mode=cases[case]
    assert len(supp)==len(set(supp))==7+len(ineq)
    assert all(k in G and allowed(mode,k)for k in supp)
    assert len(set(ineq))==len(ineq) and all(k=='cut' or (k in G and k not in base)for k in ineq)
    p,d=lift(supp,ineq)
    assert sum(p.values())==1 and p[0,0]==F(1,den)
    assert all(0<v<=F(cap(x),den)for x,v in p.items())
    hp,pm=integerize(p)
    A=shells(pm)
    assert len(A)==len(G)==18721
    assert A[0,0]==hp and sum(A.values())*den==hp*(4**n)
    assert all(0<=A[x]<=hp*cap(x) for x in G)
    assert all(not A[x] for x in base[1:])
    if mode!='full':
        assert all(A[u,v]==A[u,n-u-v]for u,v in G)
    if mode=='old_filter':assert A[n,0]*den==hp*2**n
    for g in list(cut)+base+[x for x in ineq if x!='cut']:
        assert A[g]==sum(w*lam(g,x) for x,w in pm.items())
    primal=F(sum(c*A[x]for x,c in obj.items()),hp)
    slack=F(sum(c*A[x]for x,c in cut.items()),hp)-rhs('cut')
    assert ('cut' in ineq and slack==0) or ('cut' not in ineq and slack<0)
    assert all(d[r]>0 for r in ineq)
    assert all(r=='cut' or A[r]==0 for r in ineq)
    hd,dr=integerize(d)
    # Direct check of every dual column, including zero-frequency column.
    residual={}
    for x in G:
        if not allowed(mode,x):continue
        residual[x]=hd*lam('obj',x)-sum(w*lam(r,x)for r,w in dr.items())
    assert min(residual.values())==0
    tight={x for x,u in residual.items()if u==0}
    assert tight==set(supp)
    posgap,where=min((u,x)for x,u in residual.items()if u>0)
    dual=sum(rhs(r)*z for r,z in d.items())
    assert primal==dual
    if case=='old_filter_before':
        assert primal==F(14211327101536104,8548237707529)
        assert slack==-F(1197764101961302607,8548237707529)
    if case=='mirror_after':
        assert all(allowed('old_filter',x)for x in p)
        assert A[n,0]*den==hp*2**n
    # Strict reduced costs elsewhere, positive row multipliers, and the
    # nonsingular active square system also certify primal uniqueness.
    return dict(model=mode,primal={label(x):str(w)for x,w in p.items()},
                dual={label(r):str(w)for r,w in d.items()},
                objective=str(primal),objective_floor12=dec(primal),
                cut_slack=str(slack),integer_mass_scale=str(hp),
                zero_shells=[label(x)for x in G if not A[x]],
                low_shells={label(x):str(F(A[x],hp))for x in G if sum(x)<=4},
                A_0_192=str(F(A[0,192],hp)),dual_columns=len(residual),
                tight_columns=len(tight),least_positive_reduced_cost=str(F(posgap,hd)),
                least_positive_at=label(where))

def report():
    data={name:certify(name)for name in cases}
    a,b=data['before'],data['after']
    t0,t1=F(a['objective']),F(b['objective'])
    assert t0<t1<384*5
    # New point is an LP witness, not an attainable code.
    coeff={r:F(w)for r,w in b['dual'].items()}
    c=coeff['cut']
    assert 0<8*c<1 and coeff['2,1']>32*c and coeff['3,0']>96*c
    assert F(b['low_shells']['1,2'])==t1 and F(b['low_shells']['1,3'])>0
    assert (8*t1-6144)>7399
    nextbound=(t1-c*6144)/(1-8*c)
    assert nextbound>t1
    out=dict(cases=data,change=str(t1-t0),relative_change=str(t1/t0-1),
             next_x_row_violation=str(8*t1-6144),next_bound_without_new_solve=str(nextbound))
    if sys.argv[1:]==['--json']:
        print(json.dumps(out,ensure_ascii=True,indent=2))
    else:
        assert len(sys.argv)==1
        print('FIXED rho=1/2048, minimum symbol distance 3. All 18721 shells checked.')
        for name,item in data.items():
            print(name,'T =',item['objective'],'floor12',item['objective_floor12'])
            print('  gap=0, cut slack',item['cut_slack'],'columns',item['dual_columns'],'tight',item['tight_columns'])
        print('old_filter_after inherits mirror_after by inclusion and feasibility.')
        print('change',dec(t1-t0),'relative %',dec(100*(t1/t0-1)))
        print('post T/384',dec(t1/384),'A_13',dec(F(b['low_shells']['1,3'])))
        print('separate X-row violation',dec(8*t1-6144))
        print('additional conditional lower bound, no re-solve:',nextbound,dec(nextbound))
        print('PASS exact primal / dual certificates. General (11,5) remains undecided.')
if __name__=='__main__':report()
