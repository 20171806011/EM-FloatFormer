"""Exact finite checks, not physical data. CPython 3.10+, stdlib only."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
import json

sg = (-1, 1)
cap = F(1,2)

def need(x, why):
    if not x:
        raise RuntimeError(why)

def mean(seq):
    v = list(seq)
    return sum(v,F(0))/len(v)

def signs(d):
    return product(sg, repeat=d)

def ceilscale(m,c):
    if not c:
        return None
    v = 1024*m/c
    n = isqrt(v.numerator // v.denominator)
    return n if n*n == v else n+1

def floor_low(m,c):
    if not c:
        return None
    v = m/(4*c)
    return isqrt(v.numerator // v.denominator)

def cert(p,k,t,z,l):
    need(len(p)==len(k)==len(z)>0 and sum(p)==1 and min(p)>0 and
         all(0<=h<=1 for h in k) and all(0<=v<=cap for v in z) and l>=0 and
         sum(w*v for w,v in zip(p,z))==t, 'allocation')
    for w,h,v in zip(p,k,z):
        h0=w*h**4*v**3
        need(h0==l or (v==cap and h0<=l), 'clip')
    c=sum(w*w*h**4*v**4 for w,h,v in zip(p,k,z))
    need((c==0)==(t<=sum(w/2 for w,h in zip(p,k) if not h)), 'blind floor')
    need(0<=c<=F(1,16), 'cost')
    return c

def design(name,m,p,k,z,l):
    p,k,z=tuple(map(F,p)),tuple(map(F,k)),tuple(map(F,z))
    t=sum(w*v for w,v in zip(p,z))
    c=cert(p,k,t,z,l)
    return {'name':name,'M':m,'pi':p,'kappa':k,'z':z,'ell':l,'t':t,
            'C':c,'impossible_N_through':floor_low(m,c),'sufficient_N':ceilscale(m,c)}

def cases():
    d=[]
    for name,z in [('blind',0),('just_above',F(1,12)),('above',F(1,6)),('extreme',cap)]:
        d.append(design(name,4,[F(3,4),F(1,4)],[1,0],[z,cap],F(3,4)*z**3))
    for name,m,v in [('both_free',17,F(1,64)),('on_wall',17,F(1,32)),('clipped',257,F(1,4))]:
        d.append(design(name,m,[cap,cap],[1,F(1,8)],[v,min(16*v,cap)],cap*v**3))
    d.append(design('full',16,[F(1,4)]*4,[1]*4,[F(1,4)]*4,F(1,256)))
    d.append(design('worst_prop',5,[F(1,17),F(16,17)],[1,cap],[F(1,4)]*2,F(1,17*64)))
    for r in d:
        c,n,b,m=r['C'],r['sufficient_N'],r['impossible_N_through'],r['M']
        if c:
            need((n-1)**2*c<1024*m<=n*n*c,'ceiling')
            need(4*b*b*c<=m<4*(b+1)**2*c,'floor')
    return d

def tangent_grid(d):
    grid=tuple(F(i,16) for i in range(-8,9))
    tests=0
    for r in d[:7]+d[8:]:
        p,k,z,t,c,l=(r[x] for x in ('pi','kappa','z','t','C','ell'))
        for x in product(grid, repeat=2):
            a=sum(w*abs(u) for w,u in zip(p,x))
            g=sum(w**2*h**4*v**2*u**2 for w,h,v,u in zip(p,k,z,x))
            c2=sum(w**2*h**4*u**4 for w,h,u in zip(p,k,x))
            need(g>=c+2*l*(a-t) and c2>=c+4*l*(a-t),'two supports')
            tests+=1
    return tests

def qsig(m,p,k,f):
    """Signed compressed validation observation: (m,j,A*R), A ancillary."""
    atoms={(i,j,s):p[j]*(1+s*k[j]*f[i][j])/(2*m)
           for i in range(m) for j in range(len(p)) for s in sg}
    need(min(atoms.values())>0 and sum(atoms.values())==1,'prob')
    return atoms

def dense(xs,m,k,z):
    n=len(xs)
    return F(m,n*(n-1))*sum(k[j]**2*z[j]**2*s*t
        for a,(i,j,s) in enumerate(xs)
        for b,(ii,jj,t) in enumerate(xs) if a!=b and i==ii and j==jj)

def indexed(xs,m,k,z):
    n=len(xs)
    count=defaultdict(int)
    total=defaultdict(int)
    for i,j,s in xs:
        count[i,j]+=1
        total[i,j]+=s
    return F(m,n*(n-1))*sum(k[j]**2*z[j]**2*(total[i,j]**2-count[i,j]) for i,j in count)

def audit(blocks,plan):
    """One row (block_id,m_zero_based,a,j_zero_based,r) per genuine independent holdout.
    IDs catch duplicates only; this does NOT verify the sampling assumptions."""
    m,p,k,t,z,l=(plan[x] for x in ('M','pi','kappa','t','z','ell'))
    c=cert(p,k,t,z,l)
    if not c:
        return 'BLIND',None
    rows={}
    for key,i,a,j,r in blocks:
        need(key not in rows,'reused block')
        need(0<=i<m and 0<=j<len(k) and a in sg and r in sg,'bad row')
        rows[key]=(i,j,a*r)
    n=len(rows)
    if n*n*c<1024*m:
        return 'INCONCLUSIVE_N',None
    v=indexed(list(rows.values()),m,k,z)
    return ('PASS' if v<c/4 else 'ALERT'),v

def words_test(d):
    plan=d[2]
    n=plan['sufficient_N']
    # Deterministic fixtures for routing a statistic, not iid acquisitions.
    balanced=[(t,0,1,0,(-1)**t) for t in range(n)]
    same=[(t,0,1,0,1) for t in range(n)]
    result=[audit(balanced,plan),audit(same,plan),audit(same[:-1],plan),audit(same,d[0])]
    need([z[0] for z in result]==['PASS','ALERT','INCONCLUSIVE_N','BLIND'],'test routing')
    try:
        audit(same+[same[0]],plan)
    except RuntimeError as e:
        need(str(e)=='reused block','wrong guard')
    else:
        raise RuntimeError('duplicate not blocked')
    return {'deterministic_fixtures_not_data':result, 'duplicate_rejected':True}

def full_enumeration():
    m=2
    p=(F(3,4),F(1,4))
    k=(F(1),F(1,2))
    # Here p1*k1^4 / (p2*k2^4)=48. Set the weak cell at cap.
    z=(F(1,4),cap)
    c=cert(p,k,F(5,16),z,F(3,4)*z[0]**3)
    f=((cap,-cap),(F(1,8),cap))
    base=qsig(m,p,k,[(0,0)]*2)
    law=qsig(m,p,k,f)
    theta=mean(sum(a*a*h**4*v*v*x*x for a,h,v,x in zip(p,k,z,row)) for row in f)
    clip_t=sum(a*v for a,v in zip(p,z))
    need(mean(sum(a*abs(x) for a,x in zip(p,row)) for row in f)>=clip_t and theta>=c,'alternative')
    priors=[]
    for u in signs(m):
        for v in signs(2):
            x=[[u[i]*v[j]*z[j] for j in range(2)] for i in range(m)]
            priors.append(qsig(m,p,k,x))
    n=4
    count=0
    E=E2=N=N2=norm=totbase=totmix=chi=tv=F(0)
    for xs in product(base,repeat=n):
        score=indexed(xs,m,k,z)
        need(score==dense(xs,m,k,z),'signed sum optimization')
        prob=F(1)
        nprob=F(1)
        for x in xs:
            prob*=law[x]
            nprob*=base[x]
        avg=mean(h[xs[0]]*h[xs[1]]*h[xs[2]]*h[xs[3]] for h in priors)
        chi+=(avg-nprob)**2/nprob
        tv+=abs(avg-nprob)/2
        norm+=prob
        totbase+=nprob
        totmix+=avg
        E+=prob*score
        E2+=prob*score**2
        N+=nprob*score
        N2+=nprob*score**2
        count+=1
    L2=mean((1+F(sum(u),m)*sum(a*h*h*x*x*b for a,h,x,b in zip(p,k,z,v)))**n
        for u in signs(m) for v in signs(2))
    need(norm==totmix==totbase==1 and E==theta and N==0,'means')
    need(chi==L2-1 and 4*tv*tv<=chi and chi<=F(1,3),'mixture')
    h2=sum(a*b*dense((x,y),m,k,z)**2 for x,a in law.items() for y,b in law.items())
    g2=sum(a*sum(b*dense((x,y),m,k,z) for y,b in law.items())**2 for x,a in law.items())
    need(h2==m*c and g2**2<=c*theta**2,'overlap')
    need(N2==F(2*m,n*(n-1))*c,'null variance')
    expected=(4*(n-2)*(g2-theta**2)+2*(h2-theta**2))/(n*(n-1))
    need(expected==E2-E**2,'sampling variance')
    return {'iid_words':count,'n':n,'hypotheses':len(priors),'quasi_scores':'all ordered pairs vs grouped',
            'C':c,'alternative_theta':theta,'second_moment':h2,'one_overlap':g2,
            'alt_variance':expected,'null_variance':N2,'mixture_chisq':chi,'TV':tv}

def big_overlap(plan):
    """No sign alignment removed, including the all-plus/all-minus extremes."""
    m,p,k,z,c=(plan[x] for x in ('M','pi','kappa','z','C'))
    n=min(64,plan['impossible_N_through'])
    d=[w*h*h*v*v for w,h,v in zip(p,k,z)]
    total=F(0)
    for l in range(m+1):
        for v in signs(len(d)):
            total+=comb(m,l)*(1+F(2*l-m,m)*sum(w*t for w,t in zip(d,v)))**n
    chi=total/(2**(m+len(d)))-1
    need(4*n*n*c<=m and 0<=chi<=F(1,3),'full overlap bound')
    return {'design':plan['name'],'n':n,'alignments':2**(m+len(d)), 'chi':chi}


def rank(rows):
    work=[list(map(F,row)) for row in rows]
    acc=0
    for j in range(len(work[0])):
        piv=next((i for i in range(acc,len(rows)) if work[i][j]),None)
        if piv is None:
            continue
        t=work[piv]
        work[piv]=work[acc]
        work[acc]=[v/t[j] for v in t]
        for i in range(acc+1,len(work)):
            work[i]=[a-work[i][j]*b for a,b in zip(work[i],work[acc])]
        acc+=1
    return acc

def signatures():
    # State columns 00,01,10,11. Candidate axes distinguish within two pairs.
    all_v=((-1,-1,-1),(1,0,0),(0,1,0),(0,0,1))
    axes=((1,0),(-1,0),(0,1),(0,-1))
    def count(labels,v,joint):
        if joint:
            terms=[[int(x==y) for x in labels] for y in range(max(labels)+1)]
        else:
            terms=[[(x>>b)&1 for x in labels] for b in (0,1)]
        a=[[sum(k*z for k,z in zip(t,c)) for c in zip(*v)] for t in terms]
        return rank(a)
    design={}
    for bits in (1,2):
        for v in (all_v,axes):
            for joint in (False,True):
                key=f'bits{bits}_rank{len(v[0])}_'+('linked' if joint else 'marginal')
                vals=[count(r,v,joint) for r in product(range(2**bits), repeat=4)]
                design[key]={'tested':len(vals),'full_rank':vals.count(len(v[0])),'best':max(vals)}
    need(design['bits2_rank3_linked']['full_rank']==24,'all-space')
    need(design['bits2_rank3_marginal']['full_rank']==0,'marginal')
    need(design['bits1_rank2_linked']['best']==1 and design['bits2_rank2_linked']['best']==2,'paired')
    # XOR: all marginal experiments agree; their synchronized truth laws do not.
    def joint(l):
        return {(a,b,r):(1+a*b*r*l)*F(1,8) for a,b,r in product(sg,repeat=3)}
    null,alt=joint(F(0)),joint(cap)
    def col(l,t):
        c=defaultdict(F)
        for key,w in l.items():
            c[(key[0],key[t])]+=w
        return c
    for t in (1,2):
        need(col(null,t)==col(alt,t),'single column visible')
    tv=sum(abs(null[x]-alt[x]) for x in null)/2
    need(tv==F(1,4) and sum(w for (a,b,r),w in alt.items() if a==b*r)==F(3,4),'xor')
    return {'exhaustive':design,'xor_single_column_TV':0,'xor_joint_TV':tv}

def stochastic(nom,actual,T,post):
    I=range(len(actual))
    Y=range(len(T[0]))
    X=range(len(post[0]))
    need(sum(nom)==sum(actual)==1 and min(nom)>0,'masses')
    need(all(sum(v)==1 and min(v)>0 for v in list(T)+list(post)), 'positive rows')
    u=[sum(nom[i]*T[i][y] for i in I) for y in Y]
    K={(i,j):(F(i==j)/nom[i]-sum(T[i][y]*T[j][y]/u[y] for y in Y))
       for i in I for j in I}
    # Orthonormal centered signs under the uniform four-state reference.
    phi=[(b,r,b*r) for b,r in signs(2)]
    dot=lambda f,h:sum(a*b for a,b in zip(f,h))
    obs={(i,x):actual[i]*post[i][x] for i in I for x in X}
    g=sum(nom[i]*nom[j]*K[i,j]**2 for i,j in K)
    B=max(max(v) for v in post)*4
    eta=max(abs(a/b-1) for a,b in zip(actual,nom))
    beta=B*(1+eta)
    def kernel(a,b):
        (i,x),(j,y)=a,b
        return K[i,j]*dot(phi[x],phi[y])
    V={a:sum(w*kernel(a,b) for b,w in obs.items()) for a in obs}
    first=sum(w*V[a] for a,w in obs.items())
    one=sum(w*V[a]**2 for a,w in obs.items())
    second=sum(w*h*kernel(a,b)**2 for a,w in obs.items() for b,h in obs.items())
    def energy(q,scale):
        out=F(0)
        for c in range(3):
            mu=[sum(post[i][x]*phi[x][c] for x in X)*scale[i] for i in I]
            for y in Y:
                r=sum(q[i]*T[i][y] for i in I)
                z=sum(q[i]*T[i][y]*mu[i] for i in I)/r
                out+=sum(q[i]*T[i][y]*(mu[i]-z)**2 for i in I)
        return out
    nominal=energy(nom,[a/b for a,b in zip(actual,nom)])
    true=energy(actual,[1]*len(actual))
    need(first==nominal and one<=beta*nominal and second<=beta**2*3*g,'weighted channel')
    # Exact radical comparison: x <= (sqrt(a)+sqrt(b))^2.
    def rad(x,a,b):
        return x<=a+b or (x-a-b)**2<=4*a*b
    need(rad(true/(1+eta),nominal,eta**2*B) and
         rad(nominal,true/(1-eta),eta**2*B),'shift')
    return {'theta':true,'nominal_target':nominal,'one_overlap':one,'second':second,
            'mass_eta':eta,'g':g}

def soft():
    w=[cap,F(1,3),F(1,6)]
    a=[cap,F(1,4),F(1,4)]
    T=[[F(1,4),F(3,4)],[F(3,4),F(1,4)],[cap,cap]]
    p=[[F(x,8) for x in v] for v in ((3,2,2,1),(1,2,3,2),(2,1,3,2))]
    both=stochastic(w,w,T,p)
    mismatch=stochastic(a,w,T,p)
    near=stochastic(a,w,T,[p[0]]*3)
    need(both['theta']==both['nominal_target'] and both['g']>1,'known')
    need(near['theta']==0 and near['nominal_target']>0,'false target')
    return {'matched':both,'perturbed':mismatch,'null_mistaken_center':near}

def run():
    d=cases()
    return {'fixtures':'mathematical, synthetic; no device readings',
            'designs':d, 'tangent_grid':tangent_grid(d),
            'route':words_test(d), 'joint_experiment':signatures(),
            'words':full_enumeration(), 'soft_kernel':soft(),
            'weighted_moment':[big_overlap(d[i]) for i in (2,7,8)]}

if __name__=='__main__':
    print(json.dumps(run(), indent=2,sort_keys=True,default=str))

