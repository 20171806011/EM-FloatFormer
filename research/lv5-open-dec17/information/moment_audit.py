#!/usr/bin/env python3
"""Exact cyclic moment certificates (+ optional SciPy constructor)."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations,product
from math import comb,lcm,log2,floor
from pathlib import Path
import argparse,json

FIXED=(dict(k=31,d=5,t=3,B=5,poly=0b100101,power=1),
       dict(k=17,d=6,t=4,B=8,poly=0x11d,power=15))
def check(p,*desc):
    if not p:raise AssertionError(desc)

def gf(a,b,B,p):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a>>B:a^=p
    return r

def fcols(k,B,poly,power,**_):
    g=1
    for _ in range(power):g=gf(g,2,B,poly)
    v=[1]
    for _ in range(k):v.append(gf(v[-1],g,B,poly))
    check(v[-1]==1 and len(set(v[:-1]))==k)
    return v[:-1]

def rank(cols):
    bases={}
    for c in cols:
        while c:
            j=c.bit_length()
            if j not in bases:
                bases[j]=c;break
            c^=bases[j]
    return len(bases)

def mask(l):
    return sum(1<<i for i in l)

def items(a):
    out=[]
    while a:
        b=a&-a
        out.append(b.bit_length()-1);a^=b
    return tuple(out)
@lru_cache(None)
def canon(a,k):
    orig=a;small=a
    for _ in range(k-1):
        a=((a<<1) & ((1<<k)-1))|(a>>(k-1))
        small=min(small,a)
    # orbit caching without a large memo table of d-sets
    return small

def moments_exact(A,b):
    """Solve A x = b exactly, requiring full column rank and consistency."""
    m=len(A[0]); N=len(A)
    U=[[Fraction(z) for z in row]+[b] for row in A]
    for i in range(m):
        p=next(j for j in range(i,N) if U[j][i])
        U[i],U[p]=U[p],U[i]
        pivot=U[i][i]
        if pivot!=1:
            for h in range(i,m+1):U[i][h]/=pivot
        for j in range(i+1,N):
            f=U[j][i]
            if f:
                U[j][i]=Fraction()
                for h in range(i+1,m+1):
                    if U[i][h]:U[j][h]-=f*U[i][h]
    check(all(not any(row) for row in U[m:]),"inconsistent exact system")
    sol=[Fraction() for _ in range(m)]
    for i in range(m-1,-1,-1):
        sol[i]=U[i][-1]-sum(U[i][j]*sol[j] for j in range(i+1,m) if U[i][j])
    check(all(sum(v*x for v,x in zip(row,sol))==b for row in A))
    return sol

def create_witness(f):
    import numpy as np
    from scipy.optimize import linprog
    k,d,t,B=(f[z] for z in ('k','d','t','B'))
    C=fcols(**f); K=tuple(sorted({canon(mask(S),k) for S in combinations(range(k),t)}))
    J={u:i for i,u in enumerate(K)}
    good=[]; vectors=[]; bad=None
    src=[]
    for S in combinations(range(k),d):
        w=mask(S)
        if w!=canon(w,k):continue
        src.append(S)
        if rank([C[i] for i in S])!=d:
            if bad is None:bad=S
            continue
        good.append(S)
        vectors.append(Counter(J[canon(mask(T),k)] for T in combinations(S,t)))
    check(len(src)*k==comb(k,d) and len(K)*k==comb(k,t))
    A=np.zeros((len(K),len(good)),dtype=np.uint8)
    for j,vec in enumerate(vectors):
        for i,n in vec.items(): A[i,j]=n
    b=Fraction(k*comb(d,t),comb(k,t))
    # Deterministic, separate monotonically varying objective to select a vertex.
    z=linprog(np.arange(len(good),dtype=float),A_eq=A,b_eq=np.full(len(K),float(b)),
              bounds=(0,None),method='highs')
    check(z.success, f, z.message)
    use=[j for j,a in enumerate(z.x) if a>1e-9]
    A=A[:,use].tolist()
    exact=moments_exact(A,b)
    check(all(x>=0 for x in exact) and sum(exact)==1, f)
    check(bad is not None)
    return dict(f,all_d_orbits=len(src),good_orbits=len(good),t_constraints=len(K),
                distribution=[{"representative":good[j],
                       "numerator":str(w.numerator),"denominator":str(w.denominator)}
                       for j,w in zip(use,exact) if w],
                rank_deficient_excluded_set=bad)

def verify_witness(w):
    k,d,t,B,power,poly=(w[z] for z in ('k','d','t','B','power','poly'))
    check(any(all(w[z]==tst[z] for z in tst) for tst in FIXED))
    C=fcols(**w)
    val=[Fraction(int(s["numerator"]),int(s["denominator"])) for s in w["distribution"]]
    check(len(val)<=comb(k,t)//k and all(x>0 for x in val) and sum(val)==1)
    D=lcm(*(x.denominator for x in val))
    require_bad=w["rank_deficient_excluded_set"]
    check(len(set(require_bad))==d and rank([C[i] for i in require_bad])<d)
    cnt={j:Counter() for j in range(1,t+1)}
    used=set(); worlds=0
    for row,w0 in zip(w["distribution"],val):
        S=tuple(row["representative"])
        check(len(set(S))==d and 0<=min(S)<=max(S)<k)
        check(mask(S)==canon(mask(S),k))
        n=w0*D
        check(n.denominator==1)
        for j in range(k):
            F=tuple(sorted((x+j)%k for x in S))
            check(F not in used and rank([C[i] for i in F])==d)
            used.add(F);worlds+=1
            for h in cnt:
                for T in combinations(F,h):cnt[h][T]+=int(n)
    out={}
    for j,c in cnt.items():
        a,=set(c.values())
        check(len(c)==comb(k,j) and Fraction(a,D*k)==Fraction(comb(d,j),comb(k,j)))
        out[j]=str(Fraction(a,D*k))
    L=sum(comb(k,j) for j in range(d//2+1))
    lower=(L-1).bit_length()
    check(lower>B)
    return {"tracked_worlds":worlds,"exact_moment_counts":[len(cnt[j]) for j in cnt],
             "moments":out,"exact_common_denominator_bits":D.bit_length(),
             "memory":B,"complete_sphere_lower":lower,
             "rank_deficient_set":require_bad,"support_orbits":len(val)}

def growth():
    out=[]
    for q in (16,128,1024,16384):
        k=q*q;d=q;t=max(1,floor(q/(4*log2(q))))
        width=d+(4*comb(k,t)-1).bit_length()
        L=u=1
        for j in range(1,d//2+1):
            u=u*(k-j+1)//j;L+=u
        lower=(L-1).bit_length()
        out.append({"q":q,"t":t,"k":k,"d":d,
                 "good_support_sufficient_bits":width,"uniform_full_lower_bits":lower,
                 "ratio_lower":round(lower/width,6)})
    return out

def calibration():
    q=3;k=9;d=3;A=set()
    for a in range(q):
        A.add(tuple(a+q*y for y in range(q)))
    for slope,intercept in [(i,j) for i in range(q) for j in range(q)]:
        A.add(tuple(sorted(x+q*((slope*x+intercept)%q) for x in range(q))))
    U=set(combinations(range(k),d));O=U-A
    check(len(A)==12 and len(U)==84 and len(O)==72)
    for t in (0,1,2):
        for S in combinations(range(k),t):
            F=set(S)
            vals=[Fraction(sum(F<=set(g) for g in PP),len(PP)) for PP in (A,U,O)]
            check(len(set(vals))==1)
    # Two-step adaptive preview: first read track 0, then if absent choose
    # track 1, otherwise track 4. P(O) conditional on the preview is fixed.
    def preview(F):
        b=0 in F
        return b, (4 if b else 1) in F
    counts=[Counter(map(preview,pp)) for pp in (A,U,O)]
    for x,y in product((False,True),repeat=2):
        check(len(set(Fraction(c[(x,y)],len(pp)) for c,pp in zip(counts,(A,U,O))))==1)
    alpha=Fraction(1,4)
    w=alpha*Fraction(len(O),len(U))
    eps=Fraction(1,128)
    m=0
    while (1-w)**m/2>eps:m+=1
    check((1-w)**(m-1)/2>eps >= (1-w)**m/2)
    eta=Fraction(3,5)
    C=eta*Fraction(11,2)
    lam=eta*((1-w)**5+(1-w)**6)/2
    # m randomised to 5 or 6 only when initially planning low.
    tree=eta*Fraction(1,2)*(1-w)**5+eta*Fraction(1,2)*(1-w)**6
    check(lam==tree)
    return {"affine_blocks":len(A),"uniform_blocks":len(U),"diagnostic_hazard":str(w),
        "smallest_full_samples_eta_1":m,"epsilon":str(eps),
        "random_cutoff":{"eta":str(eta),"expected_full_samples_H0":str(C),
                         "prob_low_and_no_proof_H1":str(lam)}}

def obstruction():
    f=FIXED[0];k,d,t=(f[i] for i in ('k','d','t'))
    C=fcols(**f)
    tri=next(z for z in combinations(range(k),3) if rank([C[i] for i in z])<3)
    required=Fraction(comb(d,3),comb(k,3))
    check(required>0 and rank([C[i] for i in tri])==2)
    return {"initial_fixture":"31-track, five-bit, three-moment","dependent_triple":tri,
            "moment_required":str(required),"moment_any_full_rank_support":"0",
            "exact_feasibility":"impossible, independently of numeric optimiser"}

def affine_fixture():
    # Alternative explicit comparison, not a replacement of the failed 31-track test.
    m=4;k=1<<m;d=m+1
    C=tuple((1<<m)|a for a in range(k))
    def normal(S):
        p,*v=S
        base={0}
        for t in v:
            w=p^t
            if w in base:return False
            base|={x^w for x in base}
        return True
    tot=0;counts=Counter()
    for F in combinations(range(k),d):
        one=normal(F);two=rank([C[x] for x in F])==d
        check(one==two,F)
        if not one:continue
        tot+=1
        counts.update(combinations(F,3))
    v,=set(counts.values())
    check(len(counts)==comb(k,3) and Fraction(v,tot)==Fraction(comb(d,3),comb(k,3)))
    return {"k":k,"d":d,"memory":d,"support_worlds":tot,
            "triple_probability":str(Fraction(v,tot)),
            "complete_sphere_lower":(sum(comb(k,j) for j in range(d//2+1))-1).bit_length()}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--construct',action='store_true')
    p.add_argument('--certificate',default='moment_certificate.json')
    args=p.parse_args(); dest=Path(args.certificate)
    if args.construct:
        obj=[create_witness(FIXED[1])]
        dest.write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
    w=json.loads(dest.read_text())
    check(len(w)==1)
    print(json.dumps({"certificates":[verify_witness(i) for i in w],
       "predeclared_infeasible_fixture":obstruction(),"supplementary_affine_fixture":affine_fixture(),
       "large_analytic_panel":growth(),"calibration":calibration()},indent=2,sort_keys=True))

