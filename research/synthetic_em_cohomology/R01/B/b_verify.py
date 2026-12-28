"""Run: python b_verify.py (Python >=3.9, NumPy, SciPy). Emits JSON to stdout."""
import itertools as it, collections as co, math, cmath, json
import numpy as np
from scipy.stats import beta
from b_math import edges,forest,canonical,circulation,sign_certificate
E=edges(4);V=tuple(range(4));SEED=20261228

def classification(ed):
    Eset=set(ed)
    cycles=set()
    for a in range(1<<len(ed)):
        deg=[0]*4
        for idx,(i,j) in enumerate(ed):
            if a>>idx&1:deg[i]^=1;deg[j]^=1
        if not any(deg):cycles.add(a)
    triangles=[sum(1<<i for i,e in enumerate(ed) if set(e)<=set(t))
      for t in it.combinations(V,3) if all(e in Eset for e in it.combinations(t,2))]
    span={0}
    for t in triangles:span|={x^t for x in list(span)}
    assert span<=cycles
    cat="forest" if len(cycles)==1 else ("triangle" if span==cycles else "need_square")
    return cat,len(cycles).bit_length()-1

def combinatorial():
    hist=co.Counter();bybeta=co.Counter();states=set()
    nperm=ngauge=allphase=0
    for mask in range(64):
        ed=[e for k,e in enumerate(E) if mask>>k&1]
        cat,b=classification(ed);hist[cat]+=1;bybeta[b]+=1
        tr,ch=forest(4,ed);assert len(ch)==b
        for p in it.permutations(V):
            renamed=[tuple(sorted([p[i],p[j]])) for i,j in ed]
            assert classification(sorted(renamed))==(cat,b);nperm+=1
        d={e:(i+1)%4 for i,e in enumerate(ed)}
        fixed=canonical(4,d,4)
        for h in it.product(range(4),repeat=4):
            assert canonical(4,{(i,j):(s+h[i]-h[j])%4 for (i,j),s in d.items()},4)==fixed
            ngauge+=1
        for v in it.product(range(4),repeat=len(ed)):
            d=dict(zip(ed,v));states.add((mask,canonical(4,d,4)));allphase+=1
    out={}
    for q in [2,4,8,16,256]:
        k=sum(count*q**b for b,count in bybeta.items())
        out[str(q)]={"states":k,"bits":(k-1).bit_length(),"bytes_fixed":((k-1).bit_length()+7)//8}
    assert len(states)==out["4"]["states"] and allphase==5**6
    return dict(classes=dict(hist),beta_histogram=dict(bybeta),mask_count=64,permutations=nperm,
                gauge_checks=ngauge,phase_assignments=allphase,unique_q4_states=len(states),conditional_ledger=out)

def controls():
    ed=((0,1),(1,2),(2,3),(0,3));n=nrev=0;tuples=[]
    for s in [-1,1]:
        for t in it.product(range(4),repeat=3):
            d=dict(zip(ed[:3],t));d[ed[3]]=(sum(t)-s)%4
            assert circulation(d,V,4)==s%4
            assert circulation(d,tuple(reversed(V)),4)==(-s)%4;nrev+=1
            r=canonical(4,d,4);tuples.append((tuple(d[e] for e in ed),r,s));n+=1
    assert len({r for _,r,_ in tuples})==2
    bayes={}
    for take in it.combinations(range(4),3):
        counts={}
        for x,r,s in tuples:counts.setdefault(tuple(x[i] for i in take),co.Counter())[s]+=1
        bayes[str(take)]=sum(max(c.values()) for c in counts.values())
    assert set(bayes.values())=={n//2}
    assert all(len({s for _,a,s in tuples if a==r})==1 for r in set(a for _,a,s in tuples))
    # orientation product cancellation, independent of weak chord magnitude
    maxerr=0.; trials=0
    for c in [1.,1e-4,1e-50]:
        for a,b in it.product(range(8),repeat=2):
            z=c*cmath.exp(1j*a*math.pi/4);u=z/abs(z)
            outer=cmath.exp(1j*b*math.pi/4)
            tri1=outer*u.conjugate();tri2=u
            maxerr=max(maxerr,abs(tri1*tri2-outer));trials+=1
    # a distinct estimate of the same unknown chord in the two triangles does not cancel
    assert abs(((1j).conjugate()*(-1j))-(-1))<1e-14
    # Weak-edge PSD collision: conjugate oriented square phases +/-pi/2, same midpoint
    G=np.eye(4,dtype=complex)
    for i,j in ed[:3]:G[i,j]=G[j,i]=.125
    low=[]
    for w in [1e-1,1e-3,1e-6]:
        X=G.copy();X[0,3]=1j*w;X[3,0]=-1j*w;Y=X.conj()
        assert np.max(abs(X-G))==w and np.max(abs(Y-G))==w
        low.append(float(np.linalg.eigvalsh(X)[0]))
        assert low[-1]>.5
    assert sign_certificate([1,None,1,1],[0]*4)==0
    assert sign_certificate([1,0,1,1],[0]*4)==0
    assert sign_certificate([1,-1,1,1],[0]*4)==0
    assert sign_certificate([1,1j,1,1],[0]*4)==1
    return dict(total_square_points=n,conjugate_pairs=n//2,triangle_only_Bayes_correct=n//2,
         omit_any_one_edge_Bayes_correct=bayes,direct_cycle_correct=n,
         one_bit_derived_correct=n,reverse_orientation_checks=nrev,shared_chord_cases=trials,
         max_shared_chord_error=maxerr,independent_chord_counterexample_angle_over_pi=1,
         midpoint_witness_min_eigenvalues=low,edgecase_tests=4)

def interval(x,n):
    if not n:return None
    return [0. if x==0 else float(beta.ppf(.025,x,n-x+1)),
            1. if x==n else float(beta.ppf(.975,x+1,n-x))]
def desc(x,n):
    return {"num":x,"den":n,"parentwise_CP95":interval(x,n)}

def noise():
    out=[];a=.05;m=6;alpha=.05;parents=1024
    ei=[E.index(e) for e in [(0,1),(1,2),(2,3),(0,3)]]
    for j,(h,weak) in enumerate(it.product([16,64,256],[False,True])):
        # Generate mean over h iid PSD perturbations exactly via binomial suff. statistics.
        rng=np.random.default_rng(SEED+j)
        base=np.zeros(m,complex);base[ei[:3]]=.12
        base[ei[-1]]=(.012 if weak else .12)*np.exp(-.6j)
        # Each single PSD draw has offdiag |z|<=.12+sqrt(2)*a<.191; diag=1.
        assert 3*(.12+2**.5*a)<1
        err=a*((2*rng.binomial(h,.5,(parents,m))/h-1)+1j*(2*rng.binomial(h,.5,(parents,m))/h-1))
        eta=2*a*math.sqrt(math.log(4*m/alpha)/h)
        for rep in [1,4]:
            admitted=wrong=violated=0;errors=[];rejected=[]
            for i in range(parents):
                v=base+err[i]
                seq=[v[k] for k in ei[:3]]+[v[ei[-1]].conjugate()]
                decision=sign_certificate(seq,[eta]*4)
                assert sign_certificate([x.conjugate() for x in seq],[eta]*4)==-decision
                if decision==0:rejected.append(i)
                else:admitted+=1
                if decision==-1:wrong+=1;errors.append(i)
                if np.max(abs(err[i]))>eta:violated+=1
            out.append(dict(seed=SEED+j,independent_parent_count=parents,labelled_objects=2*parents,
               effective_independent_matrices=h,duplicate_count=rep,nominal_matrices=h*rep,
               edge="weak" if weak else "strong",eta=eta,
               coverage=desc(admitted,parents),conditional_error=desc(wrong,admitted),
               rejection=desc(parents-admitted,parents),band_failure=desc(violated,parents),
               error_parent_ids=errors,rejected_parent_ids=rejected))
    return out

if __name__=="__main__":
    print(json.dumps({"spec":"R01-B-v1","seed":SEED,"combinatorial":combinatorial(),
                      "controls":controls(),"noise":noise()},indent=2,sort_keys=True))
