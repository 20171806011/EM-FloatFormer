"""Independent rational enumeration of quantized observation laws."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json

S=(-1,1)
STATES=((1,1),(1,-1),(0,1),(0,-1))
def sf(e,r): return (1+e*r)/2

def law(a,b,z,p,*,witness_replayed=False,carried_live_error=False):
    out=Counter({k:F(0) for k in product(S,repeat=3)})
    for (cop,delta),mass in zip(STATES,p):
        for s,e0,e1,ez in product(S,repeat=4):
            s1=s*delta
            x=s*e0
            y=x if cop else s1*(e0 if carried_live_error else e1)
            w=(s if cop and witness_replayed else s1)*ez
            out[x,y,w]+=mass*sf(e0,a)*sf(e1,b)*sf(ez,z)/2
    assert sum(out.values())==1
    return dict(out)

def marginal(out,indices):
    ans=Counter()
    for k,v in out.items():ans[tuple(k[i] for i in indices)]+=v
    return dict(ans)

def moments(out):
    return tuple(sum(k[i]*k[j]*v for k,v in out.items()) for i,j in ((0,1),(0,2),(1,2)))

def recover(a,b,z,u,v,t):
    c=(u-b*b+b/z*(t-v))/(1-b*b)
    d=v/(a*z)
    dc=(t-b*z+b*z*c)/(a*z)
    return ((c+dc)/2,(c-dc)/2,(1-c+d-dc)/2,(1-c-d+dc)/2)

def from_moment(u,v,t):
    return {(x,y,z):(1+u*x*y+v*x*z+t*y*z)/8 for x,y,z in product(S,repeat=3)}

def grid(n):
    for j in range(n+1):
        for k in range(n-j+1):
            for l in range(n-j-k+1):
                yield tuple(F(i,n) for i in (j,k,l,n-j-k-l))

def fact_box():
    fixed=F(1,2)
    p=(F(0),F(0),F(1),F(0)); q=(F(0),F(2,5),F(0),F(3,5))
    p0=law(fixed,fixed,fixed,p);q0=law(fixed,fixed,fixed,q)
    assert marginal(p0,(0,1))==marginal(q0,(0,1))
    assert moments(p0)[0]==F(1,4)==moments(q0)[0] and p0!=q0
    u=(F(1,4),)*4;v=tuple(F(i,32) for i in (13,5,3,11))
    a0=law(fixed,fixed,fixed,u);b0=law(fixed,fixed,fixed,v)
    assert marginal(a0,(0,1))==marginal(b0,(0,1))
    assert marginal(a0,(0,2))==marginal(b0,(0,2))
    assert marginal(a0,(1,2))!=marginal(b0,(1,2))
    alias=tuple(F(i,32) for i in (11,7,5,9))
    af=law(fixed,F(1),F(1),u);bf=law(fixed,F(1),F(1),alias)
    assert af==bf and u!=alias
    cp=(F(1),F(0),F(0),F(0));cm=(F(0),F(1),F(0),F(0))
    assert law(fixed,fixed,fixed,cp,witness_replayed=True)==law(fixed,fixed,fixed,cm,witness_replayed=True)
    assert law(fixed,fixed,fixed,cp)==law(fixed,fixed,fixed,p,carried_live_error=True)
    for x,y,w in product(S,repeat=3):
        assert law(fixed,fixed,fixed,p)[x,y,w]>0
        assert law(fixed,fixed,fixed,(F(0),F(0),F(0),F(1)))[x,y,w]>0
    # At u=1/4, the copy rate in [0,2/5] is sharp and both extremes
    # include physical non-drift mass anywhere allowed by the same two bits.
    n=0
    for k in (F(0),F(1,4),F(1,2),F(3,4),F(1)):
        for i in range(65):
            m=-k+(1+k)*F(i,64)
            lo=max(F(0),(m-k)/(1-k)) if k<1 else F(0)
            hi=min(F(1),(m+k)/(1+k))
            for c in (lo,hi,(lo+hi)/2):
                d=F(0) if k==0 else (m-c)/k
                pp=(c/2,c/2,(1-c+d)/2,(1-c-d)/2)
                assert all(v>=0 for v in pp) and sum(pp)==1
                assert moments(law(F(1),k,F(1),pp))[0]==m
                n+=1
    nt=0
    for a,b,z in product((F(1,4),F(1,2),F(3,4),F(1)),(F(0),F(1,4),F(1,2),F(3,4)),
                         (F(1,4),F(1,2),F(3,4),F(1))):
        for r in grid(6):
            o=law(a,b,z,r)
            assert from_moment(*moments(o))==o
            assert recover(a,b,z,*moments(o))==r
            nt+=1
    names=lambda seq:list(map(str,seq))
    obj={'independent_full_law_inversions':nt,'sharp_two_bit_interval_constructions':n,
         'order':['copy_same','copy_changed','live_same','live_changed'],
         'same_XY_unseen_worlds':{'population_1':names(p),'population_2':names(q),'mXY':str(moments(p0)[0]),
              'four_cell_law':{str(k):str(w) for k,w in marginal(p0,(0,1)).items()}},
         'xy_xz_only':{'population_1':names(u),'population_2':names(v),
                        'three_moments_1':names(moments(a0)),'three_moments_2':names(moments(b0))},
         'perfect_candidate_and_witness_identical_all_8_cells':{
            'population_1':names(u),'population_2':names(alias),
            'three_moments':names(moments(af)),'triple_law':{str(k):str(w) for k,w in af.items()}},
         'shared_error_fresh_equals_literal_copy':True,'copied_witness_cannot_see_state_change':True,
         'all_8_cells_possible_for_both_fresh_state_classes':True}
    print(json.dumps(obj,sort_keys=True))

if __name__=='__main__': fact_box()
