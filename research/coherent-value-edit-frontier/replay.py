"""Standard-library exact checks. No trigonometric tolerances in decision tests."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
import json

def cdist(n,a,b):
    return min(abs(a-b),n-abs(a-b))
def diameters(n):
    # Compute every cell diameter directly, including non-arcs.
    out=[0]*(1<<n)
    for mask in range(1,len(out)):
        la=mask&-mask
        a=la.bit_length()-1
        rest=mask^la
        out[mask]=max([out[rest]]+[cdist(n,a,j) for j in range(n) if rest>>j&1])
    return out
def exact_cover(n,k,ds):
    full=(1<<n)-1
    @cache
    def opt(mask):
        if ds[mask]<=k: return 1 if mask else 0
        l=mask&-mask
        # Enumerate all sets of a partition that may contain the least
        # yet-unassigned point; neither consecutive sets nor balance assumed.
        s=mask^l
        best=n
        while True:
            block=s|l
            if ds[block]<=k:best=min(best,1+opt(mask^block))
            if s==0:break
            s=(s-1)&(mask^l)
        return best
    return opt(full)
def pd(z):return sum(t*t for t in z)
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def rational_checks():
    a=(F(3),F(0))
    phases={(F(1),F(0)),(F(-1),F(0)),(F(0),F(1)),(F(0),F(-1))}
    for (x,y) in [(3,4),(4,3)]:
        for s in (-1,1):
            for t in (-1,1):
                phases.add((F(s*x,5),F(t*y,5)))
    c=Counter()
    for u in phases:
        background=tuple(e/2 for e in sub(u,a))
        assert pd(background)<pd(a)
        for slot in range(3):
            record=[background]*3
            record[slot]=a
            assert pd(add(record[0],add(*record[1:])))==1
            assert [j for j,z in enumerate(record) if pd(z)==max(map(pd,record))]==[slot]
            for v in phases|{(F(0),F(0))}:
                edited=list(record);edited[slot]=add(a,v)
                # Explicit replacement of a full window, not replacement of the output.
                ans=pd(add(edited[0],add(*edited[1:])))
                assert ans==1+pd(v)+2*dot(u,v)
                c["exact_window_changes_and_shams"]+=1
        for w in phases:
            for v in phases:
                dif=pd(add(u,v))-pd(add(w,v))
                assert dif==2*dot(sub(u,w),v)
                assert dif*dif<=4*pd(sub(u,w))*pd(v)
                c["exact_pair_response_bounds"]+=1
            wv=sub(u,w)
            if pd(wv):
                k=F(3,7)
                v=tuple(k*x for x in wv)
                dif=pd(add(u,v))-pd(add(w,v))
                assert dif*dif==4*pd(sub(u,w))*pd(v)
                c["collinear_sharpness_cases"]+=1
    return dict(sorted(c.items()))
def main():
    cases=0;mask_count=0;table={};frontiers=0;finite={}
    for n in range(2,13):
        ds=diameters(n);mask_count+=len(ds)
        row=[]
        for k in range(n//2+1):
            opt=exact_cover(n,k,ds);row.append(opt);cases+=1
            expected=1 if 2*k+2>n else (n+k)//(k+1)
            assert opt==expected
            largest=max(b.bit_count() for b in range(1<<n) if ds[b]<=k)
            assert largest==(n if opt==1 else k+1)
        table[str(n)]=row
        r=[]
        for m in range(1,n+2):
            k=next(k for k,v in enumerate(row) if v<=m)
            expected=(n//2 if m==1 else (n+m-1)//m-1)
            assert k==expected
            r.append(k);frontiers+=1
        finite[str(n)]=r
    print(json.dumps({"source":"exact synthetic coherent value replacement",
       "distance_unit":"chord step k; optimal power error is 2*R*d*sin(pi*k/N)",
       "mask_count_including_empties":mask_count,"cover_optima_checked":cases,
       "cache_alphabet_frontiers_checked":frontiers,
       "threshold_k_to_minimum_messages":table,"messages_1_through_N_plus_1_to_optimal_k":finite,
       "rational_fixture":rational_checks()},sort_keys=True,indent=2))
if __name__=="__main__":main()
