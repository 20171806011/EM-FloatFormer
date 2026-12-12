"""Independent exact rational audits. No optimization or floating-point library."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
import json

HALF, QUARTER = F(1,2), F(1,4)

def channel(q, mu):
    # Rows of joint (tag, truth) masses; entries of mu are centered at 1/2.
    raw = []
    for probs, means in zip(q, mu):
        atoms = [(w*(HALF-m), w*(HALF+m)) for w,m in zip(probs,means)]
        assert all(a > 0 and b > 0 for a,b in atoms)
        assert sum(a for a,b in atoms) == sum(b for a,b in atoms) == HALF
        raw.append(atoms)
    gains = [QUARTER-sum(a*b/(a+b) for a,b in row) for row in raw]
    assert len(set(gains)) == 1
    return raw, gains[0]

def fit(rows, prior=None):
    # Exact Bayes report for any analysis prior, used only as a lower certificate.
    if prior is None:
        prior = [F(1,len(rows))]*len(rows)
    assert sum(prior) == 1 and min(prior) >= 0
    return [sum(w*b for w,(a,b) in zip(prior,col)) /
            sum(w*(a+b) for w,(a,b) in zip(prior,col)) for col in zip(*rows)]

def excess(row, report):
    # Literal Brier bill minus separately optimized informed Brier bill.
    return sum(a*d*d+b*(1-d)**2-a*b/(a+b) for (a,b),d in zip(row,report))

def equalizer(rows):
    report = fit(rows)
    bills = [excess(row,report) for row in rows]
    assert min(bills) == max(bills)
    return bills[0]

def solve(matrix, target):
    """Full-pivot-in-column elimination; rational arithmetic and exact residual check."""
    n=len(target)
    m=[list(map(F,row))+[F(t)] for row,t in zip(matrix,target)]
    for col in range(n):
        p=max(range(col,n),key=lambda i: abs(m[i][col]))
        m[col],m[p]=m[p],m[col]
        v=m[col][col]
        assert v
        m[col]=[x/v for x in m[col]]
        for i in range(n):
            if i != col:
                z=m[i][col]
                m[i]=[x-z*y for x,y in zip(m[i],m[col])]
    ans=[row[-1] for row in m]
    assert all(sum(a*b for a,b in zip(row,ans)) == t for row,t in zip(matrix,target))
    return ans

def calibration(k, t, signs):
    # Solve the three *raw moment* conditions, not the two-variable correction formula.
    f=[-QUARTER,QUARTER]+[F(0)]*(k-2)
    h=t/4
    target=[F(1),F(0),F(1,8*k)+h*h]
    q, mu=[],[]
    for sig in signs:
        row=[x+h*s for x,s in zip(f,sig)]
        ops=[[F(1)]*k,row,[y*y for y in row]]
        rhs=[b-sum(line[3:],F(0))/k for line,b in zip(ops,target)]
        weights=solve([line[:3] for line in ops],rhs)+[F(1,k)]*(k-3)
        assert max(abs(p-F(1,k)) for p in weights)<=40*t
        q.append(weights);mu.append(row)
    raw,U=channel(q,mu)
    assert U==target[-1]
    # Check a positive balancing prior independently of any separation argument.
    mat=[[w*s for w,s in zip(col,sg)] for col,sg in zip(zip(*q),zip(*signs))]
    prior=solve(mat+[[1]*(k+1)], [0]*k+[1])
    assert min(prior)>0
    report=[x+HALF for x in f]
    assert fit(raw,prior)==report
    assert all(excess(row,report)==h*h for row in raw)
    contrast=max(max(col)/min(col) for col in zip(*q))
    return raw,report,h,contrast

def witness_audit():
    stats=Counter(); sample=None
    for k in range(3,21):
        signs=[[1]*k]+[[1 if i==j else -1 for j in range(k)] for i in range(k)]
        for t in (F(1,4000*k*k),F(1,400000*k*k)):
            raw,center,h,r=calibration(k,t,signs)
            eps=h*h*(1-F(1,4*k**4))
            stride=h/(2*k**3)
            assert 0<eps<h*h
            largest=F(0)
            for i in range(k+1):
                direction=([-1]*k if i==0 else [2-k if j==i-1 else 1 for j in range(k)])
                d=[a+stride*b for a,b in zip(center,direction)]
                assert all(0<=x<=1 for x in d)
                for j,row in enumerate(raw):
                    if i!=j:
                        b=excess(row,d)
                        assert b<=eps
                        largest=max(b,largest)
                        stats["remaining_row_checks"]+=1
                stats["strict_deletions"]+=1
            if k==3 and t==F(1,4000*k*k):
                sample=dict(k=k,contrast=str(r),threshold=str(eps),
                            all_cost=str(h*h),max_delete_report_excess=str(largest))
            stats["frames"]+=1
    return dict(counts=stats,example=sample)

def regular_audit():
    # Remove the constant column of a power-of-two sign table.
    out=[]
    for k in (3,7,15):
        signs=[[1-2*((i&j).bit_count()%2) for j in range(1,k+1)] for i in range(k+1)]
        assert all(sum(a*b for a,b in zip(x,y))==-1 for x,y in combinations(signs,2))
        t=F(1,4000*k*k)
        raw,center,h,r=calibration(k,t,signs)
        worst_lower=worst_upper=F(0)
        for x,y in combinations(raw,2):
            avg=fit([x,y])
            lo=(excess(x,avg)+excess(y,avg))/2
            fx,fy=fit([x]),fit([y])
            trial=[(a+b)/2 for a,b in zip(fx,fy)]
            hi=max(excess(x,trial),excess(y,trial))
            assert lo<=hi
            worst_lower=max(worst_lower,lo);worst_upper=max(worst_upper,hi)
        low=h*h/worst_upper; high=h*h/worst_lower
        common=F(2*(k-1),k)
        assert common < low <= high <= (r+1)*F(k,k+1)
        out.append(dict(k=k,contrast_ceiling_ppm=(r*10**6).__ceil__(),
                        factor_floor_ppm=(low*10**6).__floor__(),
                        factor_ceiling_ppm=(high*10**6).__ceil__(),
                        identical_row_factor=str(common),right_limit=str(F(2*k,k+1))))
    return out

def symmetric(k,r,amp=QUARTER):
    w=F(r,r+k-1);v=F(1,r+k-1)
    q=[[w if i==j else v for j in range(k)] for i in range(k)]
    mu=[[amp*(int(i==j)-w) for j in range(k)] for i in range(k)]
    return channel(q,mu)

def spectrum_audit():
    stats=Counter();edge=[]
    for k in range(2,9):
        for r in (1,2,7,100,100000):
            rows,U=symmetric(k,r)
            by_size={}
            for m in range(1,k+1):
                for group in combinations(rows,m):
                    D=equalizer(group)
                    assert D==F(r*(m-1),16*(r+k-1)*(r+m-1))
                    by_size[m]=D
                    stats["equalized_subsets"]+=1
            assert by_size[k]==U
            ratio=U/by_size[2]
            assert ratio==F((k-1)*(r+1),r+k-1)
            assert ratio<=min(k-1,F((r+1)*(k-1),k))
            if k==8:
                edge.append(dict(k=k,contrast=r,ratio=str(ratio)))
            stats["models"]+=1
    return dict(counts=stats,examples=edge)

def binary_audit():
    # Same U. Opposite orientations expose the constant table as optimal.
    s=F(1,10)
    tvals=[F(1,3),F(1,2),F(1),F(2),F(3)]
    q,mu=[],[]
    for t in tvals:
        p=t*t/(1+t*t)
        q.append([p,1-p])
        mu.append([s/t,-s*t])
    raw,U=channel(q,mu)
    ends=[raw[0],raw[-1]]
    e=equalizer(ends)
    assert max(excess(row,fit(ends)) for row in raw)==e<U
    flipped,_=channel(q,[[-a,-b] for a,b in mu])
    cnt=0
    for x,y in product(raw,flipped):
        a=x[0][1]-x[0][0]
        b=y[0][0]-y[0][1]
        g=fit([x,y],[b/(a+b),a/(a+b)])
        assert g==[HALF,HALF] and excess(x,g)==excess(y,g)==U
        cnt+=1
    return dict(common_orientation_radius=str(e),opposite_orientation_radius=str(U),
                opposite_pairs=cnt)

def contrast_audit():
    # Nonuniform analysis priors. The posterior table here need not have equal free saving.
    # Exercise the per-column harmonic proof directly, including tight endpoints.
    stats=Counter()
    for r in (1,2,4,10,100):
        for q in product(sorted({F(1),F(1+r,2),F(r)}),repeat=3):
            for x in product((-1,0,1),repeat=3):
                for p in ([F(1,3)]*3,[F(1,6),F(1,3),HALF],[F(0),HALF,HALF]):
                    weights=[a*b for a,b in zip(p,q)]
                    mean=sum(w*v for w,v in zip(weights,x))/sum(weights)
                    joint=sum(w*(v-mean)**2 for w,v in zip(weights,x))
                    harm=sum(p[i]*p[j]*q[i]*q[j]*(x[i]-x[j])**2/(q[i]+q[j])
                             for i,j in combinations(range(3),2))
                    assert joint <= (r+1)*harm
                    stats["column_comparisons"]+=1
    return stats

def menu_audit():
    # Both sensors have one common analysis prior, so each fixed price vector
    # has an exact mixed-policy certificate (minimum of average bills).
    rows1,U1=symmetric(4,7)
    # Two opposite calibrated binary rows, each duplicated.
    rows2,U2=channel([[HALF,HALF]]*4,
                     [[F(s,8),F(-s,8)] for s in (1,-1,1,-1)])
    data=[(rows1,U1),(rows2,U2)]
    cnt=groups=0
    for mask in (15,3,5,10,12):
        ids=[i for i in range(4) if mask>>i&1]
        values=[equalizer([rows[i] for i in ids]) for rows,U in data]
        top=F(0)
        for c in product((F(0),U1/2,U2/2,U1,U2,F(1)),repeat=2):
            informed=min([QUARTER]+[QUARTER-U+b for (_,U),b in zip(data,c)])
            common=min([QUARTER]+[QUARTER-U+b+v for (_,U),b,v in zip(data,c,values)])
            assert common-informed <= max(values)
            top=max(top,common-informed)
            cnt+=1
        assert top==max(values)
        groups+=1
    return dict(groups=groups,posted_quotes=cnt)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    print(json.dumps(dict(strict=witness_audit(),regular=regular_audit(),symmetric=spectrum_audit(),
                          binary=binary_audit(),contrast=contrast_audit(),menu=menu_audit()),
                     sort_keys=True,indent=2))
