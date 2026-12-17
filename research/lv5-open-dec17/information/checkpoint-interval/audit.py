#!/usr/bin/env python3
from itertools import product,combinations
from json import dumps

def dp(g,r):
    d=[0]
    for h in range(len(g)):
        d.append(max([d[h]]+[d[j]+min(r[j],sum(g[j:h+1])) for j in range(h+1)]))
    return d[-1],[b-a for a,b in zip(d,d[1:])]

def interval_packings(n):
    if n<=0:
        yield (); return
    for prefix in interval_packings(n-1):
        yield prefix
    for j in range(n):
        for prefix in interval_packings(j):
            yield prefix+((j,n-1),)

def counts(n,B):
    if n==1:
        yield (B,);return
    for k in range(B+1):
        for tail in counts(n-1,B-k):yield (k,)+tail

def check(g,r):
    B,w=dp(g,r)
    req={(j,h):min(r[j],sum(g[j:h+1])) for j in range(len(g)) for h in range(j,len(g))}
    exact=max(sum(req[i] for i in p) for p in interval_packings(len(g)))
    assert exact==B
    okay=lambda v: all(sum(v[j:h+1])>=k for (j,h),k in req.items())
    assert okay(w)
    smaller=sum(1 for b in range(B) for v in counts(len(g),b) if okay(v))
    assert smaller==0
    col=[h for h,k in enumerate(g) for _ in range(k)]
    ix=[h for h,k in enumerate(w) for _ in range(k)]
    masks_checked=0
    for j in range(len(g)):
        old=[k for k in range(len(col)) if col[k]>=j]
        for k in range(min(r[j],len(old))+1):
            for U in combinations(old,k):
                matched=set()
                for c in U:
                    row=next(i for i,level in enumerate(ix) if i not in matched and j<=level<=col[c])
                    matched.add(row)
                assert len(matched)==len(U)
                masks_checked+=1
    return masks_checked

Q=11
def dot(A,x):return [sum(a*b for a,b in zip(row,x))%Q for row in A]

def linear_solve(A,b,n):
    Z=[list(u)+[v] for u,v in zip(A,b)]
    for j in range(n):
        i=next(i for i in range(j,len(Z)) if Z[i][j]%Q)
        Z[j],Z[i]=Z[i],Z[j]
        z=pow(Z[j][j],-1,Q)
        Z[j]=[v*z%Q for v in Z[j]]
        for k in range(len(Z)):
            if k!=j:
                z=Z[k][j]
                Z[k]=[(u-z*v)%Q for u,v in zip(Z[k],Z[j])]
    assert all(z[-1]==0 for z in Z[n:])
    return [Z[i][-1] for i in range(n)]

def explicit():
    levels=[0,1,1,2,2]
    H=[[1]*7,
       [0]+[x for x in range(2,8)],
       [0]+[x*x%Q for x in range(2,8)],
       [0]*4+[1,1,1],
       [0]*4+[5,6,7]]
    trials=0
    for phase in range(5):
        word=[(k+phase)**3%Q for k in range(1,12)]
        old=word[:7]
        M=dot(H,old)
        for j,(D,r) in enumerate([(7,3),(8,1),(11,2)]):
            ix=[h for h,v in enumerate(levels) if v>=j]
            candidates=list(range(D-7,D))
            A=[H[i] for i in ix]
            for n in range(r+1):
                for missing in combinations(candidates,n):
                    old_erase=[c for c in missing if c<7]
                    known_old=[old[c] if c in candidates and c not in missing else 0 for c in range(7)]
                    b=[(M[i]-v)%Q for i,v in zip(ix,dot(A,known_old))]
                    ans=linear_solve([[row[c] for c in old_erase] for row in A],b,len(old_erase))
                    result=dict(zip(old_erase,ans))
                    # Appended payloads copied at their own arrival; no old cache.
                    appended={c:word[c] for c in range(7,D)}
                    for c in candidates:
                        if c>=7:result[c]=appended[c]
                        elif c not in missing:result[c]=known_old[c]
                    assert [result[c] for c in candidates]==word[D-7:D]
                    trials+=1
    return trials

if __name__=="__main__":
    profile_count=match=0
    for n in (1,2,3):
        for g in product(range(3),repeat=n):
            for r in product(range(4),repeat=n):
                match+=check(g,r)
                profile_count+=1
    assert dp((1,3,3),(3,1,2))==(5,[1,2,2])
    print(dumps({"unequal_and_boundary_profiles":profile_count,"old_erasure_matching_tests":match,
        "explicit_GF11_full_window_recoveries":explicit(),"three_date_width":5,"naive_singletons":4,
        "full_raw_old_width":7},indent=2))
