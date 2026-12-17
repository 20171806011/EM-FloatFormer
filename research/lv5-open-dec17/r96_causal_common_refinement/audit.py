import itertools as it, json
def points(r,q):
    return [v for v in it.product(range(q),repeat=r+1)
            if next((a for a in v if a),0)==1]
def dot(a,b,q):
    return sum(x*y for x,y in zip(a,b))%q
def check(r,q,s):
    ps=points(r,q)
    sub=[p for p in ps if not any(p[s+1:])]
    forms=ps
    sub_masks=[sum(1<<i for i,v in enumerate(sub) if dot(f,v,q)==0)
               for f in forms]
    count=0
    for f in forms:
        assert sum(dot(f,p,q)==0 for p in ps)==len(points(r-1,q))
    for arr in it.product(sub_masks, repeat=s):
        a=(1<<len(sub))-1
        for mask in arr:a &= mask
        assert a
        count+=1
    assert len(sub)==sum(q**i for i in range(s+1))
    return {'q':q,'r':r,'branches':s,'labels':len(sub),'histories':count}
# Fano exact transversal check, independent of the incidence recursion.
p=points(2,2)
lines=[sum(1<<i for i,v in enumerate(p) if dot(f,v,2)==0) for f in p]
point_inc=[sum(1<<i for i,L in enumerate(lines) if (L>>j)&1) for j in range(7)]
def full_cover(size):
    masks=[]
    for a,b in it.product(point_inc,repeat=2):
        masks.append(sum(1<<(7*i+j) for i,j in it.product(range(7),repeat=2)
                         if (a>>i)&1 and (b>>j)&1))
    full=(1<<49)-1
    # Minimum cover DP by branch on the least remaining covered history.
    from functools import cache
    over=[[m for m in masks if m>>i&1] for i in range(49)]
    @cache
    def solve(left,k):
        if not left:return True
        if not k or left.bit_count()>9*k:return False
        i=(left&-left).bit_length()-1
        return any(solve(left&~m,k-1) for m in over[i])
    return solve(full,size)
assert not full_cover(6) and full_cover(7)
r94=len({(a,b) for a,b in it.product(range(4),repeat=2)})
r95=len({(u[0],u[1],sum(u)>=2) for u in it.product((0,1),repeat=3)})
assert (r94,r95)==(16,6)
print(json.dumps({'geometries':[check(*t) for t in [(2,2,2),(3,2,3),(3,3,2),(4,2,3)]],
                  'fano_transversal_optimum':7,'r94_r95_signatures':[r94,r95]},indent=2,sort_keys=True))
