from itertools import combinations
import json
m=7
N=1<<m
def space(a,b):return tuple(sorted((0,a,b,a^b)))
def center(x):
    y=0
    for i in range(m):
        if x>>i&1: y^=i+1
    return x^(1<<(y-1) if y else 0)
of={space(a,b) for a,b in combinations(range(1,N),2)}
planes={w for w in of if max(v.bit_count() for v in w)>=3}
assert set().union(*(set(w) for w in planes))==set(range(N))
ball={x for x in range(N) if center(x)==0}
assert len(ball)==8
max_candidates=0;t=0;distinct=0
for w in planes:
    checked=set()
    for y in range(N):
        cos=frozenset(y^i for i in w)
        if cos in checked: continue
        checked.add(cos)
        P=cos&ball
        assert len(P)<=2
        max_candidates=max(max_candidates,len(P))
        if len(P)==2:
            a,b=P
            j=(a^b)&-(a^b)
            assert len({i&j for i in P})==2
            distinct+=1
        t+=1
corner=space(3,12)
assert corner in planes
def intersect(c,y):
    return {x for x in range(N) if center(x)==c and (x^y) in corner}
cl=[c for c in range(N) if center(c)==c]
for c in cl:
    p=intersect(c,c^1);q=intersect(c,c^4)
    assert p=={c^1,c^2} and q=={c^4,c^8}
    assert all(len({x>>i&1 for x in p})!=2 or len({x>>i&1 for x in q})!=2
               for i in range(m))
kernel=space(1,2)
assert all(len(set(kernel)&set(w))<=2 for w in planes)
kern3=set()
for a,b,c in combinations(range(1,N),3):
    ab=space(a,b)
    if c in ab: continue
    k=tuple(sorted((*ab,*(x^c for x in ab))))
    kern3.add(k)
for k in kern3:
    hx=next(x for x in k if x.bit_count()>=3)
    u=next(x for x in k if x and x!=hx)
    assert space(hx,u) in planes
assert len(cl)==16 and all(sum(center(x)==c for x in range(N))==8 for c in cl)
print(json.dumps({'full_rank2_menu_m7_count':len(planes),'all_binary_rank2_planes':len(of),
 'm7_adaptive_archive_K0_K1_K2':[7,4,0],'m7_linear_archive_K0_K1_K2':[7,5,0],
 'm7_K1_fixed_address_before_Y_archive':5,'coordinate_rank2_K1_archive':1,
 'one_ball_affine_cosets_checked':t,'two_candidate_queries_verified':distinct,
 'translated_fixed_address_negative_controls':len(cl),'rank3_linear_kernels_checked':len(kern3),
 'max_late_affine_candidates':max_candidates},indent=2))
