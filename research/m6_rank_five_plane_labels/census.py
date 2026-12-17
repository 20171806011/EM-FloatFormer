"""CPU-only independent list/bitset replay, Python 3.10+."""
import collections,itertools,json,functools
X=tuple(range(128))
S=tuple(x for x in X if x.bit_count()<=2)
H=tuple(x for x in X if x.bit_count()>=4)
W=(0,3,125,126)
P=((0,5,9,12),(17,20,24,29),(1,4,16,21),(8,13,25,28),
   (32,41,49,56),(37,44,52,61),(33,36,40,45),(48,53,57,60))
def dot(x,y):return (x&y).bit_count()%2
def lift(ps):return frozenset(w^p for p in ps for w in W)
def short(ps,q):
    p=min(ps)
    return next((r for r in S if all(not dot(q^r,x^p) for x in ps)),None)

def main():
    labels={x:i for i,ps in enumerate(P) for x in lift(ps)}
    assert len(labels)==128 and all(len(lift(ps))==16 for ps in P)
    periods=[d for d in X if all(labels[x^d]==labels[x] for x in X)]
    assert periods==list(W)
    local=sum(short(lift(p),q) is not None for p in P for q in H)
    assert local==512 and labels[9]!=(labels[1]^labels[8]^labels[0])
    captures=[]
    for q in X:
        target=sum(1<<x for x in X if dot(x,q))
        slots=[sum(1<<x for x in X if ((x|(labels[x]<<7))>>i)&1) for i in range(10)]
        @functools.cache
        def check(state,n):
            positives=state&target
            if positives in (0,state):return True
            if not n:return False
            for a in slots:
                u=state&a;v=state^u
                if u and v and check(u,n-1) and check(v,n-1):return True
            return False
        if check((1<<128)-1,3):captures.append(q)
    assert (len(captures),len(set(H)&set(captures)))==(98,34) and 39 not in captures
    cs={min(x^w for w in W) for x in X}
    dirs={tuple(sorted((0,p,r,p^r))) for p,r in itertools.combinations(cs-{0},2)}
    assert len(dirs)==155
    good=sum(all(short(lift(p),q) is not None for q in H) for p in dirs)
    assert good==65
    no_high=[]
    normalized=collections.Counter()
    for z,a,b,c in itertools.product(range(8),repeat=4):
        if z+a+b+c!=7 or not a<=b<=c or not b:continue
        pat=[0]*z+[1]*a+[2]*b+[3]*c
        x=sum((u&1)<<i for i,u in enumerate(pat))
        y=sum((u>>1)<<i for i,u in enumerate(pat))
        forbidden={r^k for r in S for k in (0,x,y,x^y)}
        missing=[q for q in H if q not in forbidden]
        if not missing:no_high.append([z,a,b,c])
        normalized[len(missing)]+=1
    assert not no_high and sum(normalized.values())==23
    ex=[x for x in X if dot(15,x)==dot(4 if x&1 else 2,x)]
    fail=[]
    for i,j in itertools.combinations_with_replacement(range(7),2):
        if any((dot(15,x)!=dot(15,y) and not ((x^y)&((1<<i)|(1<<j)))) for x,y in itertools.combinations(ex,2)):
            fail.append((i,j))
    assert len(fail)==28
    print(json.dumps(dict(normalized_rank5_annihilator_profiles=sum(normalized.values()), local_good_bad_planes=[good,155-good],
       exact_periods=periods, total_local_answers=local, true_global_answerable=len(captures),
       true_global_high_weight_answerable=len(set(H)&set(captures)),
       exact_global_query_masks=captures, pure_control_example_fixed_pairs_failed=len(fail),
       pure_control_example_row_count=len(ex)), indent=2, sort_keys=True))
if __name__=='__main__':main()
