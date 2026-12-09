"""Exact small verification of threshold revision witnesses."""
from functools import lru_cache

def arr(n,a,b):
    return [0]+[0]*a+[1]*(b-a)+[2]*(n-b)+[2]

def check_range(t,left,count,claimed_ids):
    n=len(t)-2
    right=left+count+1
    if not (0<=left<right<=n+1) or len(claimed_ids)!=count:
        return False,0
    reads=0
    for i in range(left,right+1):
        reads+=1<=i<=n  # No source access for sentinels.
        if i==left and t[i]!=0: return False,reads
        if i==right and t[i]!=2: return False,reads
        if left<i<right and (t[i]!=1 or claimed_ids[i-left-1]!=i+100):
            return False,reads
    return True,reads

def witness_groups(n,q):
    N=(1<<q)-2
    return [(a,min(n-1,a+N-1)) for a in range(1,n,N)]

def check_empty_with_hint(t,a,b):
    n=len(t)-2
    lo,hi=a-1,b+1
    reads=0
    while lo<hi:
        i=(lo+hi+1)//2
        x=t[i]
        reads+=1
        if x==1: return False,reads
        if x==0: lo=i
        else: hi=i-1
    return a<=lo<=b or lo in (0,n),reads

@lru_cache(None)
def tree_best(n,l,u,q):
    # Current set of possible no-change gaps p is [l,u], inclusive.
    if l==u: return int(0<l<n)
    if q==0:return 0
    return max(tree_best(n,l,i-1,q-1)+tree_best(n,i,u,q-1) for i in range(l+1,u+1))

def run():
    tested=0; hint_arms=0; capacities=0
    for n in range(2,17):
        for a in range(n+1):
            for b in range(a,n+1):
                t=arr(n,a,b)
                for p in range(n+1):
                    for k in range(n-p+1):
                        ok,reads=check_range(t,p,k,[i+100 for i in range(p+1,p+1+k)])
                        assert ok==(p==a and k==b-a)
                        if ok:
                            assert reads==k+int(p>0)+int(p+k<n)
                        tested+=1
                for q in range(2,6):
                    groups=witness_groups(n,q)
                    assert len(groups)==(n-2+(1<<q)-2)//((1<<q)-2)
                    res=[check_empty_with_hint(t,*g) for g in groups]
                    assert any(ok for ok,_ in res)==(a==b)
                    assert max(reads for _,reads in res)<=q
                    hint_arms+=len(res)
        for q in range(1,7):
            assert tree_best(n,0,n,q)==min(n-1,(1<<q)-2)
            capacities+=1
    print('range witnesses (honest and omitted changes):',tested)
    print('proposed empty-delta group verifier arms:',hint_arms)
    print('exact decision-tree capacity checks:',capacities)
    print('n=1024 | max source reads | minimal extra bits | minimal witness IDs')
    n=1024
    for q in (2,3,5,8,11):
        c=(n-2+(1<<q)-2)//((1<<q)-2)
        print(n,q,(c-1).bit_length(),c,sep=' | ')

if __name__=='__main__': run()
