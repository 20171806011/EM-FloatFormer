"""Check that five common cutoff candidates are impossible at the pinned panel."""
from itertools import combinations

def feasible(amplitudes,cutoffs,eta=100):
    # Output variables y[0:n], bias variables b[n:n+k].
    # Constraint v-u <= c is an edge u -> v of weight c.
    n=len(amplitudes)
    edges=[(i+1,i,0) for i in range(n-1)]
    for j,k in enumerate(cutoffs):
        for i,a in enumerate(amplitudes):
            s=-1 if i<k else 1
            edges += [(n+j,i,s*a+eta),(i,n+j,-s*a+eta)]
    d=[0]*(n+len(cutoffs))
    for _ in d:
        changed=False
        for u,v,w in edges:
            if d[v]>d[u]+w:
                d[v]=d[u]+w
                changed=True
        if not changed:
            return True
    return False

def masks(a,k):
    return sum(feasible(a,c) for c in combinations(range(7),k))

if __name__=="__main__":
    print("high_rank\tfive_compatible_sets\tfour_compatible_sets")
    for j in range(6):
        a=[126]*6
        a[j]=151
        f,s=masks(a,5),masks(a,4)
        assert f==0 and s>0
        print(j,f,s,sep="\t")
    all_equal=masks([126]*6,5)
    assert all_equal>0
    print("all_equal",all_equal,masks([126]*6,4),sep="\t")

    print("heavy_rank_two_protocol\tthree_compatible_sets\ttwo_compatible_sets")
    for j in range(6):
        a=[151]*6
        a[j]=201
        f,s=masks(a,3),masks(a,2)
        assert f==0 and s>0
        print(j,f,s,sep="\t")
