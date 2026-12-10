"""Exact integer cross-check of the local common-report constructions."""
from itertools import product

def chain(eta, m, a, i, j, free=()):
    """Other axes fixed negative, selected path increases (signed relabeling)."""
    starts = (-1,)*len(a)
    worlds, biases = [], []
    p = list(starts)
    bias = m
    for flip in (None, i, j):
        if flip is not None:
            p[flip] = 1
            bias -= 2*max(a[flip]-eta, 0)
        for signs in product((-1,1), repeat=len(free)):
            w = p.copy()
            for k,s in zip(free,signs):
                w[k] = s
            worlds.append(tuple(w))
            biases.append(bias)
    assert all(-m <= b <= m for b in biases)
    for k in range(len(a)):
        centers = [w[k]*a[k]+b for w,b in zip(worlds,biases)]
        assert max(centers)-min(centers) <= 2*eta
    return len(set(worlds))

def search():
    out = [0,0,0,0,0]
    for eta in range(1,7):
        for m in range(eta+1):
            T=eta+m
            for a in product(range(2*T+1),repeat=4):
                s=sum(a)
                if a!=tuple(sorted(a)) or not T<s<=4*T:
                    continue
                if s<=2*T and a[2]<=eta:
                    assert a[0]<=eta and a[1]<=eta
                    out[0]+=1 # all three weaker axes are independently free at b=0
                elif s<=2*T:
                    assert chain(eta,m,a,2,1,(0,))==6
                    out[1]+=1
                elif s<=3*T:
                    assert chain(eta,m,a,0,1)==3
                    out[2]+=1
                else:
                    assert a[0]<=T
                    out[3]+=1
            for x,y,z in product(range(2*T+1),repeat=3):
                if not T<x+y+z<=2*T:
                    continue
                if z>T:
                    assert x+y<T
                else:
                    assert chain(eta,m,(min(x,y),z),0,1)==3
                out[4]+=1
    print("cheap_zero_cube\tcheap_prism\tmoderate_pair\tstrong_edge\tprism_reduction")
    print(*out,sep="\t")

if __name__=="__main__":
    search()
