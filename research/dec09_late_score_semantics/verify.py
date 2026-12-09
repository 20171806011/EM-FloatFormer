"""Enumerate whole response signatures, and verify each candidate cache statistic."""
from itertools import product
from math import comb

def signature(xs,B,add):
    m=len(xs)
    out=[]
    for j in range(m):
        for t in range(-B-1,B+2):
            s=list(xs)
            s[j]=t+(xs[j] if add else 0)
            out.append(max(range(m),key=lambda i:(s[i],-i)))
    return tuple(out)

def expected(xs,add):
    if add:
        return tuple(x-min(xs) for x in xs)
    order=sorted(range(len(xs)),key=lambda i:(-xs[i],i))
    return tuple((i,xs[i]) for i in order[:2])

def run():
    states=cases=0
    for m in range(2,7):
        for B in range(5):
            cases+=1; states+=(B+1)**m
            by_mode=[]
            for add in (False,True):
                pairs={}; inverse={}
                for xs in product(range(B+1),repeat=m):
                    k=expected(xs,add);v=signature(xs,B,add)
                    assert pairs.setdefault(k,v)==v
                    assert inverse.setdefault(v,k)==k
                count=(B+1)**m-B**m if add else 1+m*B+comb(m,2)*B*B
                assert len(pairs)==len(inverse)==count
                by_mode.append([signature(xs,B,add) for xs in product(range(B+1),repeat=m)])
            assert len(set(zip(*by_mode))) == (B+1)**m
    m,B=32,255
    for method,c in [('replacement',1+m*B+comb(m,2)*B*B),('additive',(B+1)**m-B**m),('either',(B+1)**m)]:
        print(method,c,(c-1).bit_length())
    print(f'{cases} parameter cases; {states} vectors with both full signatures')
if __name__=='__main__': run()
