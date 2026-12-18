from math import comb,log2
import json
a=.75
def replay(n,w):
    h=log2(comb(n,w))
    g=0.
    for k in range(n+1):
        t=0.
        for j in range(max(0,w-n+k),min(w,k)+1):
            v=comb(n-k,w-j)/comb(n,w)
            t-=comb(k,j)*v*log2(v)
        g+=comb(n,k)*a**k*(1-a)**(n-k)*t
    f=g-a*h
    return {"n":n,"slack":round(f,6),"centered":round(f-a/2*log2(n),6)}
out=[replay(n,n//4) for n in (16,32,64,128)]
assert all(i["slack"]>0 and abs(i["centered"])<2 for i in out)
print(json.dumps(out,separators=(",",":")))
