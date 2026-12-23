from math import comb,log2,sqrt
import json
out=[]
for n in (16,32,64,128):
    w=n//4;q=.25
    mass=comb(n,w)*q**w*(1-q)**(n-w)
    exact=-log2(comb(n,w))-w*log2(q)-(n-w)*log2(1-q)
    hell=-2*log2(sqrt(mass))
    assert abs(exact-hell)<1e-9
    out.append({"n":n,"kl":round(exact,6),"renyi_half_matches":True})
print(json.dumps(out,separators=(",",":")))
