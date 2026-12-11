from itertools import combinations,product

pairs=tuple(combinations(range(4),2))
states=range(0,16,2) # fix common gauge by setting vertex 0 to zero

def signs(x, i, j):
    return (x>>i ^ x>>j)&1

checks=0
for bits in range(64):
    g=[edge for k,edge in enumerate(pairs) if bits>>k&1]
    code=[[signs(x,i,j) for i,j in g] for x in states]
    lam=[min(sum(signs(x,u,v) for u,v in g) for x in states if signs(x,i,j)) for i,j in pairs]
    bad=set()
    for w in product((-1,0,1),repeat=len(g)):
        e=w.count(-1)
        if e>2:
            continue
        distances=[sum(a!=-1 and a!=b for a,b in zip(w,c)) for c in code]
        for q,(i,j) in enumerate(pairs):
            both=max(min(d for x,d in zip(states,distances) if signs(x,i,j)==v) for v in (0,1))
            if both<=2:
                bad.add((q,e,both))
    for q,e,t in product(range(6),range(3),range(3)):
        seen=any((q,ee,tt) in bad for ee in range(e+1) for tt in range(t+1))
        assert seen==(lam[q]<=2*t+e)
        checks+=1
print(f"{checks} exhaustive finite threshold checks over 64 graphs")
