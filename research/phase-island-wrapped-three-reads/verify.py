from itertools import combinations_with_replacement

def radius2(N, centers, w):
    # Doubled ticks include exact arc endpoints + midpoint of every grid cell.
    circumference=2*N
    good=[x for x in range(circumference) if sum(
        min((x-2*c)%circumference,(2*c-x)%circumference)<=2*w for c in centers)>=2]
    if not good:
        return None
    if len(good)==circumference:
        return N # twice the radius in original ticks
    gap=max(b-a for a,b in zip(good,good[1:]+[good[0]+circumference]))
    # A positive complement gap has two exact (even) endpoint ticks.
    assert gap>=2 and gap%2==0
    return N-gap//2

count=0
for N in (12,24,36):
    # By rotation one report may be set to zero without changing risk.
    for w in range(N//2+1):
        vals=[]
        for a,b in combinations_with_replacement(range(N),2):
            r=radius2(N,(0,a,b),w)
            if r is not None:
                vals.append(r)
            count+=1
        want=2*w if 6*w<N else min(N,2*w+N//3)
        assert max(vals)==want
        assert radius2(N,(0,0,0) if 6*w<N else (0,N//3,2*N//3),w)==want
print(f"{count} exact continuous-arc transcript checks across three rational grids")
