"""Independent check of the explicit encoders at the circular outlier boundary."""
from itertools import combinations_with_replacement,product

def ball(m,x,e):
    return {(x+j)%m for j in range(-e,e+1)}

def run():
    n=cells=0
    for e in range(1,7):
        M=6*e
        allowed=range(M)
        old=[{a,a+2*e} for a in range(2*e)]+[{a+4*e} for a in range(2*e)]
        ball_e=[ball(M,z,e) for z in allowed]
        ball_2e=[ball(M,z,2*e) for z in allowed]
        if e==1:
            starts={0,3}
        else:
            starts={0,2*e+1,4*e+2}|set(range(3,2*e))
        assert len(starts)==2*e and {z%(2*e) for z in starts}==set(range(2*e))
        accepted=[{(s+i)%M for i in range(4*e+1)} for s in starts]
        cosets=[{a,a+2*e,a+4*e} for a in range(2*e)]
        assert all(sum(V<=A for V in cosets)==1 for A in accepted)
        assert all(any(B<=A for A in accepted) for B in ball_e)
        for o in combinations_with_replacement(allowed,3):
            V={y for y in allowed if sum(z in ball_e[y] for z in o)>=2}
            if not V:continue
            n+=1
            good=[z for z in allowed if V<=ball_e[z]]
            if good:
                z=good[0]
            else:
                u=min(V)
                assert V=={u,u+2*e,u+4*e}
                z=(u+e)%M
            for A in old:
                a=min(A)
                S={(x+y)%M for x,y in product(A,V)}
                assert S<=ball_2e[(a+z+e)%M]
                cells+=1
            assert any(V<=A for A in accepted)
        for a in range(2*e):
            V={a,a+2*e,a+4*e}
            for off in allowed:
                union=V|{(v+off)%M for v in V}
                assert any(union<=b for b in ball_2e)==(off%(2*e)==0)
        assert len({frozenset((a+y)%M for a,y in product({0,2*e},B)) for B in ball_e})==M
    print(n,'feasible unordered triple transcripts,',cells,'old-cell × transcript checks (e=1…6)')
if __name__=='__main__': run()
