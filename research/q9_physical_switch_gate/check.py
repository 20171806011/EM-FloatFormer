#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
from gate import decide, dump, normalize, position_row


def strf(x):
    return str(F(x))


def row(i, w, g, v):
    return {"id":str(i),"share":list(map(strf,w)),"gain":list(map(strf,g)),"trend":list(map(strf,v))}


opposed={"radii":["1/2","0"],"rows":[
    position_row("a",["2/5","3/5"],[0,0],[1,0],[["4/5","4/5"],[-9,9]]),
    position_row("b",["2/5","3/5"],[1,0],[0,0],[["1/10","1/4"],[-9,9]])]}
known=position_row("known",["3/4","3/4"],[0,0],[1,0],[["11/20","11/20"],[-9,9]])
missing={"radii":[0,0],"rows":[known,
    position_row("late",["1/4","1/4"],[0,0],[1,0],[["1/10","2/5"],[-9,9]])]}
unknown_tie={"radii":[0,0],"rows":[row("covered",("10/11",1),("1/10","1/10"),(0,0)),
                                      row("unmatched",(0,"1/11"),(-1,1),(0,0))]}
known_exceeds={"radii":[0,0],"rows":[row("covered",("19/20",1),("1/10","1/10"),(0,0)),
                                        row("unmatched",(0,"1/20"),(-1,1),(0,0))]}

contracts={"opposed_shared_directions":opposed,"one_missing_projected_label":missing,
           "unmatched_mass_exact_tie":unknown_tie,"certificate_survives_small_unmatched_mass":known_exceeds}
R={k:decide(v) for k,v in contracts.items()}
assert R["opposed_shared_directions"]["lower"]==F(17,50)
assert R["opposed_shared_directions"]["upper"]==F(23,25)
assert R["one_missing_projected_label"]["lower"]==-F(1,8)
assert R["one_missing_projected_label"]["upper"]==F(1,40)
assert R["unmatched_mass_exact_tie"]["lower"]==0
assert R["certificate_survives_small_unmatched_mass"]["lower"]==F(9,200)

counts=0; brute_worlds=0
# The feasibility grid captures a maximizing/minimizing vertex: integer
# mass limits and numerator total 5 make the ordered-fill weights integral.
sides=[(F(i,5),F(j,5)) for i,j in ((0,5),(0,3),(1,4),(2,4))]
for bounds in product(sides,repeat=3):
    if sum(x[0] for x in bounds)>1 or sum(x[1] for x in bounds)<1:
        continue
    for k in range(7):
        iv=[(F((k+i*2)%5-2,3),F((k+i*2)%5-2,3)+F((k+2*i)%4,4)) for i in range(3)]
        slope=[(F((k+3*i)%9-4,2),F((2*k+i)%7-3,3)) for i in range(3)]
        receipt={"radii":[str(F(k,7)),str(F(6-k,11))],
                 "rows":[row(i,bounds[i],iv[i],slope[i]) for i in range(3)]}
        rx,ry,ids,ws,gs,vs=normalize(receipt)
        est=decide(receipt)
        means=[]
        for numer in product(range(6),repeat=3):
            if sum(numer)!=5:
                continue
            w=tuple(F(t,5) for t in numer)
            if not all(l<=z<=u for (l,u),z in zip(ws,w)):
                continue
            for dx,dy in product((-rx,0,rx),(-ry,0,ry)):
                for gp in product(*gs):
                    means.append(sum(z*(g+vx*dx+vy*dy) for z,g,(vx,vy) in zip(w,gp,vs)))
        assert means and (min(means),max(means))==(est["lower"],est["upper"])
        brute_worlds+=len(means)
        counts+=1

joint=[]
for x,y in [(-1,1),(F(11,10),F(8,15))]:
    A=(0,0); B=(F(1,5),F(9,10))
    losses=[sum((p-t)**2 for p,t in zip(ab,(x,y))) for ab in (A,B)]
    joint.append((losses[0]-losses[1],*[all(abs(p-t)<=1 for p,t in zip(ab,(x,y))) for ab in (A,B)]))
assert joint == [(F(11,20),True,False),(F(11,20),False,True)]

print(dump({"fixture_contracts":contracts,"fixture_bounds":R,"brute_force_contracts":counts,
            "enumerated_coupled_worlds":brute_worlds,"same_projection_joint_accuracy_witness":joint}))
