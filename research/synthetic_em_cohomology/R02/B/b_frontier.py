"""Exact reject/error Pareto frontier. Standard library. Run python -B b_frontier.py."""
from b_rate import X,A,noise,counts,PARTS
from fractions import Fraction as F
import json

def knap(p,t):
    D={0:(0,0)}
    cells=[(S.bit_count(), min(t[S][2*j:2*j+2])) for S in p for j in range(4)]
    for i,(r,w) in enumerate(cells):
        out={}
        for R,(W,bits) in D.items():
            for rr,ww,bb in ((R,W+w,bits),(R+r,W,bits|(1<<i))):
                if rr not in out or (ww,bb)<out[rr]:out[rr]=(ww,bb)
        D=out
    return D

def lower_hull(points,U):
    # points indexed in units of 1/32; W uses denominator 32*U
    keys=sorted(points);br={F(0),F(1)}
    for i,j in __import__('itertools').combinations(keys,2):
        t=F(points[i][0]-points[j][0],(j-i)*U)
        if 0<t<1:br.add(t)
    def opt(l):return min((F(W,32*U)+l*F(r,32),r,W) for r,(W,p,bits) in points.items())
    b=sorted(br);out=[]
    for l,r in zip(b,b[1:]):
        val,R,W=opt((l+r)/2)
        if out and out[-1][2:]==(R,W):out[-1]=(out[-1][0],r,R,W)
        else:out.append((l,r,R,W))
    return [{"left":str(l),"right":str(r),"reject":str(F(R,32)),"wrong":str(F(W,32*U)),
             "masks":points[R][1],"reject_word":points[R][2],
             "left_best_reject":str(F(opt(l)[1],32)),"right_best_reject":str(F(opt(r)[1],32))}
             for l,r,R,W in out],opt
def run():
    prev=json.load(open("b_results.json"))
    check=0;out={}
    for nn,w in noise().items():
        u=sum(w)
        for qn,q in A.items():
            ct=counts(q,w);t={S:[sum(ct[y][i] for y in X if (S>>y)&1) for i in range(8)] for S in range(1,256)}
            for k in (1,2):
                P={}
                for p in PARTS:
                    if len(p)>1<<k:continue
                    for R,(W,bits) in knap(p,t).items():
                        v=(W,p,bits)
                        if R not in P or v<P[R]:P[R]=v
                h,opt=lower_hull(P,u)
                for row in prev["rows"]:
                    if row["noise"]==nn and row["queries"]==qn and row["k_bits"]==k and row["class"]=="nonlinear":
                        v,R,W=opt(F(row["reject_cost"]))
                        assert (str(v),str(F(R,32)),str(F(W,32*u)))==(row["loss"],row["reject_prob"],row["wrong_prob"])
                        check+=1
                # Recompute all segment witnesses exactly for their specified partition/action.
                for seg in h:
                    p=tuple(seg["masks"]);bits=seg["reject_word"];rej=wrong=0
                    for ii,(S,j) in enumerate((S,j) for S in p for j in range(4)):
                        if (bits>>ii)&1:rej+=S.bit_count()
                        else:wrong+=min(t[S][2*j:2*j+2])
                    assert F(rej,32)==F(seg["reject"]) and F(wrong,32*u)==F(seg["wrong"])
                out[f"{nn}/{qn}/{k}"]={"den":32*u,"feasible_reject_values":len(P),
                      "frontier":[{"reject":str(F(R,32)),"best_wrong":str(F(v[0],32*u)),
                         "masks":v[1],"reject_word":v[2]} for R,v in sorted(P.items())],
                      "lower_envelope":h}
    assert check==64
    print(json.dumps({"same_grid_checks":check,"groups":out},sort_keys=True,indent=2))
if __name__=="__main__":run()
