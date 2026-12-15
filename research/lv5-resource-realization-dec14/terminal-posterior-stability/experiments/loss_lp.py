from fractions import Fraction as F
from itertools import combinations, pairwise
import json
Q=[F(i,4) for i in range(5)]

def words(m,k):
    if k==1:
        yield (m,)
    else:
        for a in range(m+1):
            for w in words(m-a,k-1):yield (a,*w)

def prior(p): return sum((x*w for x,w in zip(Q,p)),F())

def calls(p):
    return [sum((w*max(F(),x-t) for x,w in zip(Q,p)),F()) for t in Q]

def lp(d):
    # A bounded two-row LP attains its optimum on a vertex. Enumerate
    # all vertices by their positive support: zero, one, or two atoms.
    one=[abs(y)/max(x,1-x) for x,y in zip(Q,d)]
    two=[]
    for i,j in combinations(range(len(Q)),2):
        # Positive support of size two uses both binding endpoint rows.
        t,u=Q[i],Q[j]
        a,b=(2*u-1)/(u-t),(1-2*t)/(u-t)
        if a>=0 and b>=0:
            assert t*a+u*b==(1-t)*a+(1-u)*b==1
            two.append(abs(a*d[i]+b*d[j]))
    return max([F(),*one,*two])

def run():
    g={}
    for p in words(8,len(Q)):
        z=tuple(F(w,8) for w in p)
        g.setdefault(prior(z),[]).append((z,calls(z)))
    tested=ordered=fair=0
    for pi,xs in g.items():
        for (a,A),(b,B) in combinations(xs,2):
            active=[t for t,p,q in zip(Q,a,b) if p or q]
            L=active[-1]-active[0]
            d=[x-y for x,y in zip(A,B)]; assert d[0]==d[-1]==0
            H=max(map(abs,d)); D=lp(d)
            W=sum((abs(y-x) for x,y in pairwise(d)),F())
            E=sum(((y-x)**2/F(1,4) for x,y in pairwise(d)),F())
            assert E==sum((v*(q-p) for v,p,q in zip(d,a,b)),F())
            assert H<=D<=2*H<=W and W**2<=L*E<=2*L*max(pi,1-pi)*D
            # Exact rational check for W + (2 sqrt(2) - 2) H <= sqrt(2 L H).
            # W-2H and both square-root sides are nonnegative.
            u=W-2*H; rad=2*L*H-u*u-8*H*H
            assert u>=0 and rad>=0 and rad*rad>=32*H*H*u*u
            if all(v>=0 for v in d) or all(v<=0 for v in d):
                assert W**2<=L*max(pi,1-pi)*D
                ordered+=1
            fair+=pi==F(1,2);tested+=1
    print(json.dumps(dict(same_prior_pairs=tested,ordered_pairs=ordered,fair_prior_pairs=fair,grid_denominator=4,weight_denominator=8),sort_keys=True))
if __name__=='__main__':run()
