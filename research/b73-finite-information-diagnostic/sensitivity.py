"""Derive exact sign changes on the frozen cost band. No cost grid or threshold search."""
from exact import *
from continuum import score_at,num
def run_check():
    out=[];census=[];summary=[]
    for w in W:
        flag=Counter()
        for s in S:
            t=Table(w,s)
            a=score_at(t,num(MIN));b=score_at(t,num(MAX))
            for d in range(3):
                for h in generation(d):
                    mass=t.m[h]
                    m=t.most[h][0]*F(1,mass)
                    qlo=a[0][h];qhi=b[0][h]
                    lhi=b[1][h][0]; ulo=a[1][h][1]
                    if qlo<=0:
                        assert ulo<=0
                        status='stop'
                    elif qhi>0:
                        assert lhi>0
                        status='read'
                    else:
                        assert d>0
                        # At d>=1 the local one-layer certificate is exactly Bellman.
                        # If Q(M)=0, Q is positive precisely below M, by strict decrease.
                        assert m>MIN and m<=MAX
                        data=score_at(t,m)
                        assert data[0][h].identity() and data[1][h][0].identity() and data[1][h][1].identity()
                        status='switch'
                    flag[status]+=1
                    if status=='read' and m<=MIN:g='miss_all'
                    elif status=='read' and m<=MAX:g='miss_from_M'
                    else:g='no_miss'
                    flag[g]+=1
                    if status=='switch' or g=='miss_from_M':
                        out.append(dict(world=w,s=s,history=h,depth=d,mass=F(mass,D),stratum=massgroup(mass),
                            event='oracle_stop_from_M' if status=='switch' else 'one_step_miss_from_M',M=m.string(),
                            lower=F(m.lo,K),upper=F(m.hi,K)))
                    census.append(dict(world=w,s=s,history=h,depth=d,mass=F(mass,D),stratum=massgroup(mass),
                        oracle=status,one_step=g,M=m.string()))
        summary.append(dict(world=w,n=99,stop=flag['stop'],read=flag['read'],switch=flag['switch'],
                            g_miss_all=flag['miss_all'],g_miss_from_M=flag['miss_from_M'],no_miss=flag['no_miss']))
    export('sensitivity',out);export('census',census);export('census_summary',summary)
    print(summary)
if __name__=='__main__':run_check()
