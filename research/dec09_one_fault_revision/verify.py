"""Exhaustive worlds and cut checks for one old contaminated lineage."""
from itertools import product,combinations

def edge(x,e):
    return ((x>>e[0])^(x>>e[1]))&1

def error_mask(x,E,Y):
    return frozenset(i for i,e in enumerate(E) if edge(x,e)!=Y[i])

def cut_mask(S,E):
    return frozenset(i for i,e in enumerate(E) if edge(S,e)==1)

def group_count(mask,G):
    return len({G[i] for i in mask})

def residual_test(M,C,G):
    if not M: return group_count(C,G)<=1
    ng={G[i] for i in M}
    assert len(ng)==1
    g=next(iter(ng))
    other={G[i] for i in C if G[i]!=g}
    return not other or (len(other)==1 and frozenset(i for i in C if G[i]==g)==M)

def verify(n):
    ij=list(combinations(range(n),2))
    worlds=range(0,1<<n,2)  # gauge fix vertex zero only
    ex=sg=ds=0
    for mask in range(1<<len(ij)):
        E=[e for i,e in enumerate(ij) if mask>>i&1]
        L=len(E)
        independent=tuple(range(L))
        coloring=set(product((0,1),repeat=L)) | {independent}
        cuts=list(map(lambda S:cut_mask(S,E),worlds))
        for G in coloring:
            cap=[[not any(edge(S,q)==1 and edge(S,f)==0 and group_count(c,G)<=2
                          for S,c in zip(worlds,cuts)) for q in ij] for f in ij]
            empirical=[[True]*len(ij) for _ in ij]
            for Y in product((0,1),repeat=L):
                err={x:error_mask(x,E,Y) for x in worlds}
                viable=[x for x in worlds if group_count(err[x],G)<=1]
                if not viable: continue
                x0=viable[0]; M=err[x0]
                for S,c in zip(worlds,cuts):
                    assert err[x0^S]==M^c
                    assert residual_test(M,c,G)==(x0^S in viable)
                    ds+=1
                for k,f in enumerate(ij):
                    for b in (0,1):
                        branch=[x for x in viable if edge(x,f)==b]
                        if not branch: continue
                        # Independently delete each possible bad lineage.
                        checks=set(G)|{None}
                        omit={x for g in checks for x in worlds if edge(x,f)==b
                              and all(i not in err[x] for i in range(L) if G[i]!=g)}
                        assert set(branch)==omit
                        ex+=1
                        for i,q in enumerate(ij):
                            empirical[k][i] &= len({edge(x,q) for x in branch})==1
            assert empirical==cap,(E,G)
            sg+=len(ij)**2
    return sg,ds,ex

def toy():
    # vertices b=0, v=1, w=2, c=3, p=4.
    b,v,w,c,p=range(5)
    E=[(b,v),(v,c),(v,w),(w,c),(b,c)]
    Y=(0,0,0,0,1)
    X=[x for x in range(0,32,2) if len(error_mask(x,E,Y))<=1]
    assert len(X)==4            # two old core worlds, with p still free
    selected=[x for x in X if edge(x,(p,b))==0]
    assert {edge(x,(p,c)) for x in selected}=={0,1}
    assert all(edge(x,(w,c))==0 for x in X)
    for y in (0,1):
        assert {edge(x,(p,c)) for x in selected if edge(x,(b,w))==y}=={y}
    print('toy:',len(selected),'opposite target worlds after trusted p-b=0; trusted b-w resolves both outcomes')

if __name__=='__main__':
    print('vertices | cut guarantees | residual-world checks | leave-one-lineage-out branch checks')
    for n in (2,3,4): print(n,*verify(n),sep=' | ')
    toy()
