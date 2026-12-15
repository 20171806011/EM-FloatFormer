#!/usr/bin/env python3
"""Finite checks of the endpoint geometry, independent of the LP verifier."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
if not __debug__:raise RuntimeError('Assertions required')

def support(z):
    return tuple((i,(z>>(2*i))&3)for i in range(3)if (z>>(2*i))&3)
E=[support(z)for z in range(64)]
shell=[(sum(b!=3 for i,b in w),sum(b==3 for i,b in w))for w in E]
kind={(2,0):'U',(1,1):'V',(0,2):'W'}
group={(0,0):0,(1,0):1,(0,1):2}

def oriented():
    # x=000, y differs from x at all 3 slots. Each entry counts centers
    # for that ORDERED pair, before converting to unordered incidences.
    totals=Counter()
    for y in range(64):
        if len(E[y])!=3:continue
        totals[shell[y]]+=1
        cnt=Counter()
        for t in range(64):
            a,b=t,t^y
            if len(E[a])!=2 or len(E[b])!=2:continue
            s1,s2=dict(E[a]),dict(E[b])
            overlap=set(s1)&set(s2)
            assert len(overlap)==1
            i=next(iter(overlap))
            assert s1[i]!=s2[i]
            k1=kind[shell[a]]+('D'if s1[i]==3 else 'B')
            k2=kind[shell[b]]+('D'if s2[i]==3 else 'B')
            cnt[k1,k2]+=1
        assert sum(cnt.values())==12
        table={
            (3,0):{('UB','VD'):6,('VD','UB'):6},
            (2,1):{('UB','UB'):4,('UB','WD'):2,('WD','UB'):2,
                   ('VB','VD'):2,('VD','VB'):2},
            (1,2):{('UB','VB'):4,('VB','UB'):4,('VB','WD'):2,('WD','VB'):2},
            (0,3):{('VB','VB'):12},
        }
        assert cnt==Counter(table[shell[y]])
    assert totals==Counter({(3,0):8,(2,1):12,(1,2):6,(0,3):1})
    print('checked',sum(totals.values()),'direction triples x 64 centers, all oriented multiplicities')

def all_sets():
    # All words of a min-distance-three set differ pairwise at every slot.
    # Sort the first slot, select the two remaining injections independently.
    letters=range(4)
    for k in range(1,5):
        seq=list(permutations(letters,k))
        for xs,ys,zs in product(combinations(letters,k),seq,seq):
            yield [i+4*j+16*l for i,j,l in zip(xs,ys,zs)]

def run():
    by_size=Counter()
    charged=0
    slots=0
    for S in all_sets():
        m=len(S)
        by_size[m]+=1
        A=Counter(shell[x^y] for x,y in product(S,repeat=2) if x!=y)
        assert all(sum(t)==3 for t in A)
        mass=Counter()
        first=[[0]*3 for _ in range(4)]
        excess=csel=call=second=0
        for t in range(64):
            slots+=1
            close=[x^t for x in S if len(E[x^t])<=1]
            assert len(close)<=1
            g=group[shell[close[0]]]if close else 3
            mass[g]+=1
            vv=[x^t for x in S if len(E[x^t])==2]
            if g==0:assert not vv
            taken=set()
            drawn=set()
            selected=[0,0,0]
            allslots=[0,0,0]
            for x in vv:
                e=E[x]
                pair=tuple(i for i,b in e)
                assert pair not in drawn
                drawn.add(pair)
                if g in (1,2):assert E[close[0]][0][0]not in pair
                for i,b in e:
                    assert (i,b)not in taken
                    taken.add((i,b))
                    allslots[i]+=1
                    selected[i]+=int(kind[shell[x]]=='U'or b==3)
            u,v,w=[sum(kind[shell[x]]==k for x in vv)for k in 'UVW']
            N=3-int(g in (1,2))
            assert 2*u+v<=2*N and v+2*w<=N
            assert sum(selected)==2*u+v+2*w
            charge=max(0,sum(selected)-N)
            overlap=sum(comb(x,2)for x in selected)
            assert charge<=overlap
            second+=max(0,2*u+3*v-2*N)
            excess+=charge
            csel+=overlap
            call+=sum(comb(x,2)for x in allslots)
            for i,b in enumerate((u,v,w)):first[g][i]+=b
        assert [mass[g]for g in range(4)]==[m,6*m,3*m,64-10*m]
        assert first[1]==[3*A[3,0],2*A[2,1],A[1,2]]
        assert first[2]==[A[2,1],2*A[1,2],3*A[0,3]]
        assert [sum(row[j]for row in first)for j in range(3)]==[12*m,12*m,3*m]
        assert excess<=csel==4*A[2,1]+6*A[3,0]
        assert second<=2*A[2,1]+6*A[3,0]
        assert call==6*sum(A.values())
        assert 2*sum(first[3])-3*mass[3]<=call
        charged+=int(excess>0)
    assert by_size==Counter({1:64,2:864,3:2304,4:576})and charged>0
    print('all 3-slot min-distance-3 nonempty sets',sum(by_size.values()),dict(by_size))
    print('center/set pairs',slots,'sets with positive selected excess',charged)
    print('PASS capacities, class identities and both overlap counts')

if __name__=='__main__':
    oriented()
    run()
