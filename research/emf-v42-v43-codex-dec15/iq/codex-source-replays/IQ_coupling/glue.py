#!/usr/bin/env python3
'''Check that each refined D edge admits joint radius-two neighborhoods.
--all checks every pair of incident pivot slots. No global gluing is claimed.
'''
from itertools import combinations,product
from collections import defaultdict,Counter
from pathlib import Path
import json,sys
if not __debug__:raise RuntimeError('Assertions required')
d=json.loads(Path(__file__).with_name('certificate.json').read_text())
R=d['cases']['L']
K=R['keys'];N=192
stars=[d['stars'][','.join(map(str,k))]for k in K]
swap=(0,2,1,3)
def prepare(W,g):
    result=defaultdict(list)
    adj=[[]for _ in range(N)]
    pairs=[]
    for row in W:
        if len(row)!=2:continue
        i,j=row[0][0],row[1][0]
        pairs.append((i,j));adj[i].append(j);adj[j].append(i)
    assert max(map(len,adj))<=2
    assert not any(set(adj[i])&set(adj[j])for i,j in pairs)
    adj=list(map(tuple,adj))
    for r in range(N):
        near={};far=[]
        for row in W:
            rem=[(i,b)for i,b in row if i!=r]
            if len(rem)==2:far.append((rem[0][0],rem[1][0]));continue
            s=dict(row).get(r,0)
            assert s not in near
            near[s]=rem[0] if rem else None
        pin={xy[0]for xy in near.values()if xy}
        assert len(pin)==sum(bool(xy)for xy in near.values())<=4
        assert all(i not in pin or j not in pin for i,j in far)
        if None in near.values():
            assert len(near)==1
            c=next(iter(near))
            lab=[(0,1,1,2)[j^c] for j in range(4)]
        else:
            lab=[1+int(near[j][1]==3)if j in near else 3 for j in range(4)]
        assert lab[0]==g
        pat=(lab[3],min(lab[1:3]),max(lab[1:3]))
        nbr=adj.copy()
        nbr[r]=()
        for j in adj[r]:nbr[j]=tuple(x for x in adj[j]if x!=r)
        result[pat].append((r,lab,near,pin,nbr,far))
    return result
ALL=[prepare(W,k[0])for W,k in zip(stars,K)]
def realize(L,R):
    a,la,na,pa,A,ea=L
    b,lb,nb,pb,B,eb=R
    # The second center is at symbol 3 of the first center's pivot.
    ss=swap if lb[1]!=la[2]else (0,1,2,3)
    assert all(lb[c]==la[3^ss[c]]for c in range(4))
    fixed={b:a}
    flips={b} if ss==swap else set()
    assert len(na)==len(nb)
    for c,y in nb.items():
        x=na[3^ss[c]]
        if x is None:
            assert y is None
            continue
        i,s=x;j,t=y
        fixed[j]=i
        if s!=t:
            assert s==swap[t]
            flips.add(j)
    assert len(fixed)==len(pa)+1==len(pb)+1
    assert len(set(fixed.values()))==len(fixed)
    image=list(range(N));inv=image.copy()
    for j,i in fixed.items():
        h=inv[i]
        inv[image[j]]=h;inv[i]=j
        image[h],image[j]=image[j],i
    count=0
    for x,y in eb:
        if image[y]not in A[image[x]]:continue
        if x in fixed:x,y=y,x
        assert x not in fixed
        for z in range(17):
            if z==x or z in fixed or z in B[x]:continue
            if any(image[j]in A[image[z]]for j in B[x]):continue
            if any(image[j]in A[image[x]]for j in B[z]):continue
            break
        else:raise AssertionError('At most 16 exclusions')
        image[x],image[z]=image[z],image[x]
        count+=1
    assert all(image[j]==i for j,i in fixed.items())
    assert all(image[y]not in A[image[x]]for x,y in eb)
    return image,flips,count
def explicit(i,j,L,R,image,flips):
    a=L[0]
    def word(row,second):
        W=[0]*N
        if second:W[a]=3
        for h,b in row:
            if second:W[image[h]]^=swap[b]if h in flips else b
            else:W[h]=b
        return (sum((c&1)<<k for k,c in enumerate(W)),
                sum((c>>1)<<k for k,c in enumerate(W)))
    A={word(w,False)for w in stars[i]}
    B={word(w,True)for w in stars[j]}
    S=A|B
    def dist(x,y):return ((x[0]^y[0])|(x[1]^y[1])).bit_count()
    assert all(dist(x,y)>=3 for x,y in combinations(S,2))
    assert A=={s for s in S if dist(s,(0,0))<=2}
    assert B=={s for s in S if dist(s,(1<<a,1<<a))<=2}
    return len(S)

def run(allslots):
    num=count=swaps=full=0
    for i,j,r,s,mass in R['M']['L']:
        P=ALL[i][K[j][0],r,s];Q=ALL[j][K[i][0],r,s]
        assert P and Q
        num+=len(P)*len(Q)
        for t,(L,M)in enumerate(product(P,Q)):
            if t and not allslots:break
            im,fl,c=realize(L,M)
            count+=1;swaps+=c
            if t==0:
                explicit(i,j,L,M,im,fl)
                full+=1
    assert full==80 and num==304531 and count==(num if allslots else full)
    print('PASS full word unions, both balls and all distances for',full,'refined blocks.')
    print('Constructed coordinate bijections',count,'of',num,'eligible pivot pairs. Collision repairs',swaps)
    print('Covers pairwise radius-two agreement only.')
if __name__=='__main__':run('--all'in sys.argv)
