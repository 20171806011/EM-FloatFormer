"""Independent exact tests for the all-width theorem. Python standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product,combinations
from json import dumps
from math import comb
import ModalFamily


def limit(w):
    return w*(w-1),comb(w,2)*max(1,w-2)


def bounds():
    out=[]
    for w in range(2,12):
        l,r=limit(w)
        h=max(l,r)
        safe=Q(1,h+w+5)
        assert (w+2)*safe < (1-safe)**(h+2)
        ok=(w+2)*100**(h+1)<99**(h+2)
        assert ok==(w<=8)
        out.append(dict(width=w,left=l,right=r,closed=str(safe),joint_99_certified=ok))
    return out


def geometry(w):
    """Every binary stationary table, all nonempty subsets, every output partition."""
    vertices=range(w)
    pairs=list(combinations(vertices,2))
    bits={pair:1<<j for j,pair in enumerate(pairs)}
    bits.update({(b,a):v for (a,b),v in list(bits.items())})
    full=(1<<w)-1
    discrete=(1<<len(pairs))-1
    def code(c):
        return sum(1<<k for k,(a,b) in enumerate(pairs) if c[a]!=c[b])
    partitions={code(c):c for c in product(vertices,repeat=w)}
    assert len(partitions)=={2:2,3:5,4:15}[w]
    l,r=limit(w)
    def first_fill(edges,pool,sat,cap,hist):
        for start in pool:
            z=start
            t=0
            seen=set()
            while z!=sat and z not in seen:
                seen.add(z)
                z=edges[z]
                t+=1
            if z==sat:
                assert t<=cap
                if t>0:assert edges[z]==sat
                hist[t]+=1
            else:
                hist[-1]+=1
    forward=Counter()
    backward=Counter()
    count=0
    for row in product(vertices,repeat=w*2):
        count+=1
        image=[(1<<row[i])|(1<<row[i+1]) for i in range(0,w*2,2)]
        ahead=[0]*(full+1)
        for m in range(1,full+1):
            ahead[m]=ahead[m&(m-1)]|image[(m&-m).bit_length()-1]
        tests=[bits.get((row[2*a],row[2*b]),0)|bits.get((row[2*a+1],row[2*b+1]),0)
               for a,b in pairs]
        back={}
        for p,classes in partitions.items():
            y=sum(1<<j for j,b in enumerate(tests) if b&p)
            assert y==code([(classes[row[z*2]],classes[row[z*2+1]]) for z in vertices])
            assert y in partitions
            back[p]=y
        first_fill(ahead,range(1,full+1),full,l,forward)
        first_fill(back,partitions,discrete,r,backward)
    assert sum(forward.values())==count*full
    assert sum(backward.values())==count*len(partitions)
    return dict(width=w,tables=count,subsets=sum(forward.values()),partitions=sum(backward.values()),
                left_hist=dict(forward),right_hist=dict(backward))


def responses(rows,output,intern):
    # Structural IDs for complete labelled input trees. No sampled words, no hashes of answers.
    a=tuple(output)
    for d in reversed(rows):
        a=tuple(intern.setdefault(tuple(a[j] for j in row),len(intern)+len(output)) for row in d)
    return a


def residuals(rows,output,s):
    w=len(output)
    reached={s}
    answer=[]
    ids={}
    for i in range(len(rows)+1):
        codes=responses(rows[i:],output,ids)
        answer.append(len({codes[z] for z in reached}))
        if i<len(rows):
            reached={y for z in reached for y in rows[i][z]}
    assert max(answer)<=w
    return answer


def two_atoms(w,d,g,o,s,t,den):
    cache={}
    target=responses([d]*t,o,cache)[s]
    rank=residuals([d]*t,o,s)
    hot=[j for j,v in enumerate(rank) if v==w]
    l,r=limit(w)
    assert hot and any(0<j<t for j in hot)
    assert hot==list(range(hot[0],hot[-1]+1)) and hot[0]<=l and t-hot[-1]<=r
    weight=ok=words=0
    for tape in product((0,1),repeat=t):
        rows=[(d,g)[i] for i in tape]
        words+=1
        if responses(rows,o,cache)[s]==target:
            weight+=(den-1)**(t-sum(tape))
            ok+=1
    rho=Q(weight,den**t)
    eps=1-rho
    assert (w+2)*eps<(1-eps)**(max(l,r)+2)
    keys=[]
    for a,b in zip(d,g):
        for x,y in zip(a,b):
            p=Counter()
            p[x]+=den-1
            p[y]+=1
            keys.append([z for z in range(w) if p[z]*(w+1)>den])
    checks=synthetic=0
    for row in product(*keys):
        unit=len(d[0])
        c=tuple(tuple(row[i:i+unit]) for i in range(0,len(row),unit))
        assert responses([c]*t,o,cache)[s]==target
        checks+=1
        synthetic+=c!=d and c!=g
    return dict(width=w,alphabet=len(d[0]),t=t,second_mass=str(Q(1,den)),profile=rank,
                tapes=words,correct=ok,joint=str(rho),frequent_tables=checks,
                correct_out_of_support=synthetic)


def laws():
    a=[]
    for w in range(2,9):
        t=max(2,2*w-3)
        d=tuple((i,(i+1)%w) for i in range(w))
        g=((0,0),)+d[1:]
        o=tuple(int(i==0) for i in range(w))
        a.append(two_atoms(w,d,g,o,0,t,200*t))
    d=((0,1),(0,3),(2,0),(2,3))
    g=((0,1),(0,3),(3,1),(2,3))
    a.append(two_atoms(4,d,g,(0,0,1,1),1,3,2))
    assert a[-1]['correct_out_of_support']==2
    # Three symbols, four possible terminal responses.
    w=6
    d=tuple((i,(i+1)%w,(i+2)%w) for i in range(w))
    g=((0,0,0),)+d[1:]
    a.append(two_atoms(w,d,g,(0,1,2,3,2,0),0,4,1000))
    return a


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Python assertions must be active.')
    print(dumps(dict(bounds=bounds(),modal_obstruction=ModalFamily.checks(),deterministic=[geometry(w) for w in (2,3,4)],laws=laws()),
                sort_keys=True,indent=2))
