"""R304 Supplement 91. Check directional quotas and the finite penalty."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
from types import ModuleType

if not __debug__:
    raise RuntimeError("enable assertions")

path=Path(__file__).resolve().parents[1]/'s89-90'/'density.py'
src=path.read_bytes()
assert sha256(src).hexdigest()=='20fd833aa437ed5d86bdbda2292ce3a903a04aceea993cf3b32723c51c446dda'
D=ModuleType("density")
D.__file__=str(path)
exec(compile(src,str(path),"exec"),D.__dict__)
I,w,b0,rho=D.I,D.w,D.w/2,D.rfree

def numbers():
    n=1000
    top=(sum((I(1)/k for k in range(1,n+1)),I(0))-I(n).log()
         -I(Q(1,2*n))+I(Q(1,12*n*n)))
    eg=D.iv.span(top-I(Q(1,120*n**4)),top)
    base=1-eg+I("2e-13")
    gap=(4*D.lc-base)/(2*D.S)
    assert gap>I(".01640109")
    print('four low addresses, finite penalty',gap.show(17))
    print('minimum directional unilateral fraction with zero gain',b0.show(17))
    # Verify the edge-sum identity on rational weights. The proof
    # in the text applies to the entire simplex.
    for a in range(101):
        for b in range(101-a):
            assert 0<=min(a,100-a)+min(b,100-b)-2*min(a,b)<=100-a-b
    print('PASS interval bound and partner weight examples')


def build(n,strong,t,left,mode):
    # Match the special gates and rings in Supplement 89. Replace all
    # other gates, distributing A, T and U asymmetrically.
    G,info=D.build(n,None,strong,t,0)
    A,C,R,l,k,b,starts=info[:7]
    m=n-A
    d=R-C
    alpha=info[-1]
    def near(x,lo,hi):
        return min(hi,max(lo,D.rounded(x,'near')))
    if strong:
        extra=rho-b0-alpha
        uni=[alpha+b0+extra*frac for frac in (left,1-left)]
        D.close(uni[0]+uni[1]-1+b0,alpha)
    else:
        uni=[alpha,rho] if left==0 else [rho,alpha]
        if left==Q(1,3):
            uni=[alpha,alpha+(rho-alpha)/3]
    if mode==0: mutual=[b0 if strong else I(0),I(0)]
    if mode==1: mutual=[I(0),b0 if strong else I(0)]
    if mode==2: mutual=[1-uni[0],w/2]
    if mode==3: mutual=[w/2,1-uni[1]]
    if mode==4: mutual=[1-uni[0],1-uni[1]]
    if mode==5: mutual=[w/4,w/4]
    each=[near(x*m,0,2*b) for x in mutual]
    if strong and sum(each)<b:
        each[1]+=b-sum(each)
    split=min(b,each[0]) if strong else 0
    blocks=[list(range(split)),list(range(split,b)) if strong else []]
    taken=near((uni[0]-alpha-b0)*m,0,d-b) if strong else 0
    for i in (0,1):
        row=G[i]
        first=[A+2*h for h in blocks[i]]
        unused=set(first)
        first.extend(j for j in range(A,C) if j not in unused)
        modified=set(first[:each[i]])
        assert len(modified)==each[i]
        for j in range(A,C):
            a=j-((j-A)%2)
            row[j]=(a,j%l,a+1) if j in modified else (a,a+1)
        copies=[]
        count=near((uni[i]-alpha)*m,0,d)
        for h in range(d):
            pos=C+h
            if strong:
                take=h<b or i==int(h>=b+taken)
            else:
                take=h<count
            if not take:
                row[pos]=(pos,)
                copies.append(pos)
                continue
            alt=C+(h+1)%d if d>1 else A
            if strong and not i and h<b:alt=A+2*h
            row[pos]=(pos%l,pos,alt)
        amount=near((mutual[i]-w).pluspart()*m,0,len(copies))
        if mode==4 or mode==2+i:
            amount=len(copies)
            # At an endpoint allow one extra A slot to absorb rounding.
            for j in range(A,C):
                a=j-(j-A)%2
                row[j]=(a,j%l,a+1)
        for j in copies[:amount]:
            row[j]=(j,0,~1)
    return G,info,uni,mutual

def verify(n,strong,t,left,mode):
    G,info,u,v=build(n,strong,t,left,mode)
    A,C,R,l,k,b,starts=info[:7]
    m=n-A
    E=[list(map(D.inputs,row)) for row in G]
    out=[[] for _ in range(2*n)]
    back=[[] for _ in range(2*n)]
    results=[]
    kinds=set()
    for side in (0,1):
        raw=[0,0]
        count=[0,0]
        for pos,g in enumerate(G[side]):
            ix=E[side][pos]
            assert 1<=len(g)<=3 and len(set(ix))==len(g)
            signature=tuple(h<0 for h in g)
            if signature not in kinds:
                D.truth(g)
                kinds.add(signature)
            for j in ix:
                assert 0<=j<n
                out[side*n+pos].append((1-side)*n+j)
                back[(1-side)*n+j].append(side*n+pos)
            if len(g)==3:
                applies=int(pos in E[1-side][ix[0]])
                raw[applies]+=1
                if pos>=A:
                    count[int(ix[0]>=A)]+=1
                    if ix[0]>=A:
                        assert applies
            if pos<A:
                for vals in product(range(2),repeat=len(ix)):
                    if any(j<l and z for j,z in zip(ix,vals)):continue
                    assert D.gate(g,vals)==(0 if pos<l else vals[ix.index(pos)])
            elif pos<C:
                a=pos-(pos-A)%2
                assert sorted(j for j in ix if j>=l)==[a,a+1]
                for x,y in product(range(2),repeat=2):
                    vals=[0 if j<l else (x,y)[j-a] for j in ix]
                    assert D.gate(g,vals)==x*y
            elif pos<R:
                for x,y in product(range(2),repeat=2):
                    vals=[0 if j<l else x if j==pos else y for j in ix]
                    assert D.gate(g,vals)==x
            else:
                assert l<=g[0]<A and g[1]==pos and R<=g[2]<n
                for state in (0,1):
                    h=G[1-side][g[1+state]]
                    assert (h[0],h[1+state])==(g[0],pos)
        for i,target in enumerate((u[side],v[side])):
            assert -6<count[i]-target*m<6
            assert abs(raw[i]-count[i])<=8*A
        results.extend(raw)
    def all_seen(rows):
        seen={0}
        stack=[0]
        while stack:
            for j in rows[stack.pop()]:
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
        return len(seen)==2*n
    if strong:
        assert all_seen(out) and all_seen(back)
    return results


if __name__=='__main__':
    numbers()
    cases=0
    print('n strong ring_fraction left mode U_X V_X U_Y V_Y')
    for n,strong,t,left,mode in product((257,1021),(0,1),
                (Q(0),Q(1,3),Q(1)),(Q(0),Q(1,3),Q(1)),range(6)):
        result=verify(n,strong,t,left,mode)
        if n==1021 and t==Q(1,3) and mode in (1,4):
            print(n,strong,t,left,mode,*result)
        cases+=1
    print('PASS directional constructions',cases)
