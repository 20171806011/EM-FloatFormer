"""R304-L 9.10 and 10.8: direct checks of the two-path test against ALL completions.
The little trees rotate the physical order; the alternate branch may
select addresses absent from the original path.
"""
from itertools import product
from math import prod
from certify import F,I,en,ln2,b,c,a,ln

def constants():
    d=F('.0023');eps=F('.00001')
    assert 2*d*d>eps and (a-d).l>F('.17') and (a+d).u<F('.175')
    assert (b+c*F('.17')-d).l>F('.208') and (b+c*F('.175')+d).u<F('.5')
    assert (b+d).u<F('.065')
    B=ln((1-b.l)/b.l)
    gap=(en(b)-en(I('.059')))*ln2-d*B-eps
    margin=(en(I('.208'))-en(I('.065'))-en(I('.175'))+en(I('.059')))*ln2
    assert gap.l>0 and margin.l>0
    print('conditional entropy margin',gap,'mutual information margin',margin)

def overlap():
    # (38i) and (38j). Operate with rational b for the point identities.
    from itertools import permutations
    from math import factorial
    assert min((a-2*b*(1-b)).l,(c*(1-a)-2*b).l,(1-4*b).l)>F('.055')
    q=F(1,16);e=1-2*q
    changed=[(0,0),(1,1),(1,0)]
    count=0
    for x,y in product((0,1),repeat=2):
        def loss(f):return int(f[y]!=x)-y+x-2*(1-y)*q
        rev=2*(1-x)*(y-q)
        table=((1+2*q)*y+(2+2*q-2*y)*x-4*q,
               e*(1-y)+2*(1-x)*(y-q),1-2*q*(2-x-y))
        for f,v in zip(changed,table):
            assert loss(f)+rev==v
            count+=1
    n=5
    perms=list(permutations(range(n)))
    checks=0
    for i in range(n):
        for x in product((0,1),repeat=n):
            j=(i+1)%n
            path=[j]
            if x[j]:path.append((i+2+x[(i+1)%n])%n)
            else:path.extend([(i+2)%n,(i+4)%n])
            assert i not in path and len(set(path))==len(path)
            successes=sum(all(s.index(j)<s.index(i) for j in path) for s in perms)
            assert successes*(1+len(path))==factorial(n)
            checks+=1
    print('bilateral loss cells',count,'permutation path checks',checks*len(perms))

def main():
    constants();overlap()
    n=6;sites=range(n);bits=list(product((0,1),repeat=n))
    toset=lambda v:frozenset(i for i in sites if v[i])
    Es=[toset(v) for v in bits]
    def run(i,v):
        j=(i+1+v[i])%n
        t=(i+3+v[j]+v[i])%n
        assert len({i,j,t})==3
        return (v[t]^v[j]^v[i]),frozenset((i,j,t))
    T={(i,v):run(i,v) for v in bits for i in sites}
    def alt(v,j):return v[:j]+(1-v[j],)+v[j+1:]
    p=F(1,4)
    total=hits=asym=0;sec=0
    for v in bits:
        for j in sites:
            vf=alt(v,j);sets=[]
            for i in sites:
                y,L=T[i,v];z,R=T[i,vf]
                if y==z:continue
                assert j in L and j in R
                S=(L|R)-{j}
                sets.append(S);asym+=int(L!=R)
                for E in Es:
                    if j not in E or S&E:continue
                    for w in bits:
                        if any(v[t]!=w[t] and t not in E for t in sites):continue
                        assert T[i,w][0]==(y if w[j]==v[j] else z)
                        total+=1
            if not sets:continue
            M=len(sets)
            E1=E2=F(0)
            for E in Es:
                if j not in E:continue
                prob=p**(len(E)-1)*(1-p)**(n-len(E))
                score=sum(((1-p)**(-len(S)) for S in sets if not S&E),F(0))/M
                E1+=prob*score;E2+=prob*score*score
                hits+=int(score>0)
            exact=sum((1-p)**(-len(S&T)) for S in sets for T in sets)/(M*M)
            assert E1==1 and E2==exact
            sec+=1
    assert total and hits and asym
    print('completion checks',total,'changed paths',asym,'second moments',sec,'hits',hits)
    print('PASS')
if __name__=='__main__':main()
