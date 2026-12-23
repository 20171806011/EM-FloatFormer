#!/usr/bin/env python3
from itertools import combinations,product
from random import Random
from json import dumps
Q=257

def solve(A,b,n):
    z=[list(row)+[v%Q] for row,v in zip(A,b)]
    piv=[]
    for j in range(n):
        i=next((i for i in range(len(piv),len(z)) if z[i][j]),None)
        if i is None:return None
        k=len(piv)
        z[k],z[i]=z[i],z[k]
        a=pow(z[k][j],-1,Q)
        z[k]=[a*v%Q for v in z[k]]
        for i in range(len(z)):
            if i!=k and z[i][j]:
                a=z[i][j]
                z[i]=[(v-a*w)%Q for v,w in zip(z[i],z[k])]
        piv.append(j)
    if any(any(r[:n])==False and r[n] for r in z):
        return None
    return [r[n] for r in z[:n]]

def masks(L,r):
    return [u for a in range(r+1) for u in combinations(range(L),a)]

def col(H,ix):return [[r[i] for i in ix] for r in H]
def mul(H,x):return [sum(a*b for a,b in zip(r,x))%Q for r in H]

def decode(H,c,word,missing):
    n=len(word)
    out=[None if j in missing else word[j] for j in range(n)]
    visible=[0 if x is None else x for x in out]
    base=mul(H,visible)
    ans=solve(col(H,missing),[(a-b)%Q for a,b in zip(c,base)],len(missing))
    assert ans is not None
    for j,x in zip(missing,ans):out[j]=x
    assert out==word

def trial(L,D,r1,r2):
    O=L-D
    e,s=min(r1,D),min(r2,O)
    B=max(r1,e+s)
    early,late=masks(L,r1),masks(L,r2)
    V=[[pow(i+1,j,Q) for i in range(L)] for j in range(r2)]
    P=[[0]*D+r[:O] for r in V[:s]]
    rnd=Random((L*7+D)*100+(r1*7+r2))
    for attempt in range(1,100):
        H=P+[[rnd.randrange(Q) for _ in range(L)] for _ in range(B-s)]
        if all(solve(col(H,U),[0]*B,len(U)) is not None for U in early):
            break
    else:raise AssertionError("unable to find a finite synthetic matrix")
    for phase in range(2):
        E=[(i+2+phase)**3%Q for i in range(L)]
        N=[(i+41+2*phase)**2%Q for i in range(D)]
        code=mul(H,E)
        for U in early:decode(H,code,E,U)
        # Actual later code formation uses only retained prefix of earlier code and N.
        retained=code[:s]
        overlap=(retained if s==r2 else mul([r[:O] for r in V],solve([r[:O] for r in V[:s]],retained,O)))
        latecode=[(a+b)%Q for a,b in zip(overlap,mul([r[O:] for r in V],N))]
        example=E[D:]+N
        assert latecode==mul(V,example)
        for U in late:decode(V,latecode,example,U)
    return len(early)*2,len(late)*2,attempt,B

if __name__=="__main__":
    ce=cl=mx=0
    n=0
    for L in range(1,6):
        for d,r1,r2 in product(range(1,L+1),range(L+1),range(L+1)):
            e,l,a,b=trial(L,d,r1,r2)
            ce+=e;cl+=l;mx=max(mx,a);n+=1
    assert trial(4,2,2,0)[-1]==trial(4,2,0,2)[-1]==2
    assert trial(4,2,2,2)[-1]==4
    assert trial(4,1,3,1)[-1]==3
    assert trial(5,2,3,2)[-1]==4
    print(dumps({"two_date_profiles":n,"literal_early_erasures_recovered":ce,
      "literal_late_erasures_recovered":cl,"max_synthetic_matrix_trials":mx,
      "known_exclusive_profile_widths":[2,2],"unknown_profile_width":4,
      "mixed_early_window_example_width":3,"mixed_rows_save_example_width":4},indent=2))
