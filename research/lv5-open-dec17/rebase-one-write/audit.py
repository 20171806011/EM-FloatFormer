#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product,combinations
from json import dumps

def dot(a,b,q):return sum(x*y for x,y in zip(a,b))%q
def solve(A,b,n,q):
    z=[list(a)+[v] for a,v in zip(A,b)]
    for j in range(n):
        k=next((i for i in range(j,len(z)) if z[i][j]%q),None)
        if k is None:return None
        z[j],z[k]=z[k],z[j];a=pow(z[j][j],-1,q)
        z[j]=[x*a%q for x in z[j]]
        for i in range(len(z)):
            if i!=j:
                a=z[i][j];z[i]=[(v-a*w)%q for v,w in zip(z[i],z[j])]
    if any(row[-1]%q for row in z[n:]):return None
    return [row[-1] for row in z[:n]]

def compile_code(L,r,q):
    col=[tuple(pow(i,k,q) for k in range(r)) for i in range(L)]
    v=[];wr=[];out=[]
    for j in range(L):
        H=[col[(j+f)%L] for f in range(r)]
        vv=solve(H,[1]+[0]*(r-1),r,q)
        assert vv is not None and [dot(vv,h,q) for h in H]==[1]+[0]*(r-1)
        J=tuple(range(max(0,j-r),j))
        W=[[dot(v[k],col[i],q) for k in J] for i in J]
        a=solve(W,[dot(vv,col[i],q) for i in J],len(J),q)
        assert a is not None
        v.append(vv);wr.append((tuple(k%r for k in J),a,j%r))
    final=tuple(range(L-r,L))
    mat=[[dot(v[j],h,q) for h in col] for j in final]
    return col,v,wr,final,mat

def run(L,r,q,code,word=None):
    cols,vv,wr,final,H=code
    slots=[0]*r
    reality=[]
    reported=0
    read_count=0
    for t,(rs,a,j) in enumerate(wr):
        prev=dot(a,[slots[k] for k in rs],q)
        x=word[t] if word is not None else (slots[j]-prev+1)%q
        reality.append(x)
        fresh=(prev+x)%q
        reported+=fresh!=slots[j]
        if fresh!=slots[j]:slots[j]=fresh
        read_count+=len(rs)
        # Independent algebraic check over old test payload. Not used to update.
        actual=[sum(cols[k][i]*reality[k] for k in range(t+1))%q for i in range(r)]
        for s in range(max(0,t-r+1),t+1):
            assert slots[s%r]==dot(vv[s],actual,q)
    c=[slots[j%r] for j in final]
    n=0
    for a in range(r+1):
        for U in combinations(range(L),a):
            visible=[i for i in range(L) if i not in U]
            z=[(c[j]-sum(row[i]*reality[i] for i in visible))%q for j,row in enumerate(H)]
            assert solve([[row[i] for i in U] for row in H],z,len(U),q)==[reality[i] for i in U]
            n+=1
    return reported,read_count,n

if __name__=="__main__":
    av={};count=0
    for r in (1,2,3):
        code=compile_code(3,r,3)
        words=list(product(range(3),repeat=3))
        stat=[run(3,r,3,code,x) for x in words]
        z=F(sum(w for w,_,_ in stat),len(words))
        assert z==2 and max(w for w,_,_ in stat)==3
        count+=sum(n for _,_,n in stat)
        av[r]=str(z)
    fixtures=[]
    for L,r,q in [(7,2,11),(7,3,11),(8,5,11)]:
        c=compile_code(L,r,q)
        w,reads,n=run(L,r,q,c)
        assert w==L
        count+=n
        fixtures.append({"L":L,"r":r,"field":q,"worst_case_writes":w,"prior_summary_reads":reads,"mask_checks":n})
    print(dumps({"small_uniform_means_q3_L3_by_r":av,"adversarial_large_fixtures":fixtures,
        "exact_recoveries":count},indent=2))
