#!/usr/bin/env python3
"""Short cuts with unary leaves. Run after forest_full.py and cuts.py."""
from itertools import product
import json
import cuts as p
import forest as c

D,q,r,h,E=p.D,p.q,p.r,p.h,p.E
H,L,C,n,U=p.H,p.L,p.C,p.n,p.U
bits=(0,1)
def reverse(w):
    # Reversing the segment swaps the arguments in each binary rule.
    return tuple(f if j%2==0 else (f&9)|((f&4)>>1)|((f&2)<<1)
                 for j,f in enumerate(w[::-1]))
def area(w):
    k=len(w)//2
    leaves=w[::2]
    extra=sum(bool(x) for x in leaves)
    num=k+extra
    den=D**(2*k-1+extra)*h**(2*k+1+extra)*H**2
    rows=[]
    for xs in product(bits,repeat=num):
        A=[0]*4
        for gs in product(bits,repeat=k-1):
            M=[[0,0],[0,0]]
            for y in product(bits,repeat=k+1):
                # x_1, u_0 (if present), u_1, x_2, u_2, ...
                pred=[]
                for i,f in enumerate(w[1::2]):
                    pred.append((f>>(2*y[i]+y[i+1]))&1)
                    if i==0 and leaves[0]:
                        pred.append((leaves[0]>>y[0])&1)
                    if leaves[i+1]:
                        pred.append((leaves[i+1]>>y[i+1])&1)
                assert len(pred)==num
                d=sum(a^b for a,b in zip(xs,pred))+sum(a^b for a,b in zip(gs,y[1:]))
                t=sum(xs)+sum(y)
                M[y[0]][y[-1]]+=q**t*r**d*D**(4*k+2*extra-t-d)
            for i,j in product(bits,repeat=2):
                z=sum(C[i][s]*M[s][t]*C[t][j] for s,t in product(bits,repeat=2))
                A[2*i+j]=max(A[2*i+j],z)
        rows.append(A)
    return den,rows
def check(w,weights):
    den,rows=area(w)
    assert len(weights)==len(rows)
    acc={}
    for wit,goal in zip(weights,rows):
        assert all(type(i)==type(j)==type(a)==int and 0<=i<n and 0<=j<n and a>0
                   for i,j,a in wit)
        for u,v in product(bits,repeat=2):
            x=sum(a*c.V[i][u]*c.V[j][v] for i,j,a in wit)
            assert x*den>=goal[2*u+v]*E*L*L
        for i,j,a in wit:acc[i,j]=acc.get((i,j),0)+a
    score=max(sum(a*f[i]*g[j] for (i,j),a in acc.items()) for f,g in product(U,repeat=2))
    assert score<E**3
    return c.ceil(score,E*E)

def check_and():
    # For x != 11 the unique best reverse word is 00. For x = 11 it is 11.
    # The matching AND pair has partition A = P^2 at the stipulated crossing.
    scale=c.d0
    def row(x,g,a,b):
        ans=0
        for y in range(4):
            z=3 if y==3 else 0
            i=x.bit_count()+y.bit_count()
            j=(x^z).bit_count()+(y^g).bit_count()
            ans+=a**i*b**j*scale**(8-i-j)
        return ans
    for x in range(4):
        g=3 if x==3 else 0
        win=row(x,g,c.q0,c.r0)
        assert win>max(row(x,k,q*1000,r*1000) for k in range(4) if k!=g)
def direct(w):
    k=len(w)//2
    assert w[0]==w[-1]
    # One y_i per cyclic place, and one x_i per rule plus any unary leaves.
    # The only mathematical equality is the two-edge AND pair.
    if w==(0,8,0,8,0):return
    out=[]
    a=k+sum(bool(s) for s in w[:-1:2])
    V=range(1<<k)
    for v in V:
        b=[(v>>j)&1 for j in range(k)]
        x=0
        for j,f in enumerate(w[1::2]):
            x=2*x+((f>>(2*b[j]+b[(j+1)%k]))&1)
            if w[2*j]:x=2*x+((w[2*j]>>b[j])&1)
        out.append(x)
    wt=int.bit_count
    extra=[[r**wt(v^g)*D**(k-wt(v^g)) for v in V] for g in V]
    val=0
    for x in range(1<<a):
        z=[]
        for v in V:
            t=wt(x)+wt(v)
            d=wt(x^out[v])
            z.append(q**t*r**d*D**(2*a+k-t-d))
        val+=max(sum(a*b for a,b in zip(row,z)) for row in extra)
    assert val<(D*h)**(a+k)
def uncovered(good):
    # Build words of each length with no certified nonempty contiguous subword.
    suffix=[(a,) for a in (0,1,2)]
    fails=[suffix]
    for k in (1,2,3):
        suffix=[s+(f,u) for s in suffix for f,u in product(c.F,(0,1,2))
                if all(s[i:]+(f,u) not in good for i in range(0,len(s),2))]
        print("length",k,"uncovered segments",len(suffix))
        fails.append(suffix)
    assert not suffix
    for k in (2,3,4):
        # A proper cut needs at least two uncut edges. Test all rotations.
        missing=set(fails[k-2])
        count=0
        for s in missing:
            for f,u,g in product(c.F,(0,1,2),c.F):
                w=s+(f,u,g,s[0])
                ring=w[:-1]*2
                if all(ring[i:i+2*k-3] in missing for i in range(0,2*k,2)):
                    direct(w);count+=1
        print("length",k,"cyclic labelled residuals",count)
def main():
    check_and()
    good=set()
    for f,_ in json.loads((p.directory/"cuts.json").read_text()):
        w=(0,)+sum(((i,0) for i in f),())
        good.update([w,reverse(w)])
    data=json.loads((p.directory/"decor.json").read_text())
    high=[0]*3
    for w,wit in data:
        w=tuple(w)
        k=len(w)//2
        assert len(w)%2==1 and 1<=k<=3
        assert all(f in c.F for f in w[1::2]) and all(u in (0,1,2) for u in w[::2])
        good.update([w,reverse(w)])
        high[k-1]=max(high[k-1],check(w,wit))
    print("decorated proofs",len(data),"upper masses",high,"/",E)
    uncovered(good)
    print("PASS")
if __name__=="__main__":main()

