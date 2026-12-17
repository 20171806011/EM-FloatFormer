#!/usr/bin/env python3
from itertools import combinations
from random import Random
from json import dumps

def rem(a,b):
    while a.bit_length()>=b.bit_length():
        a ^= b<<(a.bit_length()-b.bit_length())
    return a
def irreducible(k):
    for p in range((1<<k)+1,1<<(k+1),2):
        if not any(rem(p,q)==0 for d in range(1,k//2+1)
                   for q in range(1<<d,1<<(d+1))):
            return p
    raise AssertionError("no irreducible")
def rawmul(x,y):
    a=0
    while y:
        if y&1:a^=x
        x<<=1;y>>=1
    return a
class Field:
    def __init__(self,D):
        self.k=max(1,(2*D).bit_length());self.q=1<<self.k
        self.f=irreducible(self.k)
    def mul(self,a,b):
        z=0
        while b:
            if b&1:z^=a
            a<<=1
            if a&self.q:a^=self.f
            b>>=1
        return z
    def exp(self,a,n):
        z=1
        while n:
            if n&1:z=self.mul(z,a)
            a=self.mul(a,a);n>>=1
        return z
    def euclid(self,b):
        x,y=self.f,b;u,v=0,1
        while y:
            q=0;z=x
            while z and z.bit_length()>=y.bit_length():
                j=z.bit_length()-y.bit_length()
                z^=y<<j;q^=1<<j
            x,y=y,z;u,v=v,u^rawmul(q,v)
        assert x==1
        return rem(u,self.f)
    def dot(self,A,B):
        v=0
        for a,b in zip(A,B):v^=self.mul(a,b)
        return v
    def invmat(self,A):
        n=len(A); z=[list(a)+[int(i==j) for j in range(n)] for i,a in enumerate(A)]
        for i in range(n):
            j=next((j for j in range(i,n) if z[j][i]),None)
            if j is None:return None
            z[i],z[j]=z[j],z[i]
            u=self.exp(z[i][i],self.q-2)
            z[i]=[self.mul(v,u) for v in z[i]]
            for j in range(n):
                if j!=i and z[j][i]:
                    u=z[j][i]; z[j]=[v^self.mul(u,w) for v,w in zip(z[j],z[i])]
        return [r[n:] for r in z]

L=5
ROOT=(4,5,6,9)
R0=(4,2,1,2)
WHEN=3
BRANCH={"merge":((4,9),(4,2)),"refine":(ROOT,(2,0,1,1))}
root={i:max((a for a in ROOT if i<=a<i+L),default=0) for i in range(1,max(ROOT)+1)}
def prev(C,a):return max((v for v in C if v<=a),default=0)

def layout(t,C,r):
    g={a:[i for i in range(1,t+1) if prev(C,root[i])==a] for a in C}
    u=0;w={}
    for a,cols in g.items():
        u=max(u,r[a]);w[a]=min(u,len(cols));u-=w[a]
    return g,w

def compile_plan(branch):
    dest,rad=BRANCH[branch]
    C=ROOT;r=dict(zip(C,R0));active=[];ticks={}
    def trim(t,C,r,active):
        g,w=layout(t,C,r)
        return sorted(q for b in C for q in sorted(q for q in active if prev(C,q[0])==b)[:w[b]])
    for t in range(1,max(dest)+1):
        C=tuple(a for a in C if a>=t)
        active=trim(t-1,C,r,active);before=active[:]
        g,w=layout(t-1,C,r);G,W=layout(t,C,r)
        b=prev(C,root[t]);growth=None
        if b and W[b]>w[b]:
            R=[q for q in active if prev(C,q[0])==b]
            J=g[b]
            assert len(R)==len(J)
            fresh=(b,"root" if t<=WHEN else branch,t)
            growth=(fresh,tuple(R),tuple(J))
            active=sorted(active+[fresh])
        assert len(active)==sum(W.values())
        pre_width=len(active)
        if t==WHEN:
            C=dest;r=dict(zip(C,rad))
            active=trim(t,C,r,active)
        modes={}
        if t in C:
            assert t==min(C)
            J=tuple(range(max(1,t-L+1),t+1))
            for n in range(min(r[t],len(J))+1):
                for U in combinations(J,n):
                    ids=[]
                    for i in U:ids.append(next(q for q in active if q not in ids and q[0]<=root[i]))
                    modes[U]=tuple(ids)
        ticks[t]={"before":tuple(before),"growth":growth,"after":tuple(active),"modes":modes,"pre_width":pre_width}
    return ticks

def signature(plans):
    R=set()
    for p in plans.values():
        for step in p.values():
            if step["growth"]:
                _,old,J=step["growth"]
                if old:R.add((old,J))
            for U,rows in step["modes"].items():
                if U:R.add((rows,U))
    return sorted(R)

def main():
    plans={branch:compile_plan(branch) for branch in BRANCH}
    sig=signature(plans)
    D=sum(len(U) for rows,U in sig)
    field=Field(D);q=field.q
    assert q>2*D
    for x in range(1,q):
        z=field.exp(x,q-2)
        assert field.mul(z,x)==1 and z==field.euclid(x)
    assert all(field.mul(a,b)==rem(rawmul(a,b),field.f) for a,b in [(17,45),(q-1,q-3),(0,q-1),(q//2,q//4)])
    allrows=sorted({rid for p in plans.values() for step in p.values() for rid in step["after"]}|{step["growth"][0] for p in plans.values() for step in p.values() if step["growth"]})
    vars=[(row,i) for row in allrows for i in root if row[0]<=root[i]]
    def certify(C):
        inv={}
        for rows,U in sig:
            M=[[C.get((row,i),0) for i in U] for row in rows]
            a=field.invmat(M)
            if a is None:return None
            assert all(field.dot(x,col)==int(i==j) for i,x in enumerate(M) for j,col in enumerate(zip(*a)))
            inv[rows,U]=a
        return inv
    assert certify(dict.fromkeys(vars,0)) is None
    rng=Random(221)
    draw=0; inv=None
    while inv is None:
        C={key:rng.getrandbits(field.k) for key in vars}
        draw+=1;inv=certify(C)
    grows={}
    for branch,plan in plans.items():
        for t,step in plan.items():
            if step["growth"]:
                new,rows,J=step["growth"]
                a=inv[rows,J] if rows else []
                rhs=[C.get((new,i),0) for i in J]
                grows[branch,t]=[field.dot(rhs,col) for col in zip(*a)]
    streamed=cases=0
    maxk=maxB=0
    for phase in range(3):
        X={i:(17*i+3+phase)**3%q for i in root}
        for branch,plan in plans.items():
            state={}
            for t,step in plan.items():
                # Runtime takes current symbol, old state, precompiled control only.
                state={row:state[row] for row in step["before"]}
                if step["growth"]:
                    new,R,J=step["growth"]
                    state[new]=field.dot(grows[branch,t],[state[row] for row in R])
                maxB=max(maxB,len(state))
                for row in state:state[row]^=field.mul(C.get((row,t),0),X[t])
                state={row:state[row] for row in step["after"]}
                for U,rows in step["modes"].items():
                    residue=[state[row] for row in rows]
                    J=list(range(max(1,t-L+1),t+1))
                    visible=[i for i in J if i not in U]
                    read=[]
                    for i in visible:
                        read.append(i)
                        for k,row in enumerate(rows):residue[k]^=field.mul(C.get((row,i),0),X[i])
                    assert read==visible
                    z=[field.dot(row,residue) for row in inv[rows,U]] if U else []
                    assert z==[X[i] for i in U]
                    cases+=1;streamed+=len(read);maxk=max(maxk,len(residue))
    return {"field_q":q,"coefficient_bits":field.k,"irreducible_binary_poly":bin(field.f),
        "fixed_minors":len(sig),"degree_sum":D,"verified_nonzero_inverse_elements":q-1,
        "zero_table_rejected":True,"seeded_numeric_draws":draw,
        "coefficient_slots":len(vars),"inverse_table_field_entries":sum(len(J)**2 for _,J in sig),
        "persistent_payload_symbol_peak":maxB,"transient_release_residual_peak":maxk,
        "full_recoveries":cases,"trusted_visible_reads_charged":streamed}
if __name__=="__main__":print(dumps(main(),indent=2))
