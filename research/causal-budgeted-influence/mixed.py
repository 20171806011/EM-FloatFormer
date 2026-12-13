"""Exact finite probability trees with two pointwise intervention budgets.

Rows are flattened by (pre, post). For strength a/b>0 values at depth t have
denominator 2**t * b**(pre+post). For a=0 use the *right derivative* at zero,
scaled by 2**t; the fair masses of both children are separately supplied.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb


class Solver:
    def __init__(self,R,S,a,b):
        assert 0<=a<=b and b>0
        self.R,self.S,self.a,self.b=R,S,a,b
        self.width=S+1
        self.index=tuple((i,j) for i in range(R+1) for j in range(S+1))
        self.powers=tuple(b**(i+j) if a else 0 for i,j in self.index)
        self.zero=(0,)*len(self.index)

    def at(self,t,n,V,i,j):
        w=V[i*self.width+j]
        if self.a:
            return F(w,(1<<t)*self.b**(i+j))-F(n,1<<t)
        return F(w,1<<t)

    def combine(self,X,Y,n,m):
        a,b,d=self.a,self.b,self.width
        row=[]
        if a:
            # If no post intervention is taken, keep *both* the current bit
            # and the full remaining budget. A pre-spend rules out any post
            # decision on this round. A failed post attempt is still paid.
            for h,(i,j) in enumerate(self.index):
                z=X[h]+Y[h]
                if i:
                    l,r=X[h-d],Y[h-d]
                    z=max(z,b*(l+r)+a*abs(l-r))
                if j:
                    l,r=X[h-1],Y[h-1]
                    z=max(z,max(X[h],(b-a)*l+a*r)+max(Y[h],(b-a)*r+a*l))
                row.append(z)
        else:
            for h,(i,j) in enumerate(self.index):
                z=X[h]+Y[h]
                if i:
                    z=max(z,X[h-d]+Y[h-d]+abs(n-m))
                if j:
                    z=max(z,max(X[h],X[h-1]+m-n)+max(Y[h],Y[h-1]+n-m))
                row.append(z)
        return tuple(row)

    def direct(self,t,mask):
        # A separate rational recursion enumerates spending decisions explicitly.
        p=F(self.b+self.a,2*self.b)
        lam=F(self.a,self.b)
        @cache
        def walk(t,mask,r,s):
            if not t: return F(mask)
            k=1<<(t-1)
            left=mask&((1<<k)-1)
            right=mask>>k
            def children(i,j):
                return walk(t-1,left,i,j),walk(t-1,right,i,j)
            L,H=children(r,s)
            values=[(L+H)/2]
            if r:
                l,h=children(r-1,s)
                values += [p*l+(1-p)*h,p*h+(1-p)*l]
            if s:
                l,h=children(r,s-1)
                for go_l in (False,True):
                    for go_h in (False,True):
                        z=(1-lam)*l+lam*h if go_l else L
                        v=(1-lam)*h+lam*l if go_h else H
                        values.append((z+v)/2)
            return max(values)
        return tuple(walk(t,mask,i,j) for i,j in self.index)

    def truth(self,t):
        # Every labelled event, no pruning. Bit j in the mask is the value
        # at the binary leaf with integer index j.
        rows=[self.zero,self.powers]
        for h in range(t):
            rows=[self.combine(x,y,i.bit_count(),j.bit_count())
                  for j,y in enumerate(rows) for i,x in enumerate(rows)]
        return rows

    def counts(self,t):
        # All events with multiplicity: merge only exactly equal response
        # vectors within the same fair mass, without dominance pruning.
        prev=({self.zero:(1,0)},{self.powers:(1,1)})
        for h in range(t):
            L=1<<h
            nxt=[{} for _ in range(2*L+1)]
            for i,A in enumerate(prev):
                for j,B in enumerate(prev):
                    H=nxt[i+j]
                    for x,(cx,mx) in A.items():
                        for y,(cy,my) in B.items():
                            z=self.combine(x,y,i,j)
                            c,m=H.get(z,(0,mx|(my<<L)))
                            H[z]=(c+cx*cy,m)
            prev=tuple(nxt)
            assert all(sum(c for c,m in f.values())==comb(2*L,n)
                       for n,f in enumerate(prev))
            yield prev

    def nondominated(self,t):
        # Complete minima by monotonicity, without the multiplicities.
        prev=((self.zero,),(self.powers,))
        for h in range(t):
            L=1<<h
            prev=tuple(skyline(self.combine(x,y,i,n-i)
                           for i in range(max(0,n-L),n//2+1)
                           for x in prev[i] for y in prev[n-i])
                       for n in range(2*L+1))
            yield prev


def skyline(rows):
    front=[]
    for row in sorted(set(rows)):
        if not any(all(x<=y for x,y in zip(u,row)) for u in front):
            front.append(row)
    return tuple(front)


def assemble(t,rows,n):
    k=(1<<t)//2
    for i in range(max(0,n-k),n//2+1):
        for x in rows[i]:
            for y in rows[n-i]:
                yield i,x,y


def majority_cap(t,r,s,a,b):
    """Exact proxy upper bound from majority and a one-coordinate event.

    For a=0 compute the right derivative of the same proxy.
    """
    if not r+s: return F(0)
    m=t if t%2 else t-1
    r=min(r,m)
    if not a:
        return min(F(1,2),F(r*comb(m-1,m//2)+s*comb(m,m//2),1<<m))
    pmass=0
    for h in range(r+1):
        for w in range(s+1):
            tail=sum(comb(m-r,j) for j in range(max(0,m//2+1-h-w),m-r+1))
            pmass+=comb(r,h)*(b+a)**h*(b-a)**(r-h)*comb(s,w)*a**w*(b-a)**(s-w)*tail
    return min(F(a,2*b),F(pmass,(1<<m)*b**(r+s))-F(1,2))


def lexmask(t,n,reverse=False):
    order=[sum(1<<x for x in A) for j in range(t+1)
                   for A in combinations(range(t),j)]
    if reverse:
        order=[int(f'{s:0{t}b}'[::-1],2) for s in order]
    return sum(1<<i for i in order[:n])

