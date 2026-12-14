"""Independent exact checks on stopping-kernel arithmetic and one-bit stopping."""
from fractions import Fraction as F
from itertools import product

B=(0,1)
C=tuple(product(B,repeat=2))

def risk(routes,answers,d):
    # The answer bit is selected only after z,y, indexed by 2*z+y.
    ans=F(0)
    for u,v,z,y in product(B,repeat=4):
        r,b = routes[z]
        pz = F(3,4) if z==u else F(1,4)
        py = F(1,2) + (r==u)*(F(1,4) + b*d/32)
        if y!=v: py=1-py
        ans += pz * py / 4 * (answers[2*z+y]!=v)
    return ans

def probes():
    total = deficient = pairs = 0
    for x in (F(0),F(1,8),F(1,2),F(2,3),F(1)):
        rows={}
        for routes in product(C,repeat=2):
            for a in B:
                d = x if a else -x
                best = F(1,2) - F(3,4)*(F(1,4)+max(0,d)/32)
                vals=[risk(routes,answers,d)-best for answers in product(B,repeat=4)]
                total += len(vals)
                v = min(vals)
                rows[routes,a]=v
                assert v >= F(3,256)*x*sum(r[1]!=a for r in routes)
                if all(routes[z][0]==z for z in B):
                    assert v == F(3,256)*x*sum(r[1]!=a for r in routes)
                for z,b in C:
                    if (z,b) not in routes:
                        assert v>= F(3,256)*x*((1-b!=a)+(routes[1-z][1]!=a))
                        deficient+=1
        for r,s in product(product(C,repeat=2),repeat=2):
            k=len(set(r+s)); v=rows[r,0]+rows[s,1]
            if k<=2: assert v >= F(3,128)*x
            if k<=3: assert v >= F(3,256)*x
            pairs+=1
    print('V table checks',total,'missing-command tests',deficient,'opposite-sign pairs',pairs)

def ring():
    count=0
    for n in range(2,8):
        for w in product((-1,1),repeat=n):
            for k in (1,2,5):
                for extra in ((-1,)*(n-1),w[:-1],w[:-1][::-1]):
                    seq = w*k+extra
                    dial = [F(0)]*n
                    for t in range(n,len(seq)+1):
                        dial.append((seq[t-n]+dial[t-n])/2)
                    for i,a in enumerate(w):
                        assert dial[k*n+i] == a*(1-F(1,2**k))
                        count+=1
    print('common and periodic suffix amplitude checks',count)

def colprod(A,B):
    return tuple(tuple(sum(A[q][z]*B[z][r] for z in (0,1)) for r in (0,1)) for q in (0,1))

def rowsums(A):
    return [sum(row) for row in A]

def transparency():
    # All two-state binary machines with transition probability 0,1/2 or 1 and all preferred bits.
    files=0
    for n in (2,3,4,5):
        for tbl in product(range(3),repeat=4):
            for signs in product(B,repeat=2):
                mass = []
                for w in product(B,repeat=n):
                    A=((1,0),(0,1))
                    for b in w:
                        # substochastic trajectory of correctly announced bits; denominator 2 per step
                        T=tuple((2-tbl[2*q+b],tbl[2*q+b]) if signs[q]==b else (0,0) for q in B)
                        A=colprod(A,T)
                    mass.append(A)
                unit=2**n
                for q in B: assert sum(rowsums(A)[q] for A in mass)==unit
                Y=min(mass,key=lambda A:max(rowsums(A)))
                assert max(rowsums(Y))*2<=unit
                assert max(rowsums(Y))*2**n<=2*unit
                assert max(rowsums(colprod(Y,Y)))*4<=unit**2
                files += 1
    print('fixed periodic first-mismatch experiment: machine/width pairs',files)

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Use ordinary Python without -O")
    probes();ring();transparency()

