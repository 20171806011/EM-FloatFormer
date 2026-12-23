import math,json
from fractions import Fraction as F

def invert(A):
    n=len(A)
    M=[[F(x) for x in row]+[F(j==i) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i]); M[i],M[j]=M[j],M[i]
        M[i]=[x/M[i][i] for x in M[i]]
        for j in range(n):
            if i!=j: M[j]=[a-M[j][i]*b for a,b in zip(M[j],M[i])]
    return [r[n:] for r in M]
def transpose(A): return list(zip(*A))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mul(A,B): return [[dot(a,b) for b in transpose(B)] for a in A]
def prec(p,k=0,gain=0): return (p+k*gain)/(1+p+k*gain)
def water(lam, R):
    lam=sorted(lam,reverse=True); total=0.
    for i,l in enumerate(lam,1):
        total+=math.log2(l)
        w=2**((total-2*R)/i)
        if i==len(lam) or w>=lam[i]:
            return w,sum(max(0,x-w) for x in lam)
rows=[]
for d in (16,32,128):
    best_trace=(-1,None)
    best_avg=(-1,None)
    for h in range(d+1):
        for i in range(d-h+1):
            j=d-h-i
            L=[float(prec(F(1,d*d),h,F(1,5*d))),float(prec(F(1),i,F(4,d))),
               float(prec(F(1),j,F(4,d)))]+[1.]*(d-3)
            t=sum(L); w,a=water(L,d)
            assert L[0]<w
            if t>best_trace[0]+1e-13: best_trace=(t,[h,i,j])
            if a>best_avg[0]+1e-13: best_avg=(a,[h,i,j])
    assert best_trace[1][0]==best_avg[1][0]==0
    bound=1-F(4,5)/(d*d+1)
    safe=1-F(3,4)*F(4,5)*prec(F(1,d*d),d,F(1,5*d))
    assert safe<=F(9,10)
    rows.append(dict(d=d,trace_pilots=best_trace[1],average_MSE_pilots=best_avg[1],
              best_average_MSE=round(1-(4/5)*best_avg[0]/d,9),
              worst_floor_at_average=round(float(bound),9),
              certified_reallocated_worst=round(float(safe),9)))
# Independent original covariance inversion after rational Householder mixing.
d=4
u=(1,2,2,1)
Q=[[F(i==j)-F(2*u[i]*u[j],dot(u,u)) for j in range(d)] for i in range(d)]
b=[F(5,4)/a for a in (F(1,16)+F(2,20),F(2),F(3))]
C=mul(mul(Q,[[F(i==j)*(F(5,4)+[ *b,0 ][i]) for j in range(d)] for i in range(d)]),transpose(Q))
E=mul(mul(transpose(Q),invert(C)),Q)
assert E==[[F(i==j)/(F(5,4)+[ *b,0 ][i]) for j in range(d)] for i in range(d)]
best=0
for i in range(501):
    x=i/2000
    for j in range(2001):
        y=j/2000
        z=min(0,(1-x-y)/2)
        if z*z<=(1-x)*(1-y)+1e-15:
            best=max(best,x*y-z*z)
exact=math.sqrt(3)-1.5
assert best<=exact+1e-12 and exact-best<.0001
print(json.dumps({'rank_three':rows,'exact_max_det':round(exact,9),'grid_max_det':round(best,9),
                  'exact_rate':round(-.5*math.log2(exact),9),'coordinate_diagonal_rate':2,
                  'full_rational_rotation_dimension':d},indent=2))
