from fractions import Fraction as F
import math,json
def invert(A):
    n=len(A)
    B=[list(r)+[F(i==j) for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if B[k][i])
        B[i],B[k]=B[k],B[i]
        B[i]=[x/B[i][i] for x in B[i]]
        for j in range(n):
            if i!=j: B[j]=[u-B[j][i]*v for u,v in zip(B[j],B[i])]
    return [r[n:] for r in B]

def modes(d,s):
    C=[[F(1)+(F(5,4) if i==j and i<d else F(1) if i==j else 0)
        for j in range(d+s)] for i in range(d+s)]
    P=invert(C)
    diag=P[0][0]
    off=P[0][1]
    u,v=diag-off,diag+(d-1)*off
    assert (u,v)==(F(4,5),1/(F(5,4)+F(d,1+s)))
    return u,v

def point(d,r,L,C):
    L,C=float(L),float(C)
    theta=L*2**(-2*r/(d-1))
    if theta<C: theta=(L**(d-1)*C*2**(-2*r))**(1/d)
    return 1-((d-1)*max(0,L-theta)+max(0,C-theta))/d

def brute(d,r,L,C):
    return min(1-((d-1)*float(L)*(1-2**(-2*r*(1-i/4096)/(d-1)))+
                float(C)*(1-2**(-2*r*i/4096)))/d for i in range(4097))
out=[]
for s in range(6):
    L,C=modes(4,s)
    risk=point(4,2,L,C)
    assert abs(risk-brute(4,2,L,C))<1e-7
    out.append([s,str(C),round(risk,9),str(1-C)])
assert [row[1] for row in out[:4]]==['4/21','4/13','12/31','4/9']
assert out[0][2]==out[1][2]>out[2][2]>out[3][2]
assert F(out[4][3])>F(1,2)>F(out[5][3])
L,C=modes(4,3)
D0=1-(3*L+C)/4
target=F(13,20)
mu=F(3,5)-(1-C)
budget=4*(target-D0)
e_c=mu
e_p=(budget-mu)/3
assert sorted((e_c,e_p,L))==[e_c,e_p,L] and e_c<C
assert (e_c,e_p)==(F(2,45),F(7,15))
def rr(z,w):
    return (math.log2(float(C/z))+3*math.log2(float(L/w)))/2
opt=rr(e_c,e_p)
check=min(rr(e_c*F(i,1024),min(L,(budget-e_c*F(i,1024))/3)) for i in range(1,1025))
assert abs(check-opt)<1e-13
for d in (2,4,8,32,128):
    v,c=F(4,5),1/(F(5,4)+d)
    ideal=1-float(v)*(1-2**(-2))
    assert 0<=point(d,d,v,c)-ideal<=float(v)/d
print(json.dumps({'columns':['pilots','common_explained_variance','point_MSE_R2','mean_floor'],
                  'rows':out,'joint_target_errors':[str(e_c),str(e_p)],'joint_bits':round(opt,9),
                  'amortization_check_dimensions':[2,4,8,32,128]},indent=2))
