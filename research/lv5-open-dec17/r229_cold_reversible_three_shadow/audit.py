from fractions import Fraction as F
import json
def mv(v,A):return [sum(v[i]*A[i][j] for i in range(3)) for j in range(3)]
def mat(A,B):return [mv(v,B) for v in A]
def main():
    vals=[]
    for case in ('two_scale','near_periodic'):
        for e in map(F,['1/8','1/64','1/256','1/1024']):
            pi=[e,(1-e)/2,(1-e)/2]
            C=[[F(0)]*3 for _ in range(3)]
            C[0][1]=C[1][0]=e/2 if case=='two_scale' else e**2
            C[1][2]=C[2][1]=e**2 if case=='two_scale' else pi[1]*(1-2*e)
            P=[[C[i][j]/pi[i] for j in range(3)] for i in range(3)]
            for i in range(3):P[i][i]=1-sum(P[i])
            assert mv(pi,P)==pi and min(map(min,P))>=0
            Q=mat(P,P);D=[[F(0)]*3 for _ in range(3)]
            D[0][0]=min(P[0][0],P[0][1])/2;D[0][1]=-D[0][0]
            for E in (mat(D,P),mat(P,D)):
                assert all(sum(E[i])==0 and all(abs(E[i][j])<=Q[i][j] for j in range(3)) for i in range(3))
            x=[F(1),0,0];der=[]
            for _ in range(31):
                der=[mv(y,P) for y in der]+[mv(x,D)]
                x=mv(x,P)
            tot=sum(sum(abs(z) for z in y) for y in der)
            vals.append(dict(case=case,old_warm_factor=str(1/e),terminal_mass=float(tot)))
    J=[[F(1,3)]*3 for _ in range(3)]
    A=[[F(1,2),F(-1,2),0],[F(-1,2),F(1,2),0],[0,0,0]]
    K=[[F(i==j)-J[i][j]-A[i][j] for j in range(3)] for i in range(3)]
    l,u=F(3,5),F(2,5)
    P=[[J[i][j]+l*A[i][j]+u*K[i][j] for j in range(3)] for i in range(3)]
    assert all((P[i][j]-F(i==j)+(1-u)*(F(i==j)-J[i][j]))/(l-u)==A[i][j] for i in range(3) for j in range(3))
    return dict(cold_fixtures=vals,projector_identity='exact')
if __name__=='__main__':print(json.dumps(main(),sort_keys=True,indent=2))
