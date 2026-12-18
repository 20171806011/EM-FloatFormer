from fractions import Fraction as F
import json
def mv(x,A):return [sum(x[i]*A[i][j] for i in range(len(x))) for j in range(len(x))]
def mat(A,B):return [mv(r,B) for r in A]
def main():
    ans=[]
    for mode in ("sticky_nonuniform","periodic_uniform"):
        pi=list(map(F,["1/10","3/10","3/5"])) if mode.startswith("sticky") else [F(1,3)]*3
        mu=[F(1),F(0),F(0)]
        M=max(x/y for x,y in zip(mu,pi))
        peak=F(0)
        for eps in map(F,["1/4","1/16","1/64","1/1024"]):
            perm=(0,1,2) if mode.startswith("sticky") else (1,0,2)
            P=[[(1-eps)*int(perm[i]==j)+eps*pi[j] for j in range(3)] for i in range(3)]
            assert all(pi[i]*P[i][j]==pi[j]*P[j][i] for i in range(3) for j in range(3))
            D=[[F(0)]*3 for _ in range(3)]
            D[0][0]=min(P[0][0],P[0][1])/2;D[0][1]=-D[0][0]
            assert all(abs(D[i][j])<=P[i][j] for i in range(3) for j in range(3))
            W=[mu]
            for n in range(1,33):W.append(mv(W[-1],P))
            for n in range(33):
                val=F(0)
                for i in range(n):
                    v=mv(W[i],D)
                    for _ in range(n-i-1):v=mv(v,P)
                    val+=sum(map(abs,v))
                assert val<=4*M*4+1
                peak=max(peak,val)
        ans.append(dict(case=mode,warm=str(M),peak=float(peak)))
    return dict(case_families=ans,tested_horizons=33)
if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
