from fractions import Fraction as F
import json
def mv(x,A):
    return [sum(x[i]*A[i][j] for i in range(len(x))) for j in range(len(x))]
def mul(A,B):return [mv(x,B) for x in A]
def inv(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def main():
    S=[[F(3,4),F(1,4),0],[F(1,4),F(5,8),F(1,8)],[0,F(1,8),F(7,8)]]
    D=[[F(1),0,0],[0,F(3,4),F(1,4)],[0,F(1,4),F(3,4)]]
    J=mul(S,S)
    assert mul(S,J)==mul(J,S) and mul(S,D)!=mul(D,S)
    starts=[[F(1),0,0],[F(1,2),F(1,3),F(1,6)]]
    out=[]
    for j,start in enumerate(starts):
        x=y=z=start
        for t in range(17):
            op=lambda a,b:sum(map(min,a,b))
            assert op(x,y)>=1/(3*max(start))
            assert op(x,z)>=F(1,3)
            x,y,z=mv(x,S),mv(y,J),mv(z,D)
        out.append([j,17])
    rows=[]
    for k in (2,4,8,16,24):
        s=F(1,4*k); eps=F(1,2**(k*k))
        n=k*k
        p=eps/(1+eps);u=lambda a:p+(1-p)*(1-a*(1+eps))**n
        ratio=u(s)/u(2*s)
        assert ratio>=((1+s)**n)/2
        rows.append([k,n,float(ratio),float(1-abs(u(s)-u(2*s)))])
    return dict(three_state_checks=out,rare_return_control=rows)
if __name__=='__main__':print(json.dumps(main(),sort_keys=True,indent=2))
