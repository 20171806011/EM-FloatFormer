from fractions import Fraction as F
import random,math,json
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def norm(x):
    l=math.sqrt(dot(x,x))
    return [a/l for a in x]
def main():
    rng=random.Random(222);d=3; u=norm([1,2,3])
    N=120000; A=[[0.]*d for _ in range(d)]
    def read(v):return rng.gauss(0,math.sqrt(1+dot(v,u)**2))
    for _ in range(N):
        a=norm([rng.gauss(0,1) for _ in range(d)])
        if abs(read(a))>1:
            for i in range(d):
                for j in range(d): A[i][j]+=a[i]*a[j]-(i==j)/d
    v=norm([1,1,1])
    for _ in range(1000):v=norm([v[i]+dot(row,v)/N for i,row in enumerate(A)])
    e=norm([v[1],-v[0],0]); f=[v[1]*e[2]-v[2]*e[1],v[2]*e[0]-v[0]*e[2],v[0]*e[1]-v[1]*e[0]]
    M=6000
    def power(a):return sum(read(a)**2 for _ in range(M))/M
    pos,neg=power(v),power(e)
    assert pos>1.8>neg and abs(dot(u,v))>.97
    zs=[]
    for x in (e,f):
        p=power([(z+y)/2**.5 for z,y in zip(v,x)])
        m=power([(z-y)/2**.5 for z,y in zip(v,x)])
        zs.append((p-m)/2)
    t=dot(zs,zs);c=math.sqrt((1+math.sqrt(1-4*t))/2)
    w=[c*v[i]+(zs[0]*e[i]+zs[1]*f[i])/c for i in range(d)]
    assert abs(dot(w,u))>.995 and 3*F(1,5)+6*F(1,15)==1
    return dict(explore=N,validate=M,negative_only=M,refine=4*M,
        explored_angle=math.acos(abs(dot(u,v))),refined_angle=math.acos(min(1,abs(dot(u,w)))),
        validation_power=pos,negative_power=neg)
if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
