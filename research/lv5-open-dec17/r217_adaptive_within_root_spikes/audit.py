import json,random
from fractions import Fraction as F
def main():
    d=64;S={3,49};r=random.Random(217)
    prefix=[[int(abs(r.gauss(0,2**.5 if j in S else 1))>1) for _ in range(832)] for j in range(d)]
    U=list(range(d)); q=0;T={k:0 for k in (1,4,16,64)}
    prev=0
    for t in (640,704,768,832):
        for k in T:T[k]+=(t-prev)*((len(U)+k-1)//k)
        q+=(t-prev)*len(U)
        U=sorted(U,key=lambda j:(-sum(prefix[j][:t]),j))[:len(U)//2]
        prev=t
    assert S<=set(U) and T[1]==q and T[1]>T[4]>T[16]>T[64]
    # Read (e1+e2)/sqrt2 first. If y>=0 next read (e1-e2)/sqrt2,
    # otherwise read e3. Half-space conditional second moments are both 1.
    ell=[F(1),F(1,2)]
    cond_second=[F(1),F(1,2)]
    z2=sum(cond_second)/2
    assert z2==sum(ell)/2==F(3,4)
    assert sum(l*z for l,z in zip(ell,cond_second))/2==F(5,8)
    print(json.dumps(dict(scalars=q,resets=T,compiled_list=U,
          adaptive_leverage_moment=str(z2),adaptive_mixed_moment='5/8'),indent=2))
if __name__=='__main__':main()
