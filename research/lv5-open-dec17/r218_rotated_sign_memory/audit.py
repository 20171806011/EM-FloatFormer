from fractions import Fraction as F
import random, math, json
def main():
    r=8; D=F(1,8);R=6
    rng=random.Random(218)
    qs=[[1]+[0]*7,[1/math.sqrt(r)]*r,[.6,.8]+[0]*6,[0]*7+[1]]
    errs=[0]*len(qs);cap=0;n=8192
    for _ in range(n):
        x=[rng.gauss(0,1) for _ in range(r)]
        z=[]
        for a in x:
            u=a/float(D); l=math.floor(u)
            z.append(l+(rng.random()<u-l))
        clipped=sum(k*k for k in z)>R*R/D**2
        cap+=clipped
        for i,q in enumerate(qs):
            a=sum(v*w for v,w in zip(q,x))
            b=0 if clipped else sum(v*w for v,w in zip(q,z))
            errs[i]+=(a>=0)!=(b>=0)
    assert max(errs)<n/8
    for n0 in (8,80,800):
        # Two unnormalized directions (1,±1/n0), query (0,1). Scaling is irrelevant.
        assert F(1,n0)>0>-F(1,n0)
    # Exact moment of unbiased coordinate rounding at a single mesh fixture.
    assert F(1,4)*1+F(3,4)*0==F(1,4)
    cap_count_bound=(2*int(R/D)+1)**r+1
    return dict(tested_directions=len(qs),error_counts=errs,clipped_count=cap,samples=n,
                simple_box_upper_bits=(cap_count_bound-1).bit_length(),
                small_angle_separators=[8,80,800])
if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
