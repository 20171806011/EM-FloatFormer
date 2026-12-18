import json,math,random
from fractions import Fraction as F
def main():
    n=16384;rng=random.Random(219);a=math.pi/8
    raw=[(rng.gauss(0,1),rng.gauss(0,1)) for _ in range(n)]
    counts=[0,0];cap=0
    for x,y in raw:
        label=[]
        for v,d in ((x,1/16),(y,1/8)):
            u=v/d;j=math.floor(u)
            label.append(d*(j+(rng.random()<u-j)))
        out=any(abs(v)>5 for v in label)
        cap+=out
        truth=math.cos(a)*x+math.sin(a)*y>=0
        counts[0]+=(x>=0)!=truth
        counts[1]+=(not out and math.cos(a)*label[0]+math.sin(a)*label[1]>=0)!=truth
    assert abs(F(counts[0],n)-F(1,8))<F(1,50)
    assert counts[1]<counts[0]
    for x_over_t in (F(1),F(9,8),F(5,4)):
        assert -2*x_over_t<=-2<-F(5,4)<=-x_over_t
    print(json.dumps(dict(samples=n,linear_errors=counts[0],wider_seal_errors=counts[1],
          truncation_flags=cap,exact_projection_floor="1/8", common_threshold_interval=["-2","-5/4"]),indent=2))
if __name__=='__main__':main()
