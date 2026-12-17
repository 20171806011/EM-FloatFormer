import json,math
from functools import cache
from itertools import product

phi=lambda u:math.exp(-u*u/2)/math.sqrt(2*math.pi)
cdf=lambda u:math.erfc(-u/math.sqrt(2))/2
def calc(res):
    step=8/res
    normal=[]
    for u in range(res+1):
        z=u*step
        w=step/3*(1 if u in (0,res) else 4 if u%2 else 2)*phi(z)
        normal.extend(((z,w),(-z,w)))
    def stat(s):
        V=1+1/(1+s)
        c=math.sqrt((1-1/(1+s))/V)
        return [(m,cdf(c*z),phi(c*z)/math.sqrt(V)) for z,m in normal]
    @cache
    def value(po,ne,ph,nh,s=1):
        mm=math.sqrt(1/math.pi)/2
        v=0.
        for w,P,G in stats[s]:
            d=(po+ne)/2+ph*P+nh*(1-P)
            a=(po-ne)*mm+(ph-nh)*G
            if d: v+=w*a*a/d
        return v
    stats={s:stat(s) for s in (0,1,3)}
    base=1/math.pi
    signed={s:2*value(0,0,1,0,s) for s in stats}
    assert abs(signed[0]-base)<1e-12 and signed[3]>signed[1]>base
    out=[]
    for d,K in ((2,2),(2,4),(3,4),(4,4)):
        @cache
        def cells(mask,i):
            ip=bool(mask>>(2*i)&1); inn=bool(mask>>(2*i+1)&1)
            p=sum((mask>>(2*j))&1 for j in range(d))
            n=sum((mask>>(2*j+1))&1 for j in range(d))
            return value(p-ip,n-inn,ip,inn)/d
        fo=go=0
        gap=signed[1]-base
        for f in product(range(K),repeat=2*d):
            masks=[0]*K
            for j,n in enumerate(f): masks[n]|=1<<j
            vals=[[cells(m,i) for i in range(d)] for m in masks if m]
            adapt=sum(max(v) for v in vals)
            fixed=max(sum(v[i] for v in vals) for i in range(d))
            go=max(go,adapt); fo=max(fo,fixed)
        assert fo<=base+gap/d+1e-12
        assert go<=base+gap*min(1,K/d)+1e-12
        h=d if K//2>=d else K//2-1
        assert go+1e-12>=base+gap*h/d
        if K>=2*d:
            assert abs(go-signed[1])<1e-12 and abs(fo-(base+gap/d))<1e-12
        out.append((d,K,1-fo,1-go))
    return base,signed,out
coarse=calc(512)
fine=calc(1024)
b,s,z=fine
assert max(abs(coarse[1][j]-s[j]) for j in s)<1e-10
assert max(abs(q-r) for a,v in zip(coarse[2],z) for q,r in zip(a,v))<1e-9
v=1+2/math.pi
foil=1-v*v/(2*(v+1/4))
assert foil<1/2
print(json.dumps({'no_pilot_MSE':round(1-b,9),'matched_MSE_1_3':[round(1-s[j],9) for j in (1,3)],
                  'latched_3_MSE':round(1-s[1],9),
                  'partition_columns':['d','K','best_fixed_MSE','best_adaptive_MSE'],
                  'partitions':[list(a[:2])+[round(x,9) for x in a[2:]] for a in z],
                  'envelope_exact_adaptive':round(1/2-1/math.pi,9),
                  'envelope_quarter_noise_adaptive_bound':round(foil,9)},indent=2))
