# B3947｜六列实例的完整整数核验与费用区间复算

配 [第 10622 节](https://chatgpt.com/space/page_3ee10c6c8104819190e1ecbe071f510b) 至 [(8391)](https://chatgpt.com/space/page_491a89b8c7b48191afa0aaf7f9a60505)。以下程序接 [定点有理区间库](https://chatgpt.com/space/page_284986d828e0819192abc0b75930779f)。D=1/ε，完整乘数去掉 X 的因子后用 D⁴ 作分母。0,1,2,3,4 分别指 A,B,Z,C₊,C₋。对各个目标和基础符号组合重建两个仿射式，逐值反代。给定 e,g 和所选第三列，分开核对试读 X 时已见或未见类型的差异，并逐个核对另外两种试读。X 的符号因子单独给出一份信息 g，各模标签按均匀余数合并。
# 10629　核验结果与更正
#1561 初验失败，定位到 [(8384)](https://chatgpt.com/space/page_cc7aa8823efc8191b8f16ad904c180b9) 中 y_Z 系数一项误作 5L。因 (V+U)/2 按 (8386) 应有 3L，已改为 6L。#1562 在三种尺度下各通过 256 个归一和 1,920 个投影检验，严格正。下列输出的 g,O,Δ,G,Δ/g 各区间以 10¹⁶ 为分母。D=32 时 Δ 在 0.0032731464379006 到 0.0032731464379007 之间。费用按实际分支计算，未以预期等号反推。
```python
from itertools import product
from collections import Counter,defaultdict
from math import prod
sg=(-1,1);W=list(product(sg,repeat=5))
def C(e):return 3 if e==1 else 4
def address(y):return C(y[0]) if y[0]==y[1] else 2
def kernels(t,y,D):
 e,g,z=y[:3];p,b,c=t[:3]
 def L(v,w):return (D+p*v)*(D+b*w)
 l=L(e,g);r=L(e,-e);q=L(-g,g);le=L(e,e)
 V=(2*l-r)*D**2+c*z*(6*l-2*q-3*r)*D
 U=r*(D+c*z)*D+2*t[C(e)]*le*(D+3*c*z)*y[C(e)]
 A=l*D**2+c*r*D*z+t[C(e)]*le*D*y[C(e)]
 B=l*D**2+c*q*D*z+t[C(g)]*L(g,g)*D*y[C(g)]
 A+=3*t[3]*t[4]*le*y[3]*y[4]
 for s in sg:
  h=C(s);v=t[h]*y[h];ls=L(s,s)
  diff=D*v*(3*l-(2*(e==s)+(g==s))*ls)
  if e!=s:
   A+=diff+3*v*c*z*L(-s,s)
  if g!=s:
   B+=3*v*c*z*(L(s,-s)-ls)
   if e==s:B+=diff
 return V,U,A,B
def check(D):
 K=D**4;norm=Counter();freq=Counter();ct=0
 for t in W:
  R={y:kernels(t,y,D) for y in W}
  for y,(v,u,a,b) in R.items():
   norm[0,y]+=v;norm[1,y]+=u;freq[v]+=3;freq[u]+=3
  for i,s,h in product(range(2),sg,sg):
   o=C(-s);J=set(range(5))-{i,o}
   Y=[y for y in W if (y[i],y[o])==(s,h)]
   r={y:R[y][2+i] for y in Y}
   def avg(a):
    assert a%8==0
    return a//8
   v=avg(sum(r.values()))
   f={j:avg(sum(y[j]*r[y] for y in Y)) for j in J}
   for y in Y:
    assert v+sum(y[j]*f[j] for j in J)==r[y]
    for j in J:
     w=v+3*y[j]*f[j]
     norm[i+2,y,j]+=w;freq[w]+=2
  for e,g,h in product(sg,repeat=3):
   j=address((e,g))
   Y=[y for y in W if y[:2]==(e,g) and y[j]==h]
   q=(D+t[0]*e)*(D+t[1]*g)*(D+t[j]*h)
   for i in [2,3]:
    assert sum(R[y][i] for y in Y)==4*q*D
    ct+=1
   if j==2:
    for i in [0,1]:
     assert sum(R[y][i] for y in Y)==4*q*D
     ct+=1
   else:
    assert sum(sum(R[y][:2]) for y in Y)==8*q*D
    ct+=1
   for j2 in {2,3,4}-{j}:
    for w in sg:
     Z=[y for y in Y if y[j2]==w]
     assert sum(v+u+2*a+2*b for y in Z for v,u,a,b in [R[y]])==12*q*(D+t[j2]*w)
     ct+=1
 total=sum(freq.values())
 assert set(norm.values())=={32*K} and min(freq)>0 and total==18*32**2
 print('checks',len(norm),ct,'multipliers',min(freq),max(freq),'denom',K)
 eps=1/I(D)
 g=((1+eps)*lg(1+eps)+(1-eps)*lg(1-eps))/2
 opt=g+sum(iv(n)*(I(Q(v,K))*lg(I(Q(v,K)))) for v,n in freq.items())/total
 delta=opt-6*g
 assert delta>0
 print('g,O,Delta,G,Delta/g',*[show(v,16) for v in (g,opt,delta,4*g,delta/g)])
for m in [32,1024,1048576]:check(m)
```
```text
checks 256 1920 multipliers 799424 1324352 denom 1048576
g,O,Delta,G,Delta/g 4883607539200..4883607539201 62033109614209..62033109614210 32731464379006..32731464379007 19534430156801..19534430156802 67023126072833892..67023126072833893
checks 256 1920 multipliers 1090935314432 1108115204096 denom 1099511627776
g,O,Delta,G,Delta/g 4768372339..4768372340 60399547630..60399547631 31789313590..31789313591 19073489359..19073489360 66667011978941651..66667011978941652
checks 256 1920 multipliers 1208916596256885960605696 1208935043000959691128832 denom 1208925819614629174706176
g,O,Delta,G,Delta/g 4547..4548 57601..57602 30316..30317 18189..18190 66666666666995979..66666666666995980
```
