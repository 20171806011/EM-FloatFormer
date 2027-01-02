# B4175｜六列五读的 27648 组有理标签单元

核对 [(8961)–(8962)](https://chatgpt.com/space/page_42152c5d4ff081918d620aa7aab02b54)、[(8963)–(8965)](https://chatgpt.com/space/page_cec646eb16c88191b1cb4377e40cb597) 的读序和补偿机制。此例用有理数 13/15 代替 √(3/4)，不用它证明极限系数。k=5，目标是六个独立公平二元字母 T_i 的向量。基础输出 z_i 也取公平符号为边缘，x_i=sT_i z_i，s=1/4096。全部联合概率是基准乘积质量乘 1+∑M_i x_i。这里由于目标乘积的对称性，全部普通候选逐记录精确同分，取所有 B_i=0。用
```math
a=13/15,\quad \alpha=1/512,\quad t=1/80,\quad
 u=t/a,\quad v=t/w,\quad y=t/3,\quad q=31P_0y^2/20 .
 \tag{8974}
```
# 11074　逐格检验和真实信息
固定已见基础符号，关于目标积分时 T_i z_i 又是独立公平符号。故对于已见振幅 L，用下式计算记录信息中的熵差项，ψ(x)=(1+x)log(1+x)。
```math
J(L)=2^{-|L|}\sum_{e_i=\pm1}\psi(s\sum_i L_i e_i).
 \tag{8975}
```
g=J((1))。常见支给 d 个普通列后，试 X 与再试一普通列的差，除以 g 后分别落在以下区间，区间两端均乘 10⁻¹⁵。
```
X minus regular 1 -4212953507..-4212953506
X minus regular 2 -2206780100..-2206780099
X minus regular 3 -200605974..-200605973
X minus regular 4 1805568871..1805568872
```
稀有支第二步试 X 严格占优，其后普通列均同分。按合法并列可取得此路径值 G_path，比较树信息为 B。输入 27648 组标签，按漏列和可见标签得到 17712 个可见类，核验 3274 组条件均值和 9 种漏列、振幅类型。以下端点乘 10⁻¹⁸。
```
g 29802322683..29802322684
Gpath/g 5000008610011111288..5000008610011111289
delta/g 1266457311386513928..1266457311386513929
B/g 7266189240665503890..7266189240665503891
F/g 268070721010037..268070721010038
ratio 688119789397773087..688119789397773088
```
F/g 是 6+δ/g−B/g，ratio 是 G_path/B，故真实 G/O 不超过 0.688119789397773088。没有把给出的比较树认定为最优，或把给出的并列路径认定为最差。以下使用 [区间前导代码](https://chatgpt.com/space/page_284986d828e0819192abc0b75930779f) 后接本页脚本。符号 D 在前导代码用作区间分母，脚本中用 d 表示分支值。
```python
from itertools import product as prod
from functools import lru_cache
from collections import defaultdict
a=Q(13,15);alpha=Q(1,512);w=Q(3,4);s=Q(1,4096)
t=Q(1,80);u=t/a;v=t/w;y=t/3;P0=a*(1-a)
q=Q(31,20)*P0*y*y;b=(1-alpha)*q/alpha
# X=0,I=1,A=2,C=3,U=4,5
def table(R,d,X,J,C):
 b0=(X[0]+J[0])%4==0
 hard=d and not b0 and (X[1]+J[1]+C[0])%3==0
 if not R or hard:
  miss=1 if not d else 3 if b0 else 2 if hard else 4+(X[2]+J[2])%2
  mm=[1-q,(1-(1-a)*u)/a if d else u]
  mm.extend((v if j==miss else (4*(1-(1-a)*y)-v)/3)
            if d else 1+a*y for j in range(2,6))
  return miss,tuple(mm)
 mean=(1+b,1,1,1,1,1)
 if d and not b0:
  ell=(1-q,(1-(1-a)*u)/a,v)+((4*(1-(1-a)*y)-v)/3,)*3
  mean=tuple(z+Q(z-l,2) for z,l in zip(mean,ell))
 miss=4+(J[3]+C[1])%2
 return miss,mean[:4]+tuple(0 if j==miss else 2*mean[j] for j in (4,5))
dist=defaultdict(Q);vis={};chk={};count=0
def rec(key,values,weights=1):
 if key not in chk:chk[key]=[0]*len(values)
 for k,val in enumerate(values):chk[key][k]+=weights*val
spaces=lambda *args:prod(*map(range,args))
for R,d,X,J,C in prod((0,1),(0,1),spaces(4,3,2),spaces(4,3,2,2),spaces(3,2)):
 count+=1
 miss,M=table(R,d,X,J,C)
 tags=((d,X),J,R,C,(),())
 seen=tuple(tag if j!=miss else None for j,tag in enumerate(tags))
 vals=tuple(z for j,z in enumerate(M) if j!=miss)
 assert vis.setdefault(seen,vals)==vals
 mass=(alpha if R else 1-alpha)*(a if d else 1-a)/6912
 dist[miss,M]+=mass
 for j,tag in enumerate(tags):rec(('single',j,tag),[M[j]-1],mass)
 if R:
  err=[M[0]-1-b]+[z-1 for z in M[1:]]
  rec(('rareI',d,X,J),err);rec(('rareC',d,X,C),err)
 else:
  rec(('commonX',d,C,X),[M[0]-1+q]+[z-1+y*(d-a) for z in M[2:]])
  rec(('commonI',C,J),[z-1 for z in M[1:]],a if d else 1-a)
assert all(not any(line) for line in chk.values())
assert sum(dist.values())==1 and max(sum(map(abs,M)) for j,M in dist)*s<1
print('atoms,visible,means,types',count,len(vis),len(chk),len(dist))
@lru_cache(None)
def infog(L):
 tot=I(0)
 for signs in prod((-1,1),repeat=len(L)):
  z=1+s*sum(a0*e for a0,e in zip(L,signs))
  tot+=I(z)*lg(z)
 return tot/(2**len(L))
g=infog((1,))
def od(d):return infog((1,)*d)
def xt(d):return sum(p*infog((1-y*(D0-a),)*d+(1-q,)) for D0,p in ((0,1-a),(1,a)))
for j in range(1,5):
 gap=(xt(j)-od(j+1))/g
 assert gap<0 if j<4 else gap>0
 print('X minus regular',j,show(gap,15))
assert od(2)<infog((1,1+b))
greedy=((1-alpha)*xt(4)+alpha*infog((1,1+b,1,1,1)))/g
cost=sum(pr*infog(M) for (j,M),pr in dist.items())/g-6
compare=sum(pr*infog(M[:j]+M[j+1:]) for (j,M),pr in dist.items())/g
for name,num in zip(('g','Gpath/g','delta/g','B/g','F/g','ratio'),(g,greedy,cost,compare,6+cost-compare,greedy/compare)):
 print(name,show(num,18))
```
