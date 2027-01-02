# B3046｜三读四列的七种端点目标与全部有理单列数据生成

作 [全正有理行定理](https://chatgpt.com/space/page_ea8f574326d48191bad2e17ce88ba94f) 的 k=3,n=4 小例。额外列二位，沿第一个坐标从 00 变 10，代码以最低位表示第一个坐标，所以 u、h₁、v 用整数 0,1,3 表示。N=4 恰好达到 (6202) 的下界。树 u 漏第二位，代表 0,1，树 v 漏第一位，代表 1,3。另外两树分别漏第一位和第二位，代表同为 0,3。
# 8977　只为生成单列表可用有理替身
接 [区间算术前缀](https://chatgpt.com/space/page_284986d828e0819192abc0b75930779f)。第 1430 次程序在生成单列行时以 13/120 替代 z₀，同时以 1/3−c−13/120 替代 x。这只在 M₀ 内作零行和与零列和的变化，且各格足够留出所需质量。由 [第 8970 节](https://chatgpt.com/space/page_e1fe2a8dfa5c81918b5f722181fca43a)，得到的全部单列联合概率与真实构造精确一致。计算 γ 时仍用真正的二次无理数。程序的 I,J 用编号 0,1,2 代表正文的 1,2,3，目标编号不变。
程序逐格核对 (6189) 的排除性质。它还输出一张质量字典，键依次为 B,D,I,J、额外未读方向。以下代码接下一页。
```python
from itertools import product
from collections import defaultdict
from math import lcm
R3=range(3)
c,b,d=Q(10,81),Q(7,162),Q(10,162)
zq=Q(13,120);xq=Q(1,3)-c-zq
P0=[[c,xq,zq],[xq,c,zq],[zq,zq,Q(1,3)-2*zq]]
def amt(B,i,j):
 def a(i,j):return [[c,b,d],[b,0,0],[d,0,0]][i][j]
 if B==1:return a(i,j)
 if B==2:return a(1-i if i<2 else i,1-j if j<2 else j)
 return P0[i][j]-amt(1,i,j)-amt(2,i,j)
# (omitted direction, selected endpoints)
Cu=(1,(0,1));Cv=(0,(1,3))
cover=[Cu,Cv,(0,(0,3)),(1,(0,3))]
for j,reps in cover:
 assert {z>> (1-j)&1 for z in reps}=={0,1}
assert {(z,j) for j,reps in cover for z in reps}==set(product([0,1,3],range(2)))
AUX=[(i,r) for i,r in product(R3,repeat=2) if i!=r]
def posterior(a,h):
 i,r=h
 return Q([8,3,1][0 if a==i else 1 if a==r else 2],12)
def aux(a,u,v):
 i,r=u;j,s=v
 if i==j:return Q(int(a==i))
 p=[[Q(1,2),0],[1,Q(1,2)]][r!=j][s!=i]
 return p if a==i else 1-p if a==j else 0
for a,h in product(R3,AUX):
 assert sum(Q(aux(a,h,l)) for l in AUX)==6*posterior(a,h)
 assert sum(Q(aux(a,l,h)) for l in AUX)==6*posterior(a,h)
 assert min(aux(a,h,l) for l in AUX)==min(aux(a,l,h) for l in AUX)==0
mass=defaultdict(Q);used=defaultdict(Q)
for (o,reps),h in product(cover,R3):
 for z in reps:
  t=1 if z==0 else h
  w=Q(1,32*4*3*2)
  mass[t,z,0,1,o]+=w;used[t]+=w
for t,i,j in product(R3,repeat=3):
 w=Q(amt(t,i,j))-(used[t] if (i,j)==(0,1) else 0)
 assert w>=0
 if not w:continue
 ls=[Cv] if t!=1 else [Cu] if i==j==0 else [Cu,Cv]
 for o,reps in ls:
  for z in reps:mass[t,z,i,j,o]+=w/(2*len(ls))
assert sum(mass.values())==1
```
