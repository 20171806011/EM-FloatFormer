# B4079｜十六次反号例的 7936 个共同有理原子

对 [定理 4066](https://chatgpt.com/space/page_c3d57f866ea08191817e2e8de3c05657) 取 n=6,N=7,θ=1/32。把全部独立公平符号按给定 R 后所给的三种取值合并，进一步按 [第 10873 节](https://chatgpt.com/space/page_00bc06e10a74819197da977e8b14deb2) 的条件累积分割重排。这只保留本题所需的每个输入各自的五元联合分布，不要求几个不同输入的第五函数在同一原子上携带相同的额外符号。
# 10884　共同表
每原子前四值为 U₀,U₁,U₂,U_X，末三值除以 √7 分别是零号、下降例、上升例的 h₃。四列行不变，选择三者之一给定第五列。7,936 个正有理质量的和为一，最小格 1/5,120,000。每个输入的五元分布均有 2,048 格。输出中的未标准化混合矩为 E[U(√7 h₃)^j], j=0,…,7。
| 输入 | (D−D₀)/s¹⁶ 的极限所在区间 |
|---|---|
| k=6 | [−0.096981795906826, −0.096981795906825] |
| k=3 | [0.011540767421803, 0.011540767421804] |
末行 v₀ 为 [(8707)](https://chatgpt.com/space/page_850e72b1c884819185689fb39e0e8661) 中 n=6,r=0 的正配平值。这里只核对首个系数，未以小数代替精确配平。运行先用 [B2617](https://chatgpt.com/space/page_284986d828e0819192abc0b75930779f)、[B4002](https://chatgpt.com/space/page_e7ea7b4ed20c81918554c45ab4c55757) 到 def dval 之前、[B4055](https://chatgpt.com/space/page_7cc323977f848191ad78ffd6a3d1a0bd) 开头至 KB=LB*LB/(2*QB)。末行四个区间整数除以 10¹⁵。
```python
from math import factorial
from collections import Counter
N=7;theta=Q(1,32)
keys=[0,6,3]
UL=(-Q(2),-Q(1,2),Q(1,2),Q(2))
def marg(x):return Q(1,10) if abs(x)==2 else Q(2,5)
def vals(b,r,k):
 v=list(b)
 if k:v[k-1]=r*prod(v[:k-1])
 return sum(v)
tab={}
for R in [-1,1]:
 distributions=[]
 for k in keys:
  rows=Counter(vals(bits,R,k) for bits in product((-1,1),repeat=N))
  distributions.append(rows)
  print(R,k,sorted(rows.items()))
 cuts={0,2**N}
 for row in distributions:
  total=0
  for z,h in sorted(row.items()):
   total+=h;cuts.add(total)
 def at(row,x):
  for z,h in sorted(row.items()):
   if x<h:return z
   x-=h
  assert False
 v=sorted(cuts)
 tab[R]=[(tuple(at(d,x) for d in distributions),Q(y-x,2**N)) for x,y in zip(v,v[1:])]
mass=Counter()
for u in product(UL,repeat=4):
 w=prod(marg(t) for t in u)
 for R in [-1,1]:
  for z,h in tab[R]:
   mass[u+z]+=w*(1+R*theta*prod(u))*h/2
assert sum(mass.values())==1 and min(mass.values())>0
print('size minimum',len(mass),min(mass.values()))
for j,k in enumerate(keys):
 obs=Counter()
 for x,v in mass.items():obs[x[:4]+(x[j+4],)]+=v
 assert len(obs)==4**4*(N+1)
 ref=Counter(sum(t) for t in product((-1,1),repeat=N))
 for i in range(5):
  view=Counter()
  for x,v in obs.items():
   view[x[:i]+x[i+1:]]+=v
  for y,v in view.items():
   exp=prod(marg(t) for t in y) if i==4 else prod(marg(t) for t in y[:3])*Q(ref[y[3]],2**N)
   assert v==exp
 mm=[sum(prod(x[:4])*x[4]**w*v for x,v in obs.items()) for w in range(N+1)]
 if k:
  assert mm[k]==theta*factorial(k) and all(not m for m in mm[:k])
 else:assert all(not m for m in mm)
 print(k,'mixed moments unscaled',*mm)
def power(x,k):
 return prod([x]*k)
def L(n):
 l=n//2;B=p*(2-p);a=Q(1,n)+Q(1,n-1)
 return (n-1)*a/(power(p,n))-p*power(1-p,2)/power(B,l+1)*(1/p-2/(1-p)-(l+1)*(2-2*p)/B)
assert (L(2)-LA).l<=0<=(L(2)-LA).u
neg=power(L(6),2)/(2*QA)*theta**2*factorial(6)**2/N**6
pos=8*z0*q0*power(1-p*p,2)/power(p,6)*theta**2*factorial(3)**2/N**3
print('L6 K- K+ v0',*[show(x,15) for x in (L(6),neg,pos,rt(pos/neg))])
```
```text
-1 0 [(-7, 1), (-5, 7), (-3, 21), (-1, 35), (1, 35), (3, 21), (5, 7), (7, 1)]
-1 6 [(-5, 12), (-3, 12), (-1, 40), (1, 40), (3, 12), (5, 12)]
-1 3 [(-7, 2), (-5, 8), (-3, 18), (-1, 32), (1, 38), (3, 24), (5, 6)]
1 0 [(-7, 1), (-5, 7), (-3, 21), (-1, 35), (1, 35), (3, 21), (5, 7), (7, 1)]
1 6 [(-7, 2), (-5, 2), (-3, 30), (-1, 30), (1, 30), (3, 30), (5, 2), (7, 2)]
1 3 [(-5, 6), (-3, 24), (-1, 38), (1, 32), (3, 18), (5, 8), (7, 2)]
size minimum 7936 1/5120000
0 mixed moments unscaled 0 0 0 0 0 0 0 0
6 mixed moments unscaled 0 0 0 0 0 0 45/2 0
3 mixed moments unscaled 0 0 0 3/16 0 75/8 0 6993/16
L6 K- K+ v0 19055975403234213..19055975403234214 96981795906825..96981795906826 11540767421803..11540767421804 344962775467478..344962775467479
```
