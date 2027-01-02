# B4470｜无外部包的有理证书与逐块回放

核 [式 (9985)–(9987)](https://chatgpt.com/space/page_fe37c35ad90c819184d5f3f33f7f79c4)。运行普通 Python 3，保留断言。多项式字典键依次是 k,l,f 的幂，区间分割只用整数。各块的三个坐标为深度相同的二进分子。未过且到达深度十即触发断言，并列出所在块。打印成功意味着没有这类块。
# 11680　复算程序
中央尾项另用 Fraction，所有 Bernstein 数使用 Python 任意精度整数，未设容差。
```python
from itertools import product
from math import comb,factorial
from fractions import Fraction as Q
from collections import Counter
O=(0,0,0)
def box(u):return product(*(range(i+1) for i in u))
def plus(u,v):return tuple(x+y for x,y in zip(u,v))
def prod(s):
 a=1
 for i in s:a*=i
 return a
class Poly(dict):
 def __add__(a,b):
  c=Poly(a)
  for u,v in pol(b).items():c[u]=c.get(u,0)+v
  return c
 __radd__=__add__
 def __neg__(a):return a*(-1)
 def __sub__(a,b):return a+(-b)
 def __rsub__(a,b):return (-a)+b
 def __mul__(a,b):
  c=Poly()
  for u,x in a.items():
   for v,y in pol(b).items():
    w=plus(u,v);c[w]=c.get(w,0)+x*y
  return c
 __rmul__=__mul__
def pol(a):return a if isinstance(a,Poly) else Poly({O:a})
k,l,f=[Poly({u:1}) for u in [(1,0,0),(0,1,0),(0,0,1)]]
t=k+l;X=f*(1-k);Y=(1-f)*(1-l);U=1+f-k;V=2-f-l
A=3*U-6*X;B=3*V-6*Y
R=l*t*A*V+(k+t)*t*B*U+U*V*(-X*t*t+4*k*k*l*l-12*k*l*t)
H=A*V-B*U-(Y-X)*U*V
L=2-t-4*k*l
P=(2-t)*R+4*k*k*l*t*H
P1=(90*X+10*Y)*R+36*k*k*l*t*H
J=4*P-(4*f-1+2*l-2*k)*L
def central():
 C=Counter()
 for u,a in J.items():
  for v in box(u):
   C[v]+=Q(a*prod(comb(i,j) for i,j in zip(u,v)),2**(sum(u)-sum(v)))
 assert {u:a for u,a in C.items() if a and sum(u)<=2}=={
  (2,0,0):16,(0,2,0):16,(0,0,2):12,(1,1,0):-12,(1,0,1):16,(0,1,1):-16}
 r=sum(abs(a)*Q(1,32)**(sum(u)-2) for u,a in C.items() if sum(u)>2)
 assert r<4
 print("tail",r)
def bern(F):
 d=tuple(max(u[i] for u,v in F.items() if v) for i in range(3))
 print("degrees",d)
 b={r:sum(v*prod(comb(i,j)*(factorial(n)//comb(n,j))
       for i,j,n in zip(r,u,d)) for u,v in F.items() if v) for r in box(d)}
 return d,b
def halves(M,i):
 d,b=M;n=d[i];l={};r={}
 for u in box(d):
  if u[i]:continue
  keys=[u[:i]+(a,)+u[i+1:] for a in range(n+1)]
  row=[b[x] for x in keys]
  for j in range(n+1):
   l[keys[j]]=row[0]<<(n-j);r[keys[n-j]]=row[-1]<<(n-j)
   row=[x+y for x,y in zip(row,row[1:])]
 return ((d,l),(d,r))
count=Counter()
def rec(ms,x,depth):
 a,b,c=x;d=1<<depth
 if 2*d*d-(a+b)*d-4*a*b<0:count["outside"]+=1;return
 if d>=32 and all(15*d<=32*j and 32*(j+1)<=17*d for j in x):
  count["center"]+=1;return
 for j,(_,v) in enumerate(ms):
  if min(v.values())>=0:count["P"+str(j)]+=1;return
 assert depth<10,(x,depth)
 count["nodes"]+=1
 for i,K in enumerate(zip(*(halves(M,0) for M in ms))):
  for j,N in enumerate(zip(*(halves(M,1) for M in K))):
   for h,W in enumerate(zip(*(halves(M,2) for M in N))):
    rec(W,(2*a+i,2*b+j,2*c+h),depth+1)
central()
rec([bern(P),bern(P1)],O,0)
assert sum(count.values())==1+8*count["nodes"]
print(sorted(count.items()))
```
```text
tail 62149803/16777216
degrees (5, 4, 3)
degrees (5, 4, 4)
[('P0', 414), ('P1', 42), ('center', 6), ('nodes', 185), ('outside', 834)]
```
另以 SymPy 展开和对象数组张量变换作过一次同作者复算，尾项、次数和各类叶子数均相同。两种实现没有构成外部独立审查。
