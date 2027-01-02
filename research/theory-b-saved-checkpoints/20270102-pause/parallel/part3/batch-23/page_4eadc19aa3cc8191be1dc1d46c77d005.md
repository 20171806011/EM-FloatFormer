# B2457｜以价格域全部交点核对两端极值

核对 [(5201)](https://chatgpt.com/space/page_b3ad5d75579881919e24535264621a81) 中与价格优化有关的部分。独立于其整数化推导，直接取两个原始最优值之差，逐一检查整个分段仿射区域的顶点。这里只对有限组参数作自测，证明见 [B2451](https://chatgpt.com/space/page_3584bf8a47e481918c16f95c927fa9bd)–[B2454](https://chatgpt.com/space/page_af73e30ea6248191a2b1592b9a578e97)。
# 7843　三标签价格域的完整切分
令 πᵢ=λmᵢ/v，h=3，π₁=0。写
```math
D_{j,r}(\pi)=\max_{\sum n_i=j}
      \left[r^3(1-\|n/j\|^2)-2r^2\pi\cdot n/j\right]
         \quad(n_i\ge0\text{ 为整数}).
```
需要取界的量为 Dₗ,₁−Dₖ,꜀。把 πᵢ>1 改为 1 不影响任何最优值，因将其一份转移给标签 1 时，价格节省严格大于最坏平方损失。每个单元内的赢家由各标签依次加入一个单位的边际排序决定，跨标签次序改变只可能在
```math
\pi_i-\pi_j\in
 \{a/l:|a|\le l,\ a\in\mathbb Z\}
       \cup\{bc/k:|b|\le k,\ b\in\mathbb Z\}.                   \tag{5203}
```
方框也有边在这些直线上。两维只须列出水平、竖直、斜率 1 的三种直线任意两种相交的点。求值时不用边际算法，直接列所有非负计数三元组。下方全为整数或有理数。37 个 (k,c) 共 10,417 个按参数分别去重的交点，极值和两种实现价格均通过。
例如 k=3、c=9/10 时，归一化差下端 0，上端 22/125。下端可取 π=(0,3/4,3/4)，上端可取 (0,0,3/5)。两端的计数分别可用 (3,0,0)、(2,2,0)。这只核对给定 c 下的代数分配，不指定 ω。
```python
from fractions import Fraction as Q
from math import lcm
from itertools import product
def splits(j,h):
 if h==1:
  yield (j,);return
 for t in range(j+1):
  for a in splits(j-t,h-1):yield (t,)+a
def sq(n):return sum(x*x for x in n)
def prices(j,r,m):
 # independent integer linear pieces represented with denominator m
 a=Q(r)**3/(j*j);b=2*Q(r)**2/j/m
 return [(r**3-a*sq(n),-b*n[1],-b*n[2]) for n in splits(j,3)]
def verify(k,c):
 l=k+1
 m=l*k*c.denominator
 K=prices(k,c,m);L=prices(l,Q(1),m)
 Den=lcm(*(x.denominator for x in sum(K+L,())))
 def pieces(T):return [(int(a*Den),int(b*Den),int(d*Den)) for a,b,d in T]
 K=pieces(K);L=pieces(L)
 def val(u,v):
  return (max(a+b*u+d*v for a,b,d in L)-max(a+b*u+d*v for a,b,d in K))
 lines=set(t*m//l for t in range(-l,l+1))|set(t*c.numerator*l for t in range(-k,k+1))
 points={(x,y) for a,b in product(lines,repeat=2) for x,y in ((a,b),(a,a+b),(a-b,a))
         if 0<=x<=m and 0<=y<=m}
 vals=[val(u,v) for u,v in points]
 de=l*c**2/k-1;C=l*l*c**3/k**2-1-2*de
 rh=1-k/(l*c**2);A=l*l*c**3*(1-2*rh)/k**2-1;B=2*l*l*c**3*(1-l*rh)/k**2
 down,n=min((1-c**3+(C*sq(n)-2*(1-k*de)*n[0]-1)/l**2,n)
            for n in splits(k,3) if max(n)==n[0])
 up,a=max((1-c**3+c**3/k**2+(A*sq(a)-B*a[0])/l**2,a)
          for a in splits(l,3) if max(a)==a[0])
 assert min(vals)==down*Den==val(*[(n[0]-x)*m//l for x in n[1:]])
 assert max(vals)==up*Den==val(*[(a[0]-x)*c.numerator*l for x in a[1:]])
 assert a[0]==(l+2)//3
 if (k,c)==(3,Q(9,10)):print("3,9/10",down,n,up,a)
 return len(vals)
cc=[(j,Q(2*j+t,2*j+2)) for j in range(1,10) for t in (1,2)]
cc += [(j,Q(8*j+t,8*j+8)) for j in range(1,10) for t in (5,7)]
cc += [(3,Q(9,10))]
assert all(Q(j,j+1)<=c*c<=1 for j,c in cc)
print(len(cc),sum(verify(j,c) for j,c in cc),"vertex tests")
```
