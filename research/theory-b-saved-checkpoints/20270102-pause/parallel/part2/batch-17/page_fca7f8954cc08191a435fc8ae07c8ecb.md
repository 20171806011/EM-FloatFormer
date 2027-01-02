# B2976｜六十四原子无理先验的两个读取门槛

核验 [(6036)](https://chatgpt.com/space/page_d4ae62c8d38c81918120b28eab82fa0e) 中两种读数限制的区别。取三列相互独立的四字母随机量 Zⱼ=(Xⱼ,Uⱼ)，其中 Xⱼ 为概率 r=1/√2 的二点变量，Uⱼ 为均匀二点变量，全部相互独立。有 64 个正概率原子。这里只用抽象符号。
# 8834　一个代数无理先验的有限确定函数
设 d=ΣXⱼ，d=0 时输出 T=0，d=2 时输出 T=1，d 为奇数时输出 T=ΣUⱼ mod 2。给定三个 X 后的发生概率为
```math
(X_1+X_2+X_3-2X_1X_2X_3)/2 .
\tag{6100}
```
固定任一列，包括其 U 后，其余 U 仍使奇数情形的输出公平。再平均另外两个 X 得 (Xᵢ+2r−2Xᵢr²)/2=r。每列单独无信息。三列合读确定 T，列本身独立，所以费用与 O 均为 H=h₂(r)。
给定两列后，若两枚 X 的和为 0,1,2，则后验依次为 r/2、(1+r)/2、1−r/2。记
```math
V=(1-r)^2 h_2(r/2)+2r(1-r) h_2((1+r)/2)
           +r^2 h_2(1-r/2).
\tag{6101}
```
# 8835　只改变独立补列数
取 k=3。若 n=4，补一列常量。贪心可以先取补列，再取一活跃列，最后两活跃列逐历史的增益相同，故获得 H−V。若第一步先取活跃列，则给定第一列所有正概率结果时第二个活跃列都有正增益，再读两活跃列后第三个活跃列仍有正增益，因此最后合得 H。故最坏并列 G=H−V。若 n=5，则补两列常量，最坏贪心先取这两列，最终 G=0。
第 1424 次有理区间运算逐格检查边缘与后验，再按 16 个两列组合平均。以 nat 计，
```math
\begin{split}
 0.60472193715928&<H<0.60472193715929,\\
 0.55305587435052&<V<0.55305587435053,\\
 0.05166606280876&<H-V<0.05166606280877,\\
 0.08543771878272&<(H-V)/H<0.08543771878273 .
 \end{split}
```
程序接 [第 2617 稿区间算术](https://chatgpt.com/space/page_284986d828e0819192abc0b75930779f)。代数恒等式的依据是 (6100)，区间包含零只作核对。
```python
from itertools import product
def H(p):return -p*lg(p)-(1-p)*lg(1-p)
r=rt(I(1)/2)
row=[(i,j,(r if i else 1-r)/2) for i,j in product(range(2),repeat=2)]
def table(i,j,l):
 a,b,c=row[i],row[j],row[l]
 d=a[0]+b[0]+c[0]
 event=(a[1]+b[1]+c[1])%2 if d%2 else int(d==2)
 return event,a[2]*b[2]*c[2]
def zero(x):assert x.l<=0<=x.u and x.u-x.l<10**8
for i in range(4):
 total=sum(table(i,j,l)[0]*table(i,j,l)[1] for j,l in product(range(4),repeat=2))
 zero(total-r*row[i][2])
rem=I(0)
for i,j in product(range(4),repeat=2):
 q=sum(table(i,j,l)[0]*table(i,j,l)[1] for l in range(4))/(row[i][2]*row[j][2])
 expected=[r/2,(1+r)/2,1-r/2][row[i][0]+row[j][0]]
 zero(q-expected)
 rem+=row[i][2]*row[j][2]*H(q)
for x in (r,r/2,(1+r)/2,1-r/2,H(r),rem,H(r)-rem,(H(r)-rem)/H(r)):print(show(x,14))
```
