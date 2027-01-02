# B747｜公平二元高费用曲线的收敛展开和全局平方界

接 [公平二元的标量方程](https://chatgpt.com/space/page_787ec9ad57888191b0c7b433beda5fae)。本篇求高费用侧的精确首项和后续两项，并证明在充分大 t 存在收敛级数。在先取预算极限后，固定根行上限对这整段高费用曲线最终没有影响。
# 3583　定理 747 · 公平二元高价解析展开
对任意固定 1<L≤∞，在 (676) 的记号下，
```math
\boxed{\quad
 P_\infty(t)=2\sqrt t+\frac{1}{9\sqrt t}
       -\frac{8\sqrt{110}}{2025\,t}
       +\frac{202201}{16839900\,t^{3/2}}+O(t^{-2}).
 \quad}
\tag{680}
```
去掉 2√t 后，是 t^{-1/2} 在零处的收敛幂级数。任何两个固定帽在充分大 t 的整个函数值严格相同。充分大的阈值可随帽变化。此处 t 表示 d/S² 的极限值。
# 3584　代价对斜率平方的严格全局下界
取公平单形状 (1+y,1−y)，0≤y≤1，写 D=j(r)，N=Eₚr log²r，A=[Φ(1−y)−Φ(1+y)]/2。设 β=A/D≥0，c=2−N/D。则
```math
c\ \ge\ \tfrac92\beta^2,
 \qquad\text{单形状 }y>0\text{ 时严格}.
\tag{681}
```
证明。写 dₙ=1/[(2n)(2n−1)]，aₙ=1/[(2n)(2n+1)]，Hⱼ=∑_{l=1}^j 1/l，H₀=0。由 Taylor 展开，
```math
D=\sum_{n\ge1} d_n y^{2n},\quad A=\sum_{n\ge1}a_n y^{2n+1},
 \quad 2D-N=\sum_{n\ge1}2H_{2n-2}d_n y^{2n}.
```
最后一式也可对 (1+y)^s 的二项系数在 s=1 取两阶导得到。由 Cauchy，
```math
A^2\le D\sum_{n\ge1}(a_n^2/d_n)y^{2n+2},\qquad
 2H_{2n}d_{n+1}\ge(9/2)\,a_n^2/d_n.
```
n=1 取等，n=2 左右为 5/36 和 27/200，严格。n≥3 用 H_{2n}≥49/20>9/4 及 (2n−1)(2n+2)<(2n)(2n+1)。y=1 由收敛级数延拓，仍有严格项。这证 (681)，并用凸性将非严格式延到全部 K。
# 3585　局部最优分支与收敛级数
由奇函数 β(y) 在零点导数 1/3，c 对 z=β² 在零处有解析表示
```math
c(z)=K z+M z^2+N_3 z^3+O(z^4),\qquad
 K=9/2,\quad M=99/20,\quad N_3=7047/700 .
\tag{682}
```
本篇 K 在此后用作常数。由 (681) 的严格性及紧性，若 r↓0，则使 (c+r²)/β² 最小的单形状必趋 y=0。下列函数的定值只用这个局部段。具体设
```math
\psi(r)=\frac14\left[\min_{z>0}
       \frac{c(z)+r^2}z\right]^{-1},
```
r>0 充分小，极小值只在上述邻域寻求，ψ(0)=1/(4K)。令 z=r u，驻点方程为
```math
M+2N_3 r u+O(r^2u^2)=1/u^2 .
```
任何局部最小者均有 u→1/√M，由隐函数定理存在唯一正的解析支。它最终在任意固定帽内。故 ψ 有零点右侧的解析延拓，并且
```math
\psi(r)=a[1-br+e r^2+O(r^3)],\qquad
 a=\frac1{4K},\quad b=\frac{2\sqrt M}K,\quad
 e=\frac{4M}{K^2}-\frac{N_3}{M K}.
\tag{683}
```
这里 r² 取 (674) 中的参数 y 除以 λ，因而 gλ(y)=λ⁻¹ψ(√(y/λ))。由 (681)，Cλ(s)≤s²/(8Kλ)，对 s∈[0,1] 一致保证大 λ 时只用这个解析支。
写 Cλ(s)=s²F(√s/λ)/λ。令 h=√s/λ，(675) 等价于
```math
\begin{aligned}
 2F(h)+\tfrac h2 F'(h)&=\psi(h\sqrt{F(h)}),\\
 F(h)&=\int_0^1 r\,\psi(h\sqrt r\sqrt{F(h\sqrt r)})\,dr .
 \end{aligned}
\tag{684}
```
在小复圆盘上的有界解析函数空间，取以 a/2 为中心、半径 a/4 的闭球，平方根取正值延拓。积分算子在小半径 R 下映回此球，对一致范数的 Lipschitz 常数≤C R，因 ψ′ 和平方根导数在相应紧邻域中有界。由压缩原理得解析解，正实段由 (675) 的唯一性与实际解吻合。故这里的幂级数在充分小圆盘内收敛。
# 3586　优化对偶价格
令 F(h)=f₀+f₁h+f₂h²+⋯，代入 (684) 比较系数，
```math
\begin{aligned}
 f_0&=a/2=1/36,\\
 f_1&=-(2/5)a b\sqrt{f_0}=-\sqrt{55}/2025,\\
 f_2&=a[-b f_1/(2\sqrt{f_0})+e f_0]/3=7943/16839900 .
 \end{aligned}
```
式 (676) 中 λ≥√(t/2)/2→∞，因此 Cλ(1)=λ⁻¹F(1/λ)，小参数为 t^{-1/2}。设 λ=√t z，目标除以 √(2t) 后为
```math
2z+\frac1{4z}+\frac1{t z}F\big(1/(\sqrt t z)\big).
```
在零参数下唯一最优 z=1/√8，二阶导严格正。紧区间上一致收敛及隐函数定理给最优 z 的实解析支。为求到 t^{-3/2}，先把 λ 取为 √(t+4f₀)/√8，它精确最小化 2λ+(t/4+f₀)/λ。其余项在该处一阶导 O(λ^{-3})，全目标在最优点邻域二阶导至少为正的常数乘 λ^{-1}，故重新最小化对数值的影响≤O(λ^{-5})。于是
```math
P_\infty(t)=2\sqrt{t+4f_0}
       +\frac{8\sqrt2 f_1}{t+4f_0}
       +\frac{32 f_2}{(t+4f_0)^{3/2}}+O(t^{-2}).
```
展开即得 (680)。全部解析分支对于固定正帽最终相同，证明也给相同曲线的结论。
# 3587　符号复算
下面两段为第 372、373 条。第一段从根概率函数取 Taylor 级数并复合求逆，第二段代入方程系数。输出逐项列在末尾。
```python
import sympy as s
y,b=s.symbols('y b')
D=((1+y)*s.log(1+y)+(1-y)*s.log(1-y))/2
N=((1+y)*s.log(1+y)**2+(1-y)*s.log(1-y)**2)/2
B=((1-y)*s.log(1-y)-(1+y)*s.log(1+y)+2*y)/2
def cut(f,m=9,z=y):
    return s.series(f,z,0,m).removeO().expand()
d,n,bb=[cut(f,12) for f in [D,N,B]]
beta= cut(bb/d,8)
cost= cut((2*d-n)/d,8)
print('beta',beta,'cost',cost)
q=3*b
for _ in range(4):q=cut(q+3*(b-beta.subs(y,q)),8,b)
f=cut(cost.subs(y,q),8,b)
print('inverse',q,'cost(beta)',f)
print('K',f.coeff(b,2),'M',f.coeff(b,4),'N',f.coeff(b,6))
```
```python
from sympy import Rational as Q,sqrt,simplify
K,M,N=Q(9,2),Q(99,20),Q(7047,700)
a=1/(4*K)
b=2*sqrt(M)/K
c=b**2-N/(M*K)
f0=a/2
f1=simplify(-2*a*b*sqrt(f0)/5)
f2=simplify(a*(-b*f1/(2*sqrt(f0))+c*f0)/3)
print(a,b,c,f0,f1,f2)
print(4*f0,simplify(8*sqrt(2)*f1),32*f2-4*f0**2)
```
```
beta 281*y**7/28350 + 17*y**5/945 + 2*y**3/45 + y/3 cost 59*y**6/540 + 7*y**4/36 + y**2/2
inverse -2349*b**7/1750 - 27*b**5/175 - 18*b**3/5 + 3*b cost(beta) 7047*b**6/700 + 99*b**4/20 + 9*b**2/2
K 9/2 M 99/20 N 7047/700
1/18 2*sqrt(55)/15 1822/3465 1/36 -sqrt(55)/2025 7943/16839900
1/9 -8*sqrt(110)/2025 202201/16839900
```
