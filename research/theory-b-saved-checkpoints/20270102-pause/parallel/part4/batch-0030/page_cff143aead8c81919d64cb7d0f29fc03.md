# B1749｜最佳方差 (116−3√15)/264 的两点实现与核对

承 [(3698) 的极值](https://chatgpt.com/space/page_791e78d76c388191bbec1d673d300251) 与 [标量限制 (3702)–(3704)](https://chatgpt.com/space/page_0794c4e3af4081919f154d74a0f95a09)。此处的第四列与第三列物理输入独立，脚本用到的信息均可由已经读到的输入直接计算。
# 6273　两个长度值的准确实现
沿用 P=√(5/6)，Q=√(2/3)，a=11/16，d=5/16。让 w 取 b=√(5/27)、B=6/5，概率 λ=(B−1)/(B−b)、1−λ。定义非负系数
```math
k_1=P(1+w)/2,\quad k_2=\sqrt{(-5w^2+34w-5)/24},\quad
 \rho=\sqrt{(16w-6)/(11w)},\qquad z=Q/\mathbb E[\rho k_2].
                                                               \tag{3705}
```
有 0<z<1。可用 0.4303<b<0.4304、0.25<λ<0.27，低点的 ρ>0.42、k₂>0.59，高点 ρ=1、k₂>1.08。故分母>0.25·0.42·0.59+0.73·1.08>Q。没有依赖数值舍入确定合法性。
第三列 J=(w,ξ,ζ)，ξ 公平，ζ 均值 z，三者独立。第四列 D 以概率 d 选择只看两根的模式，以概率 a 给普通符号向量 (ω_b,ω_B)，两分量分别取均值 ρ(b),ρ(B) 的独立 ±1 符号，高点分量恒为 1。整个 D 与 J 及 X,Y 独立。令 K=k₁ e₁+ξ k₂ e₂。保留 (3695) 的第一种模式；在第二种模式取
```math
f=T K/a,\qquad
 T=\begin{cases}
 X,&\xi\zeta\omega_w=1,\\
 Y,&\xi\zeta\omega_w=-1 .
 \end{cases}                                                 \tag{3706}
```
只有实际需要的那一分量被脚本采用。X=Y 时平均第四列后得 X(Pe₁+K)，第三列再平均给 2XP e₁。X=−Y 时平均第四列后为 XρξζK，第三列再平均给 XQe₂。故两次都得到 S。与 (3695) 一样，按两强根同时取反，两后位根均为零。
令 L=‖K‖²=11w/6。由 (3705) 精确有
```math
\frac da\|K-(a/d)Pe_1\|^2=1,\qquad
           L/a-\rho^2L=1,\qquad \mathbb E L=11/6 .
```
前两式给第四列逐格容量一，第三列两种条件二次矩为 𝔼 L−P² 和 𝔼(ρ²L)−Q²，均为一。全部 f 可见，(3569) 恰为一。(3704) 取等，因此
```math
T_*=\frac{116-3\sqrt{15}}{264},\qquad
 \kappa_{M=1}=20+4T_* =21.58153106002087499\ldots .           \tag{3707}
```
这里 κ 按第 6267 节的等概率四态、指定根方向计算。任一 M 时将 (3697) 的 25/66 换成 T★。与 (3681) 同理，先只略提高前两根的内积，保持 H₃,H₄ 及原脚本不变，给任意预定余项留严格余量，故以此新常数代入 (3681) 的充分条件也成立。这完成定理 1747 的可达方向。
# 6274　符号复算
以下独立于浮点优化，用根式求支撑直线、容量及 (3707)。最后几行只是显示校准值。
```python
import sympy as s
r=s.Rational
w=s.Symbol('w',positive=True)
P=s.sqrt(r(5,6))
Q=s.sqrt(r(2,3))
a=r(11,16)
d=1-a
b=s.sqrt(r(5,27))
B=r(6,5)
h=(B-1)/(B-b)
def av(y):
    return s.simplify(h*y.subs(w,b)+(1-h)*y.subs(w,B))
K=P*(1+w)/2
L=11*w/6
Y2=s.factor(L-K**2)
R2=(16*w-6)/(11*w)
assert s.simplify(d/a*((K-a/d*P)**2+Y2)-1)==0
assert s.simplify(L*(1/a-R2)-1)==0
assert av(w)==1 and av(L)==r(11,6)
assert av((K-P)**2+Y2)==1 and av(L*R2)-Q**2==1
for Z in (b,B):
    assert Y2.subs(w,Z)>0 and 0<R2.subs(w,Z)<=1
psi=(27-6/w)*(1+w)**2
line=s.expand(psi+27*(B-w)*(w-b)**2/w)
assert s.degree(line,w)==1
T=s.factor(r(5,528)*av(psi)-r(5,12))
assert s.simplify(av(((K-P)**2+R2*K**2)/2)-T)==0
print('line',line)
print('T',s.radsimp(T),s.N(T,24))
print('K',s.N(20+4*T,24))
print('bias',s.N(Q/av(s.sqrt(Y2*R2)),24))
print('b values',*[s.N(u.subs(w,b),12) for u in [R2,Y2]])
print('B values',*[s.N(u.subs(w,B),12) for u in [R2,Y2]])
```
