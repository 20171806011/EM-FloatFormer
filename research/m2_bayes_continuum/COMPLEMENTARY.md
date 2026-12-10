# 两条符号序列在整个查询区间上的投影

取一个完整的切线区间 $[s_i,s_i+h]$。令 $n=2^k$ 为不小于 $4h/\sigma$ 的最小二次幂，$\delta=h/n$，$\alpha=n^{-1/2}$。临界条带有 $h=r^{4/7}/4$、$\sigma=r/D$，故对充分小的 $r$，$4h/\sigma\le n<8h/\sigma$，$\delta/\sigma\le1/4$，$\alpha\asymp r^{3/14}$。最后一个不足 $h$ 的锚区间可以沿用旧协议。下述结论用于已将活动标签的底先验在矩形内展平的构造；概率模型和消息定义见[主报告](README.md)。

## 相位不随查询编码

设 $P_0(z)=Q_0(z)=1$。当上一级长度为 $n$ 时，递推
$$
P_{k+1}=P_k+z^nQ_k, \qquad Q_{k+1}=P_k-z^nQ_k .
$$
相邻两段的指标不相交，由此两条长度 $n$ 的系数序列均只取 $\pm1$。因 $|u+v|^2+|u-v|^2=2(|u|^2+|v|^2)$，单位圆上逐点有
$$
 |P_k(z)|^2+|Q_k(z)|^2=2n.
$$
每行的模不超过 $\sqrt{2n}$，且对每个 $z$ 至少有一行模不小于 $\sqrt n$。选出的行可随 $z$ 变化，两行及其标签在查询揭晓前已确定。

任一行的任一前缀多项式的模至多 $4\sqrt n$。长度加倍时，取前缀若越过中点，则由前半段整行及后半段的带符号前缀组成；模至多 $\sqrt{2n}+4\sqrt n\le4\sqrt{2n}$。未越过中点时沿用归纳界。

## 连续锚区间上的精确传递

记行系数为 $b_j$，$j=0,\ldots,n-1$，在 $s\in[s_i+j\delta,s_i+(j+1)\delta)$ 上记 $b(s)=b_j$。给定查询 $t$，令 $\vartheta=t\delta/\sigma$、$z=e^{i\vartheta}$。在每个微格用 $s=s_i+(j+x)\delta$ 作换元，定义 $J(\vartheta)=\int_0^1 e^{i\vartheta x}\,dx$，则
$$
 C_b(t)=\frac1h\int_{s_i}^{s_i+h} b(s)e^{its/\sigma}\,ds
 =e^{its_i/\sigma}\frac{J(\vartheta)}n\sum_{j<n} b_j z^j .
$$
对每个 $t\in[0,1]$ 有 $|\vartheta|\le1/4$。由 $\cos x\ge1-x^2/2$，$31/32\le\Re J\le |J|\le1$。因此
$$
 \max_{b=P,Q}|C_b(t)|\ge (31/32)\alpha, \qquad
 |C_b(t)|\le\sqrt 2\,\alpha\quad(b=P,Q).
$$
结论覆盖两个端点，且完全不需要在查询上积分或排除例外查询。

## 切线残差的带权积分

对任意有界变差函数 $w:[s_i,s_i+h]\to\mathbb C$，同样分格，并先固定微格内的位置 $x\in[0,1]$。记 $w_j=w(s_i+(j+x)\delta)$，$A_j=\sum_{i<j}b_i z^i$。离散分部求和给出
$$
 \left|\sum_{j<n}w_j b_j z^j\right|
 \le |w_{n-1}|\,|A_n|+
 \sum_{j<n-1}|w_{j+1}-w_j|\,|A_{j+1}|
 \le4\sqrt n\,(\|w\|_\infty+\operatorname{TV}(w)).
$$
乘单位相位并在 $x$ 上积分、除以 $n$，原投影的模即至多 $4\alpha(\|w\|_\infty+\operatorname{TV}(w))$。对本题的 $R_i(s)=F(s)-F(s_i)-F'(s_i)(s-s_i)$，$F''\in[1,2]$，$R_i$ 从零单调增至至多 $h^2$。取 $w=R_i/h^2$ 即得 $\|w\|_\infty+\operatorname{TV}(w)\le2$，未归一化的曲率残差投影至多 $8h^2\alpha$。这一步在估计后验均值导数时保留了小因子 $\alpha$。

[Complementary.lean](Complementary.lean) 直接构造系数表，并核验单位圆互补恒等式、整行及任意前缀的界、复数分部求和和真实微格内的区间积分。`projected_bounds` 把每个微格的实际指数积分合成上面的两行模界，取的是未除以 $n$ 的和。`projected_weighted` 在实际区间积分上使用同一相对位置处的离散变差预算，给出未除以 $n$ 的加权上界。原状态坐标到微格坐标的仿射换元、以连续总变差控制各离散变差和、将 $R_i$ 代入及渐近的幂换算采用本页推导。18 条声明均已用 Lean 4.36.0 编译及 `leanchecker` 重放。
