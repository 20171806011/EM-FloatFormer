# 三张票，两次调用，公开反馈值多少

## 问题和精确答案

必须调用两个阶段。$B$ 每次一张票，$A$ 每次两张，共三张。两行独立抽样，第二次实验的选择可以依赖第一次的公开标记。给定两个有限概率对，不要求字母表一样。记

$$
F(B,A)=\sum_i D_A(P_i^B,Q_i^B).
$$

预先排程只有 $BB,BA,AB$，后两者值相同。先做 $A$ 就只剩 $B$。先做 $B$ 则可在各标记上取两种后续中较大的一项，至少达到 $BA$ 的值。因此

$$
V_{\rm fixed}=\max(F(B,B),F(B,A)),\qquad
V_{\rm adapt}=\sum_i\max\{D_A(P_i^B,Q_i^B),D_B(P_i^B,Q_i^B)\}.
$$

这两个值都是所允许实验与终端检验的最大区分能力。对替换保证来说，越大就越难控制。未授权任意控制器获得第一次的隐藏输入。

**定理。** 若 $\operatorname{TV}(A)=\operatorname{TV}(B)=d$，则对任意有限字母表

$$
0\le V_{\rm adapt}-V_{\rm fixed}
\le\frac{d(1-d)}3\le\frac1{12}.
$$

每个 $0<d<1$ 都有满足单向支撑条件的二元取等例。代数上界允许零格，无需支撑条件。相同的局部总变差是关键。取首格概率 $B=(13/20,3/20)$，$A=(1,2/5)$，分别表示左、右两行的首格，局部总变差是 $1/2$ 和 $3/5$。反馈增益为 $9/100>1/12$。这个算例见 `check.py` 的 `schedule_samples`。

### 达到上界

令 $s=(1-d)/3$，把首格叫作高，则

| 模块 | 左行高概率 | 右行高概率 |
|---|---:|---:|
| $B$ | $1-2s$ | $s$ |
| $A$ | $1$ | $3s$ |

按 $B$ 的标记分解，直接代入得

| 第一标记 | 再用 $B$ 的贡献 | 再用 $A$ 的贡献 |
|---|---:|---:|
| 高 | $d$ | $d(1+s)$ |
| 低 | $sd$ | $0$ |

两个固定方案都给 $d(1+s)$，高后选 $A$、低后选 $B$ 给 $d(1+2s)$。终端取第二个标记为高的指示即可在该自适应方案取等。$d=1/2$ 时固定值 $7/12$，反馈值 $2/3$。两行左概率都可用三个位置实现。[REALIZATION.md](REALIZATION.md) 给出相应装置。若改用翻转率 $1/8+s_{\rm leaf}/4$ 的公平位预测，两种计划下可以实现的最优错误率之差分别为 $7/48$ 和 $1/6$。两种计划的最坏任务可以不同。

## 上界证明第一步，将抵消量写成均值

设 $0<d<1,\ m=1-d$。对于任一对行 $(p_i,q_i)$，设

$$
\mu_i=\min(p_i,q_i),\qquad
w_i^+=(p_i-q_i)_+/d,\qquad w_i^-=(q_i-p_i)_+/d.
$$

两套 $w$ 分别是概率分布且支撑不交。以 $w_i^\pm$ 为权重，赋值 $x_i^\pm=\mu_i/(m w_i^\pm)$，零权时令值为零。记 $B$ 的正负两种样本为 $U,V$，$A$ 的负正两种为 $W,Z$。分别取独立样本计算交叉均值。令 $u=EU,\ v=EV$，则 $u+v\le1$，同样 $EW+EZ\le1$。记

$$
 f_Y(x)=E\min(x,Y),\qquad M=E f_V(U)=E f_U(V).
$$

对格子 $p,q$ 与 $r,s$，令 $\mu=\min(p,q),\nu=\min(r,s)$。按各自较大的分量分四种情形，直接展开有

$$
\min(pr,qs)=\mu\nu+
 \min((p-q)_+\nu,\mu(s-r)_+)+
 \min((q-p)_+\nu,\mu(r-s)_+).
$$

将第二实验 $C$ 的格子求和，$D_C(p_i,q_i)$ 等于

$$
p_i-m\mu_i-dm\left[w_i^+ f_{C^-}(x_i^+)+w_i^- f_{C^+}(x_i^-)\right]
$$

其中首格来自 $B$，$C^\pm$ 是第二实验的正负样本。设

$$
\begin{array}{ll}
P=E(f_V(U)-f_W(U))_+,&N=E(f_W(U)-f_V(U))_+,\\
P'=E(f_U(V)-f_Z(V))_+,&N'=E(f_Z(V)-f_U(V))_+.
\end{array}
$$

相对于固定第二次用 $B$ 或 $A$ 的增益，分别是每格差的正部和负部的和。正负权重支撑不交，故相对最佳固定方案的增益恰为 $dm\min(P+P',N+N')$。剩下要证这个最小值不超过 $1/3$。

## 第二步，同一侧的两个增益不能同时很大

写 $f=f_V,\ g=f_W$。两者在非负轴上非负非减、不超过自变量，并且 $0\le x\le y$ 时 $x f(y)\le y f(x)$，对 $g$ 同理。这些由 $\min(x,Y)$ 逐项得到。对 $x\le y$ 有

$$
f(x)g(y)+f(y)g(x)\le y\min(f(x),g(x))+x\min(f(y),g(y)).
$$

若两点的较小函数相同，把另一个函数用自变量上界代替。若 $f(x)\le g(x)$ 而 $g(y)\le f(y)$，第一项至多 $xg(y)$，第二项至多 $xf(y)\le yf(x)$。另一种交叉情况交换函数。该式关于两点对称，取两个独立的 $U$ 样本并平均得

$$
 M\,Eg(U)\le u\,E\min(f(U),g(U)).
$$

代入 $Eg(U)=M-P+N$、$E\min(f(U),g(U))=M-P$，得到

$$
0\le P\le M,\quad 0\le N\le u-M,\quad
(u-M)P+MN\le M(u-M). \tag{1}
$$

用 $(v,P',N')$ 替代 $(u,P,N)$ 也成立。交换两侧可设 $u\ge v$。假定 $P+P'>1/3$ 且 $N+N'>1/3$，则 $M>1/6$，又有 $M\le v$。因 $P'\le M$，第二侧式 (1) 可把 $v$ 放大到 $u$。两式相加得 $u/3<2M(u-M)\le u^2/2$，故 $u>2/3,\ v<1/3$。于是 $v-M<M$，再由第二侧式 (1) 得 $P'+N'\le M$。若 $v=M$，用 $N'=0$ 即可。

## 第三步，利用小均值侧的凹性

取 $c=3g(1/3)\in[0,1]$。有 $f(x)\le\min(x,1/3)$，$g(x)\le1$。用 $g$ 单调和比值非增，分 $x\le1/3$ 与 $x\ge1/3$ 得

$$
c f(x)\le g(x)\le c x+(1-c)/3.
$$

右边也覆盖 $f(x)$。若 $f\ge g$，有 $2(f-g)\le2(1-c)f\le(1-c)(1-f)$。若 $g>f$，用 $g\le1$。合起来并平均得

$$
2P\le(1-c)(1-M-N),\qquad N\le cu+(1-c)/3-M. \tag{2}
$$

令 $a=1/3-M,\ b=a+N'$。有 $0\le a\le b\le1/3$。由假设和 $P'+N'\le M$ 得 $P>b,\ N>1/3-N'$。将后者和 $u\le1-M$ 代入式 (2) 的第二式，有 $(1-c)(1/3+a)\le a+b$。由于

$$
2b(1/3+a)-(a+b)(1/3+b)=(b-a)(1/3-b)\ge0,
$$

式 (2) 的第一式推出 $2P\le(1-c)(1/3+b)\le2b$，矛盾。边界 $d=0,1$ 时，固定值至少为 $d$，任一自适应树的共同质量至少 $(1-d)^2$，故增益至多 $d(1-d)=0$。

## 形式化入口

[CarryCurve](CarryCurve.lean) 和 [CarryMoment](CarryMoment.lean) 给出 `paired_min`、`moment_pair`、`side_bound` 及 `fit_side`。[CarryThird](CarryThird.lean) 的 `one_third` 只假设有限非负样本、$u+v\le1$ 和 $EW,EZ\le1$，不要求 $W,Z$ 来自同一实验。[CarryCancel](CarryCancel.lean)、[CarryProduct](CarryProduct.lean)、[CarryGain](CarryGain.lean) 把它转回概率对，主结论为 `adaptive_third` 与 `one_twelfth`。[CarrySharp](CarrySharp.lean)、[CarryTickets](CarryTickets.lean) 和 [CarryBit](CarryBit.lean) 给出 `all_sharp`、`peak_physical` 与 `signal_peak`。
