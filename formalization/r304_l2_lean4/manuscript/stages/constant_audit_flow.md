# 常数问题独立核查 A：一次稀疏抽样的实际流与半对数门槛

**性质。** 以下为独立的定理和证明，不借助盲验、(I3) 或原稿渐近结论。不把校准门槛 $1/2$ 当成一般树最少读数的首项系数；后者另需论证。所列证书检验有限恒等式和指数运算，不是形式化的一般概率论证明。

## A1 条件熵与边际熵用同一实际流

给有限背景 $W$、隐藏变量 $U$、中心 $J=J(W,U)$、字 $X\in\{0,1\}^n$。记 $\pi$ 为 $\mathrm{Ber}(a)$ 乘积；$Q$ 为围绕 $J$ 的独立 $b$ 翻转。令
\[
 K_c=E D(P_{X|W,U}\Vert Q),\qquad K_m=E D(P_{X|W}\Vert\pi).
\]
$k\to\infty$，$K_c+K_m=O(n\ln k/k)$。有 $n$ 行，允许部分为零。每行给 $W$ 后是自适应程序，真实路径 $T_i(x)$ 长至多 $k$。给定 $W$ 及一个取值数不超过常数的隐藏标签 $B_i=B_i(W,U)$，可从这行问答计算 $h_i=h_i(B_i,x)\in[0,1]$。路径不看标签。任意重叠、复用均可。固定 $c>0,\ 0<\eta<1/10$，置
\[
  \mu=c\ln k/k,\quad \rho=k^{-1+\eta},\quad t_*=k^{-1/2-\eta},
  \quad \beta=1/2-3\eta.
\]
取公开独立的伯努利 $\rho$ 行集 $S$，标签 $B_S$ 只给分析。存在时间 $0<t\le t_*$ 和新字 $Z$，保留原始 $(W,U,X,S)$ 律，满足
\[
\begin{split}
 E\sum_i h_i(U,Z)&\ge E\sum_i h_i(U,X)-K_c/\mu-o(n),\\
 E d_H(X,Z)&\le nt_*,\\
 E D(P_{Z|W,U,S}\Vert Q^t)&=O(n\mu),\quad
 E D(P_{Z|D}\Vert\pi)=O(n\rho),\quad D=(W,S,B_S).
\end{split}\tag{C1}
\]
$Q^t$ 是把 $Q$ 的每个参数分别换成 $e^{-t}q+(1-e^{-t})a$ 所得乘积。还可在 $D$ 中加任何在起点按 $W,U,S$ 确定、条件熵 $O(n\rho)$ 的记录。设
\[
   L_e(Z)={\mu\over\rho}\sum_{i\in S:e\in T_i(Z)}h_i(B_i,Z),
   \qquad z(x)=\theta Q_{1}(x)/\pi_1(x),
\]
其中 $\pi_1$ 仅指单点边际，$Q_1$ 为中心一的单点翻转，$\theta=(a-b)/(1-2b)$。则
\[
 E\sum_{e:L_e(Z)\le\beta\ln k}
    \big(E[J_e|D,Z]-z(Z_e)\big)^2=o(n),\qquad
 E\#\{e:L_e(Z)>\beta\ln k\}\le cn/\beta.                     \tag{C2}
\]
即使 $Z$ 与 $S$ 相关，也不必把实际势与代理势分开，不要求抽样组的列数先验有界。

### 证明

从 $X$ 出发，给 $W,U,S$，实际运行下列有限状态连续时间链：
\[
 F(x)=(\mu/\rho)\sum_{i\in S}h_i(B_i,x),\quad
 w_e(x)=\exp[-L_e(x)].
\]
以速率 $w_e$ 从 $\pi_1$ 重抽位置 $e$。每列速率至多一，故 Hamming 距离界立即成立。翻转 $e$ 时，未问 $e$ 的程序路径及得分不变，询问 $e$ 的名单在两端相同。故对 $y=x^e$，
\[
   w_e(x)\exp F(x)=w_e(y)\exp F(y).                           \tag{C3}
\]
实际速率和势对给了 $D$ 的较小背景依然已知；后续不另抽行。记 $X^t$ 时刻 $t$ 的字。给较大背景 $W,U,S$ 用参照 $Q^t$，给较小背景 $D$ 用固定参照 $\pi$，费用记 $K(t)$ 和 $M(t)$。有 $K(0)=K_c$，$M(0)\le K_m+H(B_S|W,S)+O(n\rho)=O(n\rho)$。

先核对动态恒等式。对任一背景值，记当前质量 $p_x$、乘积参照质量 $q_x$，$x^e=y$，
\[
 A_{xe}=p_xw_e(x)\pi_1(1-x_e),\quad
 B_{xe}=p_yw_e(y)\pi_1(1-x_e)q_x/q_y.
\]
写 $\mathfrak d(A,B)=A\ln(A/B)-A+B$，$\mathcal L=E_{\rm bg}\sum_{x,e}\mathfrak d(A_{xe},B_{xe})$。所有正时间状态满支撑，因为 $w_e>0$ 且两种答案有正概率。由 (C3)，在求 $D(p\Vert q)-E F$ 的导数时真实质量变化项为 $\sum A\ln(B/A)$；$\sum(B-A)=E\sum_e w_e c_e$，其中 $c_e(x)=\pi_1(x_e)/q_e(x_e)-1$。显式参照变化项为 $-E\sum_e c_e$，在 $\pi$ 情形恒为零。因此
\[
   (E F-K)'=\mathcal L_c-E\sum_e(w_e-1)c_e,\qquad
   (E F-M)'=\mathcal L_m.                                     \tag{C4}
\]
两式用的是同一个 $E F$。从正时间积分再让起始时间退到零即可。

**条件漂移。** 固定时刻，在当前字上仅对抽中行 $i\in S$ 另以 $1-\exp(-\mu h_i/\rho)$ 独立抽签。其问答并集覆盖 $e$ 的概率为 $1-w_e$。给 $W,U,S$，把这第二次抽签与不依赖当前字、每行概率 $1-e^{-\mu/\rho}$ 比较，KL 至多 $(\mu/\rho)|S|$（二元 KL 关于参数凸，两个端点的费用至多 $\mu/\rho$）。连同当前字，平均费用至多 $K(t)+n\mu$。在参照下固定抽签，按给定次序执行抽取的程序。每个物理位置只在首次读时计入 $c_e$，它在给定此前问答后均值为零且有统一界；至多 $n$ 项，停后补零。由有界变量指数矩得到参照对数矩上界 $Cns^2$（任意实 $s$），故由熵变分
\[
   |E\sum_e(w_e-1)c_e|\le C\sqrt{n(K(t)+n\mu)}.                \tag{C5}
\]
这里第二次抽签只是同一时刻估计漂移的辅助试验。若要直接验证所用指数矩，中心变量 $V$ 在 $[-C,C]$，对数矩的二阶导数为倾斜律方差至多 $C^2$。变分式则由对倾斜律的 KL 非负得到。

$0\le E F\le n\mu$，且 $t_*/\sqrt\mu=o(1)$。在 $K(t)$ 首次大于 $K(0)+2n\mu$ 以前，(C5) 绝对积分 $o(n\mu)$，与 (C4) 矛盾，故全程有 $K(t)=O(n\mu)$。积分 (C4) 得
\[
  E F(X^t)\ge E F(X)-K_c-o(n\mu),\quad
  M(t)=O(n\rho),\quad
  \int_0^{t_*}(\mathcal L_c+\mathcal L_m)=O(n\rho).
\]

**抽样去偏。** 给定 $W,U$，$S$ 的原始边际不变。于是 $I(S;X^t|W,U)\le K(t)=O(n\mu)$。把 $S$ 与 $X^t$ 按给定 $W,U$ 后独立的联合律比较，对固定 $x$ 有
\[
 \ln E_S\exp\left[s\sum_i(1_{\{i\in S\}}-\rho)h_i(B_i,x)\right]
       \le C s^2 n \rho,\qquad |s|\le1.
\]
由 $1+y\le e^y$ 和二阶展开即得。熵变分以 $s=\pm\sqrt{\mu/\rho}$ 给
\[
   |E F(X^t)-\mu E\sum_i h_i(B_i,X^t)|
          \le C n\mu\sqrt{\mu/\rho}=o(n\mu).
\]
这一步是控制同一份抽签既参与演化又计分所必需；没有假定终点与抽签独立。

**去权。** 在 $[t_*/2,t_*]$ 选一个确定时刻使 $\mathcal L_c+\mathcal L_m=O(n\rho/t_*)$。两组有向边流量投到较小背景，正向相等。对数和不等式及 $(\sqrt A-\sqrt B)^2\le\mathfrak d(A,B)$，给两组反向流量的平方根距离平方和上界 $2(\mathcal L_c+\mathcal L_m)$。从当前字 $y$ 表示反向流量，除去公共因子 $p_yw_e(y)\pi_1(y_e)$ 后，比较的是
\[
 E[Q^t_{J_e}(1-y_e)/Q^t_{J_e}(y_e)\mid D,X^t=y]
                    \quad\text{和}\quad \pi_1(1-y_e)/\pi_1(y_e).
\]
这里 $w_e$ 在两种背景同样可见。两个比有统一上下正界，前者关于 $E[J_e|D,y]$ 的斜率绝对值有正下界。理想后验 $z_t(y_e)$ 下两者相等，且 $z_t-z=O(t_*)$。从而得到 (C2)，因为 $\rho k^\beta/t_*=k^{-\eta}$，并且 $\sum_e E L_e\le k n\mu$. 证毕。

**可直接推出的变式。** 若每个输入上每列至多有 $Ck$ 个实际访客，则 $c C<1/2$ 时取适当 $\eta$ 有全体校准。证明不能简单对 $Z$ 使用独立二项尾。给定 $W,U,x$，设 $N_e$ 为抽中访客数，$d_e$ 为访客总数，则
\[
  E_S\sum_e |N_e-\rho d_e|\le \sqrt{n\rho\sum_e d_e}\le n\sqrt{\rho k}.
\]
改变一枚抽签至多使和改变 $k$。按次序揭示，将两分支均值之差乘以中心化伯努利抽签，迭代指数矩得到对数矩至多 $C' n \rho k^2 s^2$，$|s|k\le1$。同一熵变分给真实期望至多 $n\sqrt{\rho k}+C' nk\sqrt{\rho\mu}=o(n\rho k)$。这里可以对每行乘任何由当前字和标签确定的 $[0,1]$ 权。因此超门槛数为 $o(n)$。即使无次数上界，也可把 (C2) 的坏集换成全表 $k^{-1}\sum_{i:e\in T_i}h_i > (\beta-\eta)/c$，只多 $o(n)$。

**边界。** 取小 $c$ 确实能把坏列比例任意压小，但误差支付 $K_c/\mu$ 会相应变大；例如已知解码错误趋于 $b$ 时，该支付除以 $n$ 不必趋于零。这不是普遍的 $1/(2A)$ 或 $1/(2\Lambda)$ 读数常数证明。
