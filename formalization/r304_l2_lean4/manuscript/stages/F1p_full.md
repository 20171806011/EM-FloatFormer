# F1p：隐藏全量得分的独立测率，及未抽稀的成批集中

**结论范围。** 以下强化 PC。检验集中时直接数**全部**实际程序，不再抽签，单列下界由对数级改为线性级。作为输入需要有一个条件费 $O(n\ln k/k)$ 的整批中心，局部树只要在真字上与它差 $o(n)$；原双库在所考察的任何有界首项反例上均有这样的整批中心。证明另外给出一个不以打分可见性为前提的流量引理。这里只作必要条件，不声称解出一般树的首项。

## PF1　小背景不必实际决定大背景的得分

先给出有限恒等式，沿用 (C3)–(C4) 的记号。大背景为 $(W,U)$，小背景 $D$ 只需由大背景和独立新带给出且包含 $W$；新带**不参与实际演化**。大背景下取字参照 $Q^s$ 和边际参照 $\pi$ 如 (C1)。真势 $F$、真速率 $w_e$ 在大背景下已知，$x\leftrightarrow y=x^e$ 上 $e^{F(x)}w_e(x)=e^{F(y)}w_e(y)$。实际以速率 $w_e$ 从 $\pi_1$ 重抽。另有在小背景可知的 $\widehat F,\widehat w_e$，满足本身同样的沿边恒等式。先假定速率全正；亦可删掉两份速率都为零、由 $W$ 指定的一组无向边。以下速率和势不显含时间。两笔字费用 $K(s),M(s)$ 分别给大、小背景；适用时要求大背景的条件参照只由 $W,U$ 给定。

以 $\mathfrak d(u,v)=u\ln(u/v)-u+v$ 计各有向流量之差，取 $\mathfrak d(0,0)=0$。大背景真实正向、反向比较同 (C4)，费用 $\mathcal L_c$；给小背景写 $p_x=P(Z_s=x|D)$、$\bar w_e(x)=E[w_e(x)|D,Z_s=x]$，置
\[
 A=p_x\bar w_e(x)\pi_1(y_e),\qquad
 \widehat A=p_x\widehat w_e(x)\pi_1(y_e),\qquad
 \widehat B=p_y\widehat w_e(y)\pi_1(x_e).
\]
$A$ 是大背景真实正向流在小背景的投影。写 $\widehat{\mathcal L}_m,\mathcal E$ 分别为 $\mathfrak d(A,\widehat B),\mathfrak d(A,\widehat A)$ 的各边之和再平均小背景，则
\[
 \begin{aligned}
 (E F-K)'&=\mathcal L_c-E\sum_e(w_e-1)c_e,\\
 (E\widehat F-M)'&=\widehat{\mathcal L}_m-\mathcal E,\qquad
 \mathcal E\le E\sum_e\mathfrak d(w_e,\widehat w_e),\\
 \mathcal R&:= E\sum_e(\sqrt{w_e}-\sqrt{\widehat w_e})^2
                     \ \le E\sum_e\mathfrak d(w_e,\widehat w_e).
 \end{aligned}                                                     \tag{PF1}
\]
这里及下文速率、$c_e$ 无参数时取当前字，$c_e=\pi_1((Z_s)_e)/Q^s_e((Z_s)_e)-1$。第二式按真实投影导出，**无需**小背景下过程具有 Markov 性。确实逐时刻的边际质量导数由 $A$ 给出，代入左侧得 $\sum A\ln(\widehat A/\widehat B)$，而 $\sum\widehat A=\sum\widehat B$。误差界用条件凸性，平方根界用 (C2) 所用的代数式。大背景新带忘掉或保留均无影响。有限链在正时刻各有质量的连通分量内满支撑，先从正时刻积分后退到零即可。

用 $\Delta_e=E[J_e|D,Z_s]-l((Z_s)_e)$ 记校准差，$J_e=J_e(W,U)$。任取常数 $v>0$，对于 $s\le1$ 有
\[
 \sum_e E[1_{\{\widehat w_e\ge v\}}\Delta_e^2]
 \le C_b v^{-1}(\mathcal L_c+\widehat{\mathcal L}_m+\mathcal R)
                                      +C_b n s^2.                 \tag{PF2}
\]
确实投影后大、小两个反向流与 $A$ 的平方根距离平方和分别不超过 $\mathcal L_c,\widehat{\mathcal L}_m$。把大背景反向流中的 $w_e(y)$ **在投影前**换成 $\widehat w_e(y)$，额外平方根距离平方至多 $C_b\mathcal R$，因 $Q^s_e$ 的单点比有界，投影只减此距离。然后按 (C2) 比较：两个反向流共含因子 $p_y\widehat w_e(y)\pi_1(y_e)$；余下两项分别为 $E[Q^s_e(1-y_e)/Q^s_e(y_e)|D,Z_s=y]$ 和 $\pi_1(1-y_e)/\pi_1(y_e)$。两项有统一正上下界，前一项对中心一概率的斜率绝对值有正下界，恰在距 $l(y_e)$ 为 $O(s)$ 的理想后验处相等。取平方三角并去权即得。这里没有把给定正向起点的速率估计误差用于其反端。

## PF2　真字附近的全量见证

令 $W,X,U,J$、两笔原位费用 $K_c,K_m$ 及实际深度至多 $k$ 的程序 $f_i$、访问集 $T_i$ 如 (C11)、PC1，字长和行数都为 $n$。整批中心 $G=G(W,X)$ 可读整字。假定
\[
 \begin{gathered}
 k\to\infty,\qquad n/k\to\infty,\qquad q=\ln k/k,\\
 K_c+K_m + E D(P_{U|W,X}\Vert Q_G)\le K_0 n q,\qquad
                  E\,d_H(G,f(W,X))=o(n).                         \tag{PF3}
 \end{gathered}
\]
这里 $K_0$ 固定，不设小常数。取任意固定 $H\ge1$、$0<\delta<1/4$、$0<\zeta,r<1$。存在固定常数 $L,\gamma>0$，$L$ 仅依赖 $a,b$。对充分大的序列项，以至少 $1-r$ 的概率（只取 $W,X$ 的原律）存在一个字 $z$，满足
\[
       d_H(X,z)\le n k^{-1+\delta},\qquad
       A(z):=d_H(G,f(W,z))\le \zeta n .
\]
至少有 $n k^{-\delta}$ 个不同的列 $e$ 满足
\[
 \begin{gathered}
 u_e(z)=k^{-1}\#\{i:e\in T_i(z)\}\le L,\qquad
 y_e\in\{z,z^e\},\qquad A(y_e)\le\zeta n,\\
 M_e(y_e):=\sum_{i:e\in T_i(y_e)}1_{\{G_i\ne f_i(W,y_e)\}}
                  > k\,[H A(y_e)/n+\gamma].                     \tag{PF4}
 \end{gathered}
\]
此处 $y_e$ 是一整个候选字而非其第 $e$ 位，可逐列选择。与 PC 不同，这里无抽样访客条件，失配数也不再按签样计算。若 $G$ 恰是局部判决本身，可用 $G=f(W,X)$；若只有 $o(n)$ 的差异，不能直接更换 (PF4) 中的 $G$。

原双库取各向可用的全读或局部中心使四费为 $O(nq)$，另有实际局部判决对应的整批条件费 $o(n)$，则 (PF3) 的末项自动成立：给 $W,X$ 的各目标位真实一概率分别与两种参照参数的平方差之和都是 $o(n)$，由各自的 KL、链式凸性和 Pinsker 即得；不同中心参数差恰为 $c_b=1-2b$。这里允许 $\tau$ 以任意速度趋零。按固定参数先取字长下极限可令 $n/k\to\infty$。

## PF3　整管内的有符号误差

记
\[
 d_i(z)=1_{\{U_i\ne f_i(W,z)\}}-b,\quad
 D(z)=\sum_i d_i(z),\qquad D_e(z)=\sum_{i:e\in T_i(z)}d_i(z).
\]
下文 $D(z)$ 只作函数名，小背景另写 $D_1$。固定 $L$ 后除概率 $o(1)$，对 $d_H(X,z)\le n k^{-1+\delta}$ 的每一个 $z$ 同时成立：

1. $|D(z)-c_b A(z)|\le n k^{-\delta}$；
2. 在 $u_e(z)\le L$ 的列，除不足 $n k^{-\delta}$ 列，$|D_e(y)-c_bM_e(y)|\le k^{1-\delta}$ 对 $y=z,z^e$ 均成立。

证明：给 $W,X$ 后先用 $Q_G$，每个 $d_i$ 的期望为 $c_b1_{\{G_i\ne f_i\}}$。第一项对每个固定 $z$ 的失败率至多 $2e^{-2n k^{-2\delta}}$。第二项每列两端的失败指示 $B_e$ 只用入访的目标位，因入访名单沿边一致，故任一目标位涉及至多 $k$ 项；其均值至多 $4e^{-2 k^{1-2\delta}/L}$。对任意非负函数 $g_e$ 在这种依赖下有 $E\prod_e g_e\le\prod_e(Eg_e^k)^{1/k}$：逐个目标位积分，每次对涉及它的至多 $k$ 项用 Hölder，缺项补一，已积分的各项 $k$ 次幂可在下一次同次 Hölder 中直接续积。以 $g_e=\exp(k^{-2\delta}B_e/L)$ 使用，得
\[
   P\{\textstyle\sum_e B_e\ge n k^{-\delta}\}
                  \le \exp[-n k^{-3\delta}/(2L)]
\]
对充分大 $k$ 成立。候选字数对数为 $O(n k^{-1+\delta}\ln k)=o(n k^{-3\delta})$。并合后转回真律，支付 $O(nq)=o(n k^{-3\delta})$ 的 KL，二元事件界即证。这里只用一次真正的条件积表对照；对比时不把任一 $z$ 当成独立抽签。

## PF4　势、截率和一次独立测率

取 (C108) 的 $\delta_0>0$，取 $D_*>1$ 使 $1/D_*<\delta_0$，$L=100D_*$。取
\[
 H_1>\max(2H,4L/\zeta),\qquad d=\delta/10000,\qquad
 g=d/(2H_1),\qquad p=k^{-1+5d},\qquad t_*=k^{-1+6d}.
\]
置 $B=\ln((1-b)/b)$，取 $\xi>0$ 使 $2B\xi<\delta_0$。选固定 $0<\eta<1$ 极小，使
\[
      g\,\xi\ln(1+c_b\xi/\eta)> 4(K_0+1)/r,\qquad
                        \gamma=H_1\eta/(2c_b).
\]
假定沿子列 (PF4) 所在的见证事件失败概率大于 $r$。条件于该失败和 PF3 的整管好事件，记合取为 $\mathcal G$，概率 $p_0\ge r/2$。以下以条件后的起点为真律。起点三笔 KL 各至多 $[2(K_0+1)/r]nq$ 对充分大 $k$ 成立：条件化后的联合律到原联合律增加 $\ln(1/p_0)$，原来的对应对数密度正部期望至多原 KL 加 $1/e$，再删去背景项。真起点仍有 $E A(X)=o(n)$。

对整管内各 $z$ 和所有 $u_e\le L$，记
\[
                 V_e(y)=\frac{c_b M_e(y)}
                          {k(c_b A(y)/n+\eta)},\qquad y=z,z^e .
\]
则除不足 $n k^{-\delta}$ 列，$\max_y V_e(y)\le H_1$。确实一旦 $V_e(y)>H_1$，即有 (PF4) 的失配下界及 $A(y)/n<L/H_1<\zeta/4$；且 $A(z)\le A(y)+Lk\le\zeta n$。这一步用 $n/k\to\infty$，不需要另停在失配管的边界。

令 $\psi(s)=\ln(1+s/\eta)$ 对 $s\ge-\eta/2$，在更小处以切线延伸。其导数有界且 Lipschitz。令 $J_0=\lceil180d\ln k\rceil$，
\[
 \begin{aligned}
 \Phi(u)&=P\{\mathrm{Bin}(J_0,e^{-4u/L})\ge J_0/2\},\\
 F(z)&=-g n q\,\psi(D(z)/n),\\
 G_e(z)&=g n q\,[\psi(D(z)/n)-\psi((D(z)-D_e(z))/n)],\\
 w_e(z)&=1_{\{u_e\le L\}}\Phi(u_e)
       \exp\{G_e(z)-(\max(G_e(z),G_e(z^e))-3d\ln k)_+\}.
 \end{aligned}                                                      \tag{PF5}
\]
这里 $G_e(z)$ 为率的指数，区别于整批中心的分量 $G_i$。$F+G_e$ 沿边不变，因为 $D-D_e$ 只涉及未访问者；截率乘数也两端相同。速率至多 $k^{3d}$。以 $W,U$ 为大背景实际运行这条链；**不抽样演化**。

仅在比较时另取与全过程独立的伯努利 $p$ 行名单 $S$，小背景 $D_1=(W,S,U_S)$。令 $\widehat D,\widehat D_e$ 是两和式只计抽中行后除以 $p$，其余一切不变代入 (PF5) 得 $\widehat F,\widehat G_e,\widehat w_e$，仍满足沿边恒等式。给 $W,U$ 及当前字后，两种端点的估计量均有
\[
   E_S(\widehat D-D)^2\le n/p,\qquad
   E_S(\widehat D_e-D_e)^2\le L k/p\quad (u_e\le L).
\]
以 $\psi(s)-\psi(s-r)=r\int_0^1\psi'(s-vr)\,dv$，先换前因子，再在含**真** $r$ 的余项换积分，得
\[
 |\widehat G_e-G_e|
 \le C\ln k\left(\frac{|\widehat D-D|}{n}
                            +\frac{|\widehat D_e-D_e|}{k}\right).
\]
在开边 $|\ln\widehat w_e-\ln w_e|$ 至多两端误差之和的两倍。对 $e^\alpha,e^\beta\le k^{3d}$，$\mathfrak d(e^\alpha,e^\beta)\le \frac12 k^{3d}(\alpha-\beta)^2$，由指数函数的二阶余项。因此 (PF1) 两个误差均至多
\[
                C n k^{3d}\ln^2 k/(pk)=o(n).                     \tag{PF6}
\]
并且任一时刻 $E|\widehat F|\le C n q$，因 $\psi(0)=0$ 且 $E_S|\widehat D|\le n$。没有要求势的任一项始终非负。

## PF5　漂移只用非负失配重放

在 $s\le t_*$，跳数由均值上界 $n k^{-1+9d}$ 的泊松数压住，故距原字超出 $n k^{-1+\delta}$ 的概率至多 $\exp(-n k^{-1+\delta}/2)=o(k^{-3})$（用参数一的指数矩）。在管内，除了 PF3 和 PF4 两份例外共至多 $2n k^{-\delta}$ 列，$u_e\le L$ 时下式对两端同时成立：
\[
 G_e(y)=-g n q\ln(1-(k/n)V_e(y))+O(k^{-\delta}\ln k),\qquad
                  0\le V_e(y)\le H_1 .                            \tag{PF7}
\]
确实 $D(y)/n=c_b A(y)/n+O(k^{-\delta})$：邻点用 $D(y)-D(z)=D_e(y)-D_e(z)$，相应地 $A(y)-A(z)=M_e(y)-M_e(z)$。所有代入均在 $\psi$ 的对数段，因 $k/n\to0$。用 PF4 的积分比较式即得误差，常数可依赖 $\eta,L$。右边主项介于零和 $d\ln k$ 之间，对充分大 $k$ 成立，故没有触及截率。当 $u_e\le D_*$ 时 $\Phi(u_e)\ge1/2$（二项失败均值比例至多 $4D_*/L$），于是这些非例外边的 $w_e\ge1/4$。

下面的近似只用于漂移，不把 $X$ 或 $G$ 加入大背景。令 $x=1-e^{-V/(8H_1)}$，展开
\[
                (1-(8H_1 k/n)[-\ln(1-x)])^{-g n q}
\]
取至 $\lceil24d\ln k\rceil$ 阶为 $P(x)$。如 PC3，系数非负；$x=1/4$ 时原式至多 $k^{4d}$，故在 $0\le V\le H_1$ 余项不超过 $k^{-12d}$，化为 $e^{-V/(8H_1)}$ 的幂后系数绝对和至多 $8k^{55d}$。$\Phi$ 化为 $e^{-4u/L}$ 的幂时系数绝对和至多 $3^{J_0}\le 3k^{225d}$。又 $u>L$ 时 $\Phi(u)\le 2^{-J_0}\le k^{-120d}$，由 $e^{-4}<1/16$ 及二项直接求和。以
\[
             \Phi(u_e)\,P(1-e^{-V_e/(8H_1)})
\]
替代速率。普通好边由 (PF7) 及截断余项给误差 $O(k^{2d-\delta}\ln k+k^{-12d})$，普通例外或离管最坏按 $O(k^{55d})$（用 $\Phi\le1$）；高载荷列按 $O(k^{-65d})$。因此替代后总漂移误差为 $O(n k^{-12d})$。

组合的每一项 $e^{-4j u_e/L}e^{-h V_e/(8H_1)}$ 是两份名单均未访问 $e$ 的概率。第一份所有行独立以 $1-e^{-4j/(Lk)}$ 抽取。第二份只取失配行，概率
\[
     1-\exp[-h c_b/(8H_1 k(c_b A/n+\eta))].
\]
两份中的 $j,h$ 分别不超过各自多项式次数。第二份可看原 $X$ 和当前字；在参照中改为以 $1-\exp[-h c_b/(8H_1 k\eta)]$ 抽全部行，平均条件 KL 至多 $C n q$，用二元端点凸性再对原 $X$ 混合。只保留大背景、当前字和名单，在参照下重放实际树，没问的各位仍按 $Q^s$ 独立，$c_e$ 中心化有界。用 (C5) 的指数矩即得
\[
 \left|E\sum_e(w_e-1)c_e\right|
          \le C[n k^{-12d}+k^{280d}\sqrt{n(K(s)+nq)}].            \tag{PF8}
\]
此法不对负载荷作带负概率的抽签，也没有在重放参照中固定仅从原字知道的真实失配。

## PF6　终点

在 $K(s)\le C_1nq$ 期间，(PF8) 的绝对积分除以 $nq$ 至多
\[
       C(C_1) k^{6d}(k^{-12d}+k^{280d}\sqrt q)/\ln k=o(1).
\]
真 $F$ 一致有界于 $\pm C n q$，取 $C_1$ 足够大，由 (PF1) 首次越界论证得该估计全程成立，且
\[
 K(s)=O(nq),\qquad E F(Z_s)\ge E F(X)-K(0)-o(nq),\qquad
                         \int_0^{t_*}\mathcal L_c=O(nq).
\]
边际初费 $M(0)\le O(nq)+np\ln2$。由 (PF1)、(PF6) 和估计势的期望界，$M(s)$ 及 $\int_0^{t_*}\widehat{\mathcal L}_m$ 均为 $O(nq+np)+o(nt_*)=o(nt_*)$。取后半段的确定时刻 $s$ 使两逆流费用和为 $o(n)$。由 (PF6)，真实 $w_e\ge1/4$ 而 $\widehat w_e<1/8$ 的列期望数为 $o(n)$。结合 (PF2)、(PF7)、$\sum_e u_e\le n$ 和 Jensen 删去 $S,U_S$，在 $Z=Z_s$ 有
\[
           \sum_e E(E[J_e|W,Z]-l(Z_e))^2\le n/D_*+o(n).
\]

在整管内 $\psi(D/n)=\ln(1+c_b A/(n\eta))+O(k^{-\delta})$，管外有统一界。所以 $E F(X)=o(nq)$，终点
\[
        g E\ln(1+c_b A(Z)/(n\eta))
                     \le 2(K_0+1)/r+o(1).
\]
由 $\eta$ 的选择，$E A(Z)\le 2\xi n$ 对充分大 $k$ 成立。两笔原位费在仅给 $W$ 及另给 $U$ 后均为 $o(n)$，因为删去测率资料只减，$Q^s$ 换回 $Q_J$ 至多增加 $O(nt_*)$。$H(Z|W,X)=o(n)$ 由跳数得。给 $W,X,Z$ 后，$U$ 到 $Q_G$ 的费用仍为 $o(n)$，再按失配数换中心及删去 $X$，得终字到 $Q_{f(W,Z)}$ 的目标费至多 $2B\xi n+o(n)$。连同校准误差，四项和小于 $8\delta_0 n$，违反 (C108)。这证明 (PF4)。

**界限。** PF1–PF2 消除了小背景必须实际决定全部速率这一要求，PF4 把抽稀的集中见证提升到全体真实访客。它仍保留了邻端，且 $n k^{-\delta}$ 不是固定正比例；$\gamma$ 也可很小。不能仅因当前失配很少，就断言没有这么多邻端失配；也不能把出现见证的必要条件当成达到或击穿尖常数的构造。

**复核。** check_f1p_full.py 以有理数检验 648 条投影有向边（其中 516 条的真实投影流与测率正向流不同）、1536 个反向替换分量、64 组两端同时超限的 read-$k$ 矩及 35 项二项滤波，另验独立测率的均值、方差和幂次余量。check_f1p_concentration.py 的级数部分可用于 PF5 的同一截断。有限核验不代替上述一般证明。
