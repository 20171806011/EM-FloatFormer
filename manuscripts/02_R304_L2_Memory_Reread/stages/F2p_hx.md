# HX · 可把稀有事件的可见系数预先取得任意小

**性质。** 加强 B2 的一个局部结论。只用单向 S1；不要求所有中心的联合分布到积律的费用小，不要求两向同时校准，也不加查询次数假设。与 B2 原极大化记录不同，下面的报告可用一次辅助小噪声，不需把噪声字公开。得到任意预定的小稀有系数，同时保留一条严格的众数收缩；不声称众数收缩仍有原来的数值 $.594$。

## HX1　结论

取 `scalar_audit_core.md` 中 S0 的记号：$W$ 为背景，$X$ 可见，$Y$ 隐藏，中心 $J_j=J_j(W,Y)$。只假设式 (S1)，令其中三项之和为 $o(D)$，$D>0$ 可任意；不要求式 (S2)。对任何固定 $0<\zeta<1$，有只用 $W,X$ 及新带产生的有限报告 $H$，满足
\[
                           I(X;H\mid W)=o(D).
\]
存在固定 $\beta<1$，且对每个 $\xi>0$ 存在固定 $t>0$，使在**每个正质量** $(W,H)$ 状态上：

1. 任一只用 $X$ 和新带产生的报告 $L$ 有 $I(Y;L)\le\beta I(X;L)$，因而 B2c 的众数结论成立，把 $.594$ 换成 $\beta$；
2. 对任意可见事件 $E$、隐藏事件 $G$，有
\[
  P(E)\le t\quad\Longrightarrow\quad
  P(E,G)\le\zeta P(E)+\xi P(G).                                   \tag{HX1}
\]
事件可各自另用独立新带。一切条件概率、互信息均在该状态下计算。$H$ 先于 $\xi$ 选定；$t$ 可以极小，不给它任何随原参数变化的定量保证。若取 $\xi=\zeta$，把 $t$ 再缩到 $\zeta t$，则只要 $\min(P(E),P(G))\le\zeta t$，就有 $P(E,G)\le\zeta(P(E)+P(G))$：这是用原 $t$ 的 (HX1) 或 $P(G)\le\zeta P(E)$，不交换可见、隐藏方向。

## HX2　辅助噪声的两项全局界

取小固定 $0<\delta<1/4$，由 $X$ 每位独立以概率 $\delta$ 按参照偏置 $P$ 重抽，得 $R$。此处 $R$ 是辅助字，非其他阶段的尺度比。下列互信息均给 $W$。对任意只用 $W,X,R$ 和新带的 $H$，有
\[
 \begin{split}
 I(Y;H\mid W,R)&\le r_\delta I(X;H\mid W,R)+o_\delta(D),
                          &&r_\delta\longrightarrow0,\\
 I(X;H\mid W)+I(R;H\mid W)&\le (1+\rho_0)I(X,R;H\mid W)+o_\delta(D),
                          &&\rho_0=\rho_0(\delta)<1.             \tag{HX2}
 \end{split}
\]
余量与 $H$ 无关。

**第一项。** 正是 S2「第一次加噪」中运用式 (S5) 的信息估计，此处在取任何行投影之前直接用。边际积律和给 $Y$ 后的条件积律同接重抽，条件于 $R$ 后的两项乘积费用仍是 $o(D)$；理想 $X_j$ 偏置改为 $p=(1-\delta)R_j+\delta P$，理想中心先验改为 $\eta_j(p)$，给 $X$ 后的理想后验 $\eta_j(X_j)$ 和真实后验均不因 $R$ 改变。给 $X,R$ 后 $H$ 不再依赖 $Y$。按 (S5) 展开，令 $x_j,y_j$ 为给 $W,R,H,X_{<j}$ 后 $X_j,J_j$ 的一概率；由 Jensen，$\sum_j E(y_j-\eta_j(x_j))^2=o(D)$。当 $p\le\delta$，有
\[
 \frac{D_{\rm KL}(\eta_j(x)\Vert\eta_j(p))}
      {D_{\rm KL}(x\Vert p)}
 \le C_1\max\{2\sqrt\delta,\ (\tfrac12\ln(1/\delta)-1)^{-1}\}
\]
对充分小 $\delta$ 成立。分子至多 $C_1(x-p)^2$，分母在 $x\le\sqrt p$ 时用二阶导数，否则用 $x(\ln(x/p)-1)$；$1-p\le\delta$ 时翻转。理想后验在统一紧内部，在 $\eta_j(x)$ 作 KL 差分，给上述系数任意固定小余量，即可用 $C_\delta(y_j-\eta_j(x_j))^2$ 吸收一次项和余项（一次项系数至多 $C_2|x_j-p|$）。故第一项成立，余量可取 $\delta$ 再令 $\delta\downarrow0$。此处没有把任意隐记录预先加到给定背景。

**第二项。** 写 $\Pi$ 为一位理想 $(X_j,R_j)$ 表，核 $K$ 是保留或重抽，逆核亦为 $K$。取 $m_0>0$ 使充分靠后的 $P,1-P$ 均至少 $m_0$；四格最小质量至少 $\kappa=\delta m_0^2$。对任一表 $Q$，记 $d=D_{\rm KL}(Q\Vert\Pi)$，$d_X,d_R$ 为两边际散度；$a=d-d_X,\ b'=d-d_R$。若 $u,v$ 为边际到理想的 TV，由链规则和 Pinsker，
\[
    v\le (1-\delta)u+\sqrt{a/2},\qquad
    u\le (1-\delta)v+\sqrt{b'/2}.
\]
所以 $\delta(u+v)\le\sqrt{a+b'}$，$\|Q-\Pi\|_{\rm TV}\le u+\sqrt{a/2}\le2\sqrt{a+b'}/\delta$。于是
\[
 d\le\sum_{x,r}\frac{(Q(x,r)-\Pi(x,r))^2}{\Pi(x,r)}
     \le \frac{16(a+b')}{\kappa\delta^2},
 \qquad d_X+d_R\le(1+\rho_0)d,\quad
       \rho_0=1-\kappa\delta^2/16.
\]
此式按物理位次对积表张量化：每步给两字的联合前缀用一位式，再在边际两项分别删去另一字的前缀，只降低平均散度。给 $W,H$ 取条件律代入再平均，右边联合散度为 $I(X,R;H\mid W)$ 加原边际字费用 $o(D)$，左边舍去两项非负边际费用，即 (HX2)。

## HX3　同一报告上的两种细化

取 $\rho_0<\rho<1$，写 $r=r_\delta$。先取 $\delta$ 小，再取固定 $\gamma>0$ 小，使
\[
                  \lambda=r+\gamma(1+\rho)\le\zeta/8.
\]
在所有给 $W$ 后只用 $(X,R)$ 和新带的报告 $H$ 中极大化
\[
 \begin{split}
 \Phi(H)={}&I(Y;H\mid W,R)-r I(X;H\mid W,R)\\
        &+\gamma\,[I(X;H\mid W)+I(R;H\mid W)
                       -(1+\rho)I(X,R;H\mid W)].                   \tag{HX3}
 \end{split}
\]
有限报告可达，因固定 $W$ 后每一项都可写为常数加给 $H$ 后 $(X,R)$ 后验向量的连续函数的平均；固定重心用有限维凸包同 B2。常值报告可选，由 (HX2) 有
\[
        0\le\Phi(H)\le-\gamma(\rho-\rho_0) I(X,R;H\mid W)+o_\delta(D).
\]
因此 $I(X,R;H\mid W)=o(D)$，特别给出 HX1 所需互信息。最后只发 $H$，不发 $R$。

以下固定任一正质量 $(W,H)$。只在此状态再给一个由 $X,R$ 及新带产生的 $L$，由极大性和链规则，
\[
  I(Y;L\mid R)-r I(X;L\mid R)
    +\gamma[I(X;L)+I(R;L)-(1+\rho)I(X,R;L)]\le0.                 \tag{HX4}
\]
两种不同用法同时保留：

* 给某个正质量 $R=r_0$ 指定任一 $X$ 报告；其他 $R$ 状态独立地按该报告在 $r_0$ 的边际分布抽签。于是 $I(R;L)=0$，$I(X,R;L)=I(X;L\mid R)$。在 (HX4) 中舍去 $\gamma I(X;L)$，再除以 $P(R=r_0)$ 得
\[
                I(Y;L\mid R=r_0)\le\lambda I(X;L\mid R=r_0).     \tag{HX5}
\]
* 对一般 $L$，舍去 $I(Y;L\mid R)$，用 $I(X;L\mid R)=I(X,R;L)-I(R;L)$，得
\[
       A I(X;L)+B' I(R;L)\le I(X,R;L),\quad
       A=\frac{\gamma}{r+\gamma(1+\rho)},\qquad
       B'=\frac{\gamma+r}{r+\gamma(1+\rho)}.                     \tag{HX6}
\]
这里 $0<A,B'<1$，且 $A+B'>1$。不能把后一式当成 $(X,Y)$ 的联合报告不等式；它只在 $(X,R)$ 之间使用。

若 $L$ 只由 $X$ 产生，(HX6) 给 $I(R;L)\le\tau I(X;L)$，$\tau=(1-A)/B'<1$。再用 (HX5)，
\[
 I(Y;L)\le I(R;L)+I(Y;L\mid R)
          \le[\lambda+(1-\lambda)\tau]\,I(X;L).
\]
故可取 $\beta=\lambda+(1-\lambda)\tau<1$。同 B2 以概率 $(1+x d(X))/2$ 的硬币在 $x=0$ 比较二阶项，得 $\operatorname{Var}(E[d|Y])\le\beta\operatorname{Var}(d)$；对可见有限标号各指示求和，给出 B2c 常数 $2/(1-\beta)$。

## HX4　稀有事件估计

在同一 $(W,H)$ 状态，记 $p=P(E)$，$p_R=P(E\mid R)$，$q_R=P(G\mid R)$。$p=0$ 时平凡。先由 (HX6) 得对任一 $R$ 事件 $F$
\[
                      P(E,F)\le p^A P(F)^{B'}.                     \tag{HX7}
\]
确实可见事件若需独立随机化，可把相应新带 $D_0$ 添至 $X$：对任意 $(X,D_0,R)$ 报告，边际化掉 $D_0$ 后先用 (HX6)，左端增量 $A I(D_0;L\mid X)\le I(D_0;L\mid X,R)$，由新带独立。现在对 $E\cap F$ 以小概率 $\epsilon$ 报一，别处报零，在 $\epsilon=0$ 取互信息右导数。联合侧得到 $P(E,F)\ln(1/P(E,F))$，两边际侧用支持于 $E,F$ 的条件律到原边际的散度下界，各得 $P(E,F)$ 乘 $\ln(1/p)$、$\ln(1/P(F))$。约去正公共因子即得 (HX7)，零概率时直接成立。特别地，
\[
              P(E,p_R>\omega)\le \omega^{-B'}p^{A+B'}              \tag{HX8}
\]
由 $P(p_R>\omega)\le p/\omega$。

在 $0<p_R\le\omega$ 的每个状态，(HX5) 对以小概率标出 $E$ 的报告用同一右导数，给
\[
 D_{\rm KL}(P_{Y|E,R}\Vert P_{Y|R})\le
       \lambda D_{\rm KL}(P_{X|E,R}\Vert P_{X|R})\le\lambda\ln(1/p_R).
\]
末项允许 $E$ 是随机检验，因为条件密度比至多 $1/p_R$。若 $q_R\ge\sqrt{p_R}$，则
\[
 P(E,G\mid R)\le p_R\le\sqrt\omega\, q_R .
\]
若 $0<q_R<\sqrt{p_R}$，投影到 $G$，用二元散度下界 $P(G\mid E,R)\ln(1/q_R)-\ln2$，得
\[
 P(E,G\mid R)\le p_R[\,2\lambda+2\ln2/\ln(1/\omega)\,].
\]
$q_R=0$ 时无贡献。取 $\omega\in(0,1)$ 使 $\sqrt\omega\le\xi$、$2\ln2/\ln(1/\omega)\le\zeta/4$。再取 $t$ 使 $\omega^{-B'}t^{A+B'-1}\le\zeta/2$。按 $R$ 平均并用 (HX8)，即得 (HX1)。

**适用边界。** 在 B2、N 的终端用法中，若只需严格的 B2c 和显式的稀有事件系数，可换用本报告。$H$ 可通过先由 $X$ 抽 $R$ 再出报告而实现，给 $X$ 后与隐藏量独立，故加 $H$ 不改变给 $X$ 的单点校准。反向另用独立带。若还要求依赖参数的极值核存在性，需要对 (HX3) 本身作凸包与闭图检查，不能把原目标的最优核当成新目标的最优核。特别不声称 (HX1) 对任意预给低信息报告成立，也不声称仅 $P(E)\to0$ 就能令交集同时为 $o(P(E))$ 和 $o(P(G))$。

复核：`python -B -S -X utf8 closure_work/repro/check_f2p_hx.py`。检查二位条件细化恒等式、参数余量及有限概率例子，不用数值采样代替本节的全称证明。
