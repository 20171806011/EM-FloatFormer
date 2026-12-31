# F1q 第三节 · 改变试验律、边差压力与对数尺度选价

本节只用原稿 (C108) 的无局部版校准矛盾，加上 IQ 节已经证明的翻转试验。先把判决树固定，改变用来反向证明不可能性的联合分布。新的分布不需实现为档案。这样既可避开真点之外零概率支撑的问题，又可把局部灵敏度的障碍写成**带符号的实际单边得分**。没有由此断言一般树的尖首项。

## IG1　假设和结论

沿用 IQ1，$U,X$ 都长 $n$，背景 $W$ 有限，$J=J(W,U)$，给 $W$ 的 $f(X)$ 是整批局部二元判决。这里 $a,b,\pi,Q$ 取原稿值；特别 $\pi$ 是逐位概率 $a$ 的乘积，$0<b<a<1/2$，$B=\ln((1-b)/b)>0$。所有 KL 均以自然对数结算。写
\[
 \begin{split}
 K_u &=E D(P_{U|W}\Vert\pi),\quad
 K_m=E D(P_{X|W}\Vert\pi),\\
 K_c &=E D(P_{X|W,U}\Vert Q_J),\quad
 K_f=E D(P_{U|W,X}\Vert Q_{f(X)}),\\
 K&=K_c+K_m,\quad e(P)=E\,d_H(U,f(X))-nb,\\
 g_j(x,U)&=\sum_i(2U_i-1)[f_i(x)-f_i(x^j)],\quad
 d_i(x)=\sum_j |f_i(x)-f_i(x^j)| .
 \end{split}                                                     \tag{IG1}
\]
$x^j$ 为单列翻转，$d_i(x)$ 是该行在此字的枢轴数，不是访问数。令 $s=\max_{W,i,x}d_i(x)$，只取正概率背景，但在这些背景取**全部字**。取 $n,k\to\infty$，$q=\ln k/k$，假定存在原始试验律 $P_0$ 满足
\[
                  K_u+K(P_0)=O(nq),\qquad K_f(P_0)=o(n).
                                                                    \tag{IG2}
\]
结论如下：

1. **无树形约束。** 必有 $s=\Omega(k/\ln k)$。更强地，对下面给出的全部适用价格 $\lambda$，在相应的辅助律 $P_\lambda$ 下，$|\lambda g_j|$ 不仅总量大，而且在正比例列上离零有固定距离，见 (IG8)。
2. **有二列共访界。** 若另有固定 $\alpha>0$ 使 $K_f(P_0)=O(n k^{-\alpha})$，且 $f_i$ 为各自不超过 $k$ 问的自适应树，给每个背景每个字任意两列共同出现于至多 $k^{1-d}$ 行，$0<d\le1$ 固定，则必有 $s=\Omega(k)$。并有辅助律下的分布版 (IG18)。不需要单列次数界。

第一项的 $k$ 仅是 (IG2) 中的费用参数，$f$ 甚至可以是整读表。第二项不是将第一项应用于各子树。它要用一次新的人工翻转试验，翻转时看不到原始字。两项的条件均明确写在 (IG2) 及相应附加假设中；特别不能把 $\tau\to0$ 当作 $\tau$ 有固定幂率。

## IG2　辅助律

固定 $P_0$ 的 $W,U$ 边际及全部程序和中心。在其余任意联合律中，对 $\lambda>0$ 令
\[
 L(\lambda)=\min_P \{K(P)+\lambda e(P)\},\qquad
 P_\lambda=\arg\min_P \{K(P)+\lambda e(P)\}.                    \tag{IG3}
\]
紧性、连续性及 $K_c$ 的严格凸性给出存在和唯一性（忽略无概率的背景和目标）。每个正概率 $W,U$ 下各字严格有正质量：若某一格为零，从同一条件行的正格挪入 $t$，$K_c$ 的变化含正系数乘 $t\ln t$，$K_m$ 增量至多 $O(t)$，线性项也只改 $O(t)$，矛盾。固定一个问题时 $P_\lambda$ 连续依赖于 $\lambda$，因为任意收敛价格下的极小律子列极限必为极小律。用两端的极小律互测即得
\[
      e(P_\mu)\le \frac{L(\mu)-L(\lambda)}{\mu-\lambda}
                     \le e(P_\lambda)\quad(\mu>\lambda),
      \qquad L'(\lambda)=e(P_\lambda).                          \tag{IG4}
\]

对任意参试律，每项条件积参照的交叉熵都是对应总错数的仿射式。总错数偏离积参照均值至多 $C\sqrt{n K_*}$，因为将 KL 展开到各一位边际只会减小，二元 KL 对首参数二阶导至少 $4$，再用 Cauchy。故对 $K_u=O(nq)$，
\[
 \begin{split}
 |H(U|W,X)-nh(b)|
  &\le C\big(n\sqrt q+\sqrt{nK}\big),\\
 K_f(P)&= B e(P)+nh(b)-H(U|W,X).
 \end{split}                                                     \tag{IG5}
\]
第一行用 $H(U|W)-H(X|W)+H(X|W,U)$，以及所有这里的 $K_*$ 至多固定常数乘 $n$，将一次的 $K_*$ 吸收到平方根。特别地 $e(P)\ge-C(n\sqrt q+\sqrt{nK})$，且 $|e(P_0)|\le C(n\sqrt q+K_f(P_0))$。

取随问题变动的价格，满足
\[
        \lambda/q\longrightarrow\infty,\qquad
        \lambda=O(\sqrt q),\qquad
        \lambda K_f(P_0)=O(nq).                                 \tag{IG6}
\]
上测用 $P_0$，下测用 (IG5) 及 $C\lambda\sqrt{nK}\le K/2+C^2n\lambda^2/2$，得
\[
 |L(\lambda)|+K(P_\lambda)=O(nq),\qquad
 K_f(P_\lambda)=O(n\sqrt q+nq/\lambda)=o(n).                     \tag{IG7}
\]
这些估计对满足同一界的价格区间一致成立。以下结算用 $P_\lambda$。

## IG3　边差压力不可消失

对任意满足 (IG6) 的序列，存在不随序号变化的 $c>0$，使最终恒有
\[
                  E\#\{j:|\lambda g_j(X,U)|\ge c\}\ \ge cn .     \tag{IG8}
\]
若不然，可取子列和 $\eta\downarrow0$，令 $w_j(x,U)=1_{\{|\lambda g_j(x,U)|\le\eta\}}$，有 $E\sum_j(1-w_j)=o(n)$。因 $g_j(x^j,U)=-g_j(x,U)$，$w_j$ 在边两端相同。下文证这会使 (C108) 失效。

暂定 $W$，记 $r_u=P(U=u|W)$，$p_x=P(X=x|W,U=u)$，$m_x=P(X=x|W)$，$y=x^j$，$\pi_x=\pi_1(x_j)$，$Q_x=Q_{J_j}(x_j)$ 为单点一位质量，反端符号同理。由 (IG3) 的一阶驻定方程，给定正概率 $W,u$，
\[
            \ln\frac{p_x Q_y}{p_y Q_x}
               +\ln\frac{m_x\pi_y}{m_y\pi_x}
                    =\lambda g_j(x,u).                          \tag{IG9}
\]
确实 $d_H(u,f(y))-d_H(u,f(x))=g_j(x,u)$。将其乘
$A=p_x w_j(x,u)\pi_y$ 并对有向边求和，含 $u$ 的式子用 $r_u$ 加权，不含 $u$ 时不再加权，全部再按 $W$ 的概率结算。右侧绝对值至多 $\eta n$。

用 $\mathfrak d(A,D)=A\ln(A/D)-A+D$，零质量按极限取值。设
\[
      D=p_y w_j(y,u)\pi_y Q_x/Q_y,\quad
      \bar A=\sum_u r_u A,\quad \bar D=\sum_u r_u D,\quad
      A_*=m_x\pi_y,\quad D_*=m_y\pi_x .
\]
第一个对数项的总和是
\[
       \sum\mathfrak d(A,D)
       - E\sum_j w_j(X,U)\,[\pi_1(X_j)/Q_{J_j}(X_j)-1].          \tag{IG10}
\]
这是因为对 $D$ 的线性项交换两端后的净差 $D-A$，按 $p_x w_j(x,u)$ 归一即为 $\pi_x Q_y/Q_x-\pi_y=\pi_x/Q_x-1$。末项是 $o(n)$：去掉 $w_j$ 只需 $O(E\sum(1-w_j))$，未截断各被积项在对应 $Q$ 下均值为零，故用 (IG5) 的一位估计总和至多 $C\sqrt{nK_c}$。

第二个对数项的总和是
\[
       \sum\mathfrak d(\bar A,D_*)-\sum\mathfrak d(\bar A,A_*) . \tag{IG11}
\]
因 $\sum D_*=\sum A_*$，等式成立，无须 $w_j$ 在 $W,X$ 可测。后项介于零和 $\sum(A_*-\bar A)\le E\sum(1-w_j)=o(n)$ 之间。于是 (IG9)–(IG11) 给出
\[
                \sum\mathfrak d(A,D)+\sum\mathfrak d(\bar A,D_*)
                           =o(n).                               \tag{IG12}
\]

对非负数，$(\sqrt A-\sqrt D)^2\le\mathfrak d(A,D)$（由 $\ln t\le t-1$），投影 $u$ 只减小此平方差和（由向量范数差不超过向量差的范数）。令 $D_0=\sum_u r_u p_y\pi_y Q_x/Q_y$，则 $\bar D\le D_0$ 且 $\sum(D_0-\bar D)=o(n)$，由系数有界及换端即得。用平方根距离的三角不等式，
\[
                  \sum(\sqrt{D_0}-\sqrt{D_*})^2=o(n).
\]
两项除以 $m_y\pi_y$ 后均有固定上下正界，分别是
$E[Q_x/Q_y|W,X=y]$ 与 $\pi_x/\pi_y$。前者关于 $E[J_j|W,X=y]$ 仿射且斜率绝对值为 $(1-b)/b-b/(1-b)>0$，它等于后者时的自变量为
$l(y_j)=\theta Q_{1}(y_j)/\pi_1(y_j)$，$\theta=(a-b)/(1-2b)$；这由混合律 $(1-\theta)Q_0+\theta Q_1=\pi_1$ 直接代入核对。因此上一式推出
\[
     E_0:=E\sum_j |E[J_j|W,X]-l(X_j)|^2=o(n).
\]
而 (C108) 对任意此类有限试验要求 $K_c+K_m+K_f+E_0\ge 8\delta n$，其中 $\delta>0$ 固定、$n$ 足够大。与 (IG7) 矛盾，证毕。

由于 $\sum_j |g_j(x,u)|\le ns$，若沿子列 $s q\to0$，可取 $\lambda=q\,\omega$，$\omega\to\infty$ 足够慢使 (IG6) 成立且 $\lambda s\to0$。这与 (IG8) 矛盾，即得第一项。

## IG4　负向得分的逐行价格

固定 $W,X=x$，取只依赖这两项的行集 $I$，写 $g_j^I$ 为 (IG1) 中只对 $I$ 求和。若入选行在此字均有 $d_i(x)\le t$，$t\ge1$ 为统一整数，则
\[
                B E\sum_j(g_j^I)_-\le t K_f+n\ln 2 .            \tag{IG13}
\]
这里 $(v)_-=\max(0,-v)$。给 $W,x$ 的参照 $Q_{f(x)}$ 下，$\exp(-B g_j^I)$ 为改变入选行相应中心后的概率比，故均值为一，$\exp(B (g_j^I)_-)$ 均值至多二。每个 $U_i$ 仅出现在至多 $t$ 个非平凡因子内。对独立的 $U_i$，逐坐标应用 Hölder，每次对所依赖该位的因子取 $t$ 次矩的 $t$ 次根，不足 $t$ 个补一；其余因子可提出，已处理一位的因子再处理下一位时 $t$ 次幂消去上次的根。因此
\[
 E_{Q_{f(x)}}\exp\big[(B/t)\sum_j(g_j^I)_-\big]
              \le\prod_j(E_{Q_{f(x)}}\exp[B(g_j^I)_-])^{1/t}
              \le 2^{n/t}.
\]
与真后验作熵变分再平均即得 (IG13)，并未假设真后验各行独立。

## IG5　二列共访下的选价

现在加上结论 2 的两个附加假设。固定
\[
    0<\nu_1<\nu_2<\min(\alpha,d/2,1/2),\quad
    \lambda_i=k^{-1+\nu_i}\quad(i=1,2).
\]
区间 $[\lambda_1,\lambda_2]$ 一致满足 (IG6)。对任意从区间内取出的价格，(IG8) 都成立，因而其常数 $c$ 可对全区间统一，否则抽取失效价格即可。由 (IG4)–(IG7)，
\[
 \begin{split}
 \int_{\lambda_1}^{\lambda_2} K_f(P_\lambda)\,d\lambda
   &\le B[L(\lambda_2)-L(\lambda_1)]+C n\sqrt q\,\lambda_2
       =O(nq),\\
 \min_{\lambda_1\le\lambda\le\lambda_2}
          \lambda K_f(P_\lambda)&\le C n/k .                    \tag{IG14}
\end{split}
\]
第二行按 $d\ln\lambda$ 平均，分母是 $(\nu_2-\nu_1)\ln k$。这是一次真正的对数区间费用；(IG7) 单独并不给通常的固定价格同等级别的上界。

另一方面，存在 $c'>0$，在整个区间上最终一致有
\[
                    \lambda E\sum_j(g_j)_-\ge c'n .             \tag{IG15}
\]
若不然取使左侧为 $o(n)$ 的价格子列，(IG8) 则给 $E\#\{j:\lambda g_j\ge c\}\ge cn-o(n)$。在该辅助律下作 (IQ4)–(IQ10) 的独立翻转，取
$p=(d-2\nu_2)\ln k/(16k)$，$\beta=1-2p$，权全为访问指示。两个单币强制试验 $a_0=0,1$ 都有
\[
 \frac1n E\sum_j |\lambda\widehat g_j^{(a_0)}
                  -(-1)^{a_0}\lambda g_j|^2
 \le 20 k^{2\nu_2} pk(1-p)\beta^{2-2k} k^{-d}=o(1),             \tag{IG16}
\]
用 (IQ13) 后的四角共访计数及 $\beta^{2-2k}\le e^{8kp}$。选择 $A=\{j:\lambda\widehat g_j\le-c/2\}$，只看翻过的字、$W,U$。强制不翻时，$\lambda g_j\le-c/4$ 的列期望为 $o(n)$，其余误报也只有 $o(n)$；强制翻时，$\lambda g_j\ge c$ 的列漏报期望 $o(n)$。因此对随机翻转集 $E$，有 $E|A|=o(n)$ 及 $E|E\cap A|\ge np(c-o(1))$。(IQ4)–(IQ5) 给任意固定 $u>0$，
\[
             K_c+Bpn\ \ge\ np[u(c-o(1))-(e^u-1)o(1)] .
\]
$K_c=O(nq)$ 与 $p$ 是 $q$ 的固定正倍数相冲突，因 $u$ 可以取任意大的固定数。故 (IG15) 成立。

取 (IG14) 最后一行的价格，若 $s=0$ 则 (IG15) 已矛盾，若 $s\ge1$，(IG13) 给
\[
       Bc'n\le s\lambda K_f(P_\lambda)+n\lambda\ln2
                    \le Cns/k+o(n),                            \tag{IG17}
\]
即 $s=\Omega(k)$。甚至，取足够小固定 $\rho>0$，对 $I=\{i:d_i(X)\le\lfloor\rho k\rfloor\}$ 用 (IG13)，有 $\lambda E\sum_j(g_j^I)_-\le c'n/2$，而其余行的总贡献绝对值至多 $k\# I^c$。因此至少在上述选价的辅助律下，
\[
             E\#\{i:d_i(X)>\rho k\}\ge \frac{c'n}{2\lambda k}. \tag{IG18}
\]
这是对 $P_\lambda$ 而非原律的陈述，右边也不一定是正比例。转回原律或排除如此高灵敏行均不是本节已有的推论。

**有限复算。** check_f1q_gibbs.py 采用 $b=1/65,a=1/5,\lambda=\ln64$ 的三位有理辅助律，核对 (IG9)–(IG13) 的 768 格有向边（含四种截断）、36 个非平凡投影与 64 个行子集矩界。所测恒等式不依赖 $a,b$ 满足原稿熵方程，有限例不用于推断 (C108) 或渐近量词。
