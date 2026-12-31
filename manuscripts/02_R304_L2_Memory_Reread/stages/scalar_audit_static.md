# R · 两层掩码的变分压力：外位局部化的一个精确充分条件

**范围。** 本文把全稀有尺度的静态转移化到一个带符号外位界 (R15)，证明此条件足够；最后给出等价精度的两种外位试验，其中一种是归一化的沿边率。**未证明任意自适应树满足该外位界。** 证书为 `check_scalar_static.py`。本节与 P1–P3 的符号通道引理配合。以下无列次数、地址重用、配对可见性假设；但若不补上 (R15)，还不能当成无列次数定理。字母 $R$ 用在节号或尺度参数中，依上下文区分。

## R1　输入和两个掩码

以下以单向为例；双向可加和，所有估计在期望层面成立。有限背景 $W$、隐藏量 $U$、原字 $X$ 的联合律为 $P$。背景可隐于条件中。令 $\pi$ 为可见字的积参照，$Q=Q_U$ 为给 $W,U$ 后的积参照；每位 $e$ 的参数 $p$、$q=q_{J_e}$，$J_e=J_e(W,U)$，其中 $p,q_0,q_1$ 由 $W$ 指定，均在 $[.06,.94]$，$q_0<p<q_1$ 且 $q_1-q_0\ge .75$。这覆盖补成统一翻转的 C4 接口。写 $Q_e^s=(1-s)Q_e+s\pi_e$，$q^s=(1-s)q+sp$。定义
\[
 K=K_c+K_m=E D(P_{X|W,U}\Vert Q_U)+E D(P_{X|W}\Vert\pi).
\]
沿有限问题序列给定 $D>0,\ k,\ R\to\infty$，要求 $R\le k$，$1+kK/D\ll T\ll\ln R$（$\ll$ 表小阶）。这里的 $D$ 是误差规模，不是 KL 符号本身。设
\[
 \mu=T/k,\quad r_0=R^{1/100}/k,\quad t_1=R^{3/100}/k,\quad
 s_*=10^{-14},\quad \delta=s_*/2,\quad \beta=s_*^2\delta^3/10^5.
\]
令 $z\in[0,1]$，$t=t_1 z,\ r=r_0(1+z),\ s=s_*z,\ \lambda=e^{-z}$。每位独立以概率 $t,r,1-t-r$ 分别归入 $M,N,O$，三者不交。掩码先验与原数据无关。过大参数的有限首项略去。势 $F=\mu G(W,U,y)$ 不随 $z$ 或掩码变化，可用任意隐藏标签及查询树。以下对实际用于各掩码的最优律分别计算。

给 $M,N$，考虑联合律 $\rho(W,U,Y)$，**硬约束** $(W,U,Y_O)$ 的边际为 $P_{W,U,X_O}$。定义
\[
 \begin{split}
 K_N^s(\rho)&=D(\rho\Vert P_{W,U} Q_{\neg N}Q_N^s),\\
 A_N(\rho)&=D(\rho_{W,Y_{\neg N},Z'_N}\Vert P_W\pi),\qquad
                Z'_N\sim Q_N^\delta\quad\text{给 }W,U,Y\text{ 后独立抽},\\
 H_{M,N}&=\max_\rho\{ E_\rho F-\lambda[K_N^s(\rho)+\beta A_N(\rho)]\}.
 \end{split}                                                       \tag{R1}
\]
这里 $Z'_N$ 是独立添加的辅助试验，不是反向末字。$K_N^s$ 包含给外位本身的 KL。记 $H$ 为对掩码的平均；$\mathcal K,\mathcal A$ 分别为最优律上两项 KL 的掩码平均。给定掩码的最优律唯一，因为第一项 KL 严格凸；对允许的外位状态，内部条件核的每个字均正概率：把概率零的字混入质量 $h$，第一项费用相对变化为 $h\ln h+O(h)$，第二项费用增加至多 $O(h)$，与最优矛盾。故可以在可行面内作普通求导。最优律对 $z,F$ 连续，因紧性、一致连续性和唯一性；用新旧最优律互作比较即得对参数的包络求导。固定掩码、参数，若 $\rho_\circ$ 为最优律，$\nu$ 可行，则目标损失**恰为**
\[
 \lambda D(\nu\Vert\rho_\circ)
 +\lambda\beta D(\nu_{W,Y_{\neg N},Z'_N}\Vert
                         (\rho_\circ)_{W,Y_{\neg N},Z'_N}).         \tag{R2}
\]
由最优点的一阶条件和 KL 三点恒等式；辅助试验在律上是线性核，零质量格在可行面上恒零。

## R2　初值与终端校准

在 $z=0$ 取 $\rho=P$，有
\[
                   H(0)\ge E_P F-O(K).                          \tag{R3}
\]
确实 $K_N^0(P)=K_c$。给 $W,X_{\neg N}$，以 $X_N$ 作输入、$Z'_N$ 作输出。用 P1–P2 的比较：令 $b_0=\delta$，相应正负扰动符号先按理想信道给 $U,Z'_N$ 后补，再丢掉。输出条件费用为零，输入条件费用由 $K_c$ 控制；按链规则加回外面 $X_{\neg N}$ 的边际费得 $A_N(P)\le K_m+C_\delta K_c$。常数虽大但固定，不含 $n$。

若 $z=1$ 时 $\mathcal K+\mathcal A=O(\mu D)$，联立最优末字律 $\rho$ 与掩码先验、再忘去两份掩码，得
\[
 \begin{split}
 E D(P_{Y|W,U}^{\rm end}\Vert Q^{rs})+
 E D(P_{Y|W}^{\rm end}\Vert\pi)&=O(\mu D),\\
 E\sum_e(P^{\rm end}(J_e=1|W,Y)-\eta_e^{rs}(Y_e))^2
                                      &\le C\,\mu D/r=o(D).        \tag{R4}
 \end{split}
\]
$\eta_e^a$ 为 $Q_e^a$ 下使观测偏置为 $p$ 的单点理想后验。首行条件项由投影，因为掩码先验下的参考积混合恰为 $Q^{rs}$。以下取固定 $M,N$，给 $W,Y_{\neg N}$，用 $Z'_N$ 作输入、实际 $Y_N$ 作输出，按 P1–P3 的办法补符号：入信道为 $Q^\delta$，$b_0=(s_*-\delta)/(1-\delta)$，$a_0=\sqrt{b_0/100}$。符号参考相对于 $Q^\delta$ 的两扰动是 $b_0\pm a_0$。输入条件费为零，输入边际费加 $Y_{\neg N}$ 的边际费恰为 $A_N$；输出条件费由 $K_N^s$ 控制。P2 和 P3 给
\[
 E D(P^{\rm end}_{Y|W,M,N}\Vert\pi)
 +E\sum_{e\in N}(P^{\rm end}(J_e=1|W,Y,M,N)-\eta_e^{s}(Y_e))^2
                              \le C(\mathcal K+\mathcal A).        \tag{R5}
\]
这里已对掩码平均，条件字母变化均在 P1 的数值范围。注意不能只以无掩位 $M$ 的核代入 (R5)。

最后，用 P3 末段的去权法：给 $W,U,Y$ 后，理想 $e\in N$ 概率
$d_e=rQ_e^s(Y_e)/Q_e^{rs}(Y_e)$ 在 $[r/2,2r]$，真实后验概率至 $d_e$ 的二元 KL 和至多 $\mathcal K$，按联合比较反排、给 $Y$ 后按位投影即可。因 $d_e(J_e-\eta_e^s)$ 对 $J_e$ 仿射，斜率至少 $r/2$，在理想后验 $\eta_e^{rs}$ 的均值为零。给 $W,Y$ 后若实际入选概率至多 $4r$，以 Cauchy 把入选事件上的误差平方和乘至多 $4r$；替换真概率与 $d_e$ 的平方误差按平方根分解至多 $12r$ 倍上述 KL。若实际入选概率大于 $4r$，其条件 KL 至少 $(2-\sqrt2)^2r$，直接付误差一。遂得 (R4)。

**与原字耦合。** 忘去掩码后，可重选 $X,Y$ 给 $W,U$ 的耦合使给 $W,U,X$ 后的 $Y$ 到逐位以 $h=rs$ 重抽 $\pi$ 的核的 KL 为 $O((K+\mathcal K)/h)=o(D)$。此步不可直接把原试验中 $X_M,Y_M$ 接成相互独立的新字。逐位给两前缀，原、末的条件一概率为 $a,b'$，对应理想值 $q,(1-h)q+hp$。从以 $h$ 重抽的两行核开始，输出一概率 $y=(1-h)a+hp$。若 $b'\ge y$，把每行输出零以概率 $(b'-y)/(1-y)$ 改成一，反之每行输出一按 $(y-b')/y$ 改成零。各行先按 $\chi^2$ 二次界再加权，平均 KL 至多
\[
 C h^{-1}(b'-y)^2/(1-y)
\]
或反向的 $C h^{-1}(b'-y)^2/y$。当 $|a-q|\le .03$，两分母有固定下界，用平方三角；否则用 $|b'-y|$ 不超过相应分母，再用 $(a-q)^2$ 有固定下界。所得费用不超过 $C h^{-1}[(a-q)^2+(b'-(1-h)q-hp)^2]$，按共同位序的链规则及 Pinsker 求和即得。若有逐点补中心的硬要求，耦合时须另外核对该中心给两真字、末字的条件律；本段直接适用于 $J$ 给 $W,U$ 已定的固定参照。

**裁剪率也可直接用。** 若 $q=q(W,U,e)$ 在 $[u,v]\cup[1-v,1-u]$ 随隐藏量改变，$u,v\to b$，$J$ 表两段的选择，则 P1–P2 在混合时直接用 $\overline q=E[q|\text{本步背景}]$，因为信道表对 $q$ 仿射，P1–P2 的 $\Delta$ 即混合一概率减 $p$。无需预补中心。式 (R5) 的平方项改为给 $W,M,N,Y$ 后
\[
             c^s_e(Y_e)=\pi_e(Y_e)/Q_e^s(Y_e)-1
\]
的条件均值平方：符号均值是它的固定非零倍。去权用
$d_e c^s_e(Y_e)=r(1-s)c_e^{rs}(Y_e)/(1-rs)$，
故 (R4) 给的是 $E[c_e^{rs}(Y_e)|W,Y]$ 的平方和界。用 $q^{rs}$ 混合固定 $u,1-u$，在末字给 $W,U,Y$ 后按此理想单点后验逐位补 $J_e^+$，则
\[
 E[\pi_e(Y_e)/Q_{J_e^+,u}(Y_e)-1|W,U,Y]=c_e^{rs}(Y_e).
\]
条件参照改成给 $J^+$ 后的独立 $u$ 翻转只减不增原费；左端的被平均量对 $J_e^+$ 是斜率绝对值有固定下界的仿射式，故得固定表校准。补充独立带在新耦合之后才用，给 $W,U,X,Y$ 后逐位补错率仍一致 $O(v-u+rs)$。以上投影忽略掩码前对最优律求的得分只依赖 $W,U,Y$；若另把会参与真实配对的私有随机带纳入 $U$，仍须检查其给真实隐藏字后对 $Y$ 的独立性，不能自动移作 N1 的独立配对抽签。

## R3　三种位置与变分不等式

固定一位 $e$，先按原参数给其余位置抽签，以下 $M,N$ 只记这批其余位中的两集。下标 $0,1,2$ 分别指把 $e$ 放入 $O,M,N$ 时的最优律 $\rho_j$ 或压力 $H_j$。用 $E_j$ 作相应期望。设
\[
 u'=(W,U,Y_{\neg(N\cup\{e\})}),\qquad
 L_i(u')=E_{Q_N^s}\exp(F(W,U,Y_{\neg(N\cup\{e\})},i,Y_N)/\lambda).
\]
令 $r_j(i)=P_{\rho_j}(Y_e=i|u')$，$\widehat r(i)\propto Q_e(i)L_i$，$\widehat r_s(i)\propto Q_e^s(i)L_i$。未写位值时一个二元律可表示其一概率。三种最优律给 $u',Y_e=i$ 后都按同一个 $Q_N^s e^{F/\lambda}/L_i$ 抽 $Y_N$，因为该条件核在辅助试验内被删除。并且 $r_2=\widehat r_s$，因为在新外掩码中 $e$ 也被删除。旧的 $r_1$ **不必**等于 $\widehat r$。

给候选律 $\nu_2$ 如下：保留 $\rho_1$ 的 $u'$ 边际，改用 $r_2$ 和上述条件核。外位约束仍成立。写
\[
 \begin{array}{lll}
 D_0=D(\rho_0\Vert\rho_1),&
 D_1=E_1D(r_1\Vert\widehat r),&
 D_2=D(\nu_2\Vert\rho_2),\\
 P_e^*=E_2 D(\widehat r_s\Vert Q_e^s),&
 \alpha=E_1(\widehat r-q)^2,&
 d=\sum_i\widehat r(i)c_e(i),\quad h_e=E_1 d ,
 \end{array}
\]
其中 $c_e=c_e^0$。按 (R2)，$H_1-H_0\ge\lambda D_0$。二元比值直接给
\[
 \widehat z=1+s d,\quad
 \widehat r_s(i)=\widehat r(i)\frac{1+s c_e(i)}{1+s d},\qquad
 \sum_i\widehat r_s(i)c_e^s(i)=\frac{(1-s)d}{1+s d}.             \tag{R6}
\]
这里 $\partial_s\ln Q_e^s(i)=c_e^s(i)/(1-s)$，勿丢掉分母。$|d|\le20|\widehat r-q|$，且
$|\widehat r_s-q^s|\ge|\widehat r-q|/2$（代入两值，比例为 $(1+s c_e(0))(1+s c_e(1))/(1+s d)$）。对任意两律 $A,B$ 和有界 $f$，
\[
 E_A f^2\le 2E_B f^2+2\|f\|_\infty^2 D(A\Vert B),\qquad
 |E_A f-E_B f|\le \sqrt{2D(A\Vert B)(E_A f^2+E_B f^2)},        \tag{R7}
\]
由平方根距离与 Cauchy。因此 $\alpha\le4P_e^*+2D_2$，且
\[
 |E_2[d/(1+s d)]-h_e|\le 10^4(D_2+P_e^*).                      \tag{R8}
\]
事实上 $E_2 d^2\le800 P_e^*$，用 (R7) 比较 $E_1d,E_2d$（$D_2$ 正是两份 $u'$ 律的 KL），再用 $|d/(1+s d)-d|\le2s d^2$。

**辅助边际项的单边价格。** 令 $B=(W,Y_{\neg(N\cup\{e\})},Z'_N)$，按候选的 $u'$ 律生成 $Z'_N$。$x=E[r_1|B],\ y=E[q|B]$。原辅助律与候选辅助律给 $B$ 后的 $e$ 分布分别为 $x$ 与 $(1-\delta)y+\delta p$，具有相同的 $B$ 边际。令 $f(x)=D(x\Vert p)$，有
\[
 f((1-\delta)y+\delta p)-f(x)
       \le -\delta (x-p)^2+800\,\delta^{-3}(y-x)^2.             \tag{R9}
\]
在 $(1-\delta)x+\delta p$ 处先用凸性给 $(1-\delta) f(x)$，再 Taylor；涉及区间上 $f''\le 40/\delta$，一阶系数模至多 $40|x-p|/\delta$，用 $40|x-p||y-x|/\delta\le\delta (x-p)^2+400\delta^{-3}(y-x)^2$ 及 Pinsker。故辅助费用增加至多 $800\delta^{-3}(D_1+2\alpha)$，因为 $E_1(r_1-q)^2\le D_1+2\alpha$。这里没有把给全体可见位的 Fisher 错当成总 KL。

**向 $N$ 释放。** 给 $u'$ 后把 $Y_N$ 积掉。旧的非辅助项中关于 $Y_e$ 的部分为 $\lambda[\ln(\sum Q_e(i)L_i)-D(r_1\Vert\widehat r)]$，候选则为 $\lambda\ln(\sum Q_e^s(i)L_i)$，其余部分均未变。给 (R2) 代入候选，再用 $\ln(1+s d)\ge s d-s^2 d^2$ 和 (R9)，得
\[
 \begin{split}
 (H_2-H_1)/\lambda
 &\ge D_1+D_2+s h_e-400s_*^2\alpha
                         -800\beta\delta^{-3}(D_1+2\alpha)\\
 &\ge \tfrac34(D_1+D_2)+s h_e-2000s_*^2 P_e^*.                 \tag{R10}
 \end{split}
\]
并不需要候选律在 $u'$ 上作额外倾斜。尤其，$P_e^*$ 是把 $e$ 与其余所有 $N$ 位**同时**按新最优律考察所得，因而
\[
        r\sum_e E_{-e}P_e^*\le\mathcal K.                       \tag{R11}
\]
$E_{-e}$ 是其余位的掩码平均；按 $e\in N$ 反算，将所有给 $W,U,Y_{\neg N}$ 的 $Y_e$ 单点条件 KL 相加，用积参照即可。只对此处的条件单点费用说 (R11)，不对辅助试验输出的全条件 Fisher 说此式。

## R4　沿边率要先归一化

以下任选一个核验中使用的正数 $W_e(y)$，它可以看背景、隐藏量和掩码；要求
\[
                        W_e(y)e^{F(y)/\lambda}
                           =W_e(y^e)e^{F(y^e)/\lambda}.
\]
这里 $y^e$ 为翻转 $e$；$W_e$ 不是背景 $W$。令 $B_i$ 为给 $u',Y_e=i$ 后在上述共同 $Y_N$ 核下的 $W_e$ 均值，$b_e=\sum_i\widehat r(i)B_i$。因 $B_i L_i$ 不随 $i$ 而变，
\[
               B_i/b_e=Q_e(i)/\widehat r(i).                     \tag{R12}
\]
可选以下任一外位测试：
\[
 \begin{split}
 R_{0e}&=E_0 d,\\
 R_{1e}&=E_0 c_e(Y_e)\left[\widehat r(Y_e)/Q_e(Y_e)-1\right],\\
 R_{2e}&=E_0 c_e(Y_e)1_{\{B_{Y_e}/b_e\le2\}}
                                [1-W_e(Y)/b_e].
 \end{split}                                                       \tag{R13}
\]
则对 $j=0,1,2$，
\[
              |R_{je}-h_e|\le10^7(D_0+D_1+D_2+P_e^*).           \tag{R14}
\]
证明：$E_0(\widehat r-q)^2\le2\alpha+2D_0$，由 (R7)；故 $E_0d$ 到 $E_1d$ 用同式有界。$E_0(r_0-\widehat r)^2\le D_0+2D_1+4D_0$：条件 KL 控制 $E_0(r_0-r_1)^2$，再由 (R7) 控制 $E_0(r_1-\widehat r)^2$。此处 $r_0(i)$ 指给 $u'$ 的二元律，并非前面的密度尺度。给 $u'$，第二行把 $r_0$ 换成 $Q_e$ 后恰为 $d$；误差至多 $800 |r_0-q||\widehat r-q|$，取平方和即可。第三行先把 $W_e$ 换成 $B_{Y_e}$。令 $z_i=\widehat r(i)/Q_e(i)$，则
\[
  \big|1_{\{z_i\ge1/2\}}(1-1/z_i)-(z_i-1)\big|
                                             \le 2(z_i-1)^2 .
\]
由 (R12)，再乘 $|c_e|\le 20$ 即证。

固定 $j$，写 $R_{\rm out}(z)=\sum_e E_{-e} R_{je}$。需要的充分条件是
\[
        r_0\int_0^1[-R_{\rm out}(z)]_+\,dz=o(\mu D).             \tag{R15}
\]
只需这一侧。也允许右边加不超过
$10^{-3}\int_0^1[t_1\sum_e E_{-e}D_0+r_0\sum_e E_{-e}(D_1+D_2)+\mathcal K]\,dz$，
以下吸收不变。三种测试不是逐点近似的断言；只有压到压力导数的误差预算上，才可以选一个来核对。

## R5　常数吸收与用途

记 $B_i'=\sum_e E_{-e}D_i$，$i=0,1,2$。压力对掩码概率是有限多重仿射式，配合包络求导，得精确恒等式
\[
 \begin{split}
 H'(z)/\lambda
   &=\mathcal K+\beta\mathcal A+
      \sum_e E_{-e}\big[
       (t_1+r_0)(H_1-H_0)/\lambda
        +r_0(H_2-H_1)/\lambda
        +s_*r E_2\{d/(1+s d)\}\big].
 \end{split}
\]
用 (R8)、(R10)、(R11)、(R14) 及 $r\le2r_0$，有
\[
 H'(z)/\lambda
 \ge \tfrac12\{\mathcal K+\beta\mathcal A+
                   t_1 B_0'+r_0(B_1'+B_2')\}
         +(r_0s+s_*r) R_{\rm out}(z).                           \tag{R16}
\]
事实上 (R14) 吸收的系数至多 $3\cdot10^7s_*$，(R8) 至多 $2\cdot10^4s_*$，(R10) 额外固定损失至多 $2000s_*^2$；比较 $\sum_eE_{-e}P_e^*\le\mathcal K/r$。这也核对了 $t_1$ 与 $r_0$ 的顺序，不能用 $r_0^{-1}\mathcal K$ 去估一个没乘上 $r_0$ 的正代价。

若 (R15) 成立且 $|E_P G|+|E_{\rm end} G|=O(D)$，则 (R3)、(R16) 积分给
\[
 E_{\rm end}G-E_PG\ge-o(D),\qquad
                 \mathcal K(1)+\mathcal A(1)=O(\mu D).
\]
因为 $\lambda(1)\beta$ 是固定正数。于是 (R4) 与耦合结论适用。若按 $W,U$ 预给双射核并取 $G$ 为原复制差按核**平均**，不让势使用特定一次抽签，则给 $W,U$ 后独立抽一次与末字无关的双射，得分式在 N1 中可直接使用。有限维的核空间上，最优末字对输入核连续；因此也能像 C12 一样选择同时最小化末字复制失配的核（用最小点凸紧、图闭的对应）。若为反例闭合而取分母 $D$，须含两端的复制失配或另证两端计分为 $O(D)$。例如可在势中加一项混合参数同时保持复制失配，或在原始和末端计分均为失配之下时直接估计；这不属于 (R15) 的自动后果。

## R6　没有证明的部分

1. (R15) 尚未验证。$\rho_0$ 下 $e$ 在外，原字仍须按真实外位分布核算；内部位 $M,N$ 已受势与辅助边际的共同作用。即使原始 $W_e$ 可由稀疏路径并集重放，(R12) 的 $b_e$ 也未必可以；$\sum_i\widehat r(i)B_i$ 用两种本位赋值后的配分函数。把 $b_e$ 换成给实际本位后的 $B_{Y_e}$，(R13) 第三项在条件平均后会恒为零，非所需判别。直接丢掉 $b_e$ 时，一阶残差含 $b_e(r_1-\widehat r)$ 而不是仅含满足 (R14) 的二阶误差。
2. 另一条路是仅用未归一化的沿边率，额外控制给外值的局部单点梯度。若只对 $R_{0e}$ 用全体位置 Cauchy，则出现 $\sqrt{n\sum_e E_{-e}P_e^*}$；极稀有时不能乘 $r_0$ 后当成 $o(\mu D)$。在任意小的字上也不能用未经证明的
$\sum_{e\in N}E D(P_{Z'_e|\text{全部其余辅助位}}\Vert\pi_e)\le C_\delta A_N$。
例如任一具有内部先验及可逆统一二元通道的理想潜在位积律，以相对于积律的密度 $1+\epsilon\prod_i f_i(J_i)$ 作扰动，取非零、中心化、绝对值至多一的单点 $f_i$，$0<\epsilon<1$。输出扰动是 $1+\epsilon\prod_i E[f_i(J_i)|Z'_i]$，所有真子集边际完全不变而整字 KL 严格正。逐位全条件费用因此正好每一位都等于整字 KL，和为字长倍。这只是否定无附加信息的普适 Fisher 估计。
3. 本稿的退火参数 $\delta$ 固定，未用 $\delta$ 上的导数。若另沿 $\delta$ 增长以求 Fisher 预算，须另证能同时保有 $s_*>\delta$ 的严格余量；这正是 (R5) 所需，不是可删的符号约定。

## R7　缩小扰动的允许损失

令 $s_*=10^{-14}R^{-d},\ \delta=s_*/2,\ \beta=s_*^2\delta^3/10^5$，且 $r_0=R^a/k,\ t_1=R^b/k$，其中 $0<6d<a\le b<1$；例如 $d=1/1000,\ a=1/100,\ b=3/100$。则 (R16) 仍然成立，(R15) 可放松成
\[
          s_*r_0\int_0^1[-R_{\rm out}(z)]_+\,dz=o(\mu D).
\]
(R3) 右侧费用仍是 $O(K)$，因为 P2 中的输入费用系数为 $O(\delta^{-1})$，乘 $\beta$ 后一致有界。末端只能直接断言
$\mathcal K+\beta\mathcal A=O(\mu D)$，因此需重新记录常数：P2 给 (R5) 左端的末字边际费至多 $C(\mathcal A+s_*^{-1}\mathcal K)$，符号投影的校准平方和再乘 $O(1/s_*)$，因 $a_0^2=(s_*-\delta)/(100(1-\delta))$。去权后，(R4) 的三项依次为
\[
 O(\mu D),\qquad O(s_*^{-5}\mu D),\qquad
 O(s_*^{-6}\mu D/r),
\]
耦合费为 $O(s_*^{-1}\mu D/r)$，皆为 $o(D)$。可变裁剪率版的单点恒等式仍成立，$1-s$ 远离零。因此 (R14) 右边中 $D_1,D_2,P_e^*$ 的系数允许放大至 $o(1/s_*)$，$D_0$ 的系数允许放大至 $o(t_1/(r_0s_*))$，(R16) 的吸收仍成立。**放松的是误差系数，不是说对 $R_{\rm out}$ 不再需要任何估计。**

## R8　有界单列振幅的辅助对偶

在 (R1) 中可把 $A_N$ **全程**替换为
\[
 A_N^\flat=\sup_f
 \{E_{\rho_{W,Y_{\neg N},Z'_N}}f-E_W\ln E_\pi e^{f(W,\cdot)}\},
 \qquad |f(W,y)-f(W,y^e)|\le8\quad(\forall e,W,y).              \tag{R17}
\]
这样每个背景、每位的变分梯度都有统一振幅界，但不是说梯度只看少数位。

先固定每个 $W$ 的任一基准字上 $f=0$，则可行集紧凸，目标关于 $f$ 严格凹（对数配分的 Hessian 为满支撑倾斜律下的方差，退化方向只为常数），故有唯一极大值，且随 $\rho$ 连续。以新旧极点夹逼可对 $\rho$ 求导，梯度为在辅助核下给 $W,U,Y$ 后的 $f$ 的条件期望，记 $\ell_N$。辅助目标是 $\rho$ 的凸函数，故 (R2) 的第二项改作非负的一阶凸余项即可，后文只用第一项。特别对未被 $N$ 删除的位，$|\ell_N(y)-\ell_N(y^e)|\le8$。在 (R3) 中旧初值仍有效，因为
\[
                 A_N^\flat\le A_N\le A_N^\flat+K_N^s.           \tag{R18}
\]
第一式是变分上界。令 $R_{W}$ 为在给出 $W$ 后，用原先验 $P_{U|W}$ 混合 $Q_{\neg N}Q_N^\delta$ 的律。$f=\ln(R_W/\pi)$ 合格：每个位比值受 $(.94/.06)^2<e^8$ 控制，移去基准常数不影响目标。用它的下界配 KL 分解，缺项为辅助输出至 $R_W$ 的 KL，由 (R1) 第一个 KL 经投影和同核补出 $Z'_N$ 支付。此事也解释为何末端 (R4)–(R5) 和 (R7) 节的尺度可保留。只用该线性函数替换 $A_N$ 虽也有类似 (R18)，却**不能直接沿用**下面的单步比较。

给 $N'=N\cup\{e\}$，用 (R9) 的记号 $B,x,y$。取新候选 $\nu_2$ 的辅助最优函数 $f(B,i)$，把未固定坐标 $e$ 写在最后，置 $\Delta f=f(B,1)-f(B,0)$。取 $T_\delta$ 为对 $e$ 以概率 $\delta$ 重抽 $\pi_e$ 的核，旧辅助取
\[
                  g(B,i)=\ln\sum_j T_\delta(i,j)e^{f(B,j)}.
\]
$g$ 仍有单列振幅至多八：变动其它位时对数和比值直接给出，变动 $e$ 时夹在该行两极值间。且 $E_\pi e^g=E_\pi e^f$。沿 $t f$ 的对数配分二阶导数积分，给出
\[
 g(B,i)-\sum_jT_\delta(i,j)f(B,j)
     \ge e^{-16}\operatorname{Var}_{T_\delta(i,\cdot)}(f)/2
     \ge10^{-10}\delta(\Delta f)^2 .
\]
理由是两值概率在任一倾斜时各至少为原值的 $e^{-8}$ 倍，且原概率积至少 $.05\delta$。因此
\[
 A_N^\flat(\rho_1)-A_{N'}^\flat(\nu_2)
   \ge 5\cdot10^{-11}\delta E(\Delta f)^2
                         -10^{11}\delta^{-1} E(y-x)^2 .           \tag{R19}
\]
交叉项 $(1-\delta)(x-y)\Delta f$ 用平方配方。因为 $10^{11}\delta^{-1}\le800\delta^{-3}$，(R10)–(R16) 的系数不变。按 $\rho_1$ 的一阶条件，此时
\[
 \mathrm{logit}\ r_1-\mathrm{logit}\ \widehat r
               =-\beta[\ell_N(u',1)-\ell_N(u',0)],\qquad
                 |r_1-\widehat r|\le2\beta.                     \tag{R20}
\]
这里 $\ell_N$ 不看 $Y_N$，所以 (R6) 的共同条件核也未改动。注意 (R19) 的 $f$ 属于**新**辅助候选；(R20) 用的是**旧**最优辅助梯度，两个函数不可直接等同。即使有 (R20)，逐位支付 $O(\beta)$ 仍会出现裸 $n$，并未证明 (R15)。
