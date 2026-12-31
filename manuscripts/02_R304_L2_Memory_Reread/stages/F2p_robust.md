# RB · 后选抽签的鲁棒报告与静态开机

**范围。** 先证明一般的有限投影界：抽到哪些坐标可依赖整个被报字，代价只按抽签的 KL，不按地址长度另乘对数。再用它把 [GP 的 (GP7)](M2_envelope.md) 所需的稀疏报告推广到任意端点扰动，扰动允许使用整份抽签和隐藏量。最后给 [KT](M2_stationary.md) 型变分的开机下界。这里不要求逐字列次数或幅度包络；最后一式仍含有符号漂移及逆温费用，不由此直接得出无条件临界带。

## RB1　有选择偏差的投影

给任意有限字 $A=(A_1,\ldots,A_n)$，真律 $P$，参考积律 $\theta=\prod_i\theta_i$，单点质量在各自字母表上一致至少为 $\nu>0$。令 $\nu_p$ 为各位独立 Bernoulli($p$) 抽签，$0<p\le1/2$。给整个 $A$ 后可任意抽 $S\subseteq[n]$，记
\[
 J_s=E D_{\rm KL}(P_{S|A}\Vert\nu_p).
\]
另取**独立**的 $T\sim\nu_{2p}$。则
\[
 E D_{\rm KL}(P_{A_S|S}\Vert\theta_S)
 \le E_T D_{\rm KL}(P_{A_T}\Vert\theta_T)+C_\nu J_s .               \tag{RB1}
\]
右边 $P_{A_T}$ 指固定位置集合的先验投影，不是给了选择事件的后验。本节所有式子也可以先固定公共背景、再平均，参考积表允许依赖该背景。

**证明。** 取独立均匀数 $U_i$，依序令
\[
 r_i=\Pr(i\in S\mid A,S_{<i}),\qquad
 S_i=1_{\{U_i\le r_i\}},\quad T_i=1_{\{U_i\le2p\}},\quad S'=S\cap T .
\]
这样给出所需的 $(A,S)$ 真联合律，$T$ 与 $A$ 独立，但 $T$ 不要求与 $S$ 独立。写 $D_2$ 为 Bernoulli KL，则
\[
 \begin{split}
 J_s&=\sum_i E D_2(r_i\Vert p),\\
 E|S\setminus T|&=\sum_i E(r_i-2p)_+\le C J_s,\qquad
 I(S';A\mid T)\le C J_s.                                           \tag{RB2}
 \end{split}
\]
核对常数：$r\ge2p$ 时 $D_2(r\Vert p)\ge r\ln(r/p)-r+p\ge(\ln2-1/2)r$。$r\le2p$ 时由二阶导数 $\ge1/(2p)$ 得 $D_2(r\Vert p)\ge(r-p)^2/(4p)$，端点用连续。故在整个区间
\[
             2p D_2\big(\min(1,r/(2p))\Vert1/2\big)
                             \le 8D_2(r\Vert p).
\]
左式在 $r\le2p$ 时用 KL 不超过卡方，$r\ge2p$ 时用 $2p\ln2$。给 $A,T$ 后将 $S'$ 与在 $T$ 内独立半抽的参考比较。按链规则，求第 $i$ 步上界时还可给 $S_{<i}$；$T_i=0$ 无费用，$T_i=1$ 时条件概率即上式中的截断比，因为未来 $T$ 独立，过去的 $T$ 与 $S$ 均已给。对 $T_i$ 先平均再用上式，得平均费用至多 $8J_s$，从而有最后一个互信息界。这里不把完整 $S$ 给定 $T$ 的费用估成同一数量级。

对 $P$ 正质量的字定义
\[
              L_D(A)=\ln[P_{A_D}(A_D)/\theta_D(A_D)] .
\]
真投影概率在增加坐标时不增，故 $L_S\le L_{S'}+|S\setminus T|\ln(1/\nu)$。另一方面
\[
 \begin{aligned}
 E D_{\rm KL}(P_{A_S|S}\Vert\theta_S)
   &\le I(A;S)+E L_S ,\\
 E L_{S'}
   &\le E D_{\rm KL}(P_{A_{S'}|S',T}\Vert\theta_{S'})\\
   &\le E D_{\rm KL}(P_{A_T|S',T}\Vert\theta_T)\\
   &= E_T D_{\rm KL}(P_{A_T}\Vert\theta_T)+I(A_T;S'\mid T).
 \end{aligned}
\]
首式用 $P_{A_S}$ 作中间分布，给 $S$ 后的整字费用相对 $P$ 可下界投影费用；次式相差非负的到 $P_{A_{S'}}$ 的条件费用。后两步用 $S'\subseteq T$ 及 $T$ 与 $A$ 独立。以 $I(A;S)\le J_s$、(RB2) 收尾得 (RB1)。特别没有按 $|S\setminus T|$ 个地址再收费。

## RB2　稀有反排报告

用 GP1 节的 $W,Y,X$、二元中心 $J_i=J_i(W,Y)$、积表 $\pi,Q$ 和内点及分离常数 $\nu$，费用
\[
        K=E D(P_{X|W}\Vert\pi)+E D(P_{X|W,Y}\Vert Q).
\]
$N_t$ 为每位独立以概率 $\tau=1-e^{-t}$ 按 $\pi_e$ 重抽，$0<t\le1$；$Q^t=Q N_t$，$\eta^t_i(z_i)$ 为按 $Q^t_i$ 和原理想先验计算的单点后验。设 $(S,Z)$ 给 $W,Y,X$ 后任意生成，付
\[
 \begin{split}
 J_*&=E D_{\rm KL}(P_{S,Z|W,Y,X}\Vert\nu_p\otimes N_t(\cdot|X)),\\
 J_s'&=E D_{\rm KL}(P_{S|W,Z,J}\Vert\nu_p)\le J_* .
 \end{split}
\]
$S$ 的真边际不要求为先验。存在只依赖 $\nu$ 的 $c,C>0$，在 $0<p\le c\tau$ 时有
\[
 \begin{aligned}
 E D_{\rm KL}(P_{J_S|W,Z,S}\Vert\eta^t_S(Z))
    &\le C[(p/\tau)(K+J_*)+J_s'],                                   \tag{RB3}\\
 E D_{\rm KL}(P_{S,Z,J_S|W}\Vert
       \nu_p(S)\pi(Z)\eta^t_S(Z))&\le C(K+J_*).                      \tag{RB4}
 \end{aligned}
\]
这里 $\eta^t_S(Z)$ 指相应 Bernoulli 积表。若 $S$ 原先独立抽，$J_*$ 只按当前 $W,Y,X,S$ 下端点到正常热核的平均 KL 计算。扰动不必由连续路径产生。

**证明。** 对边际和隐藏两种背景，将 $(X,S,Z)$ 与原积表接先验抽签及 $N_t$ 比较，两笔费用合计至多 $K+2J_*$。由链规则即可得 $J_s'\le J_*$、(RB4) 中 $S,Z$ 的费用上界 $K+J_*$。忘 $S$，反排先给 $W,Z$。以 $X_i\ne Z_i$ 的指示 $V_i$ 表原字，边际、隐藏两张反排参照均为独立表，参数为
\[
 m_i=\tau\pi_i(1-Z_i),\qquad
 l_{a,i}=\frac{\tau\pi_i(Z_i)Q_{a,i}(1-Z_i)}
                  {(1-\tau)Q_{a,i}(Z_i)+\tau\pi_i(Z_i)}
                      \quad (a=0,1).
\]
$Q_{a,i}$ 为中心 $a$ 时的单点表。两笔反排条件 KL 记 $K_m',K_c'$，合计至多 $K+2J_*$。有 $m_i,l_{a,i}\asymp_\nu\tau$，$|l_{1,i}-l_{0,i}|\gtrsim_\nu\tau$，由内点及相减得到；理想混合
$(1-\eta_i^t)l_{0,i}+\eta_i^t l_{1,i}=m_i$，且 $\eta_i^t$ 一致远离两端。

先估一份独立 $\nu_{2p}$ 抽签的标签费用。给 $W,Z$，每位独立按概率 $x,y,1-x-y$ 报告 $V_i$、$J_i$ 或空，给出报告类型后报告值至相应 $m_i,\eta_i^t$ 积表的平均 KL（含背景平均）记 $\Phi(x,y)$。这是有限抽样多项式。按各位分开求导，$\partial_x,\partial_y$ 分别为先报其它位后增报本位、标签的平均 KL 增量之和。

给其余位报告，记 $\theta=\Pr(J_i=1|\cdot)$，$a=\Pr(V_i=1|\cdot)$，$l_\theta=(1-\theta)l_{0,i}+\theta l_{1,i}$。有
\[
 \begin{split}
 D_2(\theta\Vert\eta_i^t)
 &\le C_\nu(\theta-\eta_i^t)^2
 \le(C_\nu/\tau)(\sqrt{l_\theta}-\sqrt{m_i})^2\\
 &\le (C_\nu/\tau)
       \left[D_2(a\Vert m_i)+E\{D_2(\Pr(V_i=1|Y,\cdot)\Vert l_{J_i,i})
                  \mid\cdot\}\right].
 \end{split}
\]
第二步用上述稀有参数和间距；末步把 $\sqrt a$ 插入，KL 控制平方根差，第二项再用混合凸性。给 $Y$ 后其余标签已知，对给定报告类型先展开所报 $V$ 位再估未报位，未报位条件费用和的平均至多 $K_c'$。按本位未报概率折回，得
\[
        \partial_y\Phi\le(C_1/\tau)\partial_x\Phi+
                      C_1K_c'/[\tau(1-x-y)]
\]
其中 $C_1\ge1$。从 $(2C_1p/\tau,0)$ 沿 $dx/dy=-C_1/\tau$ 到 $(0,2p)$，取 $c\le1/(4C_1)$，全程 $1-x-y\ge1/2$。起点 $\Phi(x,0)\le x K_m'$，因为固定次序展开抽中位费用，增给所有先前位便可按入选概率计。故
\[
                    \Phi(0,2p)\le C(p/\tau)(K+J_*).
\]
最后给 $W,Z$ 用 (RB1)，取 $A=J$，$\theta$ 为此处的理想后验积表，得 (RB3)。加回 $S,Z$ 即 (RB4)。这里不曾把实际后选的 $S$ 直接代入独立抽样多项式。

## RB3　终端对数矩的向后转移

定义 $\mathcal R_t=\nu_p(S)\pi(Z)\eta^t_S(Z)$（给 $W$）。存在常数 $0<\delta\le1,C<\infty$，只依赖内点参数，使任意函数 $m=m(W,S,Z,J_S)$ 若满足逐背景 $E_{\mathcal R_t}e^m\le e^b$，则
\[
 E_{W,Y,X} \ln E_{\nu_p,N_t(\cdot|X)} e^{\delta m(W,S,Z,J_S)}
          \le \delta (b+C K).                                     \tag{RB5}
\]
同式亦允许把先验 $S$ 的平均放到对数外。事实上用 (RB4)，任意所选联合核有 $E m\le b+C(K+J_*)$。取 $\delta\le1/C$，对 $\delta E m-J_*$ 作条件熵变分即得，后句由 Jensen。允许在实际中心取不到的标签处取 $m=-\infty$，只须热核下所用对数有限。本节只需有界的软化版本。

## RB4　给静态势的开机下界

现在固定 $0<t_f\le1,\ 0<p\le c(1-e^{-t_f})$，$S\sim\nu_p$ 事前独立。始终保持 $W,Y,S$ 联合律，$\rho$ 表给它们后的任意字分布。写
\[
 K_t(\rho)=E D(\rho_{x|W,Y,S}\Vert Q^t),\qquad
 M_t(\rho)=E D(\rho_{S,x,J_S|W}\Vert\mathcal R_t).
\]
给定分段光滑连续的有限势 $F_t(W,Y,S,x)$ 和正率 $w_e(t,W,Y,S,x)$，要求 $w_e e^{F_t}$ 在翻转 $e$ 的边两端相同，率连续或分段连续有界。这里不要求势在小背景可见。取 $\beta>0$，置
\[
 \mathcal H_*=\max_{\rho}
        \{E_\rho F_{t_f}-K_{t_f}(\rho)-\beta M_{t_f}(\rho)\}.
\]
对任意 $\zeta>0$ 存在一条显式辅助律 $\rho_t$（下述逆核公式），在 $0\le t\le t_f$ 上有
\[
 \begin{split}
 \mathcal H_* \ \ge\ & E F_0(W,Y,S,X)-(1+C\beta)K-\beta\ln(1+\zeta)\\
    &+\int_0^{t_f} E_{\rho_t}\left[
       \partial_t F_t +\sum_e(1-w_e)c_e
       -\frac{\beta}{\delta}\sum_e\pi_e(1-x_e)\mathfrak d(w_e,1)\right]dt ,
                                                                         \tag{RB6}\\
 &\hspace{2mm} c_e=\pi_e(x_e)/Q_e^t(x_e)-1,\qquad
       \mathfrak d(w,1)=w\ln w-w+1 .
 \end{split}
\]
实际初值 $X$ 在这里独立于事前 $S$（给原数据后另抽）。辅助律并非从真初值流到最优末值的路径。

**证明。** 取末端最优律 $\rho_*$，令 $r$ 为其给 $W$ 后 $(S,x,J_S)$ 联合律到 $\mathcal R_{t_f}$ 的密度，令 $m=\ln(r+\zeta)$。由有限凸优化的一阶式
\[
 \max_\rho\{E_\rho(F_{t_f}-\beta m)-K_{t_f}(\rho)\}\le\mathcal H_* .
\]
解释：最优律在每个正质量大背景下各字严格为正，把零质量点稍抬会从 $-K_{t_f}$ 获得 $-\epsilon\ln\epsilon$ 阶增益，$-M_{t_f}$ 沿该线增长至少为负的常数乘 $\epsilon$（由凹性），故零质量不可能最优。在允许的标签上 $r>0$，$\ln r$ 正是 $M$ 的一阶线性部分（差一个常量），所以无软化时上式取等号；改为更大的 $m$ 只会使左侧下降。$E_{\mathcal R_{t_f}}e^m=1+\zeta$。

定义
\[
 \begin{aligned}
 U_t&=-\frac{\beta}{\delta}
       \ln N_{t_f-t}\exp(\delta m),\\
 H_t&=E_{W,Y,S}\ln E_{Q^t}e^{F_t+U_t},\qquad
 \rho_t(x|W,Y,S)=\frac{Q^t(x)e^{F_t(x)+U_t(x)}}{E_{Q^t}e^{F_t+U_t}} .
 \end{aligned}
\]
$N$ 只作用于字，标签不动。故 $H_{t_f}\le\mathcal H_*$，$U_t\le\beta\ln(1/\zeta)$，且 $K_t(\rho_t)\le E_{\rho_t}F_t+\beta\ln(1/\zeta)-H_t$。由初字作竞争者、(RB5) 及 $b=\ln(1+\zeta)$ 得
\[
                    H_0\ge EF_0-(1+C\beta)K-\beta b.
\]
令 $z_e=U_t(x^{(e)})-U_t(x)$，其中 $x^{(e)}$ 翻转第 $e$ 位。直接求导
\[
 \partial_t U_t=\frac{\beta}{\delta}
        \sum_e\pi_e(1-x_e)(e^{-\delta z_e/\beta}-1),\qquad
 H'_t=E_{\rho_t}\left[\partial_t F_t+\partial_t U_t+\sum_e c_e\right].
\]
在 $E_{\rho_t}w_e c_e$ 中对第一项交换相邻字，利用 $w_e e^{F_t}$ 沿边不变，得
\[
           E_{\rho_t} w_e c_e
            = E_{\rho_t} w_e\pi_e(1-x_e)(e^{z_e}-1).
\]
因此只需用 $e^z-1\ge z$ 及
\[
          w z+\frac{\beta}{\delta}(e^{-\delta z/\beta}-1)
                    \ge-\frac{\beta}{\delta}\mathfrak d(w,1)
\]
（左边在 $z=-(\beta/\delta)\ln w$ 取最小值），再分段积分，即得 (RB6)。

**边界。** (RB6) 的最后一项按 $\beta$ 付费而非按 $1$ 付费；但若 $\beta$ 很小也须相应核对末端 $M_{t_f}$ 的可用精度。$\zeta=1$ 时 $U_t\le0$，付显式 $\beta\ln2$，这一项不能在小尺度下直接遗漏。若使用 (RB6) 后还要对辅助律作名单重放或后验去偏，仍需分别核对 $K_t(\rho_t)$ 与报告量级。这里没有声明该漂移自动受控。

有限复核：`python -B -S -X utf8 closure_work/repro/check_f2p_robust.py`。将小例 KL 乘统一分母后取指数，用有理乘积核对自适应投影、互信息和二元比较；另核对反排、报告多项式偏导、热核合成与换边。一般参数、最优化和积分由上文证明。
