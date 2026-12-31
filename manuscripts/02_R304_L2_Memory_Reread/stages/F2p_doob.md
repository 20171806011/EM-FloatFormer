# DH · 倒热变换：只检查一笔终点回返费用

## DH1　命题

沿用 PL1 节的单向有限实验、$K,L,R,T,\mu,p,t_0,t_*$ 和无重复本位。特别
\[
 p=R^{.03}/k,\quad t_0=R^{.07}/k,\quad t_*=R^{.12}/k,
 \qquad \Delta=t_*-t_0,\qquad \mu=T/k,\quad 1\ll T\ll\ln R.
\]
取每行实际问答可算的 $a_i\in[0,1]$，记
\[
 A(x)=\sum_i a_i(x),\qquad G(x)=\sum_i a_i(x)g_i(x),\qquad
       g_i(x)=f_i(x)(J_i-\eta_i(x_i)).
\]
$B\in(0,n]$ 仍是尺度；若 $f_i$ 已在非激活处取零，可取 $a_i$ 为激活指示。沿用独立 Bernoulli($p$) 抽签 $S$，$A_S,G_S$ 把相应和式限制在 $I\cap S$ 后除以 $p$。以固定 $u>0$ 令 $(s,v)$ 早段在 $(1,0),(1,u)$ 间线性，晚段在 $(1,u),(0,2u)$ 间线性。置
\[
 \begin{split}
   b_i(t,x)&=1+v+s g_i(x)/2,\qquad
   F^+(t,x)=(\mu/p)\sum_{i\in I\cap S}a_i b_i,\\
   \chi_e(t,x)&=(\mu/p)\sum_{i\in I\cap S:\ e\in T_i(x)}a_i b_i,
          \qquad w_e(t,x)=e^{-\chi_e(t,x)} .
 \end{split}                                                       \tag{DH1}
\]
$F^+,w_e$ 对小背景 $\mathcal H=(W,S,J_S)$ 及字可见；$w_e e^{F^+}$ 沿 $e$ 边不变。称按率 $w_e$ 以 $\pi_e$ 重抽的链为**基础链**，并非后面用于校准的实际链。给小背景指定 $b_*\ge0$，$E b_*\le C\mu B$（允许恒为零）。用基础链的终点 $Z$ 定义
\[
 h_{t_*}(z)=\exp[-(F^+(t_*,z)-b_*)_+/2],
 \qquad h_t(x)=E^{\rm base}_{t,x} h_{t_*}(Z).
\]
下标 $t,x$ 表示从该时刻及该字出发，不对初字另行抽样。特别 $0<h_t\le1$。

**倒热命题。** 若存在固定 $c>0$ 使最终
\[
                 E[F^+(0,X)+2\ln h_0(X)-b_*]\ge c\mu B,          \tag{DH2}
\]
则 $\liminf K/(\mu B)>0$。如 PL1，对 $kK/B=o(\ln R)$ 的候选反例只需能找出 $1+kK/B\ll T\ll\ln R$ 使 (DH2) 成立即可推出普通对数。没有逐字列次数或逐字活跃上限。条件是**沿基础链的条件终点对数费用**，不是 $Q$ 的矩，也不要求在基础链当前真律下有平均活跃上界。DH6 给一组分离例。这里不声称 (DH2) 是自动的。

## DH2　任意沿边势的倒热恒等式

先作独立的代数计算。记 $y=x^{(e)}$，$w_x=w_e(t,x),\ w_y=w_e(t,y)$，$z=h_t(y)/h_t(x)$。基础链的倒热方程给
\[
       \partial_t\ln h_t(x)=\sum_e w_x\pi_e(y_e)(1-z).
\]
**实际链**在 $x$ 的重抽率为 $\widehat w_x=w_x z$，势取
\[
                     F(t,x)=F^+(t,x)+2\ln h_t(x).
\]
重抽到原值不改变状态；这里的率均乘整个 $\pi_e$ 核，$z$ 始终用翻转邻点。$\widehat w_x e^F=w_x e^{F^+}h_t(x)h_t(y)$ 仍沿边不变。每个有限实验内率有正上下界，不要序列一致。分段光滑性由有限态倒热方程直接得到。

给一个能看这些量的背景，记实际当前字分布 $P_t$，参照是按全率 $\pi$ 重抽演化的产品表 $Q^t$（也可用下文小背景表）。写 $K_t=E D(P_t\Vert Q^t)$、$c_e=\pi_e(x_e)/Q_e^t(x_e)-1$。GP5 节的恒等式整理成
\[
          (E F-K_t)'=E\partial_t F^+ -E\sum_e(w_e-1)c_e
                                +\mathcal E_t.                    \tag{DH3}
\]
这里**漂移只需基础率**。$\mathcal E_t$ 非负并且有下界
\[
 \mathcal E_t\ge c_\nu\left\{
 E_{\rm bg}\sum_{x,e}\big(\sqrt{P_t(x) w_x\pi_e(y_e)}
    -\sqrt{P_t(y) w_y\pi_e(y_e)Q_e^t(x_e)/Q_e^t(y_e)}\big)^2
          + E\sum_e w_x\mathfrak d(z,1)\right\}.                   \tag{DH4}
\]
$\mathfrak d(a,b)=a\ln(a/b)-a+b$，$E_{\rm bg}$ 只平均背景。这里 $x,e$ 为有向边。尤其，第一项校准仍用 $w_e$，不除以可能很小的 $h_t(y)/h_t(x)$。

证明在无向边上进行。简写 $Q_x=Q_e^t(x_e),\ Q_y=Q_e^t(y_e)$（都是单点），$\pi_x,\pi_y$ 同理，置
\[
 a=Q_x\pi_y,\quad b=Q_y\pi_x,\quad
 m_x=P_t(x)w_x/Q_x,\quad m_y=P_t(y)w_y/Q_y,\quad
 r=\sqrt{m_x/m_y},\quad d=r^2z^2.
\]
时刻正时满支撑。GP5 的两有向耗散之和是
$(m_y/z)[a\mathfrak d(d,1)+b\mathfrak d(1,d)]$。
把漂移中的 $\widehat w$ 换回 $w$ 后，与 $2\partial_t\ln h$ 合并的多出项，在 $x$ 端为 $m_x(a+b)(1-z)$，因为 $Q_x c_e=b-a$；另端同理。因此 $\mathcal E_t$ 的这条边贡献正好是
\[
 \frac{m_y}{z^2}
 \left\{z[a\mathfrak d(d,1)+b\mathfrak d(1,d)]
                         +(a+b)(d-z)(1-z)\right\}.               \tag{DH5}
\]
两种 $\mathfrak d$ 都不小于 $(\sqrt d-1)^2$，且其和 $(d-1)\ln d\ge4(\sqrt d-1)^2$（由对数在 $1$ 两侧与 $2(v-1)/(v+1)$ 的比较，取 $v=\sqrt d$）。扣除共同的平方根下界后还各合计余至少原和的一半乘 $\min(a,b)$。又
\[
       z(\sqrt d-1)^2+(d-z)(1-z)=(\sqrt d-z)^2.
\]
故 (DH5) 不小于
\[
     (a+b)m_y(r-1)^2+
         \frac{\min(a,b)m_y}{2z}
                  [\mathfrak d(d,1)+\mathfrak d(1,d)] .          \tag{DH6}
\]
首项恰是 (DH4) 两定向平方根差的和。另有
\[
     r^2\mathfrak d(z,1)\le C[(r-1)^2+z^{-1}\mathfrak d(d,1)] .
\]
当 $z\le4$，用 $\mathfrak d(z,1)\le(z-1)^2$ 和 $r(z-1)=(rz-1)-(r-1)$。当 $z>4,\ rz\ge z^{1/4}$，有 $d\ge\sqrt z>2$，所以 $\mathfrak d(d,1)\gtrsim d\ln d\gtrsim d\ln z$；否则 $r<z^{-3/4}<1/2$，左端至多 $z^{-1/2}\ln z$。换端再作一次，用单点内界和 (DH6) 即得 (DH4)。各式先从正时刻积分，再由有限熵连续及非负耗散退回零。

## DH3　大背景和正的活跃量项

反设 $K=o(\mu B)$。从真字 $X$ 出发运行**实际链**，字记 $X^t$。给大背景 $W,Y,S$ 用 (DH3)，费用、余项分别写 $K_t,\mathcal E_{c,t}$。令
\[
 m_t=\mu E A_S(X^t),\qquad
 m_0^\circ=\operatorname{av}_{[0,t_0]}m_t,\quad
 m_1^\circ=\operatorname{av}_{[t_0,t_*]}m_t,\qquad
 C_*=\mu B+m_0^\circ+m_1^\circ .
\]
这些量均在实际链上计算。$F\le F^+$，$E F^+\le C m_t$，且
$\partial_t F^+=\mu(v'A_S+s'G_S/2)$，绝对值期望的时间积分不超过 $C C_*$。记
\[
 D_*=\int_0^{t_*}\left|E\sum_e(w_e-1)c_e\right|dt.
\]
由 (DH2)–(DH3) 和余项非负，
$K_t\le C m_t+C C_*+D_*$。为估漂移，给当前字及大背景独立逐行以概率 $1-\exp[-(\mu/p)a_i b_i]$ 抽取 $i\in I\cap S$ 成名单。平均长度至多 $C m_t$，读列并集含 $e$ 的概率恰为 $1-w_e$。按 PL3 节，名单熵至多 $C(m_t+\mu B)(L+\ln k)$；按首次访问重放真实路径，在积表下用条件指数矩及熵变分，得
\[
 \left|E\sum_e(w_e-1)c_e\right|
 \le C\sqrt{k m_t[K_t+(m_t+\mu B)(L+\ln k)]}.
\]
从而 $D_*\le C t_*\sqrt{k C_*[(L+\ln k)C_*+D_*]}=o(C_*)$，最后如 (PL4) 是解二次不等式的推论。特别 $t_*^2 k(L+\ln k)\le R^{-.76+o(1)}$。这里没要求沿实际链的活跃量不超过初始尺度。

在 $t_*$ 有 $F\le b_*$。积分 (DH3)，晚段平均简称 $\operatorname{av}$，得
\[
    \tfrac{\mu}{2}\operatorname{av} E G_S(X^t)
       \ge c\mu B+u(m_0^\circ+m_1^\circ)
           +\int_0^{t_*}\mathcal E_{c,t}\,dt-o(C_*).              \tag{DH7}
\]
左边绝对值至多 $m_1^\circ/2$，故余项积分 $O(C_*)$。同一式只积早段，用 $v'\ge0$ 和 (DH2)，得 $E F(t_0)\ge-o(C_*)$；这一步不能略去，因为变换后的势可为负。

## DH4　小背景和真实时钟

给 $\mathcal H$，参照是 $S$ 上 $Q_e^t$、其余 $\pi_e$，费用记 $M_t$，余项 $\mathcal E_{m,t}$。先有
\[
           M_{t_0}\le C[K+k t_0 m_0^\circ+C_*].                  \tag{DH8}
\]
确实起步仍可用 GP6 节 (GP7) 的稀疏报告，因为 $p=o(t_0)$，初始独立抽签不变。比较半率标记钟时，实际速率 $v'_{\rm rate}=\widehat w_x$ 的两种逐跳费率和在本例应直接用
\[
 \mathfrak d((v'_{\rm rate}-1/2)_+,1/2)+C(1-2v'_{\rm rate})_+
             \le C'\mathfrak d(v'_{\rm rate},1).
\]
在 $1$ 附近前项为二阶、后项为零，其余紧区间由连续性、无穷端由同阶增长得。不能为全部小幅变速都付一次绝对值。现
\[
 \mathfrak d(w_x z,1)\le (1-w_x)+w_x\mathfrak d(z,1)
\]
因为 $w_x\le1$。第一项按列求和不超过 $k F^+$，第二项在时间上的积分由 (DH4)、(DH7) 控制。这就得到 (DH8)。

小背景的漂移仍只用基础率，只计 $S$。如 GP7 节红蓝比较，可得
\[
      E\sum_{e\in S}(1-w_e)\le C[(1+pk)m_t+K_t].
\]
具体地，对角 $e=i$ 的贡献不超过 $E F^+$。剩下用 $\min(1,\chi_e)$，另给 $S$ 独立公平着红蓝色。留红列和蓝行，红列概率为 $1/2$，蓝行载荷是总非对角载荷的随机子和，按总量上的弦下界其截断量期望至少原截断量一半。给 $W,Y,X^t$ 后把抽签换回独立先验，平均 KL 费 $I(S;X^t|W,Y)\le K_t$。先给蓝行后，余位在参照下成为红列的概率 $p/(2-p)$，而各截断蓝载荷已知。用参数一的矩得上界 $C K_t+Cpkm_t$，其中蓝载荷和的真期望按行读至多 $k$ 位计算。这一比较不需要 $\widehat w_x$ 本身是行和的指数。

在小背景积分 (DH3)，用 (DH8)、$E F(t_0)\ge-o(C_*)$、$E F(t_*)\le E b_*$、显式导数及 $K_t$ 上界，结合大背景式得
\[
 \operatorname{av}(\mathcal E_{c,t}+\mathcal E_{m,t})
           \le C C_*[(1+k t_0)/\Delta+1+pk]
           \le k R^{-.04} C_* .                                 \tag{DH9}
\]
确有 $t_0/\Delta=R^{-.05+o(1)}$。

## DH5　校准和去偏

按 GP8 节的逆向量比较，(DH4) 中的正向量按大背景向小背景混合后相同。用平方根差的联合凸性、平方根三角、未钉位的内点及斜率界，$E'$ 表给 $\mathcal H,X^t$ 的期望，有
\[
 E\sum_{i\notin S}w_i(E'J_i-\eta_i^t(X_i^t))^2
                  \le C(\mathcal E_{c,t}+\mathcal E_{m,t}).
\]
$w_i<R^{-.02}$ 的列数不超过 $50 k F^+/\ln R$，余列去权只乘 $R^{.02}$。用 $T=o(\ln R)$ 和 (DH9)，
\[
     \mu\operatorname{av}E\sum_{i\notin S}(E'J_i-\eta_i^t(X_i^t))^2
                           =o(C_*).
\]

给 $W,Y,X^t$，在独立抽签下，若 $|b_i'|\le a_i$ 且不另看抽签，则
$\sum_i b_i'(1_{\{i\in S\}}-p)$ 在两侧参数 $\delta=\sqrt{\mu/p}$ 的对数矩至多 $C\delta^2p A$。故
\[
 \left|\frac{\mu}{p} E\sum_{i\in S} b_i'-\mu E\sum_i b_i'\right|
     \le C\delta (K_t+\mu E A).
\]
先取 $b_i'=a_i$ 吸收最后一项，得 $\mu\operatorname{av} E A=O(C_*)$。再取 $b_i'=a_i g_i$，晚段补回抽签行至全体行的得分误差为 $o(C_*)$；全体得分中钉位质量乘 $\mu$ 仅 $p m_1^\circ$。对其余行先给 $\mathcal H,X^t$，按上面校准式、Cauchy 及 $\eta_i^t-\eta_i=O(t_*)$，有 $\mu\operatorname{av} E G_S=o(C_*)$。与 (DH7) 矛盾，命题得证。

## DH6　可检验条件、分离及边界

若取 $b_*=0$，(DH2) 的一个充分条件是：给初字及小背景，找任意从该初字出发的终点核 $\mathcal R$，使
\[
 E F^+(0,X)- E_\mathcal R F^+(t_*,Z)
       -2 E D(\mathcal R\Vert\mathcal P^{\rm base}_{0,X})\ge c\mu B ,
\]
其中 $\mathcal P^{\rm base}_{0,X}$ 是相同小背景的基础终点核。由条件熵变分立得。也可改为从基础链条件于某路径事件出发，用该事件条件概率的负对数作为 KL 的上界；无需在事件外逐字控制 $A$。例如强制小背景和初字给定的 $d$ 列全程没有速率一的提议，费至多 $d t_*$，因为 $w_e\le1$。

**分离例。** 取 $n=k^4$、$B=k^3$，$k$ 充分大，$W$ 常值，$P_i=1/2,\ q_{0i}=1/4,\ q_{1i}=3/4$。有一位独立公平的 $C$，另有 $j=\lfloor k/2\rfloor$ 个门位在真字上恒零，余位独立公平。令 $Y=C$ 且 $J_i=C$。除门及 $C$ 以外都是候选本位。固定 $B$ 个永远激活，其余仅当任一门为一时激活。每行取 $a_i$ 为激活指示、$f_i=(2C-1)a_i$，永远激活的行只读 $C$ 及本位。所有行计本位深度不超过 $k$。理想后验在 $[1/4,3/4]$，激活时 $g_i\ge1/4$，所以 $E F^+(0,X)\ge(1+1/8)\mu B$。取 $u=1/64,\ b_*=0$；强制门无提议后，终点只有固定的 $B$ 个激活，抽签平均的终点 $F^+$ 恰为 $(1+2u)\mu B$，而 $j t_*=o(\mu B)$。这给 (DH2)。

每个 $Q$ 下任一门为一的概率至少 $1-(3/4)^j$，所以 CH6 的有限阶矩条件连一阶也不满足。逐字最大活跃量与 $B$ 的比无界。基础链在晚段起点前开门的概率是 $1-e^{-j t_0/2}=1-o(1)$，因为第一扇门打开前所有门位 $w_e=1$。第一扇打开后，它至终点内再次有提议的概率至多 $t_*=o(1)$。因而整个晚段的基础链平均活跃量也与 $B$ 不同阶。本例只区分所述检验；不声称 $K$ 小、门位不能预读或别的流程不能使用。

**边界。** 一般不能从初字到 $\pi$ 的费用小直接推出基础链回返费小。一个相关但受限的事实是：若某核 $N=L^2$ 且 $L$ 对一个正参考律 $\lambda$ 可逆，则任意初律 $P$ 和有限函数 $f$ 有
\[
                -E_P\ln N e^{-f}\le E_P f+D(P\Vert\lambda).
\]
先从 $P$ 用 $L$ 到中点，再用这一步的真反向核返回，终点仍为 $P$。与连续两次 $L$ 相比的路径 KL 等于 $D(P\Vert\lambda)-D(PL\Vert\lambda)$，由可逆性和链规则。用条件熵变分即证。但 (DH1) 的基础率随时间、抽签和针值变化，不能直接在此式取 $\lambda=\pi$。即便时间不变，其自然平衡权也是 $\pi e^{F^+}$，而非 $\pi$。

**核验。** check_f2p_doob.py 以有理数检查四位自适应潜势的基础及变换速率、沿边等式、倒热链规则的两端系数、(DH5) 的有理系数和平方根余量、有限返还核、参数幂次。对数凸性、热方程及极限由证明承担。
