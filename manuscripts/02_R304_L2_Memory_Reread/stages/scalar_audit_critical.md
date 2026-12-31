# C1–C9 · 稀有改善的无指定配对转移：短标签、双重钉位与末端信息抵扣

**审稿状态。** 以下为待交叉检验的独立推导，不把逐输入次数上界冒充无上界。所用已证输入为 E、S、B、N、Q 诸节；本节自证流动比较。目标是在每个二元字上每列最多被 $C_0 k$ 棵实际路径访问时，不设配对、但要求 $L\le R^{1/1000}$，得到与 AF 相配的阶。本文所说「代理」只用于信息论证明，不给实际查询者。

## C1　尺度及转移命题

沿严格改善反例列取 E、N 的 $K,B_0=n(E_1^*-D_{\rm dec})+K/\sqrt\varepsilon$，
\[
 B=B_0,\quad L=1+\ln_+(n/B),\quad R=k/L\to\infty,\qquad
 1+kK/B\ll T\ll \ln R,\qquad \mu=T/k .                           \tag{C1}
\]
两处 $\ll$ 表小阶。本节暂假定 $L\le R^{1/1000}$。只需考虑 $k\le\varepsilon^{-2}$，故 $\sqrt\varepsilon\le R^{-1/4}$。每棵树问至多 $k$ 位，同一地址在每个输入字上的实际路径中总重数至多 $C_0 k$，包括真律支撑外的字。以下固定 $d=1/1000$，设
\[
 m=\lceil R^{6d}\rceil,\quad \rho=R^{17d}/k,\quad
 t_0=R^{21d}/k,\quad t_a=R^{45d}/k,\quad t_*=R^{52d}/k,\quad \zeta=R^{-4d}.
\]
写早段 $[0,t_0]$，中段 $[t_0,t_a]$，晚段 $[t_a,t_*]$，各段均值分别记 $\operatorname{av}_e,\operatorname{av}_a,\operatorname{av}_l$。$\alpha$ 从一在中段匀降到零，$\beta$ 从 $2\zeta$ 仅在早晚两段各匀降 $\zeta$。$R^{o(1)}$ 容纳任意固定次幂的 $\ln R$ 及 $e^{O(T)}$。

沿用 N 的正向 $U,V,I,J$ 记法。每向给 $W,U$ 指定一个有限随机记录 $r$ 的分布，暂取任意；记录含两份双射 $\pi,\pi_0$，以及逐行二值标签「直接」$D_i$、$F_i,G_i$。计算时记录用给 $W,U$ 的独立抽签，不看本次实际输入 $V$ 或演化。$F_i,G_i$ 只在非直接行计。每行 $j=\pi(i),j_0=\pi_0(i)$，$f=f_i(x)$，
\[
 x^-_j=x_j(1-f),\qquad x^+_j=(1-x_j)f,\qquad a_j=x_j^-+x_j^+.
\]
本节 $x_j^\pm$ 也可指对应事件，行号省略。$h_j=(1-2U_i)(x_j-f)$。设 $c=1-2b$，$l=.532$, $b'=1.468$, $\kappa=.0005$。定义
\[
 \begin{split}
 g_i(x)&=D_i h_j+(1-D_i)[
 (1-2J_j+l F_i+\kappa)x_j^-+(-c+b'G_i+\kappa)x_j^+],\\
 A_r(x)&=\sum_i (a_j+a_{j_0}),\qquad
 {\cal G}_r(x)=\sum_i [(1-v)g_i(x)+v a_{j_0}],\quad 0\le v\le1 .
 \end{split}                                                     \tag{C2}
\]
$v$ 两向共用；它与 E 的翻转率无关。记 $Z$ 为中段独立均匀时间所见字，$Z_l$ 为晚段独立均匀时间所见字，下文指定实际过程。$\Sigma$ 始终计两向、记录独立抽签及真期望。取可放大的分母 $\mathcal D$ 至少为
\[
 B+\Sigma\left[A_r(V)+A_r(Z)+\zeta(\operatorname{av}_e+
 \operatorname{av}_l)A_r(X^t)
 +\sum_i(D_i+F_i+G_i)+\#\{i:j\ne j_0\}\right] .                 \tag{C3}
\]
记录的熵及互信息均不列入此式。结论如下：

1. 两方向给 $W,U,V$ 后可独立演化，满足 N1 之前的路径、S1、辅助中心全部条件，取尺度 $\mathcal D$。而且
\[
 \Sigma[{\cal G}_r(Z)-{\cal G}_r(V)]
 \ge\zeta\,\Sigma[(\operatorname{av}_e+\operatorname{av}_l)A_r(X^t)]
       -2\zeta\,\Sigma A_r(V)-o(\mathcal D).                     \tag{C4}
\]
2. 实际演化对所有 $r,v$ 连续，所有小量允许序列上的 $r,v$ 变化。

## C2　真势拆分与条件转移

下文每行视作两条项，分别按 $\pi,\pi_0$ 取列 $j$。每项写为
\[
 g(f;x_j)=q_i(x_j)(f-x_j),\qquad
 F_t(x)=\mu E_{r|W,U}\{\alpha(t){\cal G}_r(x)-\beta(t) A_r(x)\}
       =\mu E_r\sum g(f;x_j).
\]
这里时间系数及 $v$ 已计入 $g$；有界的 $q_i(s)$ 是 $f$ 系数。每项的支持集为原树实际命中集 $T_i(x)$ 并上所指的列 $j$。每个支持大小至多 $k+1$，每字每列总重数 $O(k)$。给 $W,U$ 的实际重抽率定义为
\[
 w_e(t,x)=\exp\{-\mu E_r\sum_{\rm 项:\ e\ 在支持中}g(f;x_j)\}.      \tag{C5}
\]
初态 $X^0=V$。每位按上述率重抽偏置 $P$；忽略原值的自环。未触及 $e$ 的项在翻转前后不变且仍不触及，故 $w_e e^{F_t}$ 沿边不变。有限状态速率有界，上下界 $e^{\pm CT}$；分段连续。用常速率上界的独立候选时钟及拒绝即可构造；在固定有限参数问题中截断候选总数再取极限，可见对 $r,v$ 及起始分布连续，且正时刻真字全支撑。

设 $A(t)=\Sigma A_r(X^t)$。绝对值项和的期望至多 $C A(t)$。故
\[
 \sum_{\rm dir} E\sum_e\big[(w_e-1)^2+\mathfrak d(w_e,1)\big]
 \le R^{o(1)}(A(t)+\mathcal D),\qquad
 \mathfrak d(p,q)=p\ln(p/q)-p+q .                                \tag{C6}
\]
用 $|\ln w_e|\le CT$、按行宽求和即可。各路径与同起始字的独立单位率重抽相比，KL 至多乘常数后的右侧积分。事实上有序跳时与标号的密度为实际跳率之积乘全程无跳指数，取对数后按强度积分即得此式。故两向路径费及各自增量互信息为 $O(R^{64d}\mathcal D/k)$。

**条件熵恒等式。** 用 $Q^t_e=e^{-t}Q_e+(1-e^{-t})\pi_e$，$\pi_e$ 在本节率式中表示偏置 $P$ 的单点律；$Q_e$ 是原裁剪条件参照。一切平均 KL 都含各背景的概率。设 $K_t$ 是到 $Q^t$ 乘积的条件费用和，背景 $W,U$。给具体背景，记当前概率 $p_x$，翻转邻点 $x'$，定义
\[
 a=p_x w_e(x)\pi_e(1-x_e),\qquad
 b_0=p_{x'}w_e(x')\frac{Q^t_e(x_e)}{Q^t_e(1-x_e)}\pi_e(1-x_e),
 \qquad c_e(x)=\frac{\pi_e(x_e)}{Q_e^t(x_e)}-1 .
\]
$\mathcal L_c$ 为 $\mathfrak d(a,b_0)$ 按有向边及背景、方向求和。则
\[
 (E F_t-K_t)'=\mathcal L_c-E\sum_e(w_e-1)c_e+E\partial_t F_t .   \tag{C7}
\]
这里 $E F_t$ 等省略两向合计。逐边以流量 $a$ 乘两端 $\ln(p_x/Q^t(x))-F_t(x)$ 的差；利用沿边恒等式是 $a\ln(a/b_0)$。$\sum (a-b_0)=-E\sum_e w_ec_e$，再加 $\partial_t\ln Q^t=\sum_e c_e$ 即得。零时刻由熵连续性延拓。

## C3　自适应漂移

设 $H(t)=A(t)+\mathcal D+K_t/\mu$。一致有
\[
   |E\sum_e(w_e-1)c_e|\le O(R^{-1/4})H(t).                      \tag{C8}
\]
这里及下文所有隐常数可依赖 $C_0$。证明如下。写正负部对应的每列加权负荷为 $u_e,v_e$，即在真率公式里改取各项正、负部再除以 $k$，故 $w_e=e^{-Tu_e+Tv_e}$，$u_e+v_e\le C_1$。在此矩形上可取 $m_1=O(\ln R)$ 与常数 $a_0>0$，使
\[
 e^{-Tu+Tv}-1=\sum_{j,h\le m_1} b_{jh}
      (1-e^{-a_0(ju+hv)})+O(R^{-1})(u+v),\qquad
 \sum |b_{jh}|\le R^{1/10}.
\]
指标从零开始。把 $(1-z)^{T/a_0}(1-y)^{-T/a_0}$ 在 $z=1-e^{-a_0u},y=1-e^{-a_0v}$ 处按两变量各截到 $m_1=\lfloor (\ln R)/100\rfloor$。两幂级数的绝对系数在半径 $1/2$ 的和均至多 $2^{T/a_0}$（下降乘积绝对值不超过上升乘积）。用 $z\le a_0u,y\le a_0v$，余项至多 $O(2^{2T/a_0}(2a_0 C_1)^{m_1})(u+v)$，先固定足够小的 $a_0$。改展成上述指数的多项式，系数总和至多 $2^{2T/a_0}4^{2m_1}$，在零点相消，即得。

每个 $(j,h)$ 给当前字和 $W,U$ 后，在各项及各记录值上条件独立取泊松数，均值为
\[
 (a_0/k)\Pr(r|W,U)[j(\text{项值})_++h(-\text{项值})_+] .
\]
支撑集之并覆盖 $e$ 的概率恰等于所需括号。总期望数至多 $C(m_1/k)(A(t)+\mathcal D)$。参照均值在每项每记录上取 $(m_1/k)\min(1,B/n)\Pr(r|W,U)$，全部抽签 KL 由两均值比的上界及泊松散度公式至多 $C (m_1/k)L H(t)$。故先给名单以后，当前字到给 $W,U$ 的条件积律 $Q^t$ 平均费用至多 $K_t+C(m_1/k)LH(t)$。模拟名单内的各树和附加地址，按首次访问的次序在参照上累加 $c_e$，每个新地址增量有界、条件均值零。给名单的长度为 $N$ 时，对每步的条件指数矩用 $\ln E e^{sD}\le Cs^2$（有界中心变量的对数矩二阶导数是倾斜方差，按值域有界），最多 $CkN$ 步；用 KL 变分后平均，再优化正负参数，得绝对期望至多
\[
 C\sqrt{m_1 H(t)[K_t+(m_1/k)L H(t)]}\le R^{-1/2+o(1)}H(t).
\]
乘系数和并用余项即证 C8。记录数目再大也没有因传送地址而付额外费用。

$|E F_t|\le C\mu A(t)$。到任意时刻，显式时间导数的绝对值积分至多 $C\mu\mathcal D$，因为早晚斜率恰与 C3 对应。由 C7、C8 及 $\mathcal L_c\ge0$，
\[
 K_t/\mu\le C(\mathcal D+A(t))+C R^{-1/4}\mu^{-1}\int_0^t H(s)\,ds .
\]
积分并吸收 $O(R^{-1/4}t_*/\mu)$ 得 $\int H\le C t_*R^{4d}\mathcal D$。故 C8 漂移积分为 $o(\mu\mathcal D)$。全程末势为零，初始费用至多 $K=o(\mu B)$，于是
\[
  K_{t_*}+\int_0^{t_*}\mathcal L_c\le C\mu\mathcal D,\qquad
  \text{C4 成立，余项为 }o(\mathcal D).                      \tag{C9}
\]
注意 C4 中早晚两项是**正号**：$\partial_t\beta<0$，移项后给积极余量。不要把终时刻的势直接替换成中段平均。

## C4　粗校准不借用任何名单

可先依 E3 按后验补中心 $J^0$ 使初始条件参照为固定 $u$ 翻转，给 $W,U,V$ 的逐位补错率 $O(\sqrt\varepsilon)$。它不参与真实演化。C7–C9 对 $W,U,J^0$ 的条件参照同样成立：新参照 $Q_e^t$ 仍以单位率向偏置 $P$ 推进，条件漂移模拟时只须多给 $J^0$，期望项值及路径数不变。下面用此条件版。

先给出通用边际比较式。较小背景下当前字概率为 $\bar p_x$，参照 $\Pi^t$ 是逐位以单位率向偏置 $P$ 推进的乘积。设 $a$ 是实际有向流量，允许速率依赖更多变量；对已知代理势和率 $\widetilde F,\widetilde w$ 满足沿边不变性，置
\[
 a_0=\bar p_x\widetilde w_e(x)\pi_e(1-x_e),\qquad
 b_0=\bar p_{x'}\widetilde w_e(x')
       \frac{\Pi_e^t(x_e)}{\Pi_e^t(1-x_e)}\pi_e(1-x_e).
\]
到 $\Pi^t$ 的费用记 $M_t$。直接按 C7 展开并使用
$a\ln(b_0/a_0)+\mathfrak d(a,b_0)=\mathfrak d(a,a_0)+b_0-a_0$，得
\[
 (M_t-E\widetilde F)' +\mathcal L_m
 = E\sum\mathfrak d(a,a_0)+
 E\sum_e(\widetilde w_e-1)(\pi_e(X_e^t)/\Pi_e^t(X_e^t)-1)
       -E\partial_t\widetilde F,\qquad
 \mathcal L_m=E\sum\mathfrak d(a,b_0).                           \tag{C10}
\]
这里把背景及方向计入 $E$。背景不是当前字的一部分；以后也允许给将来决定的标签，须用实际条件流量。

先只给 $W$，取 $\widetilde w=1,\widetilde F=0,\Pi^t=\pi$。C10 右端由混合凸性及 C6 控制。晚段因 $\alpha=0,\beta\le\zeta$，C6 右端可另乘 $\zeta^2$（$\ln w_e$ 一次界缩为 $\zeta$ 倍，两次相乘）。故
\[
 t_*^{-1}\int_0^{t_*}\mathcal L_m
 \le K/t_*+R^{o(1)}\!\left[
 R^{-7d}(\zeta^{-1}\mathcal D)
 +\zeta^2(\zeta^{-1}\mathcal D+\mathcal D)\right]
 \le R^{-3d+o(1)}\mathcal D .                                 \tag{C11}
\]
同界适用于 $\operatorname{av}_l E\sum_e(w_e-1)^2$ 及 $\operatorname{av}_l\mathcal L_c$。

将条件版本 $a,b_0$ 混合至较小背景，正向量等于实际边际正向量。由 $(\sqrt v-\sqrt u)^2\le\mathfrak d(v,u)$ 及混合凸性，两种倒向量的平方根距离平方和至多 $2(\mathcal L_c+\mathcal L_m)$。在倒向的出发字 $x'$ 处，将条件率 $w_e$ 改为一再混合，另付至多 $C E\sum_e(w_e-1)^2$，因为所有单点参照比有界。除去共因子，所比较者为
\[
 E[Q_e^t(1-z_e)/Q_e^t(z_e)\mid W,X^t=z],\qquad
 \pi_e(1-z_e)/\pi_e(z_e).
\]
它们在统一正区间内，第一项关于 $J_e^0$ 的后验仿射，绝对斜率有统一正下界；相等时为单点理想后验 $\eta_{e,t}(z_e)$。故晚段平均校准平方和至多 $R^{-3d+o(1)}\mathcal D$。

为混合不同时刻，令初始理想先验为 $(P-u)/(1-2u)$。把 $Q^t_e$ 等价表示为先以 $1-e^{-t}$ 从此先验重抽 $J^0_e$，再按固定 $u$ 翻转。真律给 $W,U,J^0,X^t$ 按参照后验逐位生成新中心 $J_e^+$，条件费用不增，原中心改变概率一致 $O(t_*)$。给 $W,X^t$ 的新中心后验为旧后验的仿射函数，绝对斜率至多一，理想值正好映成固定理想值，因此校准平方和不增。投影掉时间再用 Jensen。给 $W,U,V,X^t$ 后，$J^0$ 沿用初始后验，因为演化不看它；故两次补错概率合计一致 $o(1)$。这样晚段字在尺度 $R^{(9/2)d}\mathcal D$ 满足 N 的前置条件。路径费照 C6，边际费由初始边际加路径费用，给反向末字的条件增量由反向路径费用支付。

## C5　晚段复制与条件名单费用

本节先说明一个后验抽样估计。用 $\pi$ 作为 N1 的隐藏分布，末字改为晚段 $Z_l$，尺度 $R^{(9/2)d}\mathcal D$。C3 使 $\Sigma a_\pi(Z_l)+\Sigma a_\pi(V)=o(R^{(9/2)d}\mathcal D)$，近最小性及得分条件自动成立。因此可以使用 N2 **证明中的**可见复制结论：用 $W,Z_l$ 和新带能产生一个双射 $\sigma_l$ 使 $\Sigma a_{\sigma_l}(Z_l)=o(R^{(9/2)d}\mathcal D)$，且其自身互信息也在这一尺度为小量。两列比较（N2 第 1 点和紧随的 $L$ 估计）给
\[
 \Sigma d_H(\pi,\sigma_l)=o(R^{(9/2)d}\mathcal D).             \tag{C12}
\]
这个论证没有先假定 $r$ 的信息量小：给 $U$ 后本次 $\pi$ 独立于轨线。

对 $\pi_0$ 也有 C12，由 C3 的两列差异项即可。所有比较标签均在过程外生成。每类各取 $m$ 层，给 $W,U$ 后每层独立抽一份完整记录，独立于 $V$、补中心及轨迹；本层只用所指类别的双射。各层独立抽物理列集 $T_s$，逐列概率 $q=\rho/m$。将层索引连同类别统记为 $s$，本层双射记 $\pi_s$，$S_s=\pi_s^{-1}T_s$，$T_{\rm p}=\bigcup_s T_s$。故 $T_{\rm p}$ 是与真数据和轨迹独立的逐位抽签，密度 $\rho'\le2\rho$。每层每行独立取一张只在证明中公开的随机哈希表，每列独立均匀映到 $M=\lceil kR^{40d}\max(1,n/B)\rceil$ 色。哈希表和物理列集并称 $\Omega$。

边际小背景给
\[
 {\cal P}=(W,\Omega,V_{T_{\rm p}},J^0_{T_{\rm p}}).
\]
另给消息 $\mathcal L$：各层 $S_s$，及对 $i\in S_s$ 的 $V_j,J^0_j$、$j$ 的哈希色、本层 $D_i,F_i,G_i$、若 $D_i=1$ 再给 $U_i$。第二类项可略去无用标签。**不报真实地址。** 对独立晚段时刻 $s_1$ 有
\[
 H(\mathcal L|{\cal P},s_1,X^{s_1})
       \le R^{24d+o(1)}\mathcal D/k .                             \tag{C13}
\]
事实上用 $X^{s_1}$ 和新带生成 C12 的 $\sigma_l$，新带独立，故可给。先用 $\sigma_l^{-1}T_s$ 猜各 $S_s$，出错位置期望合计 $O(\rho R^{(9/2)d}\mathcal D)$：不同指列行上，至少一列抽中的概率至多 $2q$。在真实 $S_s$ 内，再把 $\pi_s(i)\ne\sigma_l(i)$ 标出，同样的数目界；位置相同则三个地址相关的标签都已知。另标出非零的 $D_i,F_i,G_i$，期望合计 $O(\rho\mathcal D)$。长度 $N$ 的任一标志串若期望重量 $u$，熵至多 $u\ln(eN/u)$，$u=0$ 连续延拓；颜色只在标出后传送。用 $N\le Cmn$、$\ln M=O(\ln k+L)$、$\mathcal D\ge B$，在 $u\le u_* = C\rho R^{(9/2)d}\mathcal D$ 时按 $u_*(1+\ln_+(N/u_*))$ 上界，得 C13，因为 $L\le R^d$、$\ln k=O(\ln R)$。

## C6　双重钉位

边际参照 $\Pi^t$ 在 $T_{\rm p}$ 以已知值 $V_e$ 开始按单位率演化，即
\[
 R^t_e=e^{-t}\delta_{V_e}+(1-e^{-t})\pi_e ,
\]
其余位置仍为 $\pi_e$。条件大背景给 $W,U,J^0,\Omega$、各层完整记录以及 $V_{T_{\rm p}}$，故也给定 $\mathcal P,\mathcal L$；条件参照在 $T_{\rm p}$ 用同一 $R^t_e$，其余用 C4 的 $Q^t_e$。因为所有消息只看初字、隐藏量或独立带，给大背景的速率仍为 $w_e$。大背景的初始 KL 至多 $K$，只是在原条件费用中先展开钉位。

**小背景初值。** 有
\[
 M_{t_0}({\cal P})= E D_{\rm KL}(P_{X^{t_0}|{\cal P}}\Vert\Pi^{t_0})
     \le C K+R^{o(1)}\int_0^{t_0} A(t)\,dt
     \le R^{25d+o(1)}\mathcal D/k.                              \tag{C14}
\]
先在初字上独立逐位以概率 $1-e^{-t_0/2}$ 隐去。报未隐去处的 $V$ 和独立抽签 $T_{\rm p}$ 中的 $(V,J^0)$。给抽签后到逐位理想表的平均 KL 至多 $CK$。为证，逐位以概率 $x,y$ 分别只报 $V$、报全对，否则不报，令费用 $\Phi(x,y)$。分别求导，先给其余位置记录，再给本位或本对的增量 KL 按位求和。观测的单点偏差和给 $U,J^0$ 后的翻转信道偏差一同控制全对偏差，因为两个条件概率相隔统一正量；理想四格在紧内部。用单点 KL 二次上界、Pinsker 和未报位余下条件 KL 投影，得
\[
 \partial_y\Phi\le C\partial_x\Phi+CK/(1-x-y).
\]
最后分母来自该位未报的概率，详同 S2。终点 $x=(1-\rho')e^{-t_0/2}, y=\rho'$，$\rho'\ll t_0$；沿 $dx/dy=-C$ 从 $y=0$ 积分，起点费用至多 $K$ 且全过程 $1-x-y\gtrsim t_0$，故估计成立。

在单位率参照过程用独立逐位速率 $1/2$ 的标记时钟，时刻不依赖初字，另有独立的 $1/2$ 率重抽。实际过程在标记到达时，以概率 $\min(1,2w_e)$ 按 $\pi_e$ 重抽，否则留原值；另加速率 $(w_e-1/2)_+$ 的重抽。报告标记后的值但不报接受与否；给数据和历史的标记费用至多 $C(1-2w_e)_+$，另一类按带标签跳率比较的单位时间费用为 $\mathfrak d((w_e-1/2)_+,1/2)$。合计至多 $C(|w_e-1|+w_e|\ln w_e|)$，用 C5 真率公式的按行求和界得 C14 中积分项。给标记时刻后，参照末字核只用未标记初值；由 KL 链规则先把初始量缩到未标记位与钉位全对，再把这些量替换成独立理想表，全费至多两项之和。忘掉时刻，给钉位全对时理想末字核在钉位正是 $R^{t_0}_e$，其余是 $\pi_e$。扣除所给钉位的 KL 得 C14。这里给全部 $T_s$ 也不影响，因为在给并集后其分解独立于数据。

## C7　没有问到自己的列

定义
\[
 H_m(t)=\Sigma\sum_{i,j=\pi(i),\pi_0(i)}1_{\{j\notin T_i(X^t)\}},\qquad
 J(t)=K+R^{o(1)}\int_0^t A(s)\,ds ,
\]
第一式中每行计两项，$\Sigma$ 包括各向期望。$J(t)$ 取 C6 足够大的系数，与列中心 $J_j$ 区分。用 C4 的**未钉位**条件版逆流，有
\[
 H_m(t)\le R^{o(1)}[A(t)+\mathcal L_c(t)] .                     \tag{C15}
\]
确实对每项，若列不在路径且 $f_i(x)=x_j$，翻转 $j$ 时仍不在路径、$f_i$ 不变，因此邻点活跃。该边 $p_x\le R^{o(1)}a$，$b_0\le R^{o(1)}p_{x'}$，用 $a\le2b_0+2\mathfrak d(a,b_0)$。每份双射每列一次，按行及记录平均即得。绝未假定不命中的条件概率由原单点 KL 一项支付。

记 $M_e(t)=1_{\{V_e\ne X^t_e\}}$。给 $W,U,J^0,X^t$ 后，任一 $0\le d_e\le C$ 的权（还可用给以上量后与 $V$ 条件独立的新带）满足
\[
  E\sum_e d_e M_e(t)\le C'[t E\sum_e d_e+J(t)].                 \tag{C16}
\]
在初字条件积参照上接独立单位率核，$(V,X^t)$ 联合费用不超过 $J(t)$。按末字反排时，参照的各原位条件独立，失配概率至多 $Ct$，故对 $\sum d_e M_e$ 取指数矩和 KL 变分即可。特别地，用未命中作权并按列不重，未命中且该列改值的总量至多 $C[t H_m(t)+J(t)]$。后文 $t\ge t_0$ 时，
\[
 {1\over t_a}\int_{t_0}^{t_*}\!\!
 [A(t)+H_m(t)+J(t)/t]\,dt\le R^{11d+o(1)}\mathcal D .          \tag{C17}
\]
用 C3、C9、C15 及 $t_*/t_a=R^{7d}$，交换积分至多再付 $\ln(t_*/t_0)=O(\ln R)$；若只积分 $A+H_m$ 并在晚段的系数改为 $\zeta^2$，其平均界改为 $R^{3d+o(1)}\mathcal D$。

## C8　可沿边计算的代理

给 $\mathcal P,\mathcal L$，只在 $i\in S_s$ 运行原树。在路径中找首个与标签哈希色相同的列，以该位作 $\widehat x_j$，未找到则取 $V_j$。计分项在 $J_j$ 处改用 $J^0_j$，在 $x_j$ 处改用 $\widehat x_j$，得 $\widehat g_{si}$。定义
\[
 \widetilde F_t={\mu\over\rho}\sum_{s,i\in S_s}\widehat g_{si},
 \qquad
 \ln\widetilde w_e=-{\mu\over\rho}
         \sum_{s,i\in S_s:e\in T_i(x)}\widehat g_{si}.           \tag{C18}
\]
支持只需实际长路径，没有另查真实 $j$。因而 $\widetilde w_e e^{\widetilde F_t}$ 沿边不变。设 $b_t=1$ 在早、中段，$b_t=\zeta$ 在晚段。给当前字、整条轨迹和层记录后，先对哈希求均值，单行撞色概率至多 $k/M$；路径完全不看哈希。记
\[
 E_0(t)=\sqrt\varepsilon A(t)+R^{-40d}B+t H_m(t)+J(t).
\]
若将各层按 $1/m$ 计权且暂不抽行，则真、代理项值差绝对值的总期望至多 $C b_t E_0(t)$。确实撞色用 $nk/M$，未命中改答用 C16；补中心与原中心不同的误差只在原项活跃时计，且给 $W,U,V,X^t$ 后的误差概率一致为 $O(\sqrt\varepsilon)$。所有项的绝对值至多 $C b_t$。对显式时间导数用 $|\alpha'|+|\beta'|$ 代 $b_t$。抽行后恢复系数 $\mu/\rho$，据此及 C17 有
\[
 \begin{split}
 |E\widetilde F_t|&\le C\mu b_t[A(t)+E_0(t)],\\
 \int_{t_0}^{t_*} E|\partial_t\widetilde F_t|\,dt
 &\le C\mu\int_{t_0}^{t_*}
       (|\alpha'|+|\beta'|)[A(t)+E_0(t)]\,dt=O(\mu\mathcal D).
 \end{split}                                                     \tag{C19}
\]
这里 $E_0$ 的积分在除以 $t_a$ 后为 $O(R^{-30d}\mathcal D)$，用 $k\ge R$、$t_*=R^{52d}/k$ 及 C17。

逐时刻还有
\[
 \begin{split}
 \mathcal E(t)&=E\sum_e[(w_e-\widetilde w_e)^2+
                                 \mathfrak d(w_e,\widetilde w_e)]\\
 &\le R^{o(1)}b_t^2\big[(m^{-1}+(k\rho)^{-1}+k^{-1})A(t)
                                      +E_0(t)\big],\\
 t_a^{-1}\int_{t_0}^{t_*}\mathcal E(t)\,dt
 &\le R^{-3d+o(1)}\mathcal D .                                    \tag{C20}
 \end{split}
\]
为证，先算未抽行的真项经验对数率，将 $E_r$ 换成 $m$ 个独立层的平均。固定当前字和 $W,U$，每个列上单层各项绝对和不超过 $C k b_t$，按列之和至多 $C k b_t$ 乘本层活跃数。故经验对数率与真对数率的平方差期望和至多 $C T^2 b_t^2 A(t)/m$。改成未抽行的代理经验对数率，另付 $C T^2 b_t^2[E_0(t)+A(t)/k]$：按最大差 $C T b_t$ 乘绝对差和，后者中每个项值差最多计 $k$ 次，真支持多出的一列只计一次。以上全部对数率绝对值不超过 $C T b_t$。

固定当前字、初字、中心、整层记录及哈希表，再用各行独立抽签；这是各层置换把独立列抽签转成行抽签。代理抽样对数率与其均值的差是独立中心化和，每项绝对值至多 $C\mu b_t/\rho=o(1)$，方差和 $V_e$ 逐列至多 $C T^2 b_t^2/(k\rho)=o(1)$，并满足
\[
 E\sum_e V_e\le C T^2 b_t^2[A(t)+E_0(t)]/(k\rho).
\]
由逐项指数矩展开，偏差 $z$ 在 $j=1,2$ 时有 $1\le E e^{jz}\le e^{C V_e}$。故 $E(e^z-1)^2$ 和 $E(e^z-1-z)$ 至多 $CV_e$。后一项结合中心化给出从确定真率到随机代理率的泊松散度期望：先算到对数均值所定率的散度，再加代理率的均值偏移。在 $[-CT,CT]$ 上，确定性对数率的平方差控制率平方差和泊松散度，系数 $e^{CT}$ 可放大 $C$。由此得 C20，末步用 C17 的带权版。

**钉位的奇异漂移。** 在钉位，$|\pi_e(x_e)/R_e^t(x_e)-1|\le C(1+M_e(t)/t)$。对真率及代理率分别有
\[
 E\sum_{e\in T_{\rm p}} (|w_e-1|+|\widetilde w_e-1|)
 (1+M_e(t)/t)
 \le R^{o(1)}(\rho+1/k)
             [A(t)+H_m(t)+R^{-40d}B+J(t)/t].                    \tag{C21}
\]
真率用 $|w_e-1|\le e^{CT}|\ln w_e|$，物理集独立给 $2\rho$ 因子。沿支持求和时，权取各项的活跃指示，固定每列的权和除以 $k$ 一致有界，C16 可用。代理率先用 $|\widetilde w_e-1|\le|\ln\widetilde w_e|e^{|\ln\widetilde w_e|}$，将对数绝对值按抽中项展开。给定某项抽中再给某层物理位 $e$ 抽中，至多强制两次抽签，余下绝对值和的指数矩仍不超过 $e^{CT}$：逐项大小 $C\mu/\rho$，每列涉及 $O(mk)$ 次，各自概率 $\rho/m$。故对一项与 $e\in T_{\rm p}$ 的联合指示，带指数矩后可用
\[
             e^{CT}q(2\rho+1_{\{j=e\}})
\]
上界。项值的模可用常数乘「活跃、未命中、撞色」三个指示之和，不用会看初值的改答指示。前两者与第三者均可给 C16，用哈希平均处理第三者。对 $2\rho$ 部分按路径求和并除以 $k$，对 $j=e$ 部分每行只用自己的列，合计权逐层不超过常数，不除以 $k$。乘回 $\mu/\rho$ 及层数即为 C21。这里若在 $1/t$ 前随意舍去少数位指示，所得界并不足用。

## C9　两份熵的抵扣及结论

取独立早时刻 $s_0$ 在 $[t_0/2,t_0]$ 均匀，终时刻 $s_1$ 如 C13。C14 对 $s_0$ 也成立，因 $s_0\gg\rho$；C17、C19 的导数估计、C20 的积分下限可改成 $t_0/2$，证明不变。C15–C17、C19 第一式给
\[
 E_{s_0,s_1}\big[|E\widetilde F_{s_0}|+|E\widetilde F_{s_1}|
               +|E F_{s_0}|+|E F_{s_1}|\big]\le R^{4d+o(1)}\mu\mathcal D .
\]
例如早段 $H_m$ 的均值以 $R^{o(1)}[R^{4d}\mathcal D+\mu\mathcal D/t_0]$ 上界，晚段同理。两时刻只用来积分，**不把其中任何一个作为未来条件交给过程**。

给条件大背景和钉位参照，记相应费用 $K^+_t,\mathcal L_c^+$。有 $K^+_{s_0}\le K+R^{25d+o(1)}\mathcal D/k$：直接自大背景初值接独立单位率核，用 C6 及投影，不需从零时刻积分奇异参照。C7 在 $[s_0,s_1]$ 成立，条件漂移与未钉位的只差钉位上的替换，按 C21 控制；未钉位的均值仍按 C8 计算，不需给各层后重新估。故
\[
  \int_{t_0}^{t_a}\mathcal L_c^+\,dt\le R^{26d+o(1)}\mathcal D/k .
\]
其中 C21 的右边积分至多 $t_a R^{28d+o(1)}\mathcal D/k$，C8 的积分为 $o(\mu\mathcal D)$。

现在给边际背景 $\mathcal P,\mathcal L$。对每个固定时刻
\[
 M_t(\mathcal P,\mathcal L)=M_t(\mathcal P)
                           +I(X^t;\mathcal L|\mathcal P).
\]
参照在已知 $\mathcal P$ 后不看消息。于是
\[
 E_{s_0,s_1}[M_{s_0}(\mathcal P,\mathcal L)-M_{s_1}(\mathcal P,\mathcal L)]
 \le E_{s_0}M_{s_0}(\mathcal P)+H(\mathcal L|\mathcal P,s_1,X^{s_1}).
\]
右边依 C13、C14 至多 $R^{25d+o(1)}\mathcal D/k$。这是只付**末端不确定性**的地方，不是先把每个未知配对号都无条件编码。将 C10 从 $s_0$ 积到 $s_1$，实际流量项 $\sum E\mathfrak d(a,a_0)$ 由混合凸性不超过 C20 中 $\mathcal E(t)$。用 C19、C21 及上式，得
\[
 t_a^{-1}\int_{t_0}^{t_a}(\mathcal L_m+\mathcal L_c^+
                      +\mathcal E(t))dt\le R^{-3d+o(1)}\mathcal D.        \tag{C22}
\]

只比较 $e\notin T_{\rm p}$ 的逆流。在此处两参照都在统一紧内部。如 C4，先将条件逆流混合，再与边际比较；在条件逆流将真率换成 $\widetilde w_e$，用
$(\sqrt u-\sqrt v)^2\le\mathfrak d(u,v)$ 及 C20。此时边际给定的代理率可约为共同的权，故
\[
 E\sum_{e\notin T_{\rm p}}\widetilde w_e
   (E[J^0_e|\mathcal P,\mathcal L,X^t]-\eta_{e,t}(X^t_e))^2
 \le C(\mathcal L_m+\mathcal L_c^++\mathcal E(t)).
\]
由 $w_e\le2\widetilde w_e+2(\sqrt{w_e}-\sqrt{\widetilde w_e})^2$、
$w_e\ge e^{-CT}$ 可去权，另付 $R^{o(1)}$ 因子。接着删去除 $W,X^t,T_{\rm p}$ 以外的条件并用 Jensen；物理集独立于原数据及过程，故除以 $1-\rho'$ 后得到**所有位**的通常校准界。C22 说明中段平均校准为 $o(\mathcal D)$。按 C4 一样补中心并忘去中段时间，得 S1 所需的固定参数、全部费用及逐点失配界。结合 C9 证毕 C1–C4。

**当前限制。** C13 显式使用 $L\le R^d$。行内地址可以完全自适应，未问到真实列也已处理；但 C6、C15、C20、C21 的若干步骤使用逐字列次数上限，不声称覆盖无上限。证明没有用谱扩散后把 $O(D)$ 的初始 Dirichlet 能量错误缩成 $O(D/m)$；单凭初值并无这条结论。
