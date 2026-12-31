# PX · 渐进预读、齐次逼近与本位真负载的三分之二幂

**范围。** 单向后验实验。与 [EP2](F2p_empirical.md) 同样只对**原律、按激活计的目标本位**提条件，不给非本位次数设限；在本位负载与读数同阶时把常数阶提高到对数的三分之二幂。证明中的三件事分别是：(i) 用预读给很小的末端正压付费；(ii) 净得分与正负项总量分两档逼近；(iii) 用第二次红蓝拆分，使低速位的**正**净压由后验校准支付。没有得到一般无条件的普通对数，也不处理双库无配对时的判决替换。

## PX1　结论

采用 [GP1 节](M2_envelope.md) 的有限背景 $W$、隐藏量 $Y$、字 $X$、中心 $J_e=J_e(W,Y)$，两张积表 $\pi,Q$，固定内点及分离常数 $\nu>0$，理想单点后验 $\eta_e$。费用为
\[
 K=E D(P_{X|W}\Vert\pi)+E D(P_{X|W,Y}\Vert Q).
\]
给 $W$ 选不同本位 $i\in I\subseteq[n]$，每位一棵确定查询树，实际支撑 $T_i(x)$ 包括本位，大小至多 $k$。写
\[
 a_i=|f_i|\le1,\quad A=\sum_i a_i,\quad B=EA(X)>0,\quad
 g_i=f_i(x)(J_i-\eta_i(x_i)),\quad N_i(x)=\#\{j\in I:i\in T_j(x)\}.
\]
$f_i$ 只依赖 $W$ 和该行问答。取 $0<\alpha\le1,\ m\ge1$，假设
\[
           E\sum_i g_i(X)\ge\alpha B,\qquad
           E\sum_i a_i(X)1_{\{N_i(X)>m\}}\le\alpha B/4 .              \tag{PX1}
\]
置 $L=1+\ln(n/B)$，$R=k/L$，$u=\ln_+R=\max(0,\ln R)$，$\beta=m/k$。则常数仅依赖 $\nu,\alpha$ 时，
\[
 \boxed{\displaystyle
 \frac{kK}{B}\ \gtrsim\
 1+\min\left\{u,\ \left(\frac{u^2}{\beta}\right)^{1/3},
                     \frac{u^2}{\beta\ln^2(e+\beta)}\right\}.}       \tag{PX2}
\]
特别地，$m\le C k$ 即有 $1+u^{2/3}$，$m\le C k/(1+u)$ 即有普通对数，常数可再依赖 $C$。若 $E\sum_i a_i N_i\le C k B$，按加权 Markov 取 $m=\max(1,4Ck/\alpha)$ 即得前者。没有假设 $E\max_x A(x)\lesssim B$。文中所有小阶都沿同一反例序列，$\ll$ 表小阶。

## PX2　预读控制指数矩

给有限背景 $D$、参考律 $Q$（本段可不为积律）、真律 $P$，$E D_{\rm KL}(P_{X|D}\Vert Q)<\infty$，行幅度 $a_i(x)\in[0,1]$ 由 $D$ 和该行报告决定。考虑有限轮公共读数，$H$ 含此前所有抽签及报告。给 $D,H$，一次至多选一行，选第 $i$ 行概率 $\rho_i$，选择在给定这些条件后与 $X$ 独立，选后报告该行；允许重复。参考实验也用同一规则。起初各 $s_i=0$，每步抽签前可根据 $D,H$ 取 $b_i>0$，令
\[
             0\le\Delta s_i\le(1-e^{-b_i})\rho_i.
\]
末端的随机系数与历史满足
\[
 E\ln E_{Q|D,H}\exp\!\left(\sum_i s_i a_i\right)
 \le E D_{\rm KL}(P_{X|D}\Vert Q)
              + E\sum_{\rm 步}\sum_i \rho_i b_i a_i(X).              \tag{PX3}
\]
此处 $Q|D,H$ 指在参考实验中按记录条件化。幅度函数固定，允许步长、抽签率及每轮有限的可选报告类型依历史变化（仍须由各自报告恢复幅度），不需要可选停止定理；固定有限上界内可用不抽签补足。

**证明。** 固定当前历史，用增量后的系数将当前条件参考指数倾斜得 $R'$。对数矩关于系数是凸函数，故抽签前因系数上升而增加的量至多 $\sum_i\Delta s_i E_{R'} a_i$。若选中 $i$，用下标 $i$ 表三种律在该报告上的投影，给报告产生的对数矩增量的条件期望恰为
\[
                    D(P_i\Vert Q_i)-D(P_i\Vert R'_i).
\]
这是按真律平均的对数报告质量比 $\ln(R'_i/Q_i)$。以 $-b_i a_i$ 在后一个 KL 中作变分，用 $e^{-b_i a_i}\le 1-(1-e^{-b_i})a_i$ 得
\[
          D(P_i\Vert R'_i)\ge (1-e^{-b_i})E_{R'} a_i-b_i E_P a_i.
\]
乘 $\rho_i$ 并求和即消去系数增量。各轮第一个 KL 累加不超过初字费用，由链规则与数据处理。证毕。

特别地，长度 $n$ 允许补空行；取 $\lambda>0$，每轮每行用概率 $2\lambda/N$、$b_i=1$、$\Delta s_i=\lambda/N$，共 $N\ge2n\lambda$ 轮。得到
\[
              E\ln E_{Q|D,H}e^{\lambda A}
                \le E D_{\rm KL}(P_{X|D}\Vert Q)+2\lambda B.         \tag{PX4}
\]
任一给定真字上本位 $i$ 被读到的概率至多 $2\lambda N_i(X)$，直接对所有轮用并界。这里只报告实际问答；不必给隐藏量，也不必取连续时间极限。静态版本与 EP1 的思路相通：例如独立按概率 $2\lambda\le1$ 抽各行，用 $E_S\exp(\lambda A-\sum_{i\in S}a_i)\le1$，把报告后余字换成 $e^{\lambda A}$ 倾斜条件参考，再作一次链式 KL 比较也有 (PX4)。后文只需静态费用；(PX3) 另给可逐步改动报告率的版本。

## PX3　参数与剩余实验

常数阶 $kK\gtrsim B$ 已由 GP1 节的随机留位、两种本位赋值比较给出，该段不需要上包络。反设 (PX2) 失败，故沿序列可以取
\[
  1+kK/B\ll T\ll
   \min\{u,(u^2/\beta)^{1/3},u^2/(\beta\ln^2(e+\beta))\}.
\]
置
\[
 \gamma=\alpha/2^{14},\quad
 \mu=T/k,\qquad v=\gamma\min(1,1/(\beta T)),\qquad \lambda=16v\mu.
\]
可以取
\[
          T+\ln(1/v)\ll h\ll\sqrt v\,u .                             \tag{PX5}
\]
若 $\beta T\le1$，这由 $T\ll u$；否则 $T\sqrt{\beta T}\ll u$ 及 $\sqrt{\beta T}\ln(e+\beta)\ll u$，又 $\ln T\le T$，故仍成立。特别 $h=o(\ln R)$，$v^{-1}=e^{o(h)}$。

用 (PX4)，$D=(W,Y)$，读数及选行规则其实只需 $W$、独立抽签和真字。给 $W,H$ 或 $W,H,Y$ 后，记录固定已读列，因问答是柱，未读列在各自参考下仍为原参数的积表。两笔剩余费用之和不超过 $K$，由链规则。仅保留本位未读的行，树遇已读列直接代入记录。必要时在已删处补独立的理想中心、观测对（中心加入隐藏量，树不再访问这些填充位），保持字长及参数范围。损失的幅度和收益绝对值各至多
\[
                (\alpha/4+2\lambda m)B\le(\alpha/4+32\gamma)B.
\]
因此剩余收益至少 $\alpha B/2$，剩余初始幅度期望至多 $B$。从此 $W,Y,I,X,Q,\pi,A,T_i$ 等改指剩余实验，**$B,K,L,R$ 保留原尺度与上界**。因剩余幅度逐字非负且至多原幅度，(PX4) 给
\[
              E_{W,Y}\ln E_Q e^{16v\mu A}\le K+32v\mu B.             \tag{PX6}
\]

## PX4　内外两种压力

实际另抽一次事前独立的 Bernoulli($p$) 位置集 $S\subseteq[n]$，取
\[
              p=e^h/k,\qquad t_0=e^{2h}/k,\qquad t_*=e^{4h}/k.
\]
在早段 $[0,t_0]$，$s=1$，$v_t$ 从 $v$ 线性升到 $2v$；在晚段 $[t_0,t_*]$，$s$ 从一线性降到零，$v_t$ 从 $2v$ 线性升到 $3v$。另有求和变量 $M=(M_e)$，各列独立，$\nu_0(M_e=j)=(1-q)q^j,\ j=0,1,\ldots$，$q=\alpha/(64k)$。写
\[
 \begin{aligned}
 d&=1/2,\qquad \ell_i=\sum_{e\in T_i}M_e,\qquad r_i=(-d)^{\ell_i},\\
 A_S&=p^{-1}\sum_{i\in I\cap S}a_i,\qquad
 G_M=p^{-1}\sum_{i\in I\cap S}r_i g_i,\qquad
 F=\ln E_{\nu_0}e^{\mu sG_M}+v_t\mu A_S.
 \end{aligned}
\]
$\xi$ 是按 $e^{\mu sG_M}$ 倾斜的 $\nu_0$。在固定有限问题中指数及导数一致有界，求和和分段微分可换序。逐字
\[
 |F|\le2\mu A_S,\quad D(\xi\Vert\nu_0)\le2\mu A_S,\qquad
          \partial_tF=\mu s' E_\xi G_M+v_t'\mu A_S .
\]
给定 $S,M,x$，用 $\sum_{i:e}$ 表对 $i\in I\cap S,\ e\in T_i(x)$ 求和。置
\[
 \begin{aligned}
 D_e&=\frac\mu p\sum_{i:e}a_i,\qquad D'_e=\frac\mu p\sum_{i:e}|r_i|a_i,\qquad
 H_e=\frac{\mu s}{p}\sum_{i:e} r_i g_i=P_e^+-P_e^-,\\
 P_e^\pm&=\frac{\mu s}{p}\sum_{i:e} (r_i g_i)_\pm,\qquad
 w_e=e^{-v_tD_e}E_\xi e^{-H_e}.
 \end{aligned}                                                     \tag{PX7}
\]
两部都非负，$P_e^++P_e^-\le D'_e\le D_e$，$\sum_e D_e\le k\mu A_S$。$w_e e^F$ 在翻转 $e$ 时不变：读到 $e$ 的行在两侧都被剔除，未读行的路径、值及掩码因子相同。$F,w$ 给小背景 $\mathcal H=(W,S,J_S)$ 和字即可计算。由 $X^0=X$ 开始，以率 $w_e$ 按 $\pi_e$ 重抽第 $e$ 位。有限状态正率、分段光滑；$M$ 不在过程内长期保留，只按需要在各时刻事后抽取。

**负尾。** 使用 [GM](F2p_geometric.md) 的可重复加标，但此处外部有原始幅度压力，不调用依赖内部正奖励的 (GM3)。令 $M^+=M+\mathbf e_e$，则 $H_e(M^+)=-d H_e(M)$，$D'_e(M^+)=dD'_e(M)$，故
\[
 \xi(M)e^{-(1+d)H_e(M)}=q^{-1}\xi(M^+),\qquad
 \sum_e E_\xi D'_e e^{-(1+d)H_e}
 \le\frac{1}{qd} E_\xi\sum_e D'_e1_{\{M_e\ge1\}}
 \le C k\mu A_S.                                                    \tag{PX8}
\]
末步每行至多贡献 $\ell_i d^{\ell_i}\mu a_i/p$。于是任意 $b\ge1$，
\[
 \sum_e E_\xi[e^{-H_e}1_{\{H_e<-b\}}]\le C e^{-db}k\mu A_S,\qquad
 \sum_e E_\xi |e^{-H_e}-1|\le C k\mu A_S .
\]
第一式在该区域用 $D'_e\ge1$，第二式按 $H_e$ 的正负分别用 $D'_e$ 和 $D'_ee^{-(1+d)H_e}$。同样控制 $|e^{-(1+d)H_e}-1|$ 的和。由 Jensen、$-\ln w_e\le v_tD_e+E_\xi H_e$，以及 $\mathfrak d(y,1)=y\ln y-y+1$ 于 $y\le1$ 时不超过 $1-y$、于 $y>1$ 时不超过 $C_d(y^{1+d}-1)$，有
\[
 \sum_e[|w_e-1|+(-\ln w_e)_++(w_e^{1+d}-1)_++\mathfrak d(w_e,1)]
                       \le C k\mu A_S.                              \tag{PX9}
\]
此处常数不随 $v$ 发散。

## PX5　把净压和总量分两档逼近

目标是把 $w_e-1$ 写成**系数不依赖字或列**的若干并覆盖概率的线性组合，逐字求和误差至多 $C e^{-12h}k\mu A_S$，绝对系数和 $R^{o(1)}$。单用 GP4 的负二项级数会需要处理到 $h/v$ 的次数；这里仅需 $O(h/\sqrt v)$。

置
\[
     b=32h,\qquad l=\lceil b/v\rceil,\qquad j=\lceil10\sqrt{b l}\rceil .
\]
充分远后 $1\le j\le l$（因 $v\le 2^{-14}$），且 $j=o(\ln R),\ \ln l=o(h)$。固定一列和掩码，简写 $P=P_e^+,\ N=P_e^-,\ H=P-N,\ D=D_e$。定义
\[
             x_0=e^{-(P+b)/l},\quad y=e^{-N/l},\quad z=x_0/y,
             \qquad e^{-H}=e^b z^l.
\]

**第一步：一侧截断。** 用 Chebyshev 多项式 $T_r^{\rm ch}$（不是查询路径），$T_r^{\rm ch}(\cos\theta)=\cos(r\theta)$。有正系数表示
\[
 z^l=\sum_{r=0}^l c_r T_r^{\rm ch}(2z-1),\qquad
 c_r=\Pr(|\mathrm{Bin}(2l,1/2)-l|=r).
\]
确由 $z=(1+\cos\theta)/2$ 时展开 $\cos^{2l}(\theta/2)$，再用多项式恒等式。记截至 $r=j$ 的和为 $C_j(z)$。尾质量 $\epsilon=\sum_{r>j}c_r\le 2e^{-j^2/l}$，例如对中心化二项和用 $\cosh(s/2)^{2l}\le e^{ls^2/4}$。于是
\[
 \begin{array}{ll}
 0\le z\le1:\quad |z^l-C_j(z)|\le\epsilon,\quad
          |(z^l-C_j(z))'|\le2l^2\epsilon;\\
 z\ge1:\quad 0\le C_j(z)\le z^l .
 \end{array}                                                       \tag{PX10}
\]
导数界由 $|\sin(r\theta)|\le r|\sin\theta|$ 及端点连续性；第二行因 $T_r^{\rm ch}(\cosh u')=\cosh(ru')$。由递推，$T_r^{\rm ch}(2z-1)$ 的绝对系数和至多 $7^r$，所以 $C_j$ 的也至多 $7^j$。

**第二步：消掉比值的负次幂。** 令
\[
 P_j^{\rm nb}(t)=\sum_{r=0}^{32j}\binom{j+r-1}r t^r,\qquad
 U(y)= y^j P_j^{\rm nb}(1-y).
\]
在 $0<y\le1$ 上 $0\le U\le1$，且 $N\le l$ 时
\[
                 1-U(y)\le e^{-4j}j N/l .
\]
这是 GP4 的余项（用 $V=jN/l$，$1-y<.64$ 时在半径 $.8$ 上控尾）。$P_j^{\rm nb}(1-y)$ 的绝对系数和至多 $e^{60j}$。以
\[
 c=1-e^b C_j(e^{-b/l}),\qquad
         \Psi(P,N)=e^b C_j(x_0/y) U(y)+c                              \tag{PX11}
\]
近似 $e^{-H}$。因 $|c|\le e^b\epsilon$，$\Psi(0,0)=1$，且 $y^j$ 抵消全部分母，$\Psi$ 是 $e^{-P/l},e^{-N/l}$ 的普通多项式；两变量次数至多 $j,33j$，系数和为一，绝对系数和不超过 $e^{Cj}=R^{o(1)}$。齐次化后用的是有全域上界的 $U$，没有直接在 $y$ 近零处外推 $y^{-j}$。

**误差核对。** 以下常数对充分远的项一致。
* $H\ge-b,\ N\le l,\ D\ge1$ 时，$z\le1$，误差至多 $2 e^b\epsilon+e^{b-4j}j\le C e^{-b}$。$D<1$ 时仍在此 $H,N$ 区域；用 (PX10) 的导数界把 $e^b(z^l-C_j(z))$ 减去 $H=0$ 时的值 $c$，得至多 $2l e^b\epsilon |H|$，再加 $e^{b-4j}j N/l$。故在 $H\ge-b,\ N\le l$ 上误差一律至多 $C e^{-b}D$。
* $H\ge-b,\ N>l$ 时用 $|e^{-H}-\Psi|\le 2e^b\epsilon+e^{-H}$。此时 $D\ge N>l$，外压 $e^{-v_tD}\le e^{-b}$。求和时用 $\#\{D_e>l\}\le k\mu A_S/l$，以及 (PX8) 后的 $\sum_e E_\xi|e^{-H_e}-1|$，不按 $n$ 付费。
* $H<-b$ 时由 (PX10) 第二行及 $0\le U\le1$，误差至多 $e^{-H}+|c|$，按 (PX8) 的负尾界及 $D\ge1$ 求和。

记 $\widehat w_e=e^{-v_tD_e}E_\xi\Psi(P_e^+,P_e^-)$，综上
\[
                \sum_e|w_e-\widehat w_e|\le C e^{-12h}k\mu A_S.      \tag{PX12}
\]
对任一单项 $e^{-(rP+r'N)/l}$，给定当前字和事后掩码，取一份名单，各 $i\in I\cap S$ 独立按以下概率入列：
\[
 1-\exp\!\left[-\frac{\mu}{p}\left(
    v_t a_i+\frac{rs}{l}(r_i g_i)_++\frac{r's}{l}(r_i g_i)_-\right)\right].
\]
因 $r/l\le1,\ r'/l\le33$，条件期望行数至多 $C\mu A_S$；某列不被并集覆盖的概率即相应单项乘外压。取掩码平均并用系数和一，$1-\widehat w_e$ 为这些并覆盖概率的线性组合。名单只报告行号，既不报告掩码，也不假设路径交集可作一次重放。

## PX6　大背景与末端

大背景 $(W,Y,S)$ 的当前字至 $Q^t=\prod_e(e^{-t}Q_e+(1-e^{-t})\pi_e)$ 的平均 KL 记 $K_t$。记
\[
 m_t=\mu E A_S(X^t),\quad m_0^\circ=\operatorname{av}_{[0,t_0]}m_t,\quad
 m_1^\circ=\operatorname{av}_{[t_0,t_*]}m_t,\qquad
 C_*=\mu B+m_0^\circ+m_1^\circ .
\]
下文 $\operatorname{av}$ 不加下标即晚段平均，$\Delta=t_*-t_0$。令 $c_e(x_e)=\pi_e(x_e)/Q^t_e(x_e)-1$，$d_t=E\sum_e(w_e-1)c_e$。因沿边不变，GP5 的有向流量恒等式给
\[
          (E F-K_t)'=\mathcal L_c-d_t+E\partial_t F,\qquad
          \mathcal L_c\ge0 .                                        \tag{PX13}
\]
这里 $\mathcal L_c$ 为对每一有向翻转边的 $\mathfrak d(a,b)$ 之和再按背景平均，$a$ 为真出流，$b$ 为真逆流乘参照的起终质量比，$\mathfrak d(a,b)=a\ln(a/b)-a+b$。初值以有限熵的连续性取极限。

置 $D_*=\int_0^{t_*}|d_t|dt$。对 PX5 的每一份名单，期望长度至多 $Cm_t$，条件熵至多 $C(m_t+\mu B)(L+\ln k)$：逐坐标二元熵求和、凹性及 $z\ln(en/z)$ 在 $[0,n]$ 上递增，长度上界可截为 $n$ 并放到至少 $\mu B$。给名单后当前字至积表的费用至多 $K_t$ 加该熵；在积表下按首次访问顺序重放，$c_e$ 一致有界、条件均值为零，步数至多 $k$ 乘名单长。逐步对数矩母函数有二次上界，给名单后取两向熵变分并优化参数，故由 (PX12)
\[
 |d_t|\le C e^{-12h}k m_t+
       R^{o(1)}\sqrt{k m_t[K_t+(m_t+\mu B)(L+\ln k)]}.
\]
由 (PX13)、$K_0\le K=o(\mu B)$、$|EF|\le2m_t$ 及显式时间导数绝对值的积分至多 $C C_*$，有 $K_t\le2m_t+C C_*+D_*$。于是积分、Cauchy 给
\[
 \frac{D_*}{C_*}\le C e^{-8h}
       +R^{o(1)} t_*\sqrt{k(L+\ln k+D_*/C_*)}
                          \quad\Longrightarrow\quad
                     D_*=o(v C_*).                                 \tag{PX14}
\]
确因 $t_*^2 k(L+\ln k)=R^{-1+o(1)}$（按上界，$k=RL$），先平方解二次式即可；且 $v^{-1}=e^{o(h)}$。不需要先把 $m_t$ 压到 $\mu B$ 阶。

**末端换表。** $F_*=F(t_*)=3v\mu A_S$，故熵变分、按独立先验 $S$ 用 Jensen、逐行展开，得
\[
 E F_*-K_{t_*}+v m_{t_*}
 \le E_{W,Y}\ln E_{Q^{t_*}} E_S e^{4v\mu A_S}
 \le E_{W,Y}\ln E_{Q^{t_*}}\prod_{i\in I}(1+8v\mu a_i).
\]
由 $4v\mu/p=o(1)$ 即得末步。右端至多
\[
          E_{W,Y}\ln E_Q e^{16v\mu A}+o(v\mu B)
                \le K+32v\mu B+o(v\mu B).                           \tag{PX15}
\]
详言之，固定 $W,Y$，写 $z_D=\prod_{i\in D} a_i$，$r=1/[32(L+\ln k)]$。按 [PL 的 (PL5)](P2_palette.md) 重放 $D$ 中各树；每一首次回答的 $\ln(Q_e^{t_*}/Q_e)$ 在 $Q$ 下均值非正、振幅 $O(t_*)$，逐步估计 $1/r$ 阶矩后用 Hölder 及 $0\le z_D\le1$，得
\[
 E_{Q^{t_*}} z_D\le(E_Q z_D)^{1-r}\exp(C k |D|t_*^2/r).
\]
将上式乘 $(8v\mu)^{|D|}$ 求和，在 $D$ 上再用两指数 $1/(1-r),1/r$。因为 $\ln(1/2)+C k t_*^2/r\le-1/2$，所得上界为
\[
 \left(E_Q\prod_{i\in I}(1+16v\mu a_i)\right)^{1-r}
                  [1+16v\mu e^{-1/(2r)}]^{rn}.
\]
第一项以内层乘积的指数上界替换；第二项对数为 $o(v\mu B)$。这证明 (PX15)，未逐列付 $nt_*^2$。

初端用 Jensen、$E_{\nu_0}|1-r_i|\le2kq$ 及实际 $S$ 初始独立，有 $EF(0)\ge(\alpha/2-2kq)\mu B$。积分 (PX13)，$v_t'$ 在两段分别付 $v m_0^\circ,v m_1^\circ$，$s'$ 只在晚段非零。以 (PX14)–(PX15)、$\gamma=\alpha/2^{14}$ 和 $K=o(\mu B)$，得到
\[
 \mu\operatorname{av} E E_\xi G_M
 \ \ge\ \frac{\alpha}{4}\mu B+v(m_0^\circ+m_1^\circ+m_{t_*})
              +\int_0^{t_*}\mathcal L_c\,dt-o(v C_*).              \tag{PX16}
\]
特别地左端绝对值至多 $m_1^\circ$，故 $v m_{t_*}+\int_0^{t_*}\mathcal L_c\,dt\le C C_*$，即 $EF_*\le C C_*$。早段 (PX13) 给 $EF(t_0)\ge-o(v C_*)$，因初端势减费用为正，早段显式偏导非负。

## PX7　小背景、去偏与高速列

小背景 $\mathcal H=(W,S,J_S)$ 的参照在 $S$ 上用 $Q_e^t$，其余用 $\pi_e$，费用与耗散分别记 $M_t,\mathcal L_m$。由 GP6 节的初字报告及半率标记钟，因 $p=o(t_0)$ 且 (PX9) 给比较费率和的平均上界 $Ck m_t$，有
\[
                      M_{t_0}\le C(K+k t_0 m_0^\circ).
\]
具体而言，初字在 $S$ 报整对、其余仅无标记处报原位，单点两种报告率为 $p,(1-p)e^{-t_0/2}$；(GP7) 的证明把报告费用控制在 $C K$，过程与独立重抽相比另付 $\int_0^{t_0} C E\sum_e(|w_e-1|+\mathfrak d(w_e,1))dt$。没有要求本过程速率小于一。

小背景的 (PX13) 漂移只涉及 $S$。按 GP7 节的核算，
\[
             E\sum_{e\in S}\min(1,D_e)\le C(m_t+K_t+pkm_t).
\]
确实自项最多 $m_t$；固定当前字及各大背景变量后，将 $S$ 公平着红蓝，红位上的蓝饱和量按着色平均至少为相应非对角饱和和的四分之一。给 $W,Y,x$，带颜色抽签至独立先验的平均 KL 至多 $K_t$。在先验下给蓝，余位独立以 $p/(2-p)$ 为红，指数矩以 $C p$ 乘蓝负载和控制，故上式成立。$D_e\le1$ 用 $|w_e-1|\le C D_e$；其余按 (PX9) 及 Hölder，因 $1+d=3/2$，
\[
 \operatorname{av} E\sum_{e\in S}|w_e-1|
      \le C C_*\big[(1+pk)+ k^{2/3}(1+pk)^{1/3}\big]
      \le k e^{-2h}C_* .
\]
这里用了 $\operatorname{av} K_t\le C C_*$ 及 $h=o(\ln k)$。速率在小背景与当前字下可见，故积分小背景式，利用 $M_{t_*}\ge0$、$EF_*\le C C_*$、$EF(t_0)\ge-o(v C_*)$、显式偏导绝对值积分上界及 (PX16)，得
\[
 \operatorname{av}(\mathcal L_c+\mathcal L_m)
 \le C C_*[(1+k t_0)/\Delta+k e^{-2h}]
 \le C k e^{-2h}C_* .                                               \tag{PX17}
\]

**实际抽签的去偏。** 记当前字为 $x$。给 $W,Y,x$ 后 $S$ 至先验的平均 KL 至多 $K_t$；先验下 $\ln E_S e^{-p A_S}\le-(1-e^{-1})p A(x)$，所以
\[
      \mu E A(X^t)\le C(m_t+\mu K_t/p),\qquad
      \mu\operatorname{av}E A(X^t)\le C C_* .                       \tag{PX18}
\]
给 $x,\mathcal H$ 事后抽 $M\sim\xi$，并以独立公平颜色将 $S$ 分成蓝集 $\mathcal B$ 与红集 $\mathcal R$。给 $W,Y,x,M$ 后有色抽签至先验的平均 KL 至多 $K_t+2m_t$，因为先以 $Q^t$、独立抽签及 $\nu_0$ 作联合参照再条件化。故有下列两种比较，$|z_i|\le a_i$：
\[
 \begin{aligned}
 &\mu\left|\operatorname{av}E
      \left[p^{-1}\sum_{i\in I\cap S}z_i-\sum_{i\in I}z_i\right]\right|=o(v C_*) ,
                    && z_i=z_i(W,Y,x,M,t);\\
 &\mu\left|\operatorname{av}E
      \left[2p^{-1}\sum_{i\in I\cap\mathcal R}z_i
             -\frac{2}{2-p}\sum_{i\in I\setminus\mathcal B}z_i\right]\right|
             =o(v C_*), && z_i=z_i(W,Y,x,M,t,\mathcal B).
 \end{aligned}                                                     \tag{PX19}
\]
在第二式还先给蓝集，用其余位的条件先验，平均费用不会增大。两式均用独立 Bernoulli 抽取的中心化和在 $|u'|\le1$ 时对数矩至多 $C(u')^2 p A$；取 $u'=\pm e^{-h/4}$，误差至多
$C[\mu/(p|u'|)+|u'|]C_*=o(v C_*)$，由 (PX5)、(PX18)。右侧比较对象中的整集或去蓝集可再去掉 $S$ 中全部行，增加至多 $2p m_1^\circ=o(v C_*)$。

**校准。** 令 $\delta_i=E[J_i|\mathcal H,x]-\eta_i^t(x_i)$，$\eta_i^t$ 使用 $Q_i^t$，与 $\eta_i$ 差 $O(t_*)$。GP8 节的两逆流比较给
\[
       \operatorname{av} E\sum_{i\in I\setminus S} w_i\delta_i^2
                        \le C k e^{-2h}C_* .
\]
其条件为小背景下速率可见、参照内点及分离一致、未钉位置小参照为 $\pi$，本处均成立；先将大背景逆流混合到小背景，正流相同，$\mathfrak d$ 控制平方根差，再比较两个逆流中 $Q_i^t$ 与 $\pi_i$ 的赔率，正是 (PX17) 右端乘固定常数。定义
\[
                  Z_t=\#\{e:w_e<e^{-h}\},\qquad
                  \bar Z=\operatorname{av} E Z_t .
\]
对任意 $|b_i|\le1$，若 $b_i$ 仅依赖 $\mathcal H,x,t$ 及事后变量 $M,\mathcal B,\mathcal R$，则
\[
       \mu\left|\operatorname{av} E\sum_{i\in I\setminus S} b_i g_i\right|
                 \le \mu\bar Z +o(v C_*).                            \tag{PX20}
\]
确因事后变量给定 $\mathcal H,x$ 时与其余隐藏量条件独立。低速列用一，高速列用 (PX18) 和加权 Cauchy 得至多 $C(\sqrt{T e^{-h}}+t_*)C_*=o(v C_*)$，误差对所有这些系数一致。此处不能只凭 (PX9) 直接断言 $\mu\bar Z=o(v C_*)$，因为 $v$ 可能趋零。

## PX8　用蓝净压选列，按红行校准

若 $w_e<e^{-h}$，由 $-\ln w_e\le v_tD_e+E_\xi H_e$，必有
\[
 \frac h2 Z_t\le 3v\sum_e D_e+
                   \sum_e E_\xi[H_e1_{\{H_e>h/2\}}].                \tag{PX21}
\]
只须对右端第二项作**带符号**估计。用 PX7 的着色，记
\[
       H_e^{B}=\frac{2\mu s}{p}\!\sum_{i:e,\, i\in\mathcal B} r_i g_i,\qquad
       H_e^{R}=2H_e-H_e^{B}.
\]
给当前字、$W,Y,S,M$ 后仅颜色随机，$V=H_e^{B}-H_e$ 均值零、方差 $\sigma_e^2\le(\mu/p)D_e$。有
\[
 H_e1_{\{H_e>h/2\}}
       \le E_{\rm 色}[1_{\{H_e^{B}>h/4\}} H_e^R]+16\sigma_e^2/h.       \tag{PX22}
\]
当 $H_e>h/2$，筛选失败要求 $V\le-H_e/2$，漏掉的 $H_e-V$ 期望至多 $6\sigma_e^2/H_e$。当 $h/8\le H_e\le h/2$，红和为负要求 $V>H_e$，期望损失至多 $8\sigma_e^2/h$。当 $H_e<h/8$，筛选成功要求 $V>h/8$，负的红和绝对值至多 $2V$，给出所列界。故总误差取晚段平均至多 $16(\mu/p)k m_1^\circ/h=o(vk C_*)$。

给蓝集、掩码和字后，令
\[
       B_i^{\rm sel}=k^{-1}\#\{e\in T_i(x):H_e^B>h/4\}\in[0,1].
\]
蓝筛只用蓝行的中心标签。交换求和得
\[
 \sum_e1_{\{H_e^B>h/4\}}H_e^R
      = k\frac{2\mu}{p}\sum_{i\in I\cap\mathcal R}
                      s r_i B_i^{\rm sel} g_i .
\]
用 (PX19) 第二式，因 $s r_i B_i^{\rm sel}g_i$ 给 $W,Y,x,M,t,\mathcal B$ 已知，不用红集。去掉 $S$ 中全部行后，再用 (PX20)，因 $s r_i B_i^{\rm sel}$ **只需小背景、当前字及事后变量**，不用剩余行的中心标签。故上式的晚段平均期望至多 $2k\mu\bar Z+o(vk C_*)$。代入 (PX21)–(PX22) 得
\[
       (h/2-2T)\bar Z\le3v k m_1^\circ+o(vk C_*),\qquad
              \mu\bar Z=o(v C_*)                                   \tag{PX23}
\]
因 $T=o(h)$。没有把低速筛选本身当作与抽签独立的事件。

最后对 $z_i=r_i g_i$ 用 (PX19) 第一式，去掉 $S$，由 (PX20) 与 (PX23) 得 $\mu|\operatorname{av} E E_\xi G_M|=o(v C_*)$。但 (PX16) 的右端至少为 $v C_*-o(v C_*)$，矛盾，证毕。

**限制与接口。** 若有其它只依 $W$、独立种子及实际问答的公共预读，余位费用不增，保留初始收益 $\ge\alpha B/2$、初始幅度 $\le B$ 且满足 (PX6)，则 PX4–PX8 直接适用，不必另验原律次数。反过来，(PX1) 的加权条件不来自每行 $k$ 问这件事本身。例如大量零幅度行也可都去访问几个高幅度本位。上述证明既未把这些访问一概忽略，也未将随字重选的中心配对当成给 $W$ 已知；不能直接推出一般双库临界带。

有限复核：`python -B -S -X utf8 closure_work/repro/check_f2p_progressive.py`。用有理数核对历史依赖预读的报告质量比和完整小例费用、翻边及加标、Chebyshev 低阶系数与截断、齐次多项式的并集重放、蓝筛红和及 (PX22) 三个区间。渐近尺度、任意阶误差与熵流量使用上文证明，不以有限检验替代。
