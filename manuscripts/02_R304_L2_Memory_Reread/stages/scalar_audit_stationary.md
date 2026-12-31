# V · 稀疏中心开关及带辅助报告的静态双流恒等式

**适用范围。** 本节给出一条独立于真实时间演化、W3 双时钟和奇异钉位核的变分路线。V1–V3 的局部恒等式不限树或次数。V4–V9 证明无预定配对、任意稀有尺度、**逐字列次数为 $O(k)$** 时的静态转移；同样的接口由 W 已有，本节不是解除次数限制的结论。关键是可用任意可见代理，即使其对数不会沿边积分成势；相应的真率用对数平均修正。用 S、E、B、N、R 的已证引理，末端 **接 C10–C15 而不是假定未知配对已恢复**。本节的编号 V 与原始观测字母 $V$、历史章节号无关。

## V1　可见代理不必来自势

略去恒定背景和期望权重。大状态记 $D$，其律固定；给 $D$ 的活动字 $x$ 有条件概率 $p_x$，参照 $Q$ 为积律。外面已经硬钉的位若有，放入 $D$，以下只对活动位求和。另用给 $D$ 后与活动字条件独立的核产生小背景 $S$（可含随机所选层数），小背景下字概率记 $\bar p_x$，参照 $\Pi_S$ 亦为积律。$S$ 必须包含公共背景和全部钉位值，或等价地把问题在这些值下分层。各单点概率及补概率均有统一正常数下界。$\pi_e$ 是公共重抽参照。给定有限势 $F$ 和 $\lambda>0,\,0<\beta\le1$，优化
\[
 \max_p\{ E F-\lambda(\mathcal K+\beta\mathcal M)\},\qquad
 \mathcal K=E D(p\Vert Q),\quad \mathcal M=E D(\bar p\Vert\Pi_S).
\]
两笔费用均可另加不随可行条件核变动的常数。严格凸、在可行支撑上全正、连续和包络求导同 KT1（小背景边际是大核的线性像）。记 $m_S(x)=\ln(\bar p_x/\Pi_S(x))$。最优核满足
\[
 p_x=C_D Q(x)\exp\{F(D,x)/\lambda-\beta E[m_S(x)|D]\}.            \tag{V1}
\]
右式 $x$ 固定，只对背景核平均。以下允许 $S$ 的法则、$Q,\Pi,\lambda$ 等随外参数变，在一条边的两个端点上保持相同。

对活动位 $e$、字 $x$，记 $i=x_e,j=1-i,y=x^e$。选任意正率 $W_e(D,x)$，只须 $W_e e^{F/\lambda}$ 在这条边上不变。再选**任意**正代理 $\widetilde w_e(S,x)$，定义
\[
            w_e(D,x)= W_e(D,x)
               \exp\{-\beta E[\ln\widetilde w_e(S,x)|D]\}.       \tag{V2}
\]
先求最优核，后选代理和真率；不对这些辅助选择求参数导数。令
\[
 \begin{array}{ll}
 A=p_x w_e(D,x)\pi_e(j),&
 B=p_y w_e(D,y)\pi_e(j)Q_e(i)/Q_e(j),\\
 A_s=E[A|S],&
 A_0=\bar p_x\widetilde w_e(S,x)\pi_e(j),\\
 B_0=\bar p_y\widetilde w_e(S,y)\pi_e(j)\Pi_e(i)/\Pi_e(j).
 \end{array}
\]
$A_s$ 是给 $S$ 后、固定 $x$ 对大背景概率的平均，不是已给 $x$ 后再平均概率 $p_x$。写 $\mathfrak d(a,b)=a\ln(a/b)-a+b$，对 $x,e$ 及相应背景求和平均得
\[
 \mathcal L_c=\sum\mathfrak d(A,B),\quad
 \mathcal L_m=\sum\mathfrak d(A_s,B_0),\quad
 \mathcal E=\sum\mathfrak d(A_s,A_0).
\]
置 $c_e=\pi_e(i)/Q_e(i)-1,\ \bar c_e=\pi_e(i)/\Pi_e(i)-1$，则
\[
 E\sum_e w_e c_e
   =\mathcal L_c+\beta\mathcal L_m-\beta\mathcal E
                         -\beta E\sum_e\widetilde w_e\bar c_e.  \tag{V3}
\]
确实 $\ln(A/B)=-\beta E[\ln(A_0/B_0)|D]$ 逐边成立。大边乘 $A$ 后求和为 $\mathcal L_c-E\sum w_ec_e$；小边乘 $A_s$ 后求和为 $\mathcal L_m-\mathcal E-E\sum\widetilde w_e\bar c_e$。这里用了重排 $\sum(A-B)=-E\sum w_ec_e$ 及小背景同式。代理可以使用事后门槛，(V2) 的对数修正不能省略。若 $\widetilde w=1$，当然 $w=W$。

## V2　双流的平方判别

以下 $E_s$ 表给 $S,x$ 后的大背景后验平均，$v_s=E_s w_e$。有
\[
 E\sum_e \frac{(E_s[w_e(c_e-\bar c_e)])^2}{v_s}
                         \le C(\mathcal L_c+\mathcal L_m+\mathcal E).
                                                                    \tag{V4}
\]
看反过来以 $y$ 出发、回到 $x$ 的边。两份逆向量在混合后为
$\bar p_x\pi_e(i) E_s[w_e Q_e(j)/Q_e(i)]$ 和
$\bar p_x\pi_e(i)\widetilde w_e\Pi_e(j)/\Pi_e(i)$，均与同一 $A_s(y,e)$ 比较。用混合凸性及 $(\sqrt a-\sqrt b)^2\le\mathfrak d(a,b)$、平方三角得两份逆量的平方根距离和由 $2(\mathcal L_c+\mathcal L_m)$ 控制。再用 $\mathcal E$ 在正向把第二份的 $\widetilde w_e$ 换回 $v_s$。两量除以 $\bar p_x\pi_e(i)$ 后均为 $v_s$ 的常数倍，加上
$c_e-\bar c_e=\pi_e(i)(Q_e(j)/Q_e(i)-\Pi_e(j)/\Pi_e(i))$
即证。

若 $w,w^{-1}\le U_*\ge1$，则
\[
 E\sum_e(E_s[c_e-\bar c_e])^2
 \le C U_*^3\Big\{\mathcal L_c+\mathcal L_m+\mathcal E+
             E\sum_e(E_s|w_e-\widetilde w_e|)^2\Big\}.         \tag{V5}
\]
在左侧先乘 $v_s$，误差由 $C E_s|w_e-\widetilde w_e|$ 支付，再用 (V4)。最后一项是**条件平均绝对值再平方**，不必用全部隐藏波动的二阶矩。若二元中心 $J_e$ 决定 $Q_e$、条件参数分离，且 $\Pi_e=\pi_e$，括号 $E_s c_e$ 即 $P(J_e=1|S,x)$ 减去理想单点后验的非零倍，倍数的绝对值上下有界。这是两值仿射式的直接代入。

## V3　渐增中心的初段

先不钉位。给 $W$ 的公共参照为 $\pi$，给 $D=(W,U,J^0)$ 后为 $Q^h$，单点
$Q_j^h=(1-h)Q_j+h\pi$，$Q_0,Q_1$ 为 E3 的统一翻转率 $u$ 表，$J^0$ 为 E3 后验补的中心，$U$ 为隐藏真字。$\theta$ 是使观测偏置为 $P$ 的理想中心先验，$\eta^h$ 是理想单点后验；先验不随 $h$ 变。此处 $\theta$ 取有限问题的精确表值。记可见字为 $Y$，其初值是本向真观测 $V$。对 $0\le p\le1$，逐位独立按 $p$ 取集合 $C$，定义
\[
 M^p_h(\rho)= E_C E_W D\left(\rho_{Y,J^0_C|W}
        \,\middle\Vert\,\pi(Y)\prod_{e\in C}\eta_e^h(J^0_e|Y_e)\right).
\]
$M=M_h^0$ 是普通边际费。给 $W,C,J^0_C$ 后，参照在 $C$ 为 $Q^h$、余处为 $\pi$；另加的中心先验费用在给 $D$ 分布固定时不参与变分，但要保留在压力中。记
\[
 m_p=E\sum_e D(\rho_{J^0_e|W,Y,J^0_{C_{-e}},C_{-e}}
                         \Vert \eta_e^h(\cdot|Y_e)),\qquad
 m=E\sum_e(E[c_e|W,Y])^2.
\]
$C_{-e}$ 仅在其余位置抽签。多重仿射求导及条件 KL 链式给
\[
 M_h^p\ge M+c p\,m,\qquad
 \frac d{dh}\bigg|_{\rho} M_h^{p(h)}
          =p' m_p-\frac p{1-h}E\sum_e c_e.                     \tag{V6}
\]
下界由给 $Y$ 后逐位 KL、Pinsker。导数第二项因 $\partial_h\ln\eta^h_e(J^0_e|Y_e)=c_e/(1-h)$。对压力 $H=\max(E F-\lambda[K_h+\beta M_h^p])$，取 $S=(W,C,J_C^0),\,\widetilde w=1$，(V3) 的末项恰好抵销 (V6) 第二项，故
\[
 H'=E F'-\lambda'(K_h+\beta M_h^p)-\lambda\beta p' m_p
     +\frac{\lambda}{1-h}
        \{\mathcal L_c+\beta\mathcal L_m-\beta\mathcal E+
                                    E\sum_e(1-w_e)c_e\}.         \tag{V7}
\]
且当 $p\le1/2,\ h\le1/2$ 时，$m_p$ 至多是 (V5) 右侧的常数倍：只看未钉位，其入列概率恰为 $1-p$，给 $C_{-e}$ 后标签为相同条件，理想后验各格有正下界。还用到了 $d(x\Vert y)\le(x-y)^2/(y(1-y))$。这些结论对任意有限势成立。

## V4　两段变分的设定

以下才使用逐**输入字**每物理列至多被 $C_* k$ 棵树实际命中的假设。所有期望、不等式可以双向相加，反向对换 $U,V$。用 C1 的 $B,L,R,T,\mu$（但不限制 $L$ 上界），
\[
 R=k/L\to\infty,\quad L=1+\ln_+(n/B),\quad 1+kK/B\ll T\ll\ln R,\quad\mu=T/k.
\]
$B$ 是 N 的改善规模，$K$ 为 E3 的裁剪总费用。记 $P_j=R^{j/5000}$，$P_{o(1)}$ 泛指 $R^{o(1)}$；在上界中可出现不同的这种因子。取
\[
 \begin{array}{lll}
 h_0=P_{15}/k,&h_1=P_{52}/k,&r=1/4,\quad \zeta=P_{-1},\\
 \beta_1=P_{-30},&\beta_2=P_{-50},&
 q=P_8/k,\quad l=\lceil P_4\rceil,\quad p_*=l q,\quad\delta=P_{-4}.
 \end{array}
\]
初段 $0\le h\le h_0$；中段 $h_0\le h\le h_0+h_1$；尾段再长 $h_0$，总长度 $o(1)$。均可舍去过大参数的有穷首段。

记录核按 C2 给 $W,U$ 后取，配对记 $\sigma_U$，与本次补中心无关，$\pi_0=\pi=\sigma_U$（以下 $\pi$ 单独出现时表示积参照）。$j=\sigma_U(i)$，$a_i(x)=|x_j-f_i(x)|$。计分取
\[
 G_i=(1-v)g_i+v a_i,\qquad 0\le v\le1
\]
其中 $g_i$ 为 C2，非直接行上的中心系数暂用 $J^0_j$ 代替 $J_j$；记录核中的标志 $D_i,F_i,G_i^{\rm flag}$ 不变。于是 $|G_i|\le4a_i$。$G,A$ 指各行求和并对记录核平均，$A$ 用 $a_i$。$G(Y),A(Y)$ 在期望比较中默含期望及双向和。置
\[
 B_* =B+A(V)+\sum_{\rm dir} E\sum_i (D_i+F_i+G_i^{\rm flag}).
\]
不把 $B_*$ 用来改动 $L,R$。

**初段。** 取 $\lambda=e^{-h/h_0},\ \beta=\beta_1,\ p=p_* h/h_0$，最大化 (V7) 所示压力，势为
\[
        F=\mu[G-(4-h/h_0)\zeta A].
\]
$W_e$ 取 $\exp(-L_e)$，$L_e$ 是 $F/\lambda$ 中实际路径或配对列包含 $e$ 的行项和。故两端 $W_e e^{F/\lambda}$ 相同。以下初段终点的最优律记 $\rho^0$，费用 $K^0,M^0,M_*^0$ 分别为 $K_{h_0},M,M_{h_0}^{p_*}$，幅度 $A^0$。

**中、尾两段的共同可行面。** 独立按概率 $r$ 抽物理位集 $B'$，硬钉其值，规定
\[
 (W,U,J^0,B',Y_{B'})\quad\text{的边际恰为从 $\rho^0$ 独立抽 $B'$ 所得}.
\]
此处 $B'$ 是一份公共钉位，不是各行各抽一份。$\mathcal K=K^B$ 取给 $W,U,J^0,B'$ 的**整字**费用，参照为 $Q^{h_0}_{B'}Q^h_{\neg B'}$；$M^B$ 是给 $W,B'$ 的整字至 $\pi$ 的费用。硬钉的费用恒定，但未从压力中减去。令
\[
    G^B=\frac1r E_{\rm 记录}\sum_i 1_{\{j\in B'\}}G_i,\qquad
    A^B=\frac1r E_{\rm 记录}\sum_i 1_{\{j\in B'\}}a_i.
\]
它们是**真正势中使用的**，不是事后才加掩码。对 $s=h-h_0$，令
\[
 \begin{array}{ll}
 0\le s\le h_1:\quad
     z=s/h_1,\quad \alpha=1-z,\quad\gamma=(2-z)\zeta,\quad
     \lambda=e^{-1-z}/2,\quad t=1;\\
 h_1\le s\le h_1+h_0:\quad
     z=(s-h_1)/h_0,\quad\alpha=0,\quad\gamma=(1-z)\zeta,\quad
     \lambda=e^{-2-z}/2,\quad t=1-z .
 \end{array}
\]
取 $F=\mu(\alpha G^B-\gamma A^B)$，$\beta=\beta_2$。下文 $W_e=\exp(-L_e)$ 只对 $e\notin B'$ 定义，$L_e$ 只取实际树路径经过 $e$ 的行项；配对列已钉，不另计。$t$ 是边际带标签费用的权重。

**标签核。** 对 $l$ 块分别独立按 $q$ 抽行，名单记 $\Gamma_b$。每次抽中行另按给 $W,U$ 的记录核独立取本行记录（不保留其余行）。按 $f_i=0,1$ 两种情形各对 $G_i,a_i$ 发一个独立 $\pm8$ 符号，条件均值是相应数乘 $1_{\{j\in B'\}}$。因命中时用的是已钉位 $Y_j$，未命中时均值为零，这些标签给 $(W,U,J^0,B',Y_{B'})$ 后与活动字独立。符号概率在 $[1/4,3/4]$。$S_b$ 为 $(W,B',Y_{B'})$ 加前 $b$ 块的名单与符号，$S_0=(W,B',Y_{B'})$；不另报命中或地址。记
\[
 \Delta=\frac1l\sum_{b=1}^l
   I(Y_{\neg B'};\text{前 }b\text{ 块符号}\mid W,B',Y_{B'},\Gamma_1,\dots,\Gamma_b).
\]
中尾段压力 $H$ 最大化 $E F-\lambda[K^B+\beta_2(M^B+t\Delta)]$。V1 中的 $S$ 按概率 $1-t$ 取 $S_0$，否则均匀取 $S_b,\ 1\le b\le l$，包含选择号；活动位 $\Pi=\pi$。这是因为整字 $M^B$ 的被钉部分恒定，增加条件的平均额外费用恰为 $t\Delta$。

## V5　各段统一的重放及初段估计

各处 $1/\lambda$ 一致有界。初段用 $\widetilde w=1$，尾段也用 $\widetilde w=1$；中段代理见 V6。三段的真率都具有形式
\[
   \ln w_e=-\mu\sum_{i:\,e\ \text{在支持中}} u_i ,
   \qquad |u_i|\le C E_{\rm 记录} a_i,
\]
其中配对支持随机时按记录细分；中尾段右侧只在 $j\in B'$ 计，允许固定倍 $1/r$。系数 $u_i$ 可看整个当前字和隐藏量，但**不另依赖 $e$**。中尾段只计活动列。于是 $w_e,w_e^{-1}\le e^{O(T)}=P_{o(1)}$，有
\[
 \begin{split}
 E\sum_e[(w_e-1)^2+\mathfrak d(w_e,1)]&\le P_{o(1)}\mathscr A,\\
 \left|E\sum_e(1-w_e)c_e\right|
       &\le R^{-1/4}\big[B+\mathscr A+\mathscr K/\mu\big].       \tag{V8}
 \end{split}
\]
$\mathscr A=A$ 或 $A^B$ 取本段期望，$\mathscr K$ 取本段条件费。第一式从 $|\ln w|\le CT$、总和至多 $CT\mathscr A$ 即得。第二式用 C8 的双变量截断：把正负荷和负负荷各除 $k$，落在固定矩形，取尺度常数足够小，次数 $\lfloor(\ln R)/100\rfloor$，系数总绝对值至多 $R^{1/10}$，余项至多 $R^{-1}$ 乘两负荷和。每个指数差用预期长度至多 $C(\ln R)\mathscr A/k$ 的按行泊松名单，参考均值为 $(\ln R)/k$ 乘 $\min(1,B/n)$ 及记录权，额外费用至多 $C(\ln R)L(B+\mathscr A)/k$。在硬钉值和大背景给定时重放名单，遇已钉位直接读已知值，不收 $c_e$，其余按首次访问的中心鞅估计。每一项由
$C\sqrt{(\ln R)\mathscr A[\mathscr K+C(\ln R)L(B+\mathscr A)/k]}$
控制，故余量足够。名单抽签时可看全字，重放前只给所抽记录及行号，不给选择理由。因此 V6 的事后门槛也适用。

初段 $\mathcal E\le P_{o(1)}A$。由 V5 编号公式，$m_p\le P_{o(1)}(\mathcal L_c+\mathcal L_m+A)$；$p'=p_*/h_0=P_{-3+o(1)}$，故 (V7) 给
\[
 H'\ge c h_0^{-1}(K_h+\beta_1 M_h^p+\mu\zeta A)
                                      -o(\mu/h_0) B .           \tag{V9}
\]
这里负的 $P_{o(1)}\beta_1 A$ 由 $\mu\zeta/h_0$ 支付，(V8) 中的 $\mathscr K/\mu$ 则用 $K_h/h_0$。以真律作起始候选，有
$H(0)\ge\mu[G(V)-4\zeta A(V)]-O(K)$。
(V6) 还给 $m(h_0)\le C M_*^0/p_*$，不用把初段积分结论套到指定端点。

## V6　中段代理与校准

只在中段需要较精确的代理。固定 $h$，记 $\bar a_i=E_{\rm 记录}1_{\{j\in B'\}}a_i$，$\bar g_i=E_{\rm 记录}1_{\{j\in B'\}}(\alpha G_i-\gamma a_i)$。记 $T_i=T_i(Y)$ 为实际树路径，不含另附的配对地址。令
\[
 p_i^b=E[\bar a_i|S_b,Y],\qquad D_i^b=1_{\{p_i^b>\delta\}},
 \qquad 0\le b<l.
\]
$D_i^b$ 不等于记录中的直接标志 $D_i$。$p_i^b$ 是关于已给报告层数的鞅。令 $\mathrm{av}_b$ 表 $b=0,\ldots,l-1$ 均匀平均，则
\[
 E\sum_i D_i^b\le r A^B/\delta,\qquad
 \mathrm{av}_b E\sum_i(1-D_i^b)(p_i^{b+1})^2
                        \le 2r(\delta+1/l) A^B .                \tag{V10}
\]
前式来自定义；后式将平方分解为两倍旧平方加两倍增量平方，前者在低端由 $\delta p_i^b$ 控制，后者按鞅平方差相消。

给 $S_{b+1},Y$，用新块中对应 $f_i(Y)$ 的两个符号，按 $\alpha,-\gamma$ 合成 $Z_i$，于是 $|Z_i|\le24$。取
\[
 z_e=\ln\widetilde w_e
       =-\frac{\mu}{r\lambda q}\sum_{\substack{i\in\Gamma_{b+1}\\e\in T_i}}
                                     D_i^b Z_i .
\]
给大背景、$Y$ 和前 $b$ 块的报告，新块的均值与方差上界分别是
\[
 \bar z_e=-\frac{\mu}{r\lambda}\sum_{i:e\in T_i}D_i^b\bar g_i,\qquad
 V_e=C\mu^2 N_e/q,\quad N_e=\sum_{i:e\in T_i}D_i^b.              \tag{V11}
\]
独立取本行记录正是为保证此处在已给的物理钉位条件下行间独立。由逐字次数界，$|\bar z_e|\le CT$，$V_e\le CT^2/(kq)=P_{-8+o(1)}$；且
\[
 E\sum_e V_e\le C\mu^2 k A^B/(q\delta)=P_{-4+o(1)}A^B .
\]
中心化后每个独立项绝对值至多 $C\mu/q=o(1)$，故对 $|u|\le6$，新块条件下
$1\le E_+e^{u(z_e-\bar z_e)}\le e^{C V_e}$。
这是逐项减去一次项再相乘。用 $(e^x-1)^2\le e^{2x}+e^{-2x}-2$ 和 $(e^x-1)^2e^{-x}=e^x+e^{-x}-2$，得
\[
 E_+\!\left[(e^{z_e}-e^{\bar z_e})^2(1+e^{-z_e})\right]\le P_{o(1)}V_e .
\]
由 (V2) 真率对数恰为
\[
 \ln w_e=-\frac{\mu}{r\lambda}
       \sum_{i:e\in T_i}\left(1-\beta_2\,\mathrm{av}_b
            E[D_i^b|W,U,J^0,B',Y]\right)\bar g_i .              \tag{V12}
\]
每行的修正系数与 $e$ 无关，V5 的重放无须任何门槛的沿边相容性。

写 $E_s=E[\cdot|S_{b+1},Y]$，$a_{se}=E_s|w_e-e^{z_e}|$。有
\[
 \mathrm{av}_b E\sum_e a_{se}^2(1+e^{-z_e})\le P_{-4+o(1)}A^B.
                                                                    \tag{V13}
\]
证明：第一步把 $e^{z_e}$ 换为 $e^{\bar z_e}$，用条件 Jensen 和上式。第二步用 $|\ln w_e|+|\bar z_e|\le CT$，则
\[
 E_s|w_e-e^{\bar z_e}|
 \le P_{o(1)}\mu\sum_{i:e\in T_i}
                    [\beta_2+1-D_i^b]p_i^{b+1}.
\]
不带 $e^{-z_e}$ 的平方和由每字每列 $C_* k$ 行、每行 $k$ 列及 (V10) 至多
$P_{o(1)}\mu^2 k^2(\beta_2^2+\delta+1/l) A^B$。带 $e^{-z_e}$ 的同样估计需要一次截尾：在 $|z_e|\le C'T$ 上只多 $P_{o(1)}$；在余处 $|\bar z_e|\le CT$，取 $C'>C+2$，用 $E_+e^{\pm 2(z_e-\bar z_e)}-1$ 的和控制
$E_+[(1+e^{-z_e})1_{\{|z_e|>C'T\}}]\le P_{o(1)}V_e$。
被估计的条件平均绝对差的平方本身处处至多 $P_{o(1)}$。这不要求把后验 $p_i^{b+1}$ 当成独立于新块。得证。由于 $\mathfrak d(v,e^z)\le(v-e^z)^2/e^z$，(V13) 同时控制 $\mathcal E$。

**忘掉钉位。** 令 $\bar h=r h_0+(1-r)h$。忘去 $B'$ 后的整字条件费至 $Q^{\bar h}$ 至多 $K^B$，边际费至多 $M^B$。给大背景（不含 $B'$）和 $Y$ 后，参照中 $B'$ 的各位仍独立，未被钉的概率为
$d_e=(1-r)Q^h_e(Y_e)/Q_e^{\bar h}(Y_e)$；真实后验至此乘积的平均 KL 至多 $K^B$，由链规则。于是，记
\[
 m(h)=E\sum_e\left(E[c_e^{\bar h}|W,Y]\right)^2,\qquad
               c_e^z=\pi_e(Y_e)/Q_e^z(Y_e)-1 ,
\]
有
\[
 \begin{array}{ll}
 m(h)\le P_{o(1)}(\mathcal L_c+\mathcal L_m+P_{-4+o(1)} A^B+K^B)
                                                &\text{中段},\\
 m(h)\le P_{o(1)}(\mathcal L_c+\mathcal L_m+ A^B+K^B)
                                                &\text{尾段}.   \tag{V14}
 \end{array}
\]
事实上 (V5) 控制给 $S,Y$ 后未钉位上的平方和。给 $W,Y$ 后用 Jensen，得 $E[1_{\{e\notin B'\}}c_e^h|W,Y]$ 的平方和界。把未钉概率换成 $d_e$，误差平方和用投影、Pinsker 以 $CK^B$ 支付，再用
$d_e c_e^h=(1-r)(1-h)c_e^{\bar h}/(1-\bar h)$。尾段取 $\widetilde w=1$，由 (V8) 控制 (V5) 余项。没有去掉 $r n$ 个位置。

同一反排给出对中段及尾段各时刻
\[
 |G^B-G(Y)|+|A^B-A(Y)|
    \le C\{h A(Y)+\sqrt{K^B A(Y)}\}.                            \tag{V15}
\]
这是期望差。对固定数据、字及另抽记录，$\sum_i a_i 1_{\{j\in B'\}}$ 中 $j$ 是双射；以 $r$ 为基准，每位后验偏差至多 $O(h)$ 加相对于 $1-d_e$ 的偏差。对 $a_i$ 加权后者用 Cauchy 和 Pinsker，$|G_i|\le4a_i$ 同理。特别 $A(Y)\le C(A^B+K^B)$；无须 $B'$ 与末字独立。

## V7　可见配对的价格与标签交叉熵

定义 $d_{\rm vis}(h)$ 为用 $W,Y$ 选择双射 $\sigma$ 时，至 $\sigma_U$ 的最小期望不一致行数（两向之和）。这里先忘掉 $B'$；初段终点同定义。下式在给定反例序列上一致成立：
\[
 d_{\rm vis}(h)\le C
 \left[B_*+A(Y)+(K+K^B)/h_0+M^B+m(h)\right].                   \tag{V16}
\]
初段终点用 $K^0,M^0$。证明只用 N1–N5 的可见端结论，不用本节正在证明的得分转移。否则取反例子列及对应 $h$，以 $d_{\rm vis}(h)$ 为 N 的尺度，右边方括号为该尺度的小量。由 R2 节的逐位两前缀耦合，对给 $W,U,J^0$ 后真字与忘掉钉位的末字，可做到至以 $\bar h$ 重抽的核费用至多 $C(K+K^B)/h_0$。两向给真数据后独立操作。给 $W,U,J^0$ 后再给另一末字只增加至多其反向核费用：给两真字后条件独立，按数据处理即可。于是 S1 的三项皆为小量，用 $Q^{\bar h}$ 表，不把 $\bar h^2n$ 当小量。

有一点须明确：因末字可能利用 $J^0$，不能声称给了末字后补错逐点仍小。实际所需对换仍成立。原始 $J^0$ 给 $W,U,V$ 的后验是逐位独立补出，单点错率一致 $O(\sqrt\varepsilon)$；增加末字的互信息由刚才的路径费控制。因此对任何给 $W,U,V$、两末字和其独立报告带指定、期望数目为 $O(D)$、重数有界的位置，补错总期望至多
\[
 C\sqrt\varepsilon\,D+
 C\sqrt{D\cdot(\text{两向路径费})}.                            \tag{V17}
\]
这是先给真数据，按条件乘积投影，再用加权 Cauchy。报告及重新抽取的记录均不另看实际补中心。N2–N5 使用补错的地方只在这些指定事件上；在 N2 的两列比较、N3 的移列、N7 的负改判可依次使用 (V17)。N2 的末字参照也可先给补中心再在相同行上换回真中心。给原始两真字后的核比较则直接把补中心忘去。因 $B_*,A(Y)$ 都是尺度小量，N1 的近最小性及得分保持自动满足：原字、末字的真实复制差绝对值均不超过相应的 $a_{\sigma_U}$。由 N 证明末段及两列检验，即得可见 $\sigma$ 与 $\sigma_U$ 不一致数是尺度小量，矛盾。这样给出 (V16)，无需连续地选择 $\sigma$。这一证明同时说明后续可用 (V17) 代换 C14 的稀有事件；它不是在已见末字后再假设独立。

存在对整个中尾段和每一可行律均相同的常数 $\mathfrak I$，可依赖记录核、$v$ 和两向初段终点，使
\[
 \begin{split}
 \Delta-\mathfrak I &\ge - C p_* [d_{\rm vis}(h)+B_*],\\
 (\Delta-\mathfrak I)_{\rho^0\ {\rm 独立钉位候选}}
  &\le C p_* [d_{\rm vis}(h_0)+B_*]+M_*^0 .                     \tag{V18}
 \end{split}
\]
在第二式固定候选下，$d_{\rm vis}(h_0)$ 是初段终点的量，不是中段重新优化后的量。证明如下。固定前 $b$ 块，给 $W,B',Y$ 和名单。取使 (V16) 左侧最小的 $\sigma(W,Y)$，把标签中的配对全部换成它，置非直接且其余标志为零。给上述条件后的真、替换标签在每个符号上即使再给其余符号，两个概率仍至少 $1/4$，因为真正给定大状态和各行记录后符号使用独立带。故各自负对数密度逐符号振幅至多 $\ln3$。共用独立带，在配对和标志都相同时符号不变，用两次交叉熵上界，条件熵之差绝对值在平均后至多 $C p_*[d_{\rm vis}(h)+B_*]$。名单与数据独立，记录每次按原行边际另抽，所以这个比较没有乘上地址描述长度。

对替换标签，用由 $Y_{B'}$ 的理想单点后验 $\eta^{h_0}$ 独立给中心的律作参照，**同一物理中心在多次抽中时只补一次**。给名单后其参照按行独立。真实替换标签到该参照的交叉熵在平均后是常数：先给全部实际数据和 $\sigma$，对各行的符号及抽签平均，得到只涉及 $W,B'$ 和 $(J^0_j,Y_j)_{j\in B'}$ 的同一单列函数之和，因 $\sigma$ 是双射；不命中者均为公平硬币。上述数据的边际在整个可行面不变。$\Delta$ 中未给 $Y_{\neg B'}$ 的标签熵同样是常数。令这两常数之差再按 $b$ 平均为 $\mathfrak I$；交叉熵上界即给第一式。

在初段终点独立钉位候选处，还需上界交叉熵减替换熵。令 $C=\sigma(\bigcup_{a\le b}\Gamma_a)$。给实际数据、$B'$ 和 $\sigma$ 后，$C$ 仍为密度 $1-(1-q)^b\le p_*$ 的独立抽签；故其与原数据、$B'$ 独立。固定名单时替换标签由 $J^0_{C\cap B'}$ 和已知信息经同一核生成，因此所求差由这些中心给 $W,Y,B'$ 的后验到理想乘积的 KL 支付。此候选下 $B'$ 独立于 $(W,U,J^0,Y)$，故按抽样包含和投影至多 $M_*^0$。得第二式。并未声称在其它最优律上也有这个上界。

## V8　压力积分

中尾段用修正压力
\[
      \Xi=H+\lambda\beta_2 t\,\mathfrak I .
\]
在中段起点用独立钉位候选。由 (V18)、(V16)、$p_*m(h_0)\le C M_*^0$，有
\[
 \Xi(h_0+)\ge H_{\rm 初}(h_0)+c\mu\zeta A^0-o(\mu B_*).          \tag{V19}
\]
逐项看，势因独立抽样及 $\gamma$ 的改变正好多出 $\mu\zeta A^0$；$K^0$ 系数从 $e^{-1}$ 减半，标签中的 $C\beta_2p_* K^0/h_0$ 可吸收。$M_*^0$ 对应系数由 $\beta_1$ 减到 $O(\beta_2)$；$C\beta_2p_* A^0=o(\mu\zeta A^0)$，且 $K=o(\mu B)$。初段自身由 (V9) 可进一步下界，端点费用没有被重复使用。

令 $H_s=h_1$（中段）或 $h_0$（尾段）。在中尾段 $\bar c_e=0$ 对所有活动位成立，(V3) 及包络求导给出精确等式
\[
 \begin{split}
 \Xi'={}& E F'+(-\lambda')(K^B+\beta_2 M^B)
   -\beta_2(\lambda t)'(\Delta-\mathfrak I)\\
 &+\frac{\lambda}{1-h}
   [\mathcal L_c+\beta_2\mathcal L_m-\beta_2\mathcal E+
                          E\sum_{e\notin B'}(1-w_e)c_e] .        \tag{V20}
 \end{split}
\]
这里 $\lambda t$ 非增，$|(\lambda t)'|\le 2/H_s$。有固定 $c>0$，使两段上
\[
 \begin{split}
 \Xi' \ge{}&
    -1_{\rm 中}\,\frac{\mu}{h_1} G(Y)
   +\frac c{H_s}\{K^B+\beta_2 M^B+\mu\zeta A(Y)\}
   +\beta_2 P_{o(1)}^{-1}m(h) -o(\mu/H_s) B_* .               \tag{V21}
 \end{split}
\]
这里正项 $P_{o(1)}^{-1}$ 是某个 $R^{-o(1)}$，可在全部时刻一致选择。核算如下：

1. $E F'=-1_{\rm 中}\mu G^B/h_1+\mu\zeta A^B/H_s$。用 (V15)，$h=o(\zeta)$ 且 $\mu/\zeta=o(1)$，故换成未钉计分及幅度只消耗任意小的固定比例 $[K^B+\mu\zeta A(Y)]/H_s$。同式给 $A^B\le C(A(Y)+K^B)$。
2. 由 (V14)，第四项括号的两个正项可保留固定比例后再给 $\beta_2 P_{o(1)}^{-1}m(h)$，代价至多 $C\beta_2 K^B$ 及中段 $\beta_2 P_{-4+o(1)} A^B$、尾段 $\beta_2 P_{o(1)}A^B$。$\mathcal E$ 分别用 (V13) 和 (V8)，有同一费用。中段 $\beta_2 h_1 P_{-4+o(1)}/(\mu\zeta)=o(1)$，尾段 $\beta_2 h_0 P_{o(1)}/(\mu\zeta)=o(1)$。重放余量 (V8) 的 $R^{-1/4}H_s/(\mu\zeta)=o(1)$。
3. 只用 (V18) 第一式。以 (V16) 代入后，$p_*/H_s\le P_{-3+o(1)}$，故 $m(h)$ 一项由所留正项吸收；$p_*/h_0=o(1)$、$\beta_2 p_*=o(\mu\zeta)$ 分别控制其余费用及幅度项。$B_*$、$K$ 项归入所写小量。全段不曾估计 $\mathfrak I$ 的绝对值。

总末端 $F=t=0$，故 $\Xi\le0$。写 $\mathrm{av}_m,\mathrm{av}_l$ 为中、尾段均匀平均，$Z$ 是中段的混合字。由 (V9)、(V19)、(V21) 积分，得
\[
 \begin{split}
 G(Z)-G(V)\ \ge{}&
 c\zeta (A^0+\mathrm{av}_l A(Y))
       -4\zeta A(V)-o(B_*)\\
 &+\frac c\mu\,\mathrm{av}_m(K^B+\beta_2 M^B)
       +\frac{\beta_2 h_1}{\mu P_{o(1)}}\mathrm{av}_m m(h).     \tag{V22}
 \end{split}
\]
省略了其它非负项。因 $\beta_2 h_1/\mu=P_2/T\to\infty$，且 $|G|\le4A$，
取 $\mathcal D=B_*+A(Z)+c\zeta(A^0+\mathrm{av}_l A)$ 或更大分母，有
$\mathrm{av}_m K^B=O(\mu\mathcal D)$，
$\mathrm{av}_m M^B=O(\mu\mathcal D/\beta_2)=o(\mathcal D)$，
$\mathrm{av}_m m(h)=o(\mathcal D)$。R 的逐位耦合费至多
$C(K+\mathrm{av}_m K^B)/h_0=o(\mathcal D)$。
取独立中段时间并允许给出时间，上述 S1 表可随时间变化；若要忘掉时间，须如下一节统一后验表。

## V9　混合、恢复真系数与接口

条件于时间，用 E3 同一办法在 $J^0$ 上再补一个中心 $J^+$，把 $Q^{\bar h}$ 两个参数混合成统一 $u$ 和 $1-u$，按该参照给 $J^0,Y$ 后的单点后验补出。其逐点失配率为 $O(\bar h)$，独立新带在完成耦合后使用。真实条件费用不增。固定表的校准由单点恒等式
\[
 E[\pi_e(Y_e)/Q_{J^+_e}(Y_e)-1\mid W,U,J^0,Y,h]
                    =c_e^{\bar h}(Y_e)
\]
及 Jensen、两值仿射式得到。忘去时间后条件 KL 只减不增，小背景仍为 $W$。额外隐藏量、反向字和真中心的稀有事件替换按 (V17)。特别在 (V22) 两端把 $G_i$ 系数里的 $J^0$ 换回 $J$ 仅损失 $o(\mathcal D)$：两端事件总量 $O(\mathcal D)$，双射每列一次。**不**在 $\rho^0$ 到各次压力最大化之间假想一个真实过程；只在选定的末字与真字之间逐位重耦合，热身端核查 (V16) 也可另行这样做。

各有限最优律对输入记录和 $v$ 连续。第二段硬钉状态分布随初段最优律连续，允许的隐藏状态取固定真先验的支撑，初段条件核内点使每个硬钉字有正概率；对每个钉位状态优化一个条件单纯形即可。标签带有全支撑，最大化严格凹；门槛只在导数检验中用，不进入最大化。有限前缀核的逐位耦合也可连续选取：在正质量前缀按 R2 的比例公式，零质量真前缀不影响联合律；若一行所要改的质量为零取恒等即可。两向可在给真数据后独立产生，记录按给 $W,U$ 后的新带重抽并不影响末字。故 C12 的不动点步骤可以使用。

具体把 C23 中的 $O$ 改成 $c\zeta(A^0+\mathrm{av}_l A)$、把 C25 的初始损失改成 $4\zeta A(V)$，其余 C10–C15 的量词与收束不变。所有在有界重数事件上使用的中心失配比较，按 (V17) 及 $J^+$ 的逐点失配重做即可。此桥仍用 (V8)、(V11)、(V13) 中的逐字列次数。若没有此条件，特别是 (V13) 低后验项的
$(\sum_{i:e\in T_i}p_i)^2\le C_*k\sum_{i:e\in T_i}p_i^2$
一般不成立。不能仅以活跃行总量已知就宣称上述静态证明已经无条件适用。
