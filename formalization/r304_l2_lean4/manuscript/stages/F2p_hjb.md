# HJ · 受控删行的单侧补偿、短时带权转移及去偏反例

**范围。** 这里证明一个不设列次数上限的有符号漂移估计。热钟长度可取 $k t_f\to\infty$ 且 $k t_f=o(\ln R)$；结论只传递删行导数加权后的得分。HJ5 给出严格反例：在实际运行的链上，即使初始两费用都是零，所有未抽中候选本位的后验恰好校准，抽中行的这项带权得分仍可有正比例。因此这个结果**不是**临界问题的反向，也不能直接接 GP8 节的去偏结论。所有常数按统一内点取。

## HJ1　逐字定义，辅助钟与真实钟分开

先固定一个字和各行回答，记行集 $I$，各行的实际支撑为 $T_i$，$d_i=|T_i|\le k$。给 $A\subseteq I$、物理列 $e$，记
\[
     A-e=\{i\in A:e\notin T_i\}.
\]
对一组有符号实数 $u_i$，定义有限常微分方程组
\[
 \begin{split}
    U_A(0;u)&=\sum_{i\in A} u_i,\\
    \frac{d}{dz}U_A(z;u)&=\sum_e \psi(U_{A-e}(z;u)-U_A(z;u)),\\
    \psi(v)&=
      \begin{cases} v,&v\le0,\\ e^v-1,&v>0.\end{cases}
 \end{split}                                                       \tag{HJ1}
\]
函数 $\psi$ 凸、非减、连续可微，$\psi'(v)=\max(1,e^v)$。方程有唯一全局解，始终介于初值的最小与最大值之间。因为局部 Lipschitz，且在最大分量处导数不正，在最小分量处导数不负。它保持顺序，也可比较上解：在首次接触点其余分量按单调性比较，严格上解可由所有分量共同加 $\epsilon(1+z)$ 再令 $\epsilon\downarrow0$ 得到，因右边不随统一平移改变。用两解的凸组合为上解，得 $U_A(z;u)$ 对 $u$ 凸。它只看 $A$ 内的资料；把任意一行系数改成零，相当于删除该行，这由对应子系统的唯一性得到。

以 $\sigma\ge0$ 表示辅助钟的长度，定义
\[
        F_A(\sigma,h)=U_A(\sigma;(e^{d_i\sigma}h_i)_i),\qquad
        r_i^A=\partial_{h_i} F_A .
\]
这是对 $h$ 的凸函数。对 $i\in A$，
\[
                 0\le r_i^A\le1,\qquad |F_A|\le\sum_{i\in A}|h_i|.
                                                                    \tag{HJ2}
\]
事实上先对初值参数 $u_i$ 求导，得系数
$\theta_e^A=\psi'(U_{A-e}-U_A)\ge1$
的线性删行方程，初值为 $1_{\{i\in A\}}$。有限光滑依赖可由差商的积分方程和有界区间上的一致连续导数直接得到。零为下解，$1_{\{i\in A\}}e^{-d_i z}$ 为上解：每个读到 $e$ 的行在该删除跳后消失，而不涉及的列不改变上解。乘回 $e^{d_i\sigma}$ 得第一式，零输入和线段积分给第二式。

取 $A=I$ 时省去上标，记
\[
 \begin{split}
  v_e&=F_{I-e}-F_I,\qquad w_e=e^{v_e},\\
  H_e&=\sum_{i:e\in T_i}r_i h_i,\qquad D_e=\sum_{i:e\in T_i} r_i|h_i|,\\
  \Phi_e&=v_e+H_e+1_{\{v_e>0\}}(e^{v_e}-1-v_e).
 \end{split}
\]
由链规则及凸性，
\[
 \partial_\sigma F_I=\sum_e\Phi_e,\qquad
       v_e+H_e\ge0,\quad \Phi_e\ge0,\qquad
       0\le w_e-e^{-H_e}\le \Phi_e .                             \tag{HJ3}
\]
前式用 $\sum_e H_e=\sum_i d_i r_i h_i$。把 $e$ 命中行置零，用凸函数在原点位 $h$ 的切平面下界得到 $v_e\ge-H_e$。若 $v_e\le0$，指数在 $[-H_e,v_e]$ 上斜率不超过一；若 $v_e>0$，用 $e^{-H_e}\ge1-H_e$。这证明最后一式。另有
\[
             (-\ln w_e)_+\le D_e,\qquad
                 \sum_e D_e\le k\sum_i |h_i|.
\]
这里 $H_e$ 的各行权对所有列相同，$v_e$ 本身不必能用共同的行权表示。若 $h_i$ 只看该行实际问答及给定背景，则 $F_{I-e}$ 在翻转第 $e$ 位前后相同：未读该列的路径一字不改。因此 $w_e e^{F_I}$ 沿边不变。

## HJ2　有限的漂移代理

取正整数 $m$，写 $H_e=U_e^+-U_e^-$，按 $r_i(h_i)_\pm$ 在命中行求和，所以 $D_e=U_e^++U_e^-$。定义
\[
    P_m(z)=\sum_{j=0}^{32m}\binom{m+j-1}{j} z^j,
     \qquad \widetilde w_e=e^{-U_e^+}P_m(1-e^{-U_e^-/m}).
\]
有绝对常数 $C_1$ 使
\[
 0\le w_e-\widetilde w_e
       \le C_1\Phi_e+ C_1\,1_{\{D_e>m\}}+e^{-4m}D_e.             \tag{HJ4}
\]
确实 $P_m$ 是 $(1-z)^{-m}$ 的非负下逼近。若 $D_e\le m$，照 GP4 节用半径 $.8$、$z\le .64$ 估尾，误差不超过 $e^{-4m}U_e^-$，再用 (HJ3)。若 $D_e>m,\ v_e\le1$，直接用 $w_e\le e^1$；若 $v_e>1$，$e^{v_e}\le C_1(e^{v_e}-1-v_e)\le C_1\Phi_e$ 即可。$e^1$ 表自然对数底数。故即使两符号的绝对载荷都很大，余项也只需**计数**，不需要对它们求绝对指数矩。

按 $y=e^{-U_e^-/m}$ 的多项式展开 $P_m(1-y)=\sum_{j=0}^{32m}b_j y^j$，有
\[
     \sum b_j=1,\qquad \sum |b_j|\le e^{60m},\qquad
     1-\widetilde w_e=\sum_{j=0}^{32m} b_j
                 (1-e^{-U_e^+-(j/m)U_e^-}).
\]
第二式逐项用二项系数和的上界 $2^{65m+1}$。每一项括号正好是选出的行并访问 $e$ 的概率；每行独立以 $1-\exp(-r_i[(h_i)_++(j/m)(h_i)_-])$ 入选。给字和背景后可以先算全部权，但在参考表下重放只给名单，不给权和择行理由。

## HJ3　短时积分定理

给固定有限背景 $D$（含所有需要的隐藏量和预抽签），长度 $n$ 的字，至多 $n$ 棵实际深度至多 $k$ 的程序，均可在只给 $D$ 后按真实回答重放。给 $D$ 的初字参照 $Q$ 和刷新表 $\pi$ 均为积律，单点内界为 $\nu$。$h_i(t,x)$ 只由 $D,t$ 和本行回答指定，对时间连续分段光滑。取
\[
       0<B\le n,\quad L=1+\ln(n/B),\quad R=k/L\to\infty,
       \qquad 0<kt_f=o(\ln R).
\]
最后一条件指正数 $kt_f$ 与 $\ln R$ 的比趋零。令 $\sigma(t)=\kappa t$，其中 $\kappa$ 充分大但只依赖 $\nu$。在当前字用 (HJ1)–(HJ3) 的 $F=F_I(\sigma(t),h(t,x))$ 及率 $w_e$ 按 $\pi_e$ 重抽。$K_t$ 记给 $D$ 的当前字对全率参照 $Q^t$ 的平均 KL，$\mathcal L_t$ 为 GP5 节的大背景逆流耗散。定义
\[
 \begin{split}
  M_t&=E\sum_i |h_i(t,X^t)|,\qquad
  \mathcal C= B/k+K_0+M_0+
              t_f^{-1}\int_0^{t_f} M_t\,dt+
              \int_0^{t_f} E\sum_i |\partial_t h_i|\,dt .
 \end{split}
\]
则有
\[
 \begin{split}
 E F(t_f,X^{t_f})-K_{t_f}\ \ge\ &
 E\sum_i h_i(0,X^0)-K_0
   +\int_0^{t_f} E\sum_i r_i\,\partial_t h_i\,dt\\
 &+\int_0^{t_f}\left[\mathcal L_t+E\sum_e\Phi_e\right]dt
             -o(\mathcal C).                                      \tag{HJ5}
 \end{split}
\]
这里不设 $\mathcal C$ 的正下界或 $M_t$ 的先验上限。真实过程给每个有限实例是正率有限状态链，所有用于求导的量均从正时刻起算。$h_i$ 的偏导指固定当前字时的显式偏导。

**证明。** 写 $c_e=\pi_e(X_e^t)/Q_e^t(X_e^t)-1$，取 $m=\lfloor10^{-4}\ln R\rfloor$，充分远时为正。设 $P_t=E\sum_e\Phi_e$。有
\[
 \left|E\sum_e(w_e-1)c_e\right|
 \le C_2 P_t+
       C_2(m^{-1}+e^{-4m})k M_t+
       C_2 R^{.006}\sqrt{k M_t[K_t+(M_t+B/k)(L+\ln k)]}.          \tag{HJ6}
\]
前二项由 (HJ4) 和 $|c_e|\le C_\nu$；特别 $1_{\{D_e>m\}}\le D_e/m$。末项如 GP4 节：对每个括号事后给一份名单，长度均值至多 $32 M_t$。名单熵至多 $C(M_t+B/k)(L+\ln k)$，按逐位熵及 $x\ln(en/x)$ 在 $[0,n]$ 上递增，长度上界若超过 $n$ 可直接改用 $n$。给背景和名单后至积表的平均 KL 至多 $K_t$ 加名单熵。每个名单下按首次访问重放，步数不超过 $k$ 乘名单长度，每步 $c_e$ 在参照下都是有界中心增量。逐步用正、负两向二次指数矩，熵变分后优化，得根号界，再乘系数绝对值和。没有把两条路径的交集当作中心鞅。

使 $\kappa\ge C_2+1$，$C_2$ 为 (HJ6) 的统一常数，不依赖 $\kappa$。由 GP5 节和 (HJ3)，
\[
     (E F-K_t)'=\mathcal L_t-E\sum_e(w_e-1)c_e
                  +\kappa P_t+ E\sum_i r_i\partial_t h_i .
\]
$P_t$ 被保留的正号项吸收后，记 (HJ6) 后两项在整个区间的积分为 $D_*$. 用 (HJ2)，对任一时刻有
\[
 K_t\le M_t+\mathcal C+D_* .
\]
代回并用 Cauchy，
\[
 D_*\le C(m^{-1}+e^{-4m})k t_f\mathcal C
         + C R^{.006} t_f
           \sqrt{k\mathcal C[(L+\ln k)\mathcal C+D_*]}=o(\mathcal C).
\]
最后为不等式推论：$k t_f=o(m)$，且
$R^{.012}t_f^2 k(L+\ln k)=o(1)$，由 $k=RL$ 得到；先除以 $\mathcal C$ 再解二次不等式。起点势正是初始行和，积分即得 (HJ5)。

## HJ4　可直接读出的结论

例如取 $\mu=T/k,\ 1\ll T\ll\ln R$，给每行任意 $|g_i|\le1$ 的实际得分，$h_i=\mu(1-t/t_f)g_i$。终点势零，故
\[
 \mu\operatorname{av}E\sum_i r_i g_i(X^t)
       \ge \mu E\sum_i g_i(X^0)-K_0+
         \int_0^{t_f}(\mathcal L_t+P_t)\,dt-o(\mathcal C).         \tag{HJ7}
\]
此处可用
$\mathcal C'=K_0+B/k+\mu E\sum |g_i(X^0)|+
  2\mu\operatorname{av}E\sum |g_i(X^t)|$
代 $\mathcal C$。同一证明也可把固定的额外缩放因子或抽签纳入 $h_i$；(HJ5) 本身不要求 $|h_i|\le1$。结论不等于原得分达到同样的转移，也没有断言条件耗散在这个长度上已能去权。若把 $kt_f$ 放大到 $R^\delta$，(HJ6) 的 $1/m$ 计数余项不能原样使用。

## HJ5　实际流上未抽中候选本位的校准与抽中行的后选偏差

若各支撑互不相交且行长都是 $k$，(HJ1) 完全按行相加。给一个系数 $h$，写 $q=e^{-k\sigma}$，则其贡献和导数为
\[
 F_\sigma(h)=
 \begin{cases}
 h,&h\ge0,\\
 \ln(1-q+q e^{h/q}),&h<0,
 \end{cases}
 \qquad
 r_\sigma(h)=
 \begin{cases}
 1,&h\ge0,\\
 \dfrac{e^{h/q}}{1-q+q e^{h/q}},&h<0 .
 \end{cases}                                                       \tag{HJ8}
\]
确实非负单行在 $U$ 方程中以率 $k$ 线性衰减，负单行则有 $(e^U)'=k(1-e^U)$；代入放大的初值即得。

取 $n=k^2$，分成 $k$ 个长 $k$ 的块，每块第一列为本位 $i$，候选集为 $I$，尺度 $B=k$。$W$ 常值，全部中心独立公平，给中心后各列独立，一概率分别 $1/4,3/4$；$Y$ 为全部中心，边际独立公平。于是 GP1 的两费用都为零，$R=k/(1+\ln k)$。第 $i$ 行读自己块的全部 $k$ 位，测试值恒为一，$g_i=J_i-\eta_i(x_i)$。每候选行事前独立以概率 $p$ 抽中（亦可逐列抽签，非候选签不用）。令
\[
 p=(\ln R)^{1/2}/k,\quad T=(\ln R)^{1/4},\quad
 t_f=(\ln R)^{3/4}/k,\qquad
 h_i=1_{\{i\in S\}}\,\frac{T}{kp}(1-t/t_f)g_i .
\]
按 HJ3 的率和时钟运行。未抽中的整块每列都是率一，与别块演化独立；特别在 $i\notin S$ 时，给 $S,J_S$ 和整个当前字，$J_i$ 的均值**恰为** $\eta_{i,t}(X_i^t)$。

抽中行则不同。在 $t_f/4\le t\le t_f/2$，无论当前字为何，$J_i=1$ 时 $g_i\ge1/4,\ r_i=1$；$J_i=0$ 时 $g_i\le-1/4$，且
\[
     h_i/q\le-\tfrac18(\ln R)^{-1/4}
                    \exp\{\kappa(\ln R)^{3/4}/4\}\longrightarrow-\infty.
\]
故 (HJ8) 使后一支的 $r_i$ 一致趋零。中心和抽签的事前联合分布未变，因而整个所取区间有
\[
        E\,p^{-1}\sum_{i\in I\cap S} r_i g_i(X^t)
                         \ge (1/8-o(1)) B .                      \tag{HJ9}
\]
这里初始**未加删行导数**的抽签还原得分恰为零。这里的精确校准只指未抽中候选本位（以及其未选块），不指所有未钉的物理列；选中块的非本位受同一变率影响，不能直接按单位热核断言。故不能从未抽中候选本位的精确校准推出 (HJ9) 左端为小量。难点不是抽签缺失时没有信息，而是同一行参与辅助删行选择的标签也用于给该行计分。此例既没有否定 GP 本身，也不是原双库的快速算法。

**复算。** check_f2p_hjb.py 对有理斜率和指数代换核对 (HJ3) 的单侧差额、边界，(HJ4) 的有限展开和真实并集，(HJ8) 的线性化及负支偏置。微分方程、熵变分和极限由证明承担。
