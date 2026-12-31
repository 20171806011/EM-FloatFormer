# PL · 按实际问答给行着色：无列限制的非负名单压力

**判定范围。** 本节是 GP 单向后验实验的另一条无列限制定理。行的分组可以由**当前字的实际自适应问答**决定，每个字重新分组；无需先公布分组、辨认组名、预读或对所有字的总激活量设上包络。得到普通对数的代价是 PL1 的正名单条件，或 PL8 的大组信号条件。后者不含预定配对外的 N 复制论证。本节**不**把它们当成原问题的自动性质。所有 KL 以纳特计。

## PL1　实验与命题

沿 GP1 的有限实验，给背景 $W$、隐藏量 $Y$、长度 $n$ 的字 $X$ 和中心 $J_i=J_i(W,Y)$。给 $W$ 的参照 $\pi$、给 $W,Y$ 的参照 $Q$ 均是积律，后者一概率为 $q_{J_i,i}$，前者一概率为 $P_i$；$q_{0i}<P_i<q_{1i}$，间距 $q_{1i}-q_{0i}\ge\nu$，两端及理想先验 $(P_i-q_{0i})/(q_{1i}-q_{0i})$ 均在 $[\nu,1-\nu]$。理想单点后验记 $\eta_i$。两笔平均费用和
\[
 K=E D(P_{X|W,Y}\Vert Q)+E D(P_{X|W}\Vert\pi).
\]
给 $W$ 选不重复的本位 $i\in I\subset[n]$，第 $i$ 棵树在任意 $x$ 上实际支撑 $T_i(x)$ 含本位、大小不超过 $k$，回答决定 $f_i(x)\in[-1,1]$。写 $g_i=f_i(x)(J_i-\eta_i(x_i))$。取任意尺度 $0<B\le n$（不必是期望测试量），
\[
 L=1+\ln(n/B),\quad R=k/L\longrightarrow\infty,\qquad
 1\ll T\ll\ln R,\quad \mu=T/k,\quad
 p=R^{.03}/k,\quad t_0=R^{.07}/k,\quad t_*=R^{.12}/k .
\]
$\ll$ 指小阶；常数均对序列一致。取固定 $0<\alpha<1,\ u>0,\ \omega>0$。令 $S$ 为 $[n]$ 的独立 Bernoulli($p$) 子集。对每个字给权 $z_D(x)$，$D\subseteq I$，满足：

1. $z_D$ 只依赖 $W$、行号集 $D$ 和 $D$ 中各树的实际问答。它不看 $S,Y$ 或未列行的资料。
2. 给定 $W,x$，$z_\varnothing=1$，非负，按包含关系不增，且
\[
                  z_{D\cup E}z_{D\cap E}\ \ge\ z_D z_E .
\]
权可随问题参数变化。定义
\[
 \begin{split}
 Z_S(x;s,v)&=\sum_{D\subseteq I\cap S} z_D(x)(\mu/p)^{|D|}
               \exp\{(v-s\alpha)|D|\}\prod_{i\in D}(1+s g_i/2),\\
 Z(x;v)&=\sum_{D\subseteq I} z_D(x)(\mu e^v)^{|D|}.
 \end{split}
\]
**正名单命题。** 若固定 $c>0$ 使沿序列最终
\[
 E\ln Z_S(X;1,0)
   - E_{W,Y}\ln E_Q Z(x;u+2\omega)\ \ge\ c\mu B,               \tag{PL1}
\]
则 $\liminf K/(\mu B)>0$。因此，若某类反例在每一列 $kK/B=o(\ln R)$ 下都能找到 $1+kK/B\ll T\ll\ln R$ 和上述权，则必有 $kK\gtrsim B\ln R$（相应常数按该类而定）。PL8 给不必构造反例列权的具体版本。

## PL2　空缺概率就是刷新率

反设沿子列 $K=o(\mu B)$。真实抽一份 $S$，初始独立，演化时保留它。在 $[0,t_0]$，$s=1,\ v=ut/t_0$；在晚段 $[t_0,t_*]$，$v=u,\ s=(t_*-t)/(t_*-t_0)$。令 $F=\ln Z_S(x;s,v)$，按求和项归一得名单律 $\xi$；置
\[
       m=E_\xi |D|,\qquad w_e=\Pr_\xi(e\notin\cup_{i\in D}T_i(x)).
\]
$m$ 是逐字数。各量给 $W,S,J_S,x$ 可知，且 $w_e e^F$ 在 $e$ 的翻转边上不变：不读 $e$ 的每个列中程序在两端完全相同。给 $D$ 以外的入列状态后，任一行的条件入列赔率不超过 $\lambda=C\mu/p=o(1)$，常数允许依赖固定参数。恒零的行可先删除，其余行的任意并都有正权。于是
\[
 0\le F\le2m,\qquad
 0<w_e\le1,\quad
 \sum_e(1-w_e)\le km,\quad
 \sum_e-\ln w_e\le2km.                                           \tag{PL2}
\]
解释如下。对正权坐标，给其余状态后的单行条件入列概率随其余状态逐位不减，由权的乘积式交叉比较。因而先强制若干行为零，只会降低未强制行的入列概率。证明可在全模型与强制模型上用同一轮换序列更新各坐标的条件分布，共用均匀数，强制位每次在小模型仍置零；从两个空集出发始终有序。每一轮在各自允许状态间有正转移概率，有限状态下可用公共正质量的收缩得到唯一极限，且相应的权律逐步不变，故结论成立。逐个要求一批行全不选，其概率至少为各自未选概率之积；以 $-\ln(1-v')\le2v'$（$0\le v'\le1/2$）用在全部行及访问 $e$ 的行，概率分别为 $e^{-F}$ 和 $w_e$，得 PL2。该步不要求支撑集本身正相关。

由 $X^0=X$ 开始，按率 $w_e$ 以 $\pi_e$ 重抽本位。有限问题正率、分段光滑，参照 $Q^t$ 的各位为 $e^{-t}Q_e+(1-e^{-t})\pi_e$。大背景 $W,Y,S$ 下当前字相对 $Q^t$ 的平均 KL 为 $K_t$。以下记
\[
 m_t=E m,\quad m_0^\circ=\operatorname{av}_{[0,t_0]}m_t,\quad
 m_1^\circ=\operatorname{av}_{[t_0,t_*]}m_t,\quad
                  C_*=\mu B+m_0^\circ+m_1^\circ .
\]
这里 $m_0^\circ,m_1^\circ$ 不是时刻端值。所有先固定时刻的平均均按当前真律，$E_\xi$ 是事后另抽名单；过程不保持 $S$ 与当前字独立。

## PL3　只用当前名单的并集漂移

写 $c_e(x)=\pi_e(x_e)/Q_e^t(x_e)-1$。由 GP5
\[
 \big(E F-K_t\big)'=\mathcal L_c-d_t+E\partial_t F,\qquad
 d_t=E\sum_e(w_e-1)c_e,\qquad \mathcal L_c\ge0.                 \tag{PL3}
\]
其中两条流量按 GP5 的有向边定义；显式偏导为 $v'm+s'E_\xi\sum_{i\in D}(g_i/(2+s g_i)-\alpha)$。名单熵按坐标熵和、凹性有界于
$C(m_t+\mu B)(L+\ln k)$，因为 $m_t\le n,\ \mu B\le n$，可用 $\max(m_t,\mu B)$ 代入递增的 $v'\ln(en/v')$。给名单以后重放，按首次读位累加 $c_e$；名单中任意多行可共用一列，仍只计一次。正如 GP4，条件参照下的对数矩母函数至多常数乘参数平方及 $k|D|$，熵变分取两向即给
\[
       |d_t|\le C\sqrt{k m_t[K_t+(m_t+\mu B)(L+\ln k)]}.
\]
记 $D_*=\int_0^{t_*}|d_t|dt$。由 PL2、PL3、$F\ge0$，任一时刻
$K_t\le2m_t+C C_*+D_*$（充分远的项）。积分并用 Cauchy 得
\[
 D_*\le C t_*\sqrt{k C_*[(L+\ln k)C_*+D_*]}
           =o(C_*)\quad\text{作为不等式的推论}.                 \tag{PL4}
\]
确有 $t_*^2 k(L+\ln k)\le R^{-.76+o(1)}$，因为 $k=RL$；先平方解关于 $D_*/C_*$ 的二次不等式即可。全程没有使用 $m_t\le C\mu B$。


## PL4　末端归一与积分账

记 $P_* = E_{W,Y}\ln E_Q Z(x;u+2\omega)$。有
\[
 E F(t_*)-K_{t_*}+\omega m_{t_*}
      \le E_{W,Y,S}\ln E_{Q^{t_*}}Z_S(x;0,u+\omega)
      \le P_*+o(\mu B).                                         \tag{PL5}
\]
第一步由对数和对参数的凸性和条件熵变分。第二步先对事前 $S$ 用 Jensen，指数和恰变成 $Z(x;u+\omega)$。为比较两种积表，固定 $D$，用 $r=\min(1/4,\omega/[10(L+\ln k)])$，有
\[
         E_{Q^{t_*}} z_D
             \le (E_Q z_D)^{1-r}\exp(C k |D|t_*^2/r).
\]
事实上每个首次回答的对数似然比在 $Q$ 下均值非正、振幅 $O(t_*)$；按倾斜方差界控制 $1/r$ 阶指数矩，沿重放的至多 $k|D|$ 步迭代，再用 Hölder 及 $0\le z_D\le1$。有 $kt_*^2/r=o(1)$。于是对 $D$ 再用指数 $1/(1-r),1/r$ 的 Hölder，
\[
 Z_{\rm av}:=E_{Q^{t_*}} Z(x;u+\omega)
 \le [E_Q Z(x;u+2\omega)]^{1-r}
        [1+\mu e^{-\omega/(2r)}]^{rn}.
\]
确因余因子每行的对数多出 $r(u+2\omega)-\omega+Ckt_*^2/r\le-\omega/2$。第二项对数至多 $rn\mu e^{-5(L+\ln k)}=o(\mu B)$，第一项中括号至少一。若已知全字或 $Q^{t_*}$ 下的终端归一界，当然可直接跳过换表。

记 $\Delta=t_*-t_0$，晚段平均 $G^\circ=\operatorname{av}_{[t_0,t_*]}E E_\xi\sum_{i\in D}g_i/(2+s g_i)$。将 PL1、PL3–5 合并，
\[
 G^\circ\ge c\mu B+u m_0^\circ+\alpha m_1^\circ+
                   \omega m_{t_*}+\int_0^{t_*}\mathcal L_c\,dt-o(C_*).
                                                               \tag{PL6}
\]
特别地 $|G^\circ|\le m_1^\circ\le C_*$，故 $m_{t_*}$ 及耗散积分均为 $O(C_*)$。早段略升的 $v$ 支付早段载荷，末端多留的 $\omega$ 支付端点载荷；不从时间平均直接推出任何固定端点界。

## PL5　抽签的条件律：不交付整份名单熵

在固定时刻给当前字 $x$、$W,Y$。只在本段用 $P_s$ 表现在 $S$ 的条件分布，$\nu_p$ 表独立抽签，$D_s=D(P_s\Vert\nu_p)$；平均后有 $E D_s\le K_t$。按 $\xi$ 增抽 $D$。给 $D$ 后将 $S$ 与**强制包含 $D$、其余仍独立**的抽签 $\nu_p^D$ 比较。其平均条件 KL 满足
\[
        J_t:=E D(P_{S|W,Y,x,D}\Vert\nu_p^D)
                  \le 2 K_t+\lambda m_t.                        \tag{PL7}
\]
证明：写 $b_D=z_D\mu^{|D|}\exp\{(v-s\alpha)|D|\}\prod_{i\in D}(1+s g_i/2)$，$F(S)=\ln\sum_{D\subseteq S}p^{-|D|}b_D$（非候选集赋零）。增添一行使 $F$ 增加介于零和 $\lambda$ 之间，逐项比较含此行与去掉此行即可。给固定条件的名单边际写为 $r_D$。将 $P_s(S)\xi(D|S)$ 与 $r_D\nu_p^D(S)$ 作比，平均对数为
\[
          D_s-E_{P_s}F+\sum_D r_D\ln(b_D/r_D).
\]
并且
\[
       1=\sum_D b_D E_{\nu_p^D}e^{-F}
         \ge E_{\nu_p}e^{-F}\ \sum_D b_D e^{-\lambda|D|},
\]
因为把普通抽签补足 $D$ 便成强制抽签。故最后一和至多
$\lambda\sum r_D |D|-\ln E_{\nu_p}e^{-F}\le
\lambda\sum r_D |D|+E_{P_s} F+D_s$，其中使用对数和及熵变分。平均得证。特别本段没有因恢复未列行而支出 $m_t\ln(n/m_t)$。

## PL6　小背景校准

以 $\mathcal H=(W,S,J_S)$ 为小背景，钉位用 $Q_e^t$、其余用 $\pi_e$，参照费用记 $M_t$。由 GP7 的初字报告与半率标记钟，
\[
                  M_{t_0}\le C(K+k t_0 m_0^\circ).
\]
这里 $p=o(t_0)$，且 $0<w_e\le1$；因 $\mathfrak d(w,1)\le1-w$，标记钟及普通钟的比较费率总和至多 $C\sum(1-w_e)\le C k m$，其余初字报告不变。在小背景应用 GP5，漂移只出现在 $S$。给 $W,Y,x,D$ 后，其绝对期望上界所需的是 $S$ 与已知并集 $\cup_{i\in D}T_i(x)$ 的交量。按 $\nu_p^D$ 先付 $|D|$，剩余用参数一的指数矩和 PL7，得
\[
 E\sum_{e\in S}(1-w_e)\le m_t+(e_{\rm nat}-1)p k m_t+J_t,
\]
这里 $e_{\rm nat}=\exp(1)$。于是积分小背景式，代 PL2、PL4–7 和 $K_t\le2m_t+C C_*$，得
\[
 \operatorname{av}_{[t_0,t_*]}(\mathcal L_m+\mathcal L_c)
   \le C C_*[(1+k t_0)/\Delta+1+kp]\le k R^{-.04} C_* .
\]
最后用 $k\ge R$ 并取充分远的项。小背景端点只用 $EF(t_*)=O(C_*),\ F(t_0)\ge0,\ M_{t_*}\ge0$。

给 $\mathcal H,x$ 后记 $E'$ 为真条件期望。GP8 的两反向量比较适用，因为速率在小背景可见。在 $e\notin S$，先以 $Q^t$ 的理想后验为零点；未钉位比较右端至多常数乘两耗散。$w_e<R^{-.02}$ 的列按 PL2 数，平均至多 $100 k C_*/\ln R=o(C_*/\mu)$；其余去权后有 $O(k R^{-.02} C_*)=o(C_*/\mu)$。故
\[
 \operatorname{av}_{[t_0,t_*]}E\sum_{e\notin S}
             (E'J_e-\eta_e^t(x_e))^2=o(C_*/\mu).
\]
换回 $\eta_e$ 时只在有权处用一致 $O(t_*)$ 的误差。


## PL7　精确的移除一行公式

给 $W,x,D$，写
\[
 r_i=1_{\{i\in I\setminus D\}} z_{D\cup\{i\}}/z_D,\qquad
 b_i=e^{v-s\alpha}(1+s g_i/2) .
\]
零分母处赋零；$0\le r_i\le1$，$b_i$ 有固定正上下界。在每个 $S,x,W,Y$ 下把含 $i$ 的和项改写成不含 $i$ 的和项，得
\[
 m=E_\xi\frac{\mu}{p}\sum_{i\in S} r_i b_i,\qquad
 E_\xi\sum_{i\in D}\frac{g_i}{2+s g_i}
       =E_\xi\frac{\mu}{2p}e^{v-s\alpha}\sum_{i\in S}r_i g_i .
                                                                    \tag{PL8}
\]
**线性因子** $1+s g_i/2$ 正好消掉偏导中的分母；否则不能直接按小背景作后验替换。

给 $W,Y,x,D$ 后，对任何绝对值有固定上界、此时已知的 $h_i$，按 $\nu_p^D$，随机和 $\sum r_i h_i(1_{\{i\in S\}}-p)$ 的两侧对数矩母函数在参数 $\sqrt{\mu/p}$ 处至多 $C\mu\sum r_i$，因为强制位的 $r_i=0$。用 PL7 与熵变分即得（期望包含名单）
\[
 \left|E\frac{\mu}{p}\sum_{i\in S}r_i h_i-
             E\mu\sum_i r_i h_i\right|
      \le C\sqrt{\mu/p}\left[J_t+\mu E\sum_i r_i\right].
\]
先取 $h_i=b_i$，据 PL8、$J_t\le C(m_t+C_*)$ 并吸收，晚段 $\mu\operatorname{av}E\sum_i r_i=O(C_*)$。再取 $h_i=g_i$ 和 $1$，误差各为 $o(C_*)$，且晚段 $\mu\operatorname{av}E\sum_{i\in S} r_i=O(p C_*)$。PL8 第二式因此给
\[
 G^\circ=\frac{\mu}{2}\operatorname{av}e^{v-s\alpha}
                        E\sum_{i\notin S}r_i g_i+o(C_*)=o(C_*).
\]
最后一步先对 $\mathcal H,x$ 条件化。名单的核只用已给中心，故不额外泄露未钉中心；$r_i$ 也不看它。按 PL6 的校准、$0\le r_i\le1$ 及带权 Cauchy，时间换回误差为 $O(t_* C_*)$，余项为 $o(C_*)$。与 PL6 式矛盾，正名单命题得证。

## PL8　动态组的普通对数

给定 $W$，每行可由自己的树在叶上产出一个颜色 $j$ 或弃权；可用的颜色数任意有限。给每个颜色预定容量 $b_j^*>0$，要求**每个字**上该色行数 $d_j(x)\le b_j^*$；无需知道会出现哪些颜色，访问列不受限制。记 $G_j=\sum_{i:\mathrm{col}_i=j} g_i$。固定 $0<\gamma<1/2$，取
\[
              B=E\sum_{j:\ d_j(X)+G_j(X)/2\ \ge(1+\gamma)b_j^*} b_j^*>0 .
                                                                    \tag{PL9}
\]
括号事件可看隐藏中心，不要求读者可见。有利颜色至少有 $2b_j^*/3$ 行，故 $B\le 3n/2$；以下用 $\widehat B=\min(B,n)$ 定义 $L=1+\ln(n/\widehat B), R=k/L$。固定 $C_0\ge1$。存在只依赖 $\nu,\gamma,C_0$ 的常数 $d_0,c_0>0,R_0\ge e$，当 $R\ge R_0$ 且下述两条件之一成立时，
\[
                           kK\ge c_0 B\ln R.                       \tag{PL10}
\]

* 所有可能非空的颜色容量 $b_j^*\ge d_0 k L/\ln R$；
* 或 $b_j^*\ge d_0 k/\ln R$，$E_{W,Y}E_Q\sum_j d_j(x)\le C_0 B$，且给 $W,Y$ 后颜色能划分为至多 $C_0$ 类，每类的各个**计数** $d_j(x)$ 在 $Q$ 下相互独立。不要求各树的判决、行号、问答或组内得分独立。

容量下界须对任何输入上可能非空的颜色一致。第一版对极稀有度要求更强，但不需要对参照检查任何测试量。二者均无每字总激活量的稀有上界，允许有正有负的无利颜色，更不要求每行所属的组事前给定。本命题不对有界 $R$ 单由 PL9 推断基本尺度。

**证明。** 若不存在这些常数，取 $d_0,R_0\to\infty,\ c_0\to0$ 下的反例列，再沿子列固定上述两条分支之一。此时 $kK/\widehat B=o(\ln R)$，可选 $1+kK/\widehat B\ll T\ll\ln R$ 且 $d_0T/\ln R\to\infty$；例如令 $T$ 为 $\ln R$ 与 $\max\{1+kK/\widehat B,(\ln R)/d_0\}$ 的几何均值。故均匀有 $\mu b_j^*/L\to\infty$（第一支）或 $\mu b_j^*\to\infty$（第二支）。

置 $\alpha=u=\omega=\gamma/100,\ d=1+\gamma/3$。含弃权行的名单赋零，其余令
\[
                z_D=\exp\Big(-d\mu\sum_{j:\text{名单含该色}} b_j^*\Big).
\]
每色只付一次的函数是次模的：并与交集中出现该色的次数不超过原两集合总次数。因此负号给出 PL1 所需的乘积不等式。每一有行颜色对 $Z_S$ 的因子为
\[
 1+ e^{-d\mu b_j^*}
 \left[\prod_{\mathrm{col}_i=j,\,i\in S}
       \big(1+(\mu/p)e^{v-s\alpha}(1+s g_i/2)\big)-1\right].
\]
它既不小于一，也不小于方括号中未减一的乘积乘 $e^{-d\mu b_j^*}$。在真字上固定颜色和全数据后，$S$ 独立。用第二个界、$\ln(1+x)\ge x-x^2/2$，有利颜色对初始期望对数的贡献至少
\[
 \mu \{e^{-\alpha}(1+\gamma)-d-O(\mu/p)\} b_j^*
                 \ge (\gamma/2)\mu b_j^* .
\]
故起点下界为 $(\gamma/2)\mu B$。对 $Z(x;u+2\omega)$，用 $e^{u+2\omega}<1+\gamma/10$，逐色对数至多
$C\mu d_j e^{-\gamma\mu b_j^*/5}$。第一支直接逐字求和，得到 $o(\mu B)$ 的上界。第二支不能把对数放进期望以作上界。按给 $W,Y$ 后的类别用 Hölder，再在每一类内部用乘法。若类别数为 $r\le C_0$，上式乘 $r$ 后仍一致趋于零（$v e^{-\gamma v/5}\to0$，此处 $v=\mu b_j^*$），故单色对 $1/r$ 倍对数矩的贡献至多
$2C\mu e^{-\gamma\mu b_j^*/5} E_Q d_j$，用 $e^x-1\le2x$ 于充分小非负 $x$ 即可。求和并对 $W,Y$ 平均仍得 $o(\mu B)$。两支遂均给出 PL1，使用尺度 $\widehat B$ 即矛盾。


**有限核算。** 附带 check_palette.py 以四位真实分支、两色和弃权同时出现的分数表，按有理权核对沿边不变、空缺事件的乘积界、强制抽签的分母、PL7 取对数前的比值分解、PL8 的移除一行公式及逐色乘法，并以有理数核实幂次和系数余量。钟、熵变分与极限由上述证明承担。

**仍缺什么。** PL9 按组内实际有利的字计质量。即便活跃总分正，活跃行未必发生在容量接近饱和的同色组。把全部非空颜色合成一种、容量取 $n$ 不解决稀有问题；把每个处于激活状态的行自成一色，又不满足容量下界。用整字重排名次作暗中分组的一般操作不满足 PL1 的第一项。
