# G · 随机强制位和 Bessel 不等式：不限制任何列次数的定向校准

这里给一条独立的有限宽度结论。它处理 **自适应、任意重用、任意隐藏量** 的带符号单点误差。其分母为预先指定的测试行数；不是把随机活跃行数当作预定行数。对这条结论无须已有配对定理或一读刚性。

## G1　定理

给背景 $W$、隐藏量 $Y$，字 $X$ 长 $n$，潜在位 $J_e=J_e(W,Y)$。理想边际 $\pi$ 和给 $W,Y$ 后的 $Q$ 都是积律；边际一概率 $P_e$，按潜在位取的条件一概率 $q_{0e},q_{1e}$ 均由 $W$ 指定，三个单点参数在 $[\nu,1-\nu]$ 内，$q_{0e}<P_e<q_{1e}$ 且 $q_{1e}-q_{0e}\ge\nu>0$。以先验 $(P_e-q_{0e})/(q_{1e}-q_{0e})$ 给出理想单点后验 $\eta_e(X_e)$。记
\[
 K=E D_{\rm KL}(P_{X|W}\Vert\pi)+E D_{\rm KL}(P_{X|W,Y}\Vert Q).
\]
给 $W$ 后指定一批**不同**的被测位置 $I=I(W)$，$D=E|I|>0$。对每个 $i\in I$，$|f_i|\le1$ 为自适应查询树读字后输出的分数。加上读本位后，实际支撑 $T_i(x)$ 在任一字上至多 $k$，允许任意相交、复用和冗余读取。若某固定 $\alpha>0$ 满足
\[
       E\sum_{i\in I} f_i(X)(J_i-\eta_i(X_i))\ge\alpha D ,
\]
则有只依赖 $\nu,\alpha$ 的常数 $c>0$，使
\[
       K\ \ge\ c\,\frac{D}{k}
       \left[1+\ln_+\ln\ln(e^e+k)\right].                         \tag{G1}
\]
各有限问题背景、隐藏量及树的取值有限，可给独立公共带后再平均。式中三重对数只为增长因子，不是所求临界区的普通对数。特别地，若有很多罕见测试混在任意多行中，不能由 (G1) 把 $D$ 改成 $\sum E|f_i|$。

**有界 $k$ 的核查。** 沿独立随机排列逐位展开两项 KL。在第 $i$ 步给 $W$ 与排列的位值前缀，观测一概率与 $P_i$ 的偏差、再给 $Y$ 后与 $q_{J_i i}$ 的偏差的平方和按期望合计至多 $K/2$。解单点线性方程（斜率至少 $\nu$），再分解二元联合表，得给前缀的真实 $(J_i,X_i)$ 与理想二元表的 TV 平方按期望合计至多 $C_\nu K$。把 $i$ 的树在两种本位赋值上均试跑，除 $i$ 后所需位置的并集至多 $2k$。排列前缀中若能完成两次试跑，则只看前缀及本位即可评分。对固定原数据，此事概率恰为 $1/(1+m_i)$，其中 $m_i$ 为并集大小；能完成时 $m_i$ 已知。用权 $1+m_i$ 还原原评分，理想二元表条件下其期望为零，故总量的模至多 $C_\nu(1+2k)\sqrt{D K}$。这已覆盖有界 $k$。

## G2　两个删位层，稀疏试验和真实速率

反设 $k\to\infty$ 且 $kK/D=o(\ln H)$，其中
\[
 H=\ln\ln k,\quad M=H^{1/4},\quad
 1+kK/D\ll T\ll\ln H,\quad \mu=T/k,\quad
 p=H^{1/32}/k,\quad t_*=H^{1/16}/k,\quad q=q_*/k .
\]
两处 $\ll$ 表小阶。固定 $0<q_*\le\alpha/16$，$\gamma=1/8$，$a_t=1-t/t_*$。以下所有费都对背景平均，核心构造在给 $W,Y$ 时进行。$S\subset I$ 逐行以概率 $p$ 独立入选，$A,B\subset[n]$ 各以概率 $q$ 独立按位入选。三份独立。写
\[
 g_i(x)=f_i(x)(J_i-\eta_i(x_i)),\quad
 r_i(A,B,x)=1_{\{T_i(x)\cap(A\cup B)=\varnothing\}},
\]
\[
 G_{A,S,B}(x)=\frac{\mu a_t}{p}\sum_{i\in S}g_i(x)r_i(A,B,x),
 \quad F_{A,S}(x)=\gamma\ln E_B e^{G_{A,S,B}(x)/\gamma},\quad
 F_S=E_A F_{A,S},\quad F=E_S F_S.                                 \tag{G2}
\]
**真实**动力学不使用任何一份实际抽签，只用已作平均的 $F$。记 $A+e=A\cup\{e\}$，取速率
\[
 \ln w_e(x)=E_{A,S}[F_{A+e,S}(x)-F_{A,S}(x)],\qquad
 \ln w^S_e(x)=E_A[F_{A+e,S}(x)-F_{A,S}(x)].
\]
在真实过程从 $X^0=X$ 出发，以 $w_e$ 速率按 $\pi_e$ 独立重抽第 $e$ 位。$w^S$ 仅为分析代理。$F_{A+e,S}$ 在翻转 $e$ 时不变：受影响的任何叶必先读 $e$，且读前的分支相同，故两侧均弃分；本位也属于支撑。由此 $e^F w_e$ 和 $e^{F_S}w_e^S$ 分别沿边不变。有限问题所有速率连续、严格正、有限，按最大率的独立候选钟及拒绝即可构造。

固定 $A,S,W,Y,x$，把 $B$ 的分布按 $e^{G/\gamma}$ 归一后记作 $\xi$。令
\[
 U_e,V_e=\frac{\mu a_t}{\gamma p}
          \sum_{i\in S:e\in T_i(x)} r_i(A,B,x)\,(g_i(x))_{\pm},
 \qquad
 R_e=E_\xi e^{-U_e+V_e}.
\]
此处 $+$ 号给 $U$，负部绝对值给 $V$。强制入位仅删掉所指各项，故 $F_{A+e,S}-F_{A,S}=\gamma\ln R_e$。且
\[
 E_{A,S}\sum_e |R_e-1|\le C T|I| .                               \tag{G3}
\]
确实 $(1-R_e)_+\le E_\xi U_e$，按每行宽度求和即可。另一向 $(R_e-1)_+\le E_\xi e^{-U_e+V_e}V_e$。此处宜保留 $B$ 的**事前**概率：将归一分子中的指数换成强制 $e$ 后的指数，$V_e$ 只在 $e\notin B$ 时可非零。把这个 $B$ 送至 $B+e$，原概率是新概率的 $(1-q)/q$ 倍；相应 $V_e$ 只能计入在 $A$ 中无触及、在新 $B$ 中恰触 $e$ 一位的行。对新 $B$ 求和时，这些私有行彼此不交，故合计至多 $\mu |S|/(\gamma p q)$。平均即证。

对 $z=w_e,w^S_e$，写 $\mathfrak d(x,y)=x\ln(x/y)-x+y$。由 Jensen，$z^{1/\gamma}$ 不超过相应的 $R_e$ 算术均值。对 $z\ge1$，$(z-1)^2+\mathfrak d(z,1)\le C(z^8-1)$；对 $z<1$，二者之和至多 $C(-\ln z)$，且 $(-\ln R_e)_+\le E_\xi U_e$。于是
\[
 \sum_e\left[(w_e-1)^2+\mathfrak d(w_e,1)+(w_e^8-1)_+
                       +(-\ln w_e)_+\right]\le C T|I|,        \tag{G4}
\]
$w^S$ 先对 $S$ 平均亦然。由路径密度的逐跳比，真实过程给初字后至单位率重抽的条件路径 KL 至多 $C t_* T D$：忽略自环，跳率对数比按真实强度积分，再减去两率积分之差即可。因此每个时刻给 $W,Y$ 的真字到
$Q^t=\prod_e[e^{-t}Q_e+(1-e^{-t})\pi_e]$
的条件费 $K_t\le K+C t_* TD$，由链规则和投影。

## G3　Bessel 消除代理对相别的敏感性

对任一函数 $b(A)$，$A$ 的独立指示中心化后两两正交，故
\[
 \sum_e (E_A[b(A+e)-b(A)])^2\le \frac{1-q}{q}\ E_A b(A)^2.     \tag{G5}
\]
确实第 $e$ 个差为 $E_A[b(A)(1_{\{e\in A\}}-q)]/q$。对 $b=F_{A,S}-E_S F_{A,S}$ 用 (G5)。固定 $A$ 后改动一行的抽签使 $F_{A,S}$ 改变至多 $\mu/p$；故 $E_A\operatorname{Var}_S F_{A,S}\le\mu^2|I|/p$，按行依次揭示，条件均值鞅各步方差至多 $p(1-p)(\mu/p)^2$。因此
\[
 E_S\sum_e(\ln w^S_e-\ln w_e)^2
 \le \frac{\mu^2}{pq}|I|\le C T^2 H^{-1/32}|I|,\qquad
 E_S\sum_e\mathfrak d(w_e,w^S_e)\le C T^{3/2}H^{-1/64}|I|.        \tag{G6}
\]
末式用 $\mathfrak d(u,v)\le(u-v)(\ln u-\ln v)$、(G4) 与 Cauchy。这一估计不需要 Gibbs 选择的各位近独立；若将最外层 $E_A$ 改成指数再取对数，(G5) 不再这样适用。

## G4　先截受控列，再用泊松并集，绝不改动真实速率

我们证明各时刻一致的
\[
 \left|E\sum_e(w_e-1)c_e\right|\le C T H^{-1/8}D,\qquad
 c_e=\pi_e(X^t_e)/Q^t_e(X^t_e)-1 .                              \tag{G7}
\]
以下各函数近似只用于估计，非过程一部分。固定 $W,Y,x,t$，记
\[
 N_e=\#\{i\in I:e\in T_i(x)\},\quad u_e=\mu N_e/\gamma,\qquad
 L_e=\frac{\mu}{\gamma p}\#\{i\in S:e\in T_i(x)\}.
\]
有 $U_e+V_e\le L_e$，$E_S L_e=u_e$，$\sum u_e\le C T|I|$。只要求在 $u_e\le M$ 上有精度。对于其余列，数目至多 $CT|I|/M$。由 (G4)，若把所有列的 $w_e$ 截成 $\min(M^{1/8},w_e)$，对求和仅付 $O(T|I|M^{-7/8})$；若再把 $u_e>M$ 的截断值换成任意 $O(M^{1/8})$ 有界的近似，费用同阶。没有在概率分布中先以高负载为条件。

**多项式器件。** 存在 $\Psi_e$，其**全域**界为 $|\Psi_e|\le C M^{1/8}$，且在 $u_e\le M$ 时
\[
 |\Psi_e-[\min(M^{1/8},w_e)-1]|\le e^{-M} u_e .                \tag{G8}
\]
它由有限次加、乘、对 $A,S,B$ 的平均及单项 $e^{-U_e},e^{-V_e}$ 形成。$B$ 的平均用 $\xi$。完全展开后，系数绝对值之和至多 $\exp(\exp(C M))=k^{o(1)}$；每个单项所用独立复制数和总次数也都至多 $k^{o(1)}$。**所有系数与 $e$ 无关**。

详细构造如下。一元 Lipschitz 函数在区间 $[a,b]$ 上用 $N$ 次 Bernstein 多项式，误差至多 $\operatorname{Lip}(f)(b-a)/(2\sqrt N)$；这由二项变量的方差和 Cauchy 直接得出。在下述各区间上，端点绝对值、区间长度倒数、函数上界与 Lipschitz 常数都在 $e^{CM}$ 以内，故取 $N\le e^{C'M}$ 可达到任意固定常数 $C''$ 所需的 $e^{-C''M}$ 精度。展开到原自变量的幂，系数绝对和至多 $\exp(\exp(C''' M))$：由二项公式，仿射换元的系数和为 $e^{O(M)}$；固定三层的代入、独立复制求乘及取期望仍满足同型界。

1. 置 $z=e^{-U_e},y=e^{-V_e},\delta=e^{-20M}$。在 $[0,1]$ 上以绝对误差 $e^{-60M}$ 逼近 $1/(y+\delta)$，得 $P(y)$；以 $1+(z-y)P(y)$ 逼近 $z/y$。它在全域位于 $[e^{-21M},e^{21M}]$，因与 $(z+\delta)/(y+\delta)$ 仅差 $e^{-60M}|z-y|$。当 $L_e\le2M$，误差至多
\[
 (e^{-60M}+\delta e^{4M})L_e\le 2 e^{-16M}L_e .
\]
用 $\xi$ 取平均得 $\hat R_e$。同一条件下 $R_e\ge e^{-2M}$，因此 $|\ln R_e-\ln\hat R_e|\le 4e^{-14M}L_e$（可取 $M$ 足够大）。且全域 $|\hat R_e-1|\le C e^{20M}L_e$。
2. 在上述全域区间以误差 $e^{-60M}$ 逼近 $\ln x/(x-1)$（一点处填一），再乘 $x-1$ 代入 $\hat R_e$。商的 Lipschitz 性由 $\int_0^1(1+s(x-1))^{-1}ds$ 得到。所得 $\hat l_e$ 在 $[-22M,22M]$。当 $L_e\le2M$ 时，总误差 $|\hat l_e-\ln R_e|\le 5e^{-14M}L_e$。当 $L_e>2M$ 时，直接用 $22M+L_e\le 12 L_e$。若 $u_e\le M$，有
\[
 E_S[L_e1_{\{L_e>2M\}}]\le C e^{-16M}u_e .
\]
事实上 $L_e$ 是尺度 $\lambda=\mu/(\gamma p)=o(1)$ 的二项和，$E[L_e e^{20 L_e}]\le u_e e^{20\lambda}\exp(u_e(e^{20\lambda}-1)/\lambda)\le C u_e e^{21M}$，再乘 $e^{-40M}$。故 $l=\gamma E_{A,S}\hat l_e$ 与 $\ln w_e$ 在所要求的列上相差至多 $e^{-12M}u_e$，且 $|l|\le2u_e$，因为 $|\ln R_e|\le L_e$。
3. 在 $[-22M,22M]$ 上以误差 $e^{-30M}$ 逼近
$[\min(M^{1/8},e^x)-1]/x$，零点填一。商在未截断段用 $\int_0^1 e^{s x}ds$，截断段远离零；两段连接连续。把所得多项式乘 $x$ 代入 $l$，得 $\Psi_e$。由截断指数的 Lipschitz 常数至多 $M^{1/8}$ 与前项即得 (G8)。全域界亦成立，且在所有 $U_e,V_e$ 为零时必为零。

**并集重放。** 将上述多项式完全展开。同一条件均值的幂按条件独立复制展开，嵌套时外层条件按原式共享。每个单项在给当前字和隐藏量后，都是
\[
 E\exp\!\left[-\sum_{i\in I:e\in T_i(x)} b_i\right],\qquad b_i\ge0 ,
\]
其中 $b_i$ 可依赖本批各层掩码、所有原数据、所用样本及所有分数。要点为 $b_i$ 不随测试列 $e$ 改变，并且若该行从未入样就为零。这来自 $U,V$ 的定义，$\xi$ 是完整掩码的后验而不看 $e$。因所有变量取零时 $\Psi_e=0$，可将每一单项改成一减该单项后反号。再给这些量，按概率 $1-e^{-b_i}$ 逐行独立选入名单，所改单项恰为支撑并覆盖 $e$ 的概率。

名单 $\mathcal B$ 每行入选率至多 $k^{o(1)} p$（先对所有 $S$ 取平均，使用复制数的并界；不传掩码和地址）。故 $E|\mathcal B|\le k^{-1+o(1)}D$，$H(\mathcal B|W,Y)\le k^{-1+o(1)}D$，后者用逐行二值熵上界。给名单后，当前字对 $Q^t$ 的条件 KL 至多 $K_t+H(\mathcal B|W,Y)\le k^{-1+o(1)}D$。在该参照下重放名单中各树，按**首次访问**次序求并集上的 $\sum c_e$。每步增量有界、条件均值零，至多 $k|\mathcal B|$ 步。因此条件对数矩母函数至多 $C s^2 k|\mathcal B|$：单步对数矩二阶导数为倾斜方差，按有界值域控制，再迭代。用 $s$ 和 $-s$ 的 KL 变分不等式再优化，得该单项带 $c_e$ 的求和绝对期望至多
\[
 C\sqrt{k E|\mathcal B|\,[K_t+H(\mathcal B|W,Y)]}
       \le k^{-1/2+o(1)}D.
\]
乘系数和的开销仍为 $k^{o(1)}$。合并截断及 (G8)（$M^{-7/8}\le H^{-1/8}$），得 (G7)。没有以各条路径之**交集**作中心鞅。

## G5　一次样本在边际侧可见

以下 $\operatorname{av}$ 表在 $[0,t_*]$ 上均匀平均。$a_t$ 只作为显式时间参数求偏导。由 (G2)，
\[
 \partial_t F=-\frac{\mu}{t_*} E_{A,S,\xi}
                      \sum_{i\in S}g_i(X^t) r_i(A,B,X^t)/p.
\]
称右端去掉 $-\mu/t_*$ 的部分为 $G^*_t$，其绝对值至多 $|I|$，$\partial_t F_S$ 的绝对值在先对独立 $S$ 平均后亦至多 $\mu|I|/t_*$。时刻零用 Jensen 取事前的 $B$，每行被两份掩码删除的概率至多 $2q_* \le\alpha/8$，故 $E F_0\ge(7\alpha/8)\mu D$；末时刻两势均为零。

**流量比较恒等式。** 给大背景 $W,Y$，$x'=x^{(e)}$，当前条件概率记 $p_x$，有向量
\[
 a(x,e)=p_x w_e(x)\pi_e(1-x_e),\quad
 b(x,e)=p_{x'}w_e(x')\frac{Q^t_e(x_e)}{Q^t_e(1-x_e)}\pi_e(1-x_e).
\]
把 $\mathfrak d(a,b)$ 按所有有向边及背景求和平均记为 $\mathcal L_c$。在 $t>0$，
\[
 (E F-K_t)'=\mathcal L_c-E\sum_e(w_e-1)c_e+E\partial_t F .       \tag{G9}
\]
确实分布变化部分是 $\sum a\ln(a/b)$，由势沿边不变；$\sum(a-b)=-E\sum w_e c_e$，参照的导数加 $E\sum c_e$。初始端用有限熵连续。积分并用 (G7)、$K=o(\mu D)$、$t_* TH^{-1/8}=o(\mu)$，得
\[
 \operatorname{av} E G^*_t\ge(\alpha/2)D,\qquad
 \operatorname{av}\mathcal L_c\le C T H^{-1/16} D .             \tag{G10}
\]

独立抽一份 $S$，只在小背景 $\mathcal H=(W,S,J_S)$ 给出。真实轨迹从未使用它。给大背景再添 $S$ 不改 (G9)；给小背景时，$\tilde w=w^S$ 与 $F_S$ 可用当前字计算。设当前小背景下的概率为 $\bar p$，以 $a_m=E[a|\mathcal H]$ 记真实有向量的混合（对每个固定 $x,e$），以 $a_0=\bar p_x\tilde w_e(x)\pi_e(1-x_e)$ 为代理正向量，并取
\[
 b_m=\bar p_{x'}\tilde w_e(x')\frac{\pi_e(x_e)}{\pi_e(1-x_e)}
                             \pi_e(1-x_e).
\]
设 $\mathcal L_m$ 为 $\mathfrak d(a_m,b_m)$ 的相应和，$M_t$ 为给小背景的当前字至 $\pi$ 的费用。则
\[
 (M_t-E F_S)' +\mathcal L_m
       = E\sum_{x,e}\mathfrak d(a_m,a_0)-E\partial_t F_S .      \tag{G11}
\]
这是沿边不变性与
$a_m\ln(b_m/a_0)+\mathfrak d(a_m,b_m)=\mathfrak d(a_m,a_0)+b_m-a_0$
之和，末两项换端即消。$M_0\le K+p D\ln2$，因为只给实测行中的中心，且 $S$ 独立。正向散度由混合凸性和 (G6) 控制。故
\[
 \operatorname{av}\mathcal L_m
 \le C \left[(K+pD+\mu D)/t_*+T^{3/2}H^{-1/64}D\right]
 \le H^{-1/64+o(1)}D.                                           \tag{G12}
\]

给 $\mathcal H,X^t$ 后的期望记 $E'$。由于
$(\sqrt x-\sqrt y)^2\le\mathfrak d(x,y)$，对大背景逆向量先以代理率换真率，费用由 (G6) 控制（单点比一致有界）；再混合逆向量，用 (G10)、(G12) 及两种比较的正向量相同。具体地，取给小背景混合后的三份逆向量
\[
 E[b|\mathcal H],\qquad
 \bar p_{x'}\tilde w_e(x')\pi_e(1-x_e)\,
   E[Q^t_e(x_e)/Q^t_e(1-x_e)\mid\mathcal H,X^t=x'],\qquad b_m .
\]
第一和第三到 $a_m$ 的平方根距离平方和由 $\mathcal L_c,\mathcal L_m$ 控制；第一和第二的距离平方和由 $C E\sum(\sqrt{w_e}-\sqrt{\tilde w_e})^2$ 控制。合并、倒换 $x,x'$ 后，得
\[
 \operatorname{av} E\sum_e\tilde w_e
 \left(E'\left[\frac{Q^t_e(1-X_e^t)}{Q^t_e(X_e^t)}\right]
                     -\frac{\pi_e(1-X_e^t)}{\pi_e(X_e^t)}\right)^2
 \le H^{-1/64+o(1)} D .                                         \tag{G13}
\]
这里将平方根差改回原差只用括号内单点比的统一上界，没有把所有速率都假设在常数间。括号是关于 $E'J_e$ 的仿射式，斜率绝对值有正下界，理想零点为使用 $Q^t$ 时的单点后验，距 $\eta_e(X^t_e)$ 一致 $O(t_*)$。在 $\tilde w_e<H^{-1/128}$ 的列上用 (G4)，期望列数至多 $C TD/\ln H=o(D)$。在余列去权并只取 $I$，得
\[
 \operatorname{av} E\sum_{i\in I}
    (E[J_i|\mathcal H,X^t]-\eta_i(X_i^t))^2=o(D).                \tag{G14}
\]
这里 $t$ 先固定再平均。给出 $J_S$ 后**未**假设仍能在抽中的位置上精确预报中心；这些位置平均仅 $pD$ 个。

## G6　留一行后回到未钉位置

要比较 (G10) 和 (G14)，不能直接在 $S$ 内用 (G14) 再除以 $p$。给 $W,Y,X^t,A$，对每个 $i$ 固定 $S\setminus\{i\}$，分别强制把 $i$ 加入或不加入。两种 $\xi$ 的密度比位于 $[e^{-2\mu/(\gamma p)},e^{2\mu/(\gamma p)}]$，故对 $r_i$ 的期望相差 $O(\mu/p)=o(1)$。先对 $1_{\{i\in S\}}/p$ 平均，再把 $i$ 的状态从强制入选改成通常的抽签，得
\[
 \operatorname{av} E G^*_t
  =\operatorname{av} E\sum_{i\in I} g_i(X^t)\,
     E_{A,\xi}[r_i(A,B,X^t)\mid W,Y,X^t,S]+o(D).
\]
右边的内期望只看 $\mathcal H,X^t$：$\xi$ 中只用所抽行的实际中心，且 $r_i$ 可直接在当前字上重放，不需 $J_i$。用 (G14)、$|f_i|\le1$ 和 Cauchy，右端为 $o(D)$，与 (G10) 矛盾。证毕。

**适用边界。** 原因不是重复查询不存在，而是用独立强制位的正交性来比较势差，用得分重抽的留一行把已见中心换回未见中心。证明中若 $\sum E|f_i|\ll E|I|$，则 (G3)–(G8) 的固定测试行总预算及给 $J_S$ 的初始费用均不能直接用前者代替。此处所证不含一般临界区的完整结论。
