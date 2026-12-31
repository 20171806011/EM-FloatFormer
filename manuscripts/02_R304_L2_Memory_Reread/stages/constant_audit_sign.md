# 常数与临界问题独立核查 Q：有符号探针及独立翻标时钟

本节针对**负压力截断**的邻点问题，给严格动力学引理；这不等于已消除正负大载荷抵消时的漂移，也不等于两种符号的读出收益都有用。

### Q1 两种背景、两个通道

沿用 (C4) 的两种有限背景，分别以 $Q^t$ 和 $\pi$ 为字参照，实际强度、得分在较小背景和当前状态下可知。各个 $Q_e^t$ 两值之比及倒比均不超过 $C_Q$（本文的 $a,b$ 可取 18）。临时用 $a_0\ge24\ln 2$ 表示截断，取 $C_Q e^{-a_0/3}\le1/2$，$q=e^{-a_0/4}\le1/2$。对字 $x$，记 $P_i(x)$ 为第 $i$ 棵程序的真实访问集合、$g_i(x)$ 为依赖真实问答的任意实数得分，已含抽样、缩放、标签等；得分还可分段光滑连续依赖时间。加一个内部标记集合 $s\subset[n]$，初始为空；其参照 $\omega_t$ 是每个标记按速率 $q$ 独立反复翻转的边际律，参数 $(1-e^{-2qt})/2$。两种背景的联合参照均为字参照乘 $\omega_t$，当前真实态为 $(x,s)$。设
\[
 G_i(x,s)=g_i(x)(-1)^{|P_i(x)\cap s|},\quad
 F(x,s)=\sum_i G_i(x,s),\qquad
 \chi_e(x,s)=\sum_{i:e\in P_i(x)}G_i(x,s).
\]
对 $y=x^e$，未访问 $e$ 的程序全部不变，故
\[
 F(x,s)-\chi_e(x,s)=F(y,s)-\chi_e(y,s),\qquad
 F(x,s\triangle\{e\})-F(x,s)=-2\chi_e(x,s).                    \tag{C89}
\]
取实际字刷新率和标记翻转率如下，字刷新仍按 $\pi_e$ 独立抽答：
\[
 w_e=\exp[-\max(\chi_e,-a_0)],\qquad
 r_e=\begin{cases}
 q e^{-2(\chi_e)_+}, &\chi_e\ge-a_0,\\
 e^{-4\chi_e/3}, &\chi_e<-a_0.
 \end{cases}                                                     \tag{C90}
\]
要求速率可测。每个有限实例在所论紧时间区间上若各得分有界，则所有速率有正的上下界（无需在不同实例间一致），有限态演化对时间绝对连续、所有正时刻满支撑。

### Q2 精确反向吸收

对任一背景，联合相对熵记 $K$。在每个背景值下写 $p_{x,s}$ 为实际质量，$Q$ 为该时刻字参照，$A=p_{x,s}w_e(x,s)\pi_e(1-x_e)$，$B=p_{y,s}w_e(y,s)\pi_e(1-x_e)Q_e(x_e)/Q_e(1-x_e)$。约定 $\mathcal L$ 为 $\mathfrak d(A,B)=A\ln(A/B)-A+B$ 对所有有向字边及 $s$ 求和再平均背景。令 $\rho_x=\chi_e(x,s)+\ln w_e(x,s)=\min(0,\chi_e(x,s)+a_0)$。相对于 (C4)，字通道对 $(E F-K)'-E\partial_t F$ 的贡献多出 $\sum A(\rho_y-\rho_x)$，因 (C89) 仅改变了对数恒等式中的残余。可忽略非负项 $-A\rho_x$。若 $\rho_y<0$，由 $\mathfrak d(A,Be^u)\ge0$ 取 $u=-4\rho_y/3$ 得
\[
 \frac34\mathfrak d(A,B)+A\rho_y
 \ge-\frac34B(e^{-4\rho_y/3}-1)
 \ge-\frac34 C_Q e^{-a_0/3}p_{y,s}r_e(y,s).                       \tag{C91}
\]
最后一步是 $w_e(y,s)e^{-4\rho_y/3}=e^{-a_0/3}r_e(y,s)$。每个 $y,s,e$ 只支付一次。若 $\rho_y=0$ 无需支付。因此从低压力点到巨大负压力邻点的有向边也被控制。

标记通道对 $K'$ 的贡献至多 $E\sum_e\mathfrak d(r_e,q)$。验证：对任一有向标记边 $z=(x,s)\to z'=(x,s\triangle\{e\})$，当前联合参照质量记 $l_z$，贡献是
\[
 p_z r_e\ln\frac{p_{z'}l_z}{p_z l_{z'}}
   -q(p_{z'}l_z/l_{z'}-p_z)
 =p_z\left[\mathfrak d(r_e,q)-\mathfrak d(r_e,q\,p_{z'}l_z/(p_z l_{z'}))\right].
\]
其中已计入参照的显式导数。标记通道对 $(E F-K)'-E\partial_t F$ 的逐点下界因而为
\[
 -2\chi r-\mathfrak d(r,q)
 =
 \begin{cases}
 q(e^{-2\chi}-1)\ge-2q\chi,&\chi\ge0,\\
 -2q\chi\ge0,&-a_0\le\chi<0,\\
 r(\frac23|\chi|-a_0/4+1)-q\ge \frac5{12}|\chi|r+r-q,
       &\chi<-a_0 .
 \end{cases}                                                       \tag{C92}
\]
第三式中 $r-q\ge r/2$，足够吸收 (C91)。合并，记 $c_e=\pi_e(x_e)/Q_e(x_e)-1$（较小背景为零），得到几乎处处成立的
\[
 (E F-K)'\ge E\partial_t F+\tfrac14\mathcal L
 - E\sum_e(w_e-1)c_e -2q E\sum_e(\chi_e)_+
 +\tfrac5{12} E\sum_{\chi_e<-a_0}|\chi_e|r_e.                   \tag{C93}
\]
从正时刻积分，再由连续性退回零；初始纯标记态无奇异费用，因为非空标记总概率 $O(t)$、标记参照最小质量的负对数 $O(1+|\ln t|)$（逐个固定有限实例）。关键是全式没有裸 $nq$ 费用：无访问时标记按参照钟演化，为零成本。若每行访问至多 $k$ 列，负付费项的绝对值至多 $2qk E\sum_i |g_i|$。若另能控制 (C93) 的漂移和终点打分，则终点 KL 为联合 KL，可对真实行抽样和标记一并去偏，不能无代价条件于全部时钟历史。

证书：check_constant_sign.py，幂二对数系数精确核查 (C89)–(C92) 的有限部分，通用 KL 恒等式与积分边界由上文证明。
