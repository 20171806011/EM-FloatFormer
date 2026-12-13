# 固定配对设计的两侧样本定理

## 盲测合约

所有集合有限。对于每个已固定的世界，设备先见旧名 $I$，只写一次 $Y=T(I)$，再揭晓一张试卷。试卷是任意有限个选项 $U_d:X\to[0,1]$；双方各自按记录选一个，同一 $X$、同一奖励。记

$$
\Delta_\infty=\sup_{U}\left[
\mathbb E\max_d \mathbb E(U_d(X)\mid I)-
\mathbb E\max_d \mathbb E(U_d(X)\mid Y)
\right].
$$

$\Delta_2$ 限至多二选一。最优值按**真实固定核**定义；审查者不知道该核，不以某个拟合器的准确率冒充最优值。任务不依赖这一块的实现，允许事后来考任何试卷；不是每块先挑一套针对它的奖励。电池与两个最优决策者分离：验证中对留出块采集的外部真值标签，不是推理时可送回机器的新观测。

以下所有参数 $M\ge1,s\ge1,\pi_j>0,\sum\pi_j=1,\kappa_j\in[0,1]$ 在采样前确定，未知的只有矩阵 $f_{mj}\in[-1/2,1/2]$。$\pm1$ 记号均作数值使用。

1. 外部真值 $X=(J,B,R)$。$\Pr(J=j)=\pi_j$；$B$ 是公平符号，$\Pr(R=r\mid J=j,B=b)=(1+\kappa_jbr)/2$。若 $\kappa_j=1$，从状态表删掉零质量格 $r\ne b$；$\kappa_j<1$ 时两种 $R$ 都出现。$R$ 是独立仪器对同一物理状态的弱标签，生成噪声给定 $(J,B)$ 后独立于旧读数。真值核可等价写成下列先验。
2. 旧名 $I=(m,a)$，$1\le m\le M,\ a=\pm1$。压缩只存 $Y=m$。旧观测核、真值先验为
$$
\Pr(I=(m,a)\mid X=(j,b,r))=\frac{1+a b f_{mj}}{2M},
\qquad \nu(j,b,r)=\frac{\pi_j(1+\kappa_jbr)}4.
$$
每个旧名概率至少 $1/(4M)$（条件于真值），并未借无噪声信号。旧名边际 $1/(2M)$，与 $f$ 无关。观察 $Y$ 后后验仍为 $\nu$；旧后验是 $\nu(j,b,r)(1+a b f_{mj})$。$M$ 个不同旧名对会发生不同关联，不是同一格重复抽取。
3. **唯一可用于验证的真值签名为 $(J,R)$**，可由固定的 $\lceil\log_2(2s)\rceil$ 个二值题同块编码，每块都问同一套。不能再见 $B$，也不能让标注者按 $I$ 自适应挑问题。$\kappa=1$ 的组签名含完整真值；否则这个权限是有损的。若能在同一批验证块直接核准全部 $B$，按全真值另算，不能引用有损下界。若目标试卷也只允许问签名而不是物理真值，则目标已改变。
4. 数据为 $N$ 个独立同分布的 $(m,a,J,R)$。只需 $(m,J,S)$，其中 $S=aR$。给定 $(m,J)=(m,j)$ 后，$a$ 公平且独立于 $S$，而
$$
\Pr(m,j,S=u)=\frac{\pi_j}{2M}(1+u\kappa_j f_{mj}).
$$
因此丢掉 $a$ 不缩小检验能力，随机检验也不能从它再获信息。各块共享同一个 $f$，并非逐块重新抽方向。

## 目标值和可预先列出的真值题

令 $A(f)=M^{-1}\sum_{m,j}\pi_j |f_{mj}|$。该族恰有

$$
\Delta_\infty=\Delta_{2M}=A(f)/2\le1/4.
$$

任一旧名的任一选项，压缩者即使只取这同一选项作为其最大值的下界，也让该行行差至多为两后验 TV，即 $\sum_j\pi_j |f_{mj}|/2$。反向构造**一张**含 $2M$ 个选项的试卷：对每个 $m$ 定义符号 $v_{mj}=\operatorname{sgn}f_{mj}$，零点任取。把两个互补事件 $B v_{mJ}=\pm1$ 都列入。压缩观察下各选项都恰得 $1/2$；旧观察 $(m,a)$ 选该行符号 $a$，得到 $1/2+\sum_j\pi_j|f_{mj}|/2$。若 $f_{mj}=u_m v_j z_j$ 且 $u_m,v_j$ 为符号、$z_j\ge0$，只需两个互补选项。这里的最坏试卷可依固定核选择，**不作为验证者的先验输入**。

另有真正能预先锁定的 $s$ 张二选一：奖励 $\mathbf1_{\{J=j,R=+1\}}$ 与常数 $\pi_j/2$。它们的最优分差为

$$
D_j=\frac{\pi_j\kappa_j}{4M}\sum_m |f_{mj}|.
$$

因为旧后验下事件概率是 $\pi_j/2+a\pi_j\kappa_jf_{mj}/2$，对 $a$ 两值平均。因而知道这些**总体最优分差**时
$$
2\sum_{\kappa_j>0}D_j/\kappa_j
\le \Delta_\infty\le 2\sum_{\kappa_j>0}D_j/\kappa_j
+\tfrac14\sum_{\kappa_j=0}\pi_j .
$$
这不是说从有限数据能直接读出这些 Bayes 分差；下面不拟合每个名字的最优动作。

## 极小极大检验及优化问题

$N_*$ 为最小的固定独立块数，使一台测试器对所有 $\Delta_\infty=0$ 误报警概率至多 $1/4$，对所有 $\Delta_\infty\ge t/2$ 误放行概率至多 $1/4$。两者之间不强求检验选择；不是双侧容差检验。允许任意随机检验。若 $t\le0$ 假设重叠，不可能；$t>1/2$ 时备择为空，可零样本。其余固定 $0<t\le1/2$。记

$$
q_j=\pi_j^2\kappa_j^4,\quad
t_0=\tfrac12\sum_{\kappa_j=0}\pi_j,\qquad
C=C(t)=\min_{0\le z_j\le1/2,\;\sum\pi_jz_j\ge t}
\sum_j q_j z_j^4 .
$$

若 $t\le t_0$，仅无响应的组就能放入质量 $t$，$C=0$，秩一有损者与无损者的可见数据同分布，$N_*=\infty$。若 $t>t_0$，$C>0$，并且

$$
\boxed{\quad\tfrac12\sqrt{M/C}< N_*\le\lceil 32\sqrt{M/C}\rceil.\quad}
$$

量词逐个固定设计；右端允许所有 $f$，左端仅用无损零方向对未知秩一。它是匹配阶而非最优常数。[下界见此](LOWER.md)。

### 无需求解高维统计优化

对于 $t>t_0$，取
$$
z_j=
\begin{cases}
1/2,&\kappa_j=0,\\
\min\{1/2,(\ell/(\pi_j\kappa_j^4))^{1/3}\}, &\kappa_j>0,
\end{cases}
\qquad\sum_j\pi_j z_j=t.
$$
连续单调函数从 $t_0$ 增至 $1/2$；在 $t=1/2$ 取 $\ell=\max_j\pi_j\kappa_j^4/8$ 即可。所需 $\ell>0$。置 $c_j=q_j z_j^3$，则 $c_j=\ell\pi_j$ 或 $z_j=1/2$ 且 $c_j\le\ell\pi_j$。对任意 $x\le1/2$，有 $c_j(x-z_j)\ge\ell\pi_j(x-z_j)$。利用四次幂在 $z_j$ 处的切线，逐项得
$$
q_j x^4\ge q_j z_j^4+4\ell\pi_j(x-z_j).
$$
相加证明给出的 $z$ 确实使原优化取到最小值。对任意 $|x|\le1/2$，同一截断条件还给出
$$
q_j z_j^2 x^2\ge q_j z_j^4+2\ell\pi_j(|x|-z_j).
$$
这里用 $z_j^2(|x|-z_j)^2\ge0$。第二式把最难的隐藏信号转成**一个同时保护所有方向的检验**。

## 同一统计量、上界和证书

两不同块 $d,e$ 的得分
$$
H_{de}=M\,\mathbf1_{\{m_d=m_e,J_d=J_e\}}\,
\kappa_{J_d}^2 z_{J_d}^2 S_d S_e,
\qquad
\widehat\theta=\frac{\sum_{d\ne e} H_{de}}{N(N-1)} .
$$

无需枚举全部配对。按 $(m,j)$ 存计数 $n_{mj}$ 和符号和 $s_{mj}$，把分子改为 $M\sum_{m,j}\kappa_j^2z_j^2(s_{mj}^2-n_{mj})$。独立样本是块，不是配对。得分可以为负，不能因为有负值就删掉样本。令 $Z=(m,j,S)$，直接展开可得

$$
\theta=\mathbb E H_{12}=M^{-1}\sum_{m,j}q_j z_j^2 f_{mj}^2
\ge C+2\ell(2\Delta_\infty-t),\qquad
\mathbb E H_{12}^2=M C .
$$

条件于第一块，$\mathbb E(H_{12}\mid Z)=\pi_j\kappa_j^3 z_j^2 f_{mj}S$。其二阶矩至多 $\max_j(\pi_j\kappa_j^2z_j^2)\theta\le\sqrt C\,\theta$。不相交块对独立，只重叠一块时协方差至多这个二阶矩；同一块对含反序至多 $MC$。每对至多有 $4(N-1)$ 个单端重叠和两个双端重叠，故
$$
\operatorname{Var}(\widehat\theta)
\le4\sqrt C\,\theta/N+2MC/[N(N-1)]
\le4L\theta+4L^2,\quad L=\sqrt{MC}/N,\quad N\ge2 .
$$
最后一步用 $M\ge1$。由于 $C\le1/16$，$N\ge32\sqrt{M/C}$ 自动足够大，此时 $32L\le C$。

- **固定门槛检验。** $\widehat\theta<C/4$ 放行，反之报警。无损者 $\theta=0$，误报警概率至多 $16\operatorname{Var}(\widehat\theta)/C^2\le1/16$。损失至少 $t/2$ 者 $\theta\ge C$，误放行概率至多 $\operatorname{Var}(\widehat\theta)/(\theta-C/4)^2\le11/48$，均小于 $1/4$。检验不知道 $f$，也没有加另一套真值。
- **读成上置信界。** 用[通用区间](GENERAL.md) $[\theta_-,\theta_+]$，同一次覆盖事件上
$$
\Delta_\infty\le \min\{1/4,\ t/2+(\theta_+-C)/(4\ell)\},
\qquad
\max_j D_j\ge \frac{\theta_-}{2\sum_j\pi_j\kappa_j^3 z_j^2}.
$$
右式用 $f^2\le |f|/2$ 逐项代入；分母在 $C>0$ 时为正。上式在置信事件外若为负可截在零。下式只保证**存在**预定题有差，不定位哪一道。置信界不是把固定门槛的 $11/48$ 错误率改小；用更高置信的数值界可能暂时不给放行结论。目标 $t$ 和权重先锁定，不按同一数据反复调参。

### 几个可算的后果

1. 全组 $\kappa_j>0$，最优振幅未触上限时，$S_0=\sum_j\pi_j^{2/3}\kappa_j^{-4/3}$，$z_j=t(\pi_j\kappa_j^4)^{-1/3}/S_0$，$C=t^4/S_0^3$。有零组时，对可见组把 $t$ 换成 $t-t_0$，同样要检查上限。一个组已失明时，接近 $t_0$ 的代价仍有清晰的转折，而不是无条件“整组报废”。
2. 固定正 $\kappa_j$，在质量 $\pi_j\propto\kappa_j^{-4}$ 时恰有 $z_j=t$、$C=t^4/\sum_j\kappa_j^{-4}$，覆盖全 $0<t\le1/2$。任意质量下 Cauchy 给 $(\sum_j\pi_jz_j^2)^2\le C\sum_j\kappa_j^{-4}$，左端至少 $t^4$，故这是同一保真谱下最坏的质量选择；不是说每个固定 $\pi$ 都达最坏。
3. 等质量、等强度 $\kappa>0$、$t=2\varepsilon$ 得样本阶 $\sqrt{Ms}/(\kappa^2\varepsilon^2)$。在 $\kappa=1$，真值全见，秩一方向**已知**为 $v_j=\pm1$ 时，只需记 $Bv_J$，退为 $s=1$；同样的下界也成立，因为这时 $J$ 对该变换后的数据只是独立辅助变量。只告诉审查者秩上界为一则仍需前式，即使完整真值也不能白送朝向。

