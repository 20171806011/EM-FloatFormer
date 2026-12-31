# 局部末端证书：保留负散度的 S5，及其在 N、C 两条接口上的测试清单

以下是**充分条件**，不是说无界重用时已经取得这些条件。单向写，另向同。$D>0$ 表示所用规模，不必有正下界。$d(x\Vert p)$ 表示伯努利相对熵。以 $X$ 表示末字，$Y$ 表示隐藏量，$W$ 表示已给背景，$J_j$ 表示当前表所用的中心（在 N、C 中是 $J_j^+$）。用 S0 的参照，允许逐位和逐背景的观测偏置 $p_{0j}\in(0,1)$、仿射后验 $\eta_j$、先验 $\theta_j=\eta_j(p_{0j})$；$\eta_j([0,1])\subset[c_0,1-c_0]$，$0<c_0<1/2$，且 $\eta_j'>0$。$\pi$ 是观测积律，$Q_Y$ 是给中心后的条件积律。保留两费
\[
 K_m=E D_{\rm KL}(P_{X|W}\Vert\pi),\qquad
 K_c=E D_{\rm KL}(P_{X|W,Y}\Vert Q_Y).
\]
先不假设给 $W,X$ 的中心后验校准。

## L1　一个报告仅需一个带符号检验

给出报告 $N$，允许任意依赖，先选背景指定的位次序。记
\[
 C_j=(W,N,X_{<j}),\qquad
 p_j=E[X_j|C_j],\quad y_j=E[J_j|C_j],\quad z_j=E[J_j|C_j,X_j],
\]
\[
 \lambda_j(p)=\operatorname{logit}\eta_j(p)-\operatorname{logit}\theta_j,\qquad
 \mathfrak c_W(N)=E\sum_j \lambda_j(p_j)(J_j-\eta_j(X_j)).
\]
令 $r$ 为 $\sup_{j,W,x\ne p_{0j}} d(\eta_j(x)\Vert\theta_j)/d(x\Vert p_{0j})$ 的任意上界。则
\[
 \begin{split}
 I(Y;N|W)&\le K_c-K_m+I(Y;N|W,X)
    +E\sum_j [d(y_j\Vert\theta_j)-d(z_j\Vert\eta_j(X_j))]\\
 &\le K_c-(1-r)K_m+I(Y;N|W,X)+r I(X;N|W)+\mathfrak c_W(N).
 \end{split}                                                       \tag{L1}
\]
证明：以下略 $W$。有
\[
 I(Y;X)=K_c-K_m+E\ln (Q_Y(X)/\pi(X)),\qquad
 I(Y;X|N)\ge\sum_j I(J_j;X_j|N,X_{<j}).
\]
把理想似然比逐位写成理想后验对先验之比。按给 $C_j$ 的实际四格表相减，恰得首行，非不等处可由 $I(Y;N)=I(Y;X)-I(Y;X|N)+I(Y;N|X)$ 复核。按 $C_j$ 给定，用联合凸性及 $\eta_j$ 仿射，
\[
 E[d(z_j\Vert\eta_j(X_j))|C_j]\ge d(y_j\Vert\eta_j(p_j)).
\]
两个以 $y_j$ 为首参数的散度之差恰为
$d(\eta_j(p_j)\Vert\theta_j)+\lambda_j(p_j)(y_j-\eta_j(p_j))$；
末项可把 $y_j,\eta_j(p_j)$ 同时换成 $J_j,\eta_j(X_j)$ 后取平均。再用
$E\sum d(p_j\Vert p_{0j})=K_m+I(X;N|W)$ 即证。实际概率可为零，零质量状态不计。

尤其检验含一项**可见的非正基线**：
\[
 \mathfrak c_W(N)=E\sum_j\left[\lambda_j(p_j)(J_j-\theta_j)
                   -\eta_j'\lambda_j(p_j)(p_j-p_{0j})\right].
                                                                    \tag{L2}
\]
因 $\lambda_j'(p)=\eta_j'/[\eta_j(p)(1-\eta_j(p))]$，
第二项扣除量至少 $c_0(1-c_0)\lambda_j(p_j)^2$；且
\[
 \sum_j E\lambda_j(p_j)^2\le
 [2 c_0^2(1-c_0)^2]^{-1}(K_m+I(X;N|W)).
\]
于是若 $N$ 给 $W,X$ 后只用新带，$K_m+I(X;N|W)=O(D)$，原 S1 由 Cauchy 即推出 $|\mathfrak c_W(N)|=o(D)$。反过来，在 (L1) 中只须所用 $N$ 的**上侧**界，连绝对值都不要。

还可先减去可预见部分。给 $B_j=(W,X_{<j})$；令 $b_j=E[\lambda_j(p_j)|B_j]$。若 $K_m+K_c=o(D)$，$I(X;N|W)=O(D)$，则 $\lambda_j(p_j)$ 在 $\mathfrak c_W(N)$ 的原定义中可改为 $\lambda_j(p_j)-b_j$，误差 $o(D)$。确实在原表中 $\eta_j'$ 及翻转两列一概率之差均有正下界；在下文固定 $\delta$ 的平滑条件表中亦然，常数可依赖 $\delta$。给 $B_j$ 后令 $x=E[X_j|B_j]$，$y=E[J_j|B_j]$，理想条件一概率为 $v_0,v_1$。则
$|y-\eta_j(x)|\le C(|x-p_{0j}|+|x-v_0-(v_1-v_0)y|)$；
两平方和由链规则、Pinsker 和 Jensen 以 $K_m+K_c$ 的常数倍控制。对 $b_j$ 用上面的二阶矩界即可。这一步不容许任意增加不可见的条件。

## L2　极大报告用一次预算 $D$

在 B2 的原表令 $W$ 不含本次新报告，$p_{0j}=P$。设两费 $o(D)$，$\limsup r<.591$，且 $H$ 是 B2 所用极大核，经 $W,X$ 及新带产生。令 $Y_{\rm opt}$ 为 $Y$ 或它的投影。只需如下一个检验：按独立开关概率
\[
 s=\min(1,D/I(X;H|W))
\]
开时给出 $H$，否则给固定值，开关也公开，所得 $\widehat H$ 满足 $\mathfrak c_W(\widehat H)\le o(D)$（分母零取 $s=1$）。确实因常值报告可用，极大值非负，且独立开关使两互信息等比缩放，故
\[
 .594 \min(D,I(X;H|W))\le I(Y_{\rm opt};\widehat H|W)
 \le .592\min(D,I(X;H|W))+o(D).
\]
于是 $I(X;H|W)=o(D)$。其后逐状态 B2c 及小事件界只用**未稀释**的 $H$ 的极大性，不再用后验校准。这里检验须对实际用的极大核序列成立，例如若后续论证要求任取极大核，便须对任何所选序列均成立。开关不是代替极大核，也不把互信息解释成熵。

## L3　直接端只测首次平滑

令 $W_0=(W,H)$，其中 $H$ 是自身可见的报告，$I(X;H|W)=o(D)$。按 $W_0$ 选 $S$，$m=E|S|=O(D)$。令 $f_i=f_i(W_0,X)\in[0,1]$ 为实际要用的可见判决。可将额外的低互信息隐藏标志放入 $Y$（C0 的 $L$），但不许在决定 $f_i$ 或 $S$ 前先将它们给可见侧。设已经核对给 $W_0$ 的边际费及给 $W_0,Y$ 的条件费仍为 $o(D)$。仅在 $m\asymp D$ 的子列有事要证。

固定 $0<\delta<1/4$，把 $X$ 每位独立以概率 $\delta$ 按 $P$ 重抽，得 $\bar X$，不公布掩码。取 $W'=(W_0,\bar X)$。两项参照按同核扩展，链分解给 $W'$ 的两费仍为 $o(D)$，此时 $p_{0j}=(1-\delta)\bar X_j+\delta P$，先验为 $\eta_j(p_{0j})$，$\eta_j$ 不改。S2 的端点证明给 $r\le r_\delta$（或取略大上界），$r_\delta\to0$。每行独立以概率 $\alpha$ 入选，掩码和入选行各一枚均值 $(1+\ell f_i)/2$ 的独立硬币合为 $N$，$0<\alpha,\ell<1/2$。这里硬币给 $X,W_0$ 后独立，仅用新带，$I(X;N|W')\le \alpha\ell^2m$，比较公平硬币用 $d\le\chi^2$ 即得。只须对这些报告及每个固定 $\delta,\alpha,\ell$ 考察
\[
                       \mathfrak c_{W'}(N)\le o_{\delta,\alpha,\ell}(D).     \tag{L3}
\]
由 (L1) 和 S4，先逐问题取列极限，再 $\alpha\downarrow0,\ell\downarrow0$，恰得 S7 对这批 $f$ 的投影估计。等价地，只需检验的正部除以 $\alpha\ell^2m$ 后在相同顺序的上极限为零。S2 的第二步稀疏中心比较仅需原两费；由此平滑后的整字校准在事后给小记录时也可用，其后 S3–S8 和 C0 的证明无需原始全后验校准。B3b 去辅助列号仅用两项积 KL。注意 B3a 若对正部取子批、直接端若另对失配超阈值子批检验，也须给这些按 $W_0$ 指定的批作 (L3)；隐藏标志指定的子批只在 C0 经过平滑后才用，不必给它单作 (L3)。

## L4　稀有负改判的一侧检验

N7 在所选小端上、C30 的第二种情形在可见 $C_Z=1$ 全集上，各自按可见双射 $\sigma$ 令
\[
 E_i=1_{\{\text{所选可见行}\}} X_{\sigma(i)}(1-f_i(X)).
\]
这些事件及 $\sigma$ 可用 $W,X$ 和自身独立带确定。两处都只须
\[
                     E\sum_i E_i(J_{\sigma(i)}-\eta_{\sigma(i)}(X_{\sigma(i)}))
                         \ge -o(D).                                  \tag{L4}
\]
因为总质量 $O(D)$，$\eta_j(1)\to p_1$ 一致，且在 N7、C30 中 $J_j$ 的系数均为负。此处 $J$ 是辅助中心；改回真中心照旧用逐位条件失配界。C30 的另两情形各由 C0a、二位积比较，C31 的隐藏稀有标记则由 B2 的极大性。若回到 N 的原报告重选小端，需对重新选出的事件复核 (L4)。各次固定门槛先取问题列极限。若行批数或质量是所用尺度的小量，直接用有界性即可。

综上，N1–N8 与 C10–C15 的**末端** S1 假设可按以上清单替代，其余假设仍须逐一保留。各处 $D$ 取对应步骤的费用尺度，如 N2 首次极大化用 $C$，随后选端用膨胀后的 $D$。没有要求对任意无关函数或额外隐藏子批成立，也未断言测试集合在任意编码器上严格弱于全校准。W 中早、晚探测端如仍调用原版 N 的接口，可照用原证明的较粗全校准。以上仅把困难压到可见的带符号检验，并不解决如何在任意拥塞下生成合适的末字。
