# MH · 末端掩码分层重抽，避免猜测整份隐藏配对

**结论类型。** 在 NM 之外给第二个无配对端点接口。允许热后公标 $M$ 对应的隐藏配对核与原字核不同。非自适应的读集掩码（行振幅由 $W,M$ 决定）无需支付被删行的隐藏列值歧义；自适应时只剩**冲突行上的带符号相关差**。实际流仍须证明其得分转移、校准及所用正负振幅的近似，不把接口当作一般临界下界。

## MH1　输入与结论

背景、两向、严格改善、尺度 $C\ge B$ 以及两真字、末字、补中心、时间和后挂公标 $M$ 的要求同 NM1（ `F2p_masked.md` ），暂不取检验双射。因此该节 $\mathcal X$ 先去掉 $\pi,\nu$，保留公标费用 $I(M;\mathcal X\mid W)=o(C)$ 和加标记后的 S1 等条件。本文所有检验抽签在相应条件下独立另用新带。正向目标 $U$，原字 $V$，末字 $Z$，$f_i$ 为原二值判决；反向互换，$\Sigma$ 表两向期望之和。令
\[
 d_{ij}(x)=f_i(x)-x_j,\quad
 h_\pi(x)=\sum_i(2U_i-1)d_{i,\pi(i)}(x),\qquad
 F_\pi=\sum_i1_{\{U_i=0,J_{\pi(i)}=1\}}.
\]
给任一 $0\le b_i=b_i(W,M,Z)\le1$，不要求 $b_i$ 很接近一；写
\[
 A_\pi^b=\sum_i b_i|d_{i,\pi(i)}(Z)|,\qquad
 h_\pi^b=\sum_i b_i(2U_i-1)d_{i,\pi(i)}(Z).
\]

在背景 $(W,M)$ 下按 B2 对完整隐藏量取一份自身极大报告 $H$，反向同理；直接用原 B2 即够。给 $W,M,H$ 后取任一使
\[
                E[A_\sigma^b+F_\sigma\mid W,M,H]                  \tag{MH1}
\]
最小的双射 $\sigma$，等号可用新带打破。另取两份检验双射：
\[
 \pi_0\sim{\cal L}(\sigma\mid W,U),\qquad
 \pi_M\sim{\cal L}(\sigma\mid W,U,M).
\]
因此 $\pi_0$ 只按原隐藏端抽，$\pi_M$ **另看公标**，均不看本次自身报告的取值。置
\[
       D=C+\Sigma(A_\sigma^b+F_\sigma).
\]
取任何一致有界的 $v_i=v_i(W,U,M)$。假设
\[
 \begin{aligned}
 \Delta&=\Sigma[h_{\pi_M}^b-h_{\pi_0}(V)]\ge P_0-o(D),
                                                        \qquad P_0\ge0,\\
 \mathcal J&=\Sigma\sum_i (b_i-v_i)(2U_i-1)
                 (Z_{\sigma(i)}-Z_{\pi_M(i)})\le o(D).             \tag{MH2}
 \end{aligned}
\]
则
\[
 B+P_0+|\Delta|+
 \Sigma\big[A_\sigma^b+F_\sigma+A_{\pi_M}^b+
      d_H(\pi_0,\sigma)+d_H(\pi_M,\sigma)\big]=o(C),                 \tag{MH3}
\]
$d_H$ 为不同位置数。故 $C=B+P_0+\Sigma A_{\pi_M}^b$ 时不可能成立；若原字失配另有 $\Sigma\sum_i |d_{i,\pi_0(i)}(V)|\le O(P_0+\Sigma A_{\pi_M}^b)+o(D)$，亦可加入 $C$。

## MH2　冲突项为何只付相关差

按 NM2，给 $M$ 后两份 B2 的报告只需 $o(C)$ 自身互信息，令总记录先包括 $M$、两份自身报告和实际双射（等号选择的独立新带亦可给出）。该记录对 $\mathcal X$ 给 $W$ 后互信息为 $o(C)$。再加入两向的 $\pi_0,\pi_M$ 仍如此。以 $\pi_M$ 为例，给 $W,U,M$ 后此次重抽独立于其余变量，故增加至多
\[
 I(U;\pi_M\mid W,M)=I(U;\sigma\mid W,M)=o(C).
\]
$\pi_0$ 则用 $I(U;\sigma\mid W)=o(C)$。由条件重抽，
\[
                \Sigma F_{\pi_0}=\Sigma F_{\pi_M}=\Sigma F_\sigma.
\]
从而
\[
            \Sigma[d_H(\pi_0,\sigma)+d_H(\pi_M,\sigma)]=O(D).       \tag{MH4}
\]
这是 N5 末段的同目标冲突检验：给上述联合记录，若同一目标所指两列不同，且两边的 $F$ 条件概率都小，则除固定偏差行外两复制错误均小于 $e_*+.005$（按 N4 的单边展开）；故两列同时一概率至少 $a-e_*-.01>a^2+.02$，与二位积比较相矛盾。两列有界重数，固定偏差行总量 $o(D)$，其余例外由两批 $F$ 支付。

仅在 (MH4) 的冲突行上，给记录和 $U$ 后按 NM2、N2 把各 $Z_j$ 换为 $b+cJ_j$，$b$ 是极限翻转率，$c=1-2b$，误差总量 $o(D)$。由于 $v_i$ 可用 $W,U,M$ 求出，且 $\pi_M$ 和 $\sigma$ 给 $W,U,M$ 后同分布，
\[
 \Sigma\sum_i v_i(2U_i-1)(Z_{\sigma(i)}-Z_{\pi_M(i)})=o(D).
\]
右边理想表中的两项在全部行上精确相消，同列行本来也为零。因此
\[
                 \Sigma[h_{\pi_M}^b-h_\sigma^b]=\mathcal J+o(D).
                                                                    \tag{MH5}
\]
这里没有把给 $W,U,M$ 后同分布误用到乘着可见 $b_i$ 或 $Z_j$ 的项。特别地若 $b_i=b_i(W,M)$，直接取 $v_i=b_i$。

## MH3　严格性回扣

由 (MH2)、(MH5)，$\Sigma[h_\sigma^b-h_{\pi_0}(V)]\ge P_0-o(D)$。式 (N4) 对原 $\pi_0$ 成立；由 $|h_\sigma^b|\le A_\sigma^b$ 和 $\Sigma F_{\pi_0}=O(D)$，原双射的长边未裁剪费用为 $O(\sqrt\varepsilon D)=o(D)$，并得
\[
           \Sigma[h_\sigma^b-2cF_\sigma]\ge c_0 B+P_0-o(D)         \tag{MH6}
\]
对某固定 $c_0>0$ 成立。这里保留 $\sigma$ 的实际目标准确率，不按加权失配最小把它直接当成 N2 的初选。

令
\[
           q_i=b_i f_i(Z)+(1-b_i)Z_{\sigma(i)},\qquad
           \hat f_i=1_{\{\mathcal U\le q_i\}},
\]
$\mathcal U$ 为新独立均匀硬币（以全部有限阈值分段即可）。该终端判决可用自己的 $W,M,H,Z$ 和新带，**不看** $\pi_0,\pi_M$。其相对 $\sigma$ 的总得分和总失配按期望恰为 $\Sigma h_\sigma^b,\Sigma A_\sigma^b$。现把 $\mathcal U$ 加入独立背景，原极大报告仍极大；$\sigma$ 在抛这枚硬币前选定。等号打破带可先并入自身报告，不改变其最优性。

对 $\hat f$ 按 N2 的门槛、删重、补齐选新的 $\tau$。记两向弃权期望和为 $N_b$，$Q_\tau=\Sigma\sum_i|\hat f_i-Z_{\tau(i)}|$，$D'=D+N_b+Q_\tau$。按 N2 的不同列比较，$\Sigma d_H(\sigma,\tau)=O(D')$，因为本方向 $\sigma,\tau$ 的复制失配和至多 $\Sigma A_\sigma^b+Q_\tau$。同式 (N3) 在不同列上换复制边后，(MH6) 给
\[
 \Sigma\left[\sum_i(2U_i-1)(\hat f_i-Z_{\tau(i)})-2cF_\tau\right]
                       \ge c_0 B+P_0-o(D').
\]
按 $\pi_0$ 到 $\sigma$ 再到 $\tau$ 的不同列数和长边费用，B3 的实际配对未裁剪费用为 $o(D')$，理由同 NM2。其余核、校准、B2 自身报告输入均如 NM2。N4–N5 的终端严格性只要求 $\hat f$ 为原自身报告下的可见函数（B3 明确允许此依赖），遂有
\[
               N_b+Q_\tau+\Sigma F_\tau+B+P_0=o(D').
\]
因此 $D'\sim D$。

尚须回收用 (MH1) 选出的量。独立换一枚 $\mathcal U'$，保持原 $W,M,H,\sigma,Z$ 等，得 $\hat f',\tau'$。两套 $\tau,\tau'$ 关于真字和末字联合低信息、各自 $F$ 为 $o(D)$，故用 (MH4) 的冲突检验得 $\Sigma d_H(\tau,\tau')=o(D)$。这一步避免错误地对依赖 $\mathcal U$ 的 $\tau$ 直接平均同一枚硬币。于是
\[
 \begin{split}
  \Sigma A_\tau^b
     &\le \Sigma\sum_i |q_i-Z_{\tau(i)}|
          =\Sigma\sum_i |\hat f'_i-Z_{\tau(i)}|\\
     &\le Q_{\tau'}+\Sigma d_H(\tau,\tau')=o(D),
 \end{split}
\]
首个不等式因到二值 $Z_{\tau(i)}$ 的绝对值对 $[0,1]$ 仿射。由 (MH1)，对允许另用独立硬币的 $\tau$ 也有 $\Sigma(A_\sigma^b+F_\sigma)\le\Sigma(A_\tau^b+F_\tau)$。故 $D\sim C$。再用 (MH4) 的证明得两批不同列数均为 $o(C)$，于是 $\Sigma A_{\pi_M}^b=o(C)$。结合式 (N4) 的原得分下界及 (MH2)，得 (MH3)。

## MH4　有限核与弱化用法

**可同时选择。** 固定有限字母表和问题，设含原数据、两向末字、公标和全套补中心的联合律（特别是 $W,U,V,Z,Z',M,J^+,I^+$ 及 B2 所用的其余隐藏量）连续依赖拟用的 $\pi_0,\pi_M$ 分布参数（可通过其均值系数），但不看这几份检验的实际抽签；正反向先对末字分别生成的条件及 NM1 各费用在实际应用时另验。给定的 $b_i$ 是可见状态的固定函数，或随参数连续变化。则可在一个不动点使上述 B2 报告、(MH1) 和两类重抽核同时成立。具体地：

* 以两向所有原隐藏状态及带 $M$ 隐藏状态上的双射分布为参数，允许零概率状态任取。给现有参数先求末端试验，再在 $(W,M)$ 下极大化 B2，取 (MH1) 的允许选列。有限摘要仅需报告所附的双射和它与整个试验的联合质量表。最优报告和选列允许混合：把独立混合号并入报告，目标不变，(MH1) 在每个状态仍成立。
* 这些摘要非空紧凸且图闭。按 C12（ `scalar_audit_critical_pair.md` ）的凸包做法，给 $W,M$ 处理末字后验向量、B2 熵差及带双射的联合质量，在维数加一的报告数内即可实现。对恒为零的末字可不参与后验；若参数变化使部分概率趋零，可取统一有界字母表上的报告核子列，按联合质量取极限。正质量报告处的 (MH1) 是有限个弱不等式，零质量处无约束。B2 目标对固定核连续，最优值连续，因为任一核都可在新参数下重附一个极小双射，不影响其目标。
* 更新核用线性约束 $P(W,U)r_0=P(W,U,\sigma)$、$P(W,U,M)r_M=P(W,U,M,\sigma)$，反向相同。左侧的状态概率用**现有参数**算，未知的是更新的条件分布。联合更新集仍非空紧凸且图闭；有限单纯形积上用 C12 的连续插值加 Brouwer 即得。若允许两份报告共用公标，更新只用两方向各自的摘要边际，最后给真字、末字、公标后两份报告仍用独立新带。

**带符号扰动。** 若实际转移使用 $s_i$ 而非 $b_i$，只需把 (MH2) 的第一行换为 $\Delta_s=\Sigma[\sum_i s_i(2U_i-1)d_{i,\pi_M(i)}(Z)-h_{\pi_0}(V)]\ge P_0-o(D)$，并把第二行的 $\mathcal J$ 换成
\[
       \mathcal J+\Sigma\sum_i(s_i-b_i)(2U_i-1)d_{i,\pi_M(i)}(Z).
\]
则 (MH3) 以 $\Delta_s$ 代 $\Delta$ 仍成立，证明从 (MH5) 直接相加。$s_i$ 甚至可看检验所指列，$b_i$ 仍须可见。若 $s_i=(-\delta)^{|S_i\cap M|}$，$S_i$ 为固定读集，$0<\delta<1$，可取 $b_i=(s_i)_+$、$v_i=b_i$，只余负振幅行项；若 $s_i=1_{\{S_i\cap M=\varnothing\}}$，此项也为零。若 $S_i=S_i(Z)$ 自适应，则可用 $\Sigma\sum_i |b_i-v_i|1_{\{\pi_M(i)\ne\sigma(i)\}}=o(D)$ 作为 $\mathcal J$ 的充分界，但**不**假定它自动成立。

**特别限制。** $\pi_M$ 的核可依赖整个公标。若把这份核放入动态压力，而在删一列时公标也变化，核的变化必须另行处理；上面的不动点和终端转移没有证明压差不变性。允许把对公标的依赖缩为 $M_0=M_0(W,M)$：从头改为给 $W,U,M_0$ 重抽 $\pi_{M_0}$，并取 $v_i(W,U,M_0)$，(MH4) 的互信息估计改为先给 $M_0$ 再用 $I(U;\sigma\mid W,M_0)=o(C)$，其余不变。$M_0$ 取常量即给出两份同核抽签的版本。

复核：`python -B -S -X utf8 closure_work/repro/check_f2p_mh.py`，只检验有限概率步骤，不替代渐近严格性证明。
