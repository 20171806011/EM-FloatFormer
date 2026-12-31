# NM · 末端投影、隐掩码和无配对的转移

**范围。** 给 N 一条可接随机删行、衰减乃至有符号振幅的接口。既不要求指定配对，也不要求把掩码或被删行的隐藏列号交给实际查询者。要补的额外估计是一个**单向、两向合计的投影得分损失**，不是逐行的误差。下文证明有限核的不动点和这条充分条件，未断言任意热流满足该损失界，因而仍非无假设反向。

## NM1　允许后挂标记的随机判决

用 N1（见 `M2_transfer.md`）的严格改善序列、两向记号、$B=B_0=n\rho+K/\sqrt\varepsilon$ 及 $C\ge B$。先按 N1 在给 $W,U,V$ 后两向独立地产生末字、相应辅助中心和可选的时间。要求 N1 在给两真字后至普通小强度重抽核的两向费用为 $o(C)$。正向 $\pi$ 按 $W,U$ 抽，反向 $\nu$ 按 $W,V$ 抽，给两真字后这两份检验抽签与所有端点试验相互独立。记
\[
  \mathcal X=(U,V,Z,Z',J^+,I^+,\pi,\nu,\text{两向时间}).
\]
允许在这些试验后给出有限公共标记 $M$，也可恒定。要求

1. $I(M;\mathcal X\mid W)=o(C)$；
2. 对背景 $\bar W=(W,M)$，两向满足 N1 所要的 S1，正向隐藏量 $(U,J^+,Z')$；$P(J^+_j\ne J_j\mid W,U,V,Z,Z',M,\pi,\nu)=o(1)$ 在支持上一致，反向同样。若 $M$ 不看额外补中心带且端点按 ET2 节独立补中心，最后一项自动成立。

条件 1 单独并不声称能推出条件 2。所有以下端点判决、标记、双射只参加不等式，不加给原 $k$ 读解码器。特别地，除 $M$ 外，还可有任意隐标签，不将它们列入 $\bar W$。

记 $q_i=q_i(\bar W,Z)\in[0,1]$ 为任意终端判决概率；$f_i$ 仍是原二值判决。对双射 $\tau$ 记
\[
 \begin{aligned}
 Q_\tau(q)&=\sum_i|q_i-Z_{\tau(i)}|,\quad
 H_\tau(q)=\sum_i (2U_i-1)(q_i-Z_{\tau(i)}),\\
 h_\tau(x)&=\sum_i(2U_i-1)(f_i(x)-x_{\tau(i)}),\\
 \Delta_q&=\Sigma [H_\pi(q)-h_\pi(V)].
 \end{aligned}
\]
$\Sigma$ 对两向取期望再相加，反向的 $\pi$ 读作 $\nu$。设
\[
 \Sigma Q_\pi(q)\le\sum_{\rm dir}\min_{\tau(W,U)} E Q_\tau(q)+o(C),
 \qquad \Delta_q\ge-o(C).                                      \tag{NM1}
\]
这里先冻结整个末端试验及 $q$，右边候选只看**原**背景及本方向目标，不看 $M$。则
\[
             B+\Sigma Q_\pi(q)+|\Delta_q|=o(C).                    \tag{NM2}
\]
这里**不须先设** $\Sigma Q_\pi(q)=O(C)$。例如 $C=B+\Sigma Q_\pi(q)+P_0$ 且 $\Delta_q\ge P_0-o(C),\ P_0\ge0$ 时不可能存在这样一列。

## NM2　证明与记录次序

给独立公共带 $D_*$，以 $\hat f_i=1_{\{D_*\le q_i\}}$ 作二值终端判决，保持原字的 $f_i$ 不动。可用一个共同均匀标量；有限实验只需按全部阈值分出的有限段取样。对 $\pi$ 以及给 $W,U$ 后独立新抽的任意候选 $\tau$，$\hat f_i$ 对应的总失配和得分的期望正是上述 $Q$ 和 $H$ 的期望。这不表示对依赖 $D_*$ 的可见配对也能作这种替换。

按 N2 对背景 $(\bar W,D_*)$ 取两份 B2 极大自身报告；优化量可取完整的 $(U,J^+,Z')$ 及其反向。B2 的路径互信息输入在加 $M$ 后仍成立：未加时由 N1 核比较及分向独立，加后任一所需条件互信息增加至多 $I(M;\mathcal X\mid W)$。不在给 $M$ 后重新假设两路独立。S1 已另要求；原两真字积费及裁剪费只增 $o(C)$。因此 B2a、B2b、逐状态收缩和稀有事件界照用。令 $H$ 合并 $M,D_*$ 及两份报告（$W$ 默认已给出），则
\[
                   I(H;\mathcal X\mid W)=o(C).
\]
按 N2 对 $\hat f$ 初选、删重、补成 $\sigma$，记两向弃权期望总数 $A$，$Q_z=\Sigma\sum_i|\hat f_i-Z_{\sigma(i)}|$。取
\[
                   D=C+\Sigma Q_\pi(q)+A+Q_z .
\]
说明 N2–N5 的各步如何在此尺度上使用：

* 给 $H$ 后的短批次比较、时间核比较和改答估计均按 N2 第 1、2 点；若再给 $\pi$ 比较 $V,Z$，先给 $W,U,\pi$ 时 $\pi$ 不改变原条件试验，再给 $H$ 的总增费至多 $I(H;\mathcal X\mid W)$。不必认为给 $M$ 后 $\pi$ 还与末字独立。于是 $\Sigma\#\{\pi(i)\ne\sigma(i)\}=O(D)$，因为两列不同的行上两位参照有固定正概率不同，实际失配总质量至多 $\Sigma Q_\pi(q)+Q_z$，投影误差为行数与 $o(D)$ 之积的平方根量级。N 的式 (N3) 只比较两复制边，终端判决项消去，故对 $\hat f$ 成立。
* 式 (N4) 在未给 $M$ 的真字上原样使用。由 $\Delta_q\ge-o(C)$ 和 $|H_\pi(q)|\le Q_\pi(q)$ 得 $\Sigma F_\pi=O(D)$，$\Sigma K'_\pi=O(\sqrt\varepsilon D)=o(D)$（$K'_\pi$ 按两向分别记）。按 N3 节换成长边所需的 $\sigma^{-1}$，只改 $O(D)$ 个配对参数，另付 $O(\varepsilon D)$ 及原费用的常数倍。故 B3 的长边未裁剪费用满足。于是式 (N5) 对 $\hat f$ 成立。
* N4–N5 的直接端和稀有端只用二值终端判决，不与原判决逐行相比；在给自身背景和自身报告后，$\hat f$ 正是本向可见函数。B3 证明中关于路径的信息费用如上，优化完整隐藏量时 B3 的去辅助列号步骤无需再用给 $M$ 后的分向独立。N 的式 (N7) 中 $J$ 换 $J^+$ 使用 NM1 的一致失配条件，式 (N8) 的反向报告仍用独立新带。由 N 的式 (N5) 及其后至 N5 节最后一段以前的严格性论证，
\[
                    A+Q_z+\Sigma F_\sigma+B=o(D).
\]
* 此时按 $\sigma$ 给 **$W,U$** 的条件律独立重抽 $\sigma^0$，忘掉 $M,D_*$ 和报告。由 $F$ 只看原隐藏端和双射，$\Sigma F_{\sigma^0}=\Sigma F_\sigma$。其额外互信息至多 $I(U;\sigma\mid W)=o(D)$，因为 $\sigma$ 由 $W,H$ 指定，且重抽在给 $W,U$ 后与其余试验独立。用 N5 末段给联合记录后的两列冲突检验得 $\Sigma\#\{\sigma(i)\ne\sigma^0(i)\}=o(D)$。故
\[
  \Sigma Q_{\sigma^0}(q)
   =\Sigma\sum_i|\hat f_i-Z_{\sigma^0(i)}|
   \le Q_z+o(D)=o(D).
\]
等号因 $\sigma^0$ 的**此次**抽签与 $D_*$ 独立。取确定候选的最小值只会更小；(NM1) 给 $\Sigma Q_\pi(q)=o(D)$。于是 $D\sim C$，由式 (N4) 的 $\Sigma h_\pi(V)\ge-o(C)$ 和 $|\Sigma H_\pi(q)|\le\Sigma Q_\pi(q)$ 得 (NM2)。

若不用公共后挂标记，以上证明仅是把 N 的原、末判决分离，并在尺度中预留未知的 $\Sigma Q_\pi$。有标记时，尤其要区分终端的可见背景和原字的隐藏重抽背景。

## NM3　有符号隐振幅

允许任意 $s_i\in[-1,1]$，可依赖隐藏量、被掩路径和新带。记 $b_i=|s_i|$（这里 $b_i$ 不是信道参数 $b$），
\[
 \begin{aligned}
 z_i&=Z_{\pi(i)},\qquad d_i=f_i(Z)-z_i,\\
 T_i&=z_i+b_i d_i,\qquad t_i=E[T_i\mid\bar W,Z],\\
 A_b&=\Sigma\sum_i b_i |d_i|,\qquad
 A_-=\Sigma\sum_i(-s_i)_+|d_i|,\\
 \Delta_s&=\Sigma\left[\sum_i(2U_i-1)s_i d_i-h_\pi(V)\right],\\
 \mathcal L&=\Sigma\sum_i(2U_i-1)\big[(s_i-b_i)d_i+T_i-t_i\big].
 \end{aligned}
\]
特别地，$\mathcal L=\Delta_s-\Delta_t$ 是带符号的净损失。允许把一部分可见改进量计回来：置 $u_i=P(U_i=1\mid\bar W,Z)$，$q_i^*=1_{\{u_i\ge1/2\}}$，
\[
  \mathcal G=\Sigma\sum_i(2u_i-1)(q_i^*-t_i)\ \ge0,\qquad
  q_i=(1-\alpha)t_i+\alpha q_i^*,\quad 0\le\alpha\le1-\alpha_0
\]
其中 $\alpha_0>0$ 固定；最简单取 $\alpha=0$。若 NM1 的背景、核费用和对上述 $q$ 的近最小性成立，并有
\[
     \Delta_s\ge P_0-o(C),\qquad \mathcal L\le\alpha\mathcal G+o(C),
                       \qquad P_0\ge0,                             \tag{NM3}
\]
则
\[
      B+P_0+|\Delta_s|+\Sigma Q_\pi(q)+A_b
                      +\Sigma\sum_i |T_i-t_i|=o(C).                \tag{NM4}
\]
所以 $C=B+P_0+A_b$ 即足以排除该列；若另外转移了原字失配 $A_{\rm in}=\Sigma\sum_i|f_i(V)-V_{\pi(i)}|\le O(A_b+P_0)+o(C)$，也可把它加入 $C$。

**证明。** 精确地 $\Delta_q=\Delta_s-\mathcal L+\alpha\mathcal G$，由 NM2 得 $B+\Sigma Q_\pi(q)+|\Delta_q|=o(C)$，再由 (NM3) 得 $P_0+|\Delta_s|=o(C)$。注意投影后的幅度没有被遗失：$0\le T_i\le1$，在给 $\bar W,Z$ 后以端点弦上界绝对值，得
\[
 E(|T_i-t_i|\mid\bar W,Z)\le2t_i(1-t_i)
                  \le 2|t_i-z_i|.
\]
最后一项按任一二值 $z_i$ 逐点成立，不要求 $z_i$ 可见。又 $|q_i-z_i|\ge\alpha_0|t_i-z_i|$，故
\[
               A_b=\Sigma\sum_i|T_i-z_i|
                          \le 3\Sigma Q_\pi(q)/\alpha_0.           \tag{NM5}
\]
这也证明最后一项。若仅要求 $B+P_0+|\Delta_s|+\Sigma Q_\pi(q)=o(C)$，允许 $\alpha=1$，但不再据此回收 $A_b$。

## NM4　对接稀薄掩码的可检验上界

设 $m_i,c_i\in[0,1]$ 均仅看 $\bar W,Z$。以下任选可见猜测即可，不要求它们是双射。由 $T_i$ 与 $m_i f_i(Z)+(1-m_i)c_i$ 之差及条件期望的三角不等式，
\[
 \mathcal L\le2A_-+
  2\Sigma\sum_i\big[ |m_i-b_i||d_i|+(1-m_i)|z_i-c_i|\big].       \tag{NM6}
\]
第二项中 $c_i$ 的最小条件代价为 $\min\{p_i,1-p_i\}$，$p_i=P(z_i=1\mid\bar W,Z)$。这里只需猜对被抑制部分的**列值**，不必猜对列号。另一种上界把中括号换成 $|m_i-b_i||f_i(Z)-c_i|+(1-b_i)|z_i-c_i|$，由换一种展开直接得到。两式只是充分上界，(NM3) 本身允许抵消。

例如 $M$ 含一份本向随机物理掩码 $L$，$S_i=S_i(Z)$ 为原树在末字的读集。取
\[
 s_i=(-\delta)^{|(S_i\cup\{\pi(i)\})\cap L|},\qquad
 m_i=\delta^{|S_i\cap L|},\qquad 0<\delta<1.
\]
则 $|m_i-b_i|=(1-\delta)m_i1_{\{\pi(i)\in L\setminus S_i\}}$。故只须在 (NM6) 中计有权的负振幅、有权的额外本位损失和有权的被抑制列值歧义。若 $L$ 隐去不交给 $\bar W$，也可直接用 (NM3) 或任一可见 $m_i$ 的 (NM6)，不能把不可见 $L$ 用于构造 $m_i$。无论是否给 $L$，都不能单凭先验掩码稀薄断言这三项在**后选**分布中为小量。

**为何不能无条件删除投影项。** 单行代数例子：可见 $f=1,z=0$ 固定，隐藏 $U$ 公平，$s=b=U$。则 $t=1/2$，$\mathcal G=0$，$\mathcal L=1/2$；其正号完全来自隐藏标签。这只是否定单行形式推论，不是满足 N 全部假设的双库反例。

## NM5　两条接入说明

1. **不动点。** 固定有限字母表和实验，参数为两向各正质量原隐藏状态下的双射分布。若含原数据、两向检验抽签、末端、公标、补中心及附加隐标签的联合律连续依赖参数（特别要求生成 $t_i,u_i$ 的各个联合质量与 $s_i$ 等加权矩连续），公共 $M$ 及末字均不看此次检验抽签（可用其分布），取 $\alpha=0$ 时可同时达到两向 (NM1) 的精确最小性。事实上每个候选的条件代价连续：在正质量可见状态用除法算 $t$，趋向零质量的状态总贡献趋零。按这些条件代价的负数乘整数 $m$ 作指数归一，逐状态更新双射分布，Brouwer 后令 $m\to\infty$，同 ET3 节即得。$T_i$ 和隐标签本身可使用此次检验抽签，更新时冻结原参数所算的 $t$。若选 $\alpha>0$，可把 $q_i^*$ 在 $u_i=1/2$ 时的选择扩为 $[0,1]$，用 $1/(1+\exp[-m(2u_i-1)])$ 同时平滑，正质量处取子列极限；零质量处任取，不参与代价。极限所选的 $q_i^*$ 仍有同一 $\mathcal G$。若 $M$ 实际依赖所抽双射，以上不动点论证不直接适用。
2. **公标的一个充分费用界。** 用 ET2 节的固定热强度 $t_{\rm h}\to0$，两向普通热核的端点 KL 合计为 $J_{\rm end}$，补中心给 $W,U,V$ 后与两端点、公标及两向检验抽签 $(Z,Z',M,\pi,\nu)$ **整组联合独立**，并用 ET2 的核。若
\[
     K+J_{\rm end}+I(M;\mathcal X\mid W)=o(t_{\rm h} C),
\]
则满足 NM1 的两项标记要求。只须在 ET2 节对 $(V,Z)$ 的两项联合积表比较中再给 $M$，费用至多再增上述互信息，反排仍给校准平方和 $o(C)$。这里取固定热强度，未把不同时刻的混合当成积核。若公标按末端 Gibbs 核抽取，任一给 $W$ 的参考掩码分布 $\nu_W$ 都有
\[
 I(M;\mathcal X\mid W)\le E D_{\rm KL}(P_{M\mid W,\mathcal X}\Vert\nu_W),
\]
可用它计公标费用；仍须实际证明右端足够小，或独立证明添加标记后的 S1。

**尚缺。** 对一般自适应树，(NM3) 的核得分和有符号投影损失尚未同时控制；特别是负振幅的列尾界不是 (NM6) 的后选行费用界。本文未使用逐字次数条件，也未从深度界推出这些缺失估计。

复核：`python -B -S -X utf8 closure_work/repro/check_f2p_masked.py`，只校验有限概率恒等式、上界与反例，不替代 N 的渐近论证。
