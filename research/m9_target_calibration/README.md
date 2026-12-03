# M9 · 从目标机参考读数到安全反馈

目标机的校准偏置可以从反馈中扣除。读数给出区间 $[9,11]$ 时，扣除中点 10 把该行的失真半径从 11 降到 1。以信号半径 2、未来任务偏置界 11、噪声方差 1 为例，原点球的极小极大决策是零反馈。中心化后的最优权重是 1，最坏均方误差从 169 降到 145。两次决策使用同一个未来任务偏置界。[绝对风险证明](AbsoluteTransfer.lean)

另有一个七频点例说明，探测策略的价值取决于要回答的问题。对于最坏峰值歧义宽度，即便探测点可以随读数改变，任意初始设计都有一个固定补测方案达到同样的最优值。对于平方能量是否小于 40，在给定的两种旧读数下按读数再选一个点，可以判定与任一记录相容的全部设备。预先固定同一个额外频点时，七个候选地址逐个都有反例。[自适应证明](MultiGapAdaptive.lean)

## 观测协议与 U5 风险

使用工作状态、增益和频带固定的目标机参考输入，记录地址 $s_i$ 和扣除理想响应后的 $y_i$。参考和反馈行须共享剖面及单位。每个读数可以来自一次单音测量，或来自多音采集中对应的频点。校准后的反馈为 $y_{\rm fb}-\hat\delta$。被动目标数据的列空间歧义、只给源记录时失真的不可辨识性以及未知变化率时的全测下界，仍由原 M9 见证给出。[Limits.lean](Limits.lean)

U5 在 $y=O\theta+\delta+\varepsilon$、目标 $\langle v,\theta\rangle+b$ 下比较线性反馈和零反馈。3b-I 对有界信号取最坏绝对 MSE，原点球的严格收益条件是 $B^2<\tau=R^2\|Ov\|^2/\|v\|^2$，其中 $R>0,\ v\ne0$。3b-II 对信号先验取平均，对失真和任务偏置取最坏值，比较同一设备上的超额风险。两种风险使用不同的权重。下文给出的闭式逐行权重适用于单位观测增益、逐坐标预测和平方损失求和；一般混合算子 $O$ 下 U5 的任务锥仍保留其算子依赖。未来任务偏置使用单独的界 $T$。要把它也缩为 $L_{\rm new}\|r\|$，需要未来任务本身满足残差尺度上的界。[固定版本 U5 理论 §3](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/research/deconfounded_ssl_and_safe_transfer/THEORY.md) · [U5 Lean 定义与定理 14–18](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/research/deconfounded_ssl_and_safe_transfer/DeconfoundedSafeTransfer.lean)

## 实数区间与复数增益

给定伪度量 $D$、有限非空探测索引、候选 $L\ge0$ 和误差界 $e\ge0$，允许重复测量同一位置。有符号实剖面的包络是

$$
\ell(x)=\max_i\{y_i-e-LD(x,s_i)\},\qquad
u(x)=\min_i\{y_i+e+LD(x,s_i)\}.
$$

存在满足全部约束的实剖面，当且仅当每对读数满足 $|y_i-y_j|\le 2e+L D(s_i,s_j)$。每个相容剖面逐点处于这两个包络之间，而且 $\ell,u$ 各自就是一份同时满足全部读数的剖面。零距离读数必须相差至多 $2e$。其余读数给出候选速率下限 $\max_{D_{ij}>0} (|y_i-y_j|-2e)_+/D_{ij}$，没有正距离对时取零。通过检验说明存在相容剖面，未测频点仍可隐藏更陡的真实变化。[SmoothAndSubGaussian.lean](SmoothAndSubGaussian.lean) · [McShane 延拓](https://doi.org/10.1090/S0002-9904-1934-05978-0)

令 $m_j=(\ell_j+u_j)/2,\ r_j=(u_j-\ell_j)/2$。残差满足 $|\delta_j-m_j|\le r_j$。任何其他中心至少要覆盖相距 $2r_j$ 的两个端点，所需半径至少是 $r_j$。因此中心化后的最坏二范数等于 $\sqrt{\sum_j r_j^2}=\|u-\ell\|_2/2$。取整条上包络即可同时达到。一般有符号区间的原点半径为 $B_j=\max(|\ell_j|,|u_j|)=r_j+|m_j|$，从而 $\|r\|_2\le\|B\|_2$，有一个非零中点即严格。原 M9 幅值满足 $0\le\ell_j\le u_j$，此时 $B_j=u_j$。若允许负数，只取上端点会漏掉可行残差，例如 $[-10,1]$ 的中心半径为 5.5，原点半径为 10。对于 U5 的同一个 $\tau$，当 $\sum r_j^2<\tau\le\sum B_j^2$ 时，中心化恰好多认证了这一段。[CenteredTransfer.lean](CenteredTransfer.lean) · [原幅值能量门](Readout.lean)

复数读数满足 $\|\delta(x)-\delta(z)\|\le LD(x,z)$、$\|y_i-\delta(s_i)\|\le e$。三角不等式逐点给出

$$
 \delta(x)\in K_x=\bigcap_i\overline B_{\mathbb C}(y_i,e+LD(x,s_i)).
$$

每个非空透镜 $K_x$ 存在最小外接圆盘。证明在一个已知可行半径以下，对中心和半径的紧可行集取最小值。扣除该中心即可使用圆盘半径。例中半径 5、中心 $7+2i,13+2i$ 的两个圆盘相交，交集的切比雪夫中心为 $10+2i$，半径为 4。上下两个相距 8 的交点给出下界。逐行最坏风险在**外接圆盘的直积**上精确达到；透镜的形状及不同频点的耦合可能进一步降低真实风险。实数的成对相容性等价式没有在这里外推到复平面。[CenteredTransfer.lean](CenteredTransfer.lean) · [离散数值核对](verification.json)

## 最优权重、最坏风险与严格门限

以已知锚点为坐标原点，用 $w\in[0,1]$ 加权基线已扣除的目标反馈。设每行噪声方差 $V\ge0$，噪声零均值且满足风险分解所需的不相关条件。使用复数时，平方误差取模平方。实数符号和复平面相位都允许对手选择最坏方向。

**U5 3b-I 的逐行绝对风险。** 信号半径为 $R$、校准残差半径为 $r$、未来任务偏置界为 $T$。它们的最坏偏置方向可对齐，真实角点 $(-R,r,-T)$ 对每行同时达到

$$
 F(w)=((1-w)R+wr+T)^2+Vw^2=C-2Dw+Aw^2,\qquad
 C=(R+T)^2,\quad D=(R+T)(R-r),\quad A=(R-r)^2+V .
$$

最优权重在 $D\le0$ 时为 0，在 $0<D$ 且 $A\le D$ 时为 1，其余情形为 $D/A$。对应的最小 MSE 分别为 $C,\ C-2D+A,\ C-D^2/A$。共享权重时先把所有行的 $A,D,C$ 分别求和再使用公式，严格收益当且仅当 $\sum D_j>0$。逐行加权时逐行取极小值再求和，严格收益当且仅当某一行的 $D_j>0$。零曲率也在分支定义内。[AbsoluteTransfer.lean](AbsoluteTransfer.lean)

**U5 3b-II 的先验平均风险。** 把信号半径换成中心信号的二阶矩 $a$。对手仍可选校准残差和未来任务偏置的相反方向。真实最坏 MSE 和相对于同一偏置的最坏超额 MSE 分别为 $F(w)$ 和 $F(w)-F(0)$，其中

$$
 F(w)=a(1-w)^2+Vw^2+(wr+T)^2,\quad
 C=a+T^2,\quad A=a+V+r^2,\quad D=a-rT .
$$

此处 $D\le A$，所以 $w_*=(D)_+/A$，$F_*=C-(D)_+^2/A$。当 $A=0$ 时取 $w_*=0$，收益为零。共享权重和逐行权重分别使用 $\sum_jD_j>0$ 和 $\exists j,\ D_j>0$ 的严格门限。单行取 $a=12,T=11,[\ell,u]=[9,11]$，原点模型的 $D=-109$，中心模型的 $D=1$。这个例子保持了未来偏置界。若有独立依据取 $T=L_{\rm new}r$，则单行门限化为 $a>L_{\rm new}r^2$。[CenteredTransfer.lean](CenteredTransfer.lean)

**同一任务由多行共同预测。** 设 $a_j$ 是观测算子的行向量。实 Hilbert 空间中绝对风险的最坏偏置为
$R\|\sum_j w_j a_j-v\|+\sum_jr_j|w_j|+T$。允许正负权重时，存在严格收益当且仅当某一行满足 $R|\langle a_j,v\rangle|>r_j\|v\|$；权重限于 $[0,1]$ 时去掉内积外的绝对值即可。例如，单位观测、任务仅取第一行、$R=2,r=(1,20),T=0$、单位噪声方差。半径平方 401 的外接球超过阈值 4，但取第一行反馈可把绝对 MSE 从 4 降至 2。[AbsoluteCone.lean](AbsoluteCone.lean)

在先验平均模型中，若 $S$ 为对称半正定观测协方差，$g$ 为目标互协方差，且 $0\le w_j\le1$，则同一任务偏置下最坏超额风险为
$$
 E(w)=w^\top(S+rr^\top)w-2(g-Tr)^\top w.
$$
存在严格收益当且仅当某个 $g_j>Tr_j$。设 $H=S+rr^\top,d=g-Tr$。在立方体的每个面上，将固定坐标代入 $(Hw)_j=d_j$ 求自由坐标。可行解在下边界须有 $(Hw-d)_j\ge0$，在上边界须有 $(Hw-d)_j\le0$。这个检验也适用于奇异协方差。数值例取 $S_{11}=S_{22}=2,S_{12}=S_{21}=1,\ g=(4,7),r=(1,2),T=1$，最优权重为 $(1/3,2/3)$，最坏超额风险为 $-13/3$。以上固定 $T$ 的精确值针对给定的联合不确定集合。若真实目标偏置还耦合于原始失真，精确性取决于同一最坏角点能否达到该偏置界；单独的上界仍可用于认证。[CoupledReadout.lean](CoupledReadout.lean)

## 保留旧测点后的自适应最优性

整数频带的模型为 $X=\{0,\ldots,H\}$，幅值非负，相邻变化不超过一格，读数误差不超过 $e$。对宽度目标 $W=2e+r$，设旧测点包含两端，间隙为 $g_1,\ldots,g_m$。即使允许每一步读取结果后再选下一个点、重测或提前停止，足够且必要的最少补测数为

$$
 k_{\min}(r)=\sum_i\left\lfloor\frac{(g_i-1)_+}{2r+1}\right\rfloor .
$$

在全部旧点和新点都答 $e$ 的实际交互路径上，平坦的零剖面和 $2e+\operatorname{dist}(x,\text{已访问点})$ 可产生相同记录。宽度保证因此迫使这一路径覆盖整个频带。把新增点按原间隙归属后逐隙计数得到下界。在每个间隙安排相应数量的固定探测点使子间隙长度不超过 $2r+1$，达到下界。结论包括不等长间隙、任意初始读数产生的策略分支和零补测。[MultiGapAdaptive.lean](MultiGapAdaptive.lean) · [Refinement.lean](Refinement.lean) · [Adaptive.lean](Adaptive.lean)

**能量决策的分离例。** 取 $H=6,e=0,\ Q=\sum_{x=0}^6d(x)^2$。旧点 $0,2,4,6$ 的读数为 $(3,3,1,1)$ 或其逆序。中点 3 的值必为 2。高读数一侧的未测值 $h\in\{2,3,4\}$，另一侧 $c\in\{0,1,2\}$，全部九种组合均合法。$Q=24+h^2+c^2$，故 $Q<40$ 等价于 $h\le3$。适应性来自先读旧记录，再决定测 1 还是 5。若预先固定任意一个地址，总可选到它没有测到 $h$ 的分支，取 $c=0,h=3$ 或 4，全部可见读数相同，能量为 33 或 40。此处的比较单位是**四份相同位置的旧读数之后，一次额外探测**。[MultiGapAdaptive.lean](MultiGapAdaptive.lean)

| 额外测点 | 探测后高侧、低侧的值区间宽度 | 最坏剩余能量宽度 |
|---|---:|---:|
| 高侧 | 0，2 | 4 |
| 低侧 | 2，0 | 12 |
| 其余五点 | 2，2 | 16 |

所以在本例中按最大能量缩减贪心是唯一最优的一步。更一般地，独立非负区间、一次精确探测揭示一个坐标、能量可加时，探测 $j$ 确定消去 $u_j^2-\ell_j^2$ 的能量歧义。取最大的 $k$ 项达到全局最优，近似比为 1。对于相互耦合的 Lipschitz 纤维、带噪补测或其他门限，贪心收益需要按相应的条件纤维重新计算。中心半径平方、原点能量跨度和是否跨过阈值是三个不同目标；上例高低两侧半径相同，只有能量跨度刻画出优先级。[MultiGapAdaptive.lean](MultiGapAdaptive.lean)

## 概率安全与二阶光滑性

令 $n\ge1$，第 $i$ 次读数误差 $\xi_i=y_i-\delta(s_i)$ 满足真实概率测度下的矩母函数界 $\mathbb E e^{t\xi_i}\le e^{ct^2/2}$，$c=\sigma^2>0$。对 $0<\alpha\le1$ 取

$$
 e_\alpha=\sqrt{2c\log(2n/\alpha)} .
$$

对正负尾各用一次 Chernoff 界，再对探测索引求并，得到 $\Pr(\exists i:|\xi_i|>e_\alpha)\le\alpha$。这个证明允许误差之间相关。在补事件上，实包络同时夹住**全部**频点，因此校准后可根据整份记录选择反馈行与权重。若实际风险为 $A+(\sum_j w_j(\delta_j-m_j)-b)^2,\ |b|\le T$，使用证书 $A+(\sum_j|w_j|r_j+T)^2$。证明直接限制“证书严格低于基线，但真实风险达到或超过基线”事件的概率。它给出无条件的误认证率上界，未将其解释成给定通过后的条件概率。测量位置固定；任意可选停止时间的保证还需要相应的序贯概率模型。[SmoothAndSubGaussian.lean](SmoothAndSubGaussian.lean)

当 $c=0$ 时，零方差代理的矩母函数条件保证每个误差几乎处处为零；有限个探测可同时使用 $e=0$。[SmoothAndSubGaussian.lean](SmoothAndSubGaussian.lean)

在等间隔网格上另知 $|\Delta^2 f|\le\kappa$ 时，设长为 $n$ 的间隙两端各与参考直线相差至多 $e$。内点 $t$ 到该线的偏差至多 $e+\kappa t(n-t)/2$，证明使用离散凸序列的最大值原理。三点情形可直接把中间频点的原包络与 $[(y_0+y_2)/2-e-\kappa/2,\ (y_0+y_2)/2+e+\kappa/2]$ 相交。适用的 $\kappa$ 和 $L$ 都是设备假设。[SmoothAndSubGaussian.lean](SmoothAndSubGaussian.lean)

## 复现

2026-12-03，GitHub Actions 在 Ubuntu 24.04 上完成提交 `5d97dee06a42cf6554e8747185c7a2620d4cfef0` 的验证。16 个模块全部在警告视为错误的条件下编译，并通过 `leanchecker -v` 重放。162 个公开定理和引理通过公理审计，Python 独立重算与数值归档一致。本目录的两份证据文件来自该次运行上传的制品。[通过的云端运行](https://github.com/20171806011/EM-FloatFormer/actions/runs/47001104915) · [编译和重放原始输出](LEAN_CHECK.txt) · [数值与逐模块计数](verification.json)

本目录从 `c945b0f2dcf2597abccf47e4ab7f4f23dd7c3104` 的十个模块继续。原有读数、可达幅值端点、固定设计及原五频点决策例均进入同一次核验。[Envelope](Envelope.lean) · [Fiber](Fiber.lean) · [Grid](Grid.lean) · [Bridge](Bridge.lean) · [Readout](Readout.lean) · [GateExample](GateExample.lean) · [Statistical](Statistical.lean)

推送到 `research/dec03-m9-closure` 或手动触发工作流，会在 GitHub 托管的 Ubuntu 24.04 上核验本目录。工作流安装 Lean 4.36.0，检出 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，按源码中的直接导入下载预编译依赖。[工作流](../../.github/workflows/dec03-m9-lean-ci.yml)

运行器用 `python3 -B verify.py` 重新枚举数值例，用 `python3 -B check.py --record` 按依赖顺序在空临时目录编译每个模块。编译启用 `-DwarningAsError=true`，公开定理的 `#print axioms` 输出须属于 `propext`、`Classical.choice`、`Quot.sound`。随后逐个调用 `leanchecker -v` 重放本项目声明。工作流上传 `m9-verification`，包含编译与重放记录、数值和模块清单、运行链接及被验证的提交。[check.py](check.py) · [LEAN_CHECK.txt](LEAN_CHECK.txt)

独立的标准库 Python 枚举包括 25,000 份整数读数记录、累计 292,160 个相容世界、16,383 个定点设计和 9,841 对嵌套设计。扩展核对包括 4,650 份带符号记录与参数组合、两份七频点记录的全部合法剖面、绝对风险与先验风险的有限角点比较、二阶插值和一个可精确求和的亚高斯例子。最后一例取三个探测、$c=1,\alpha=0.1$，联合越界概率为 $29701/1000000$。这些数值来自数学模型，本目录没有采集新的 RF 硬件数据。[verify.py](verify.py) · [verification.json](verification.json)
