# Frozen Round 3 contract

Pinned comparison: `1e719c5b46351532719b1b503222a8a9a08e72fb`. The primary theorem concerns the exact real-input model below; a separately committed finite holdout is not an asymptotic test. The four protocol names always refer to the timing/menu in the table, even when a fixed sensor is also evaluated.

### 核心模型

取已知有限时域 $T\ge2$，$X_0=0$。每步只输入一个任意实数 $u_t\in[0,1]$，每条输入序列都合法。物理系统与最终目标为

$$
X_t=R X_{t-1}+e_1u_t,\qquad
R=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix},\qquad
Z=\frac{X_T}{T}=\frac1T\sum_{t=1}^T R^{T-t}e_1u_t .
$$

$e_1,e_2$ 是坐标单位向量。控制器只看当前输入和旧标签，不能直接看 $X_t$。加载结束后，外界才提出 $q\in\{1,2\}$，要求估计 $Z_q$。允许的一次补测为

$$
r=a^\top Z+\xi,\qquad a\in\{e_1,e_2\},\qquad |\xi|\le\sigma .
$$

传感器读的是同一个最终物理状态，噪声集合含端点。主问题要求确定性策略对所有输入、问题及合法噪声满足绝对误差至多 $\varepsilon$。传感器读数只能在最终回答阶段使用。任意两个相邻输入在最终坐标系下的方向均线性无关，单步可取增量却只有一条线段。必须证明如何在不放松原计算要求的前提下使用分块。

| 协议 | 选择规则 |
|---|---|
| 无读 | 最后只看标签和问题。 |
| 互补读 | 询问坐标 1 只能补读 2，反之亦然。 |
| 预选 | 输入已离开后，仅由末标签决定传感器，随后才得知问题。不能通过选择动作另外保存历史。 |
| 后选 | 由末标签和问题共同决定传感器，可读被问坐标或另一坐标。 |

每个协议允许跳过补测，所有读数统一在问题揭示后返回。另列“加载前就固定同一传感器”的弱对照，禁止混入预选。记最小峰值状态数为 $W_0,W_{\rm comp},W_{\rm pre},W_{\rm post}$。分别报告状态数和向上取整的比特数。报告预选相对后选的代价

$$
\Delta B=\lceil\log_2 W_{\rm pre}\rceil-\lceil\log_2 W_{\rm post}\rceil .
$$

### 同时保留时钟的两种口径

1. **公开时钟**允许 $m_t=f_t(m_{t-1},u_t)$，主表先用恒定宽度，再允许逐层上限 $W_t$。同一层的状态可共享一份任意联合编码。
2. **自主更新**要求 $m_t=f(m_{t-1},u_t)$，固定初态，$T$ 可预知但当前步号不公开。仅在最后收到终止符和问题。计所有加载层可达物理状态的并集。相位、掩码、计数器和保留的随机种子都占状态。若只能通过把层号存进状态模拟公开时钟，明确写出开销，并研究它是否必要。

两种口径均先允许自由写入。写入图和每步至多一位翻转作为后续压力测试。另报单步实数运算、表规模和临时空间是否收费。相同全历史控制器按已知动力学能精确求出 $Z$。这里的核心困难是有限记忆。若另加隐藏过程噪声，必须重新计算全历史参考风险。


## Additional conventions

During the two-step or longer real stream no query, sensor receipt or terminal oracle is visible. The public width is the maximum label alphabet cardinality across loading cuts; the stationary width counts the union of physical states. Free computation and real input evaluation within a transition are permitted, but cannot persist beyond the transition. Do not charge the analyst's reachable sets to controller memory or treat state count as an energy measurement. Endpoints of noise and error balls are closed. All outputs must be correct for every query. Error in the main theorem is the worst absolute coordinate error. State prefix restrictions for lower bounds must consist of legitimate input words. Compare uniform absolute constants only inside the proved parameter domain; label the probabilistic extension and finite enumerations as separate models.

