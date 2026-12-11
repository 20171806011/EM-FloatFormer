# Fourth-round frozen model and comparison

The public-to-autonomous experiment is the same rotation and the same record sequence across all A/B/C results. Original Round 3 before errata remains pinned; the independent finite holdout is not used in the asymptotic bounds.

## 1　主代理冻结 MODEL、符号和资源

取固定已知时域 $T$，$u_t\in[0,1]$ 可任意组合。物理状态和目标为

$$
X_0=0,\qquad X_t=R X_{t-1}+e_1u_t,\qquad
R=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix},\qquad
Z=X_T/T .
$$

一次只输入一个实数。控制器不直接观察 $X_t$。所有输入消失且最后一次写入完成后，外界发出终止符并给出 $j\in\{1,2\}$。后选者凭末状态和 $j$ 选择 $a\in\{e_1,e_2\}$，取得至多一次读数 $r=a^\top Z+\xi$，$|\xi|\le\sigma$，估计 $Z_j$。允许跳过。对每条输入、每个问题和每个闭噪声端点均需满足绝对误差 $\le\varepsilon$。只考虑确定性自由写入，单步精确运算和只读程序表不收费。无共用随机带、重读、数据相关延迟或跨步工作区。

- 公开时钟有 $m_t=f_t(m_{t-1},u_t)$，状态数按各加载层可达标签数的最大值收费，记最优值为 $W_{\rm pub}$。
- 自主时钟只有 $m_t=f(m_{t-1},u_t)$。函数和初态可依赖 $T,\sigma,\varepsilon,R$，但运行中不见步号、剩余长度或外部相位。终止符不允许补写。状态数按 $t=0,\ldots,T$ 所有可达物理标签的并集收费，记最优值为 $W_{\rm aut}$。不同时间复用同一标签时，对每个共同输入必须执行完全相同的更新。

固定 $\theta=\arg(3+4i)$。令 $q$ 遍历满足 $\|q\theta/\pi\|_{\mathbb R/\mathbb Z}<\|d\theta/\pi\|_{\mathbb R/\mathbb Z}$ 对所有 $1\le d<q$ 成立的记录分母。主序列为

$$
T=2q,\qquad \sigma=T^{-1/2},\qquad \varepsilon=T^{-3/2}.
$$

所有渐近断言注明是否对全部充分大的记录分母成立。筛选另一个无界子序列时，原命题的状态不得更改。数值样本用有理矩阵幂、整数比较或经认证区间运算处理严格阈值及角度次序。


Inputs, worst-case closed sensor noise and free writes are identical for the two clocks. No transient program accumulator survives a load. Main-sequence rates are uniform on all sufficiently large strict record denominators unless explicitly labelled as a further subsequence. The initial state is charged. No-read and finite periodic systems are separate negative controls.

