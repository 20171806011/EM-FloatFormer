# 少测多少个入口，还能保证同一台控制器接得住？

**Sharp approximate test orders for a shared update.** A finite controller has
\(W\) writable names at every clock tick. Suppose a replacement passes every
simultaneous test of \(k\) entrances that the reference can pass. With only
two normalized scores, deterministic worst-case substitution error is
\(\Theta(1/k)\); with a free public precommitment it is
\(\Theta((W-k)/(Wk^2))\), for every \(1\le k<W\). Keeping the expected charge threshold exact changes the worst-case public rate to
\(\Theta((W-k)/(Wk))\). At \(k=W\) all vanish.
Matching lower bounds use one binary prediction target, a real action charge
in a normalized model and optional sensing. They apply to **all** replacement
controllers, not just selections of reference rows.

## 结论

在[共享更新定理](https://github.com/20171806011/EM-FloatFormer/tree/d293209b3259a27d87943da6a7e2c9efec58b38b/research/causal-shared-update)中，\(W\) 个入口的联合测试足以鉴别能否共用一个后缀，最坏不能少。这次问的是：如果只测 \(k<W\) 个入口，想容忍一点误差，剩下多少风险？

令 \(G\) 是参照，\(F\) 是替代设备。两者每拍都有 **\(W\) 个名字**；\(k\) 是一起测试多少个入口，不是给机器的名字数。假定 \(G\) 能通过的每个 \(k\) 阶阈值测试，\(F\) 也能通过。下表是恢复全部入口保证时，给各归一化分量共同加上的最小松弛之**最坏值** \(E(W,k)\)。只比较两个分量，例中就是预测错误率和期望能耗。公共预混指试验前抽一份独立随机表，所有拍免费读，记忆上限逐次满足。

| \(1\le k<W\) | 任何设备的上界 | 某对有限设备的下界 |
|---|---:|---:|
| 确定性 | \(1/k\) | \(1/(1120k)\) |
| 免费公开预混 | \(100(W-k)/(Wk^2)\) | \((W-k)/(2240Wk^2)\) |

上界也可截在 1；\(k\ge W\) 时精确误差为零。常数未求最优。结论比“低秩有用”更具体：

- **没有隐藏题号。** 反例的计分目标始终是同一个二元 \(T\)，连同动作费用也只有两列。不需要给每个入口另设一个独立任务。不同入口的风险与费用门槛迫使控制器保留不同的补测反应。
- **不是挑几条代表曲线就结束。** 构造返回一套已安装的共同后缀及合法写入改道；下界允许对方重新生成任意控制表。靠近满阶时，公开预混额外得到因子 \((W-k)/W\)。只漏一行，其最坏误差阶从确定性的 \(W^{-1}\) 降至 \(W^{-3}\)。
- **高维也可压。** 若每张待替换整表含费用、含全部可审计隐状态的行在上确界范数下距仿射秩 \(r\) 的表至多 \(\eta\)，确定性误差至多 \(2\eta+O_r(k^{-1/r})\)（\(r\ge1\)）；公开预混至多 \(\frac{W-k}{W}(O(\eta)+O_r(k^{-2/(r-1)}))\)（\(r\ge2\)）。秩 1 的线段端点插值只在公开预混、\(k\ge2\) 时使用。这里不主张所有高秩指数都紧。
- **费用并非免费松动。** 表中松弛同时作用于两列。若只松弛风险、严格保住期望费用，确定性阶不变，但公开预混的最坏误差变成 \(\Theta((W-k)/(Wk))\)。下界沿用同一套信号核，只把地址间费差改为几何阶梯，追加费也变小。有共同的严格便宜后备、费用余量一致为正时，公开构造仍可保住较好的平方速率。

## 读法

1. [接口、公共种子、全局重定向及预算](INTERFACE.md)
2. [由核计算方向空间；高维球网和二维尖锐上界](RANK.md)
3. [所有 \(W,k\) 的匹配下界：定价、观测、更新槽缺口](SENSOR.md)
4. [最小算例](TINY.md)：\(W=2,k=1\) 时确定性误差 \(1/64\)，公开 \(3/272\)，若费用严格不增则公开需风险松弛 \(3/256\)。
5. [费用严格不增：公开误差最坏阶的上下界](STRICT.md)
6. [核验范围](VERIFY.md) · [Lean](Ranked.lean) · [整数与有理数交叉检查](exact.py) · [CPU 结果](records/exact.json) · [清单](SHA256SUMS)

这是固定损失口径、有限时域、公开时钟、单向切口和任意重写的模型。费用按实际动作发生，不是芯片功耗实测；均值预算不是逐路径限额。公开预混不是私有新币。没有给任意物理系统的普适资源公式，也不把经典凸体逼近的指数据为新结果。
