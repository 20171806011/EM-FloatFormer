# 从“平均不多花”到“每次都付得起”

**Hard caps and tail-preserving substitution for finite sensing controllers.**
For one risk score and one pathwise charge cap, exact agreement through
\(k<W\) simultaneous entrances guarantees worst-case excess risk of order
\(1/k\) deterministically, or \((1-k/W)/k\) with independent public
precommitment. A fixed-tariff family additionally has a sharp crossover in
the allowed overrun probability, even with the original mean charge enforced.
This crossover is for that family, not a universal law for all cost profiles.

## 一个问题，两层结果

入口是同一台机器在切口处可能遇到的不同要求。\(W\) 是每拍可用的记忆名字数，\(k\) 是同时测几个入口。**不是**把机器从 \(W\) 名缩成 \(k\) 名。若参照 \(G\) 能通过的全部 \(k\) 阶测试，另一台 \(F\) 都能通过，那么有多少风险保证能传给**所有**入口？

1. **任意有限设备，标量风险与一条逐路径硬预算。** 每个入口可有不同上限，风险取均值，支出则在每个有正概率的种子和路径上都不能超。这一口径不另加均费要求。令 \(\rho=1-k/W\)，\(1\le k<W\)。恢复全部测试所需的最坏风险松弛满足：

   | 控制器 | 下界 | 上界 |
   |---|---:|---:|
   | 确定性 | \(1/(1024k)\) | \(1/k\) |
   | 试验前免费公开抽签 | \(\rho/(1024k)\) | \(4\rho/k\) |

   可把平凡上界截在 1。若 \(k\ge W\)，精确替代即可。公开抽签可以随机决定照顾哪些名字，但**不能用概率很小的超支凑出硬门槛**。

2. **同一个严格带噪设备族，保留期望费用，再给超支概率一点余地。** 沿用[低阶替代包的基础收费](https://github.com/20171806011/EM-FloatFormer/blob/57447aa3ccb50856714c1e5eaea0bda37dd72849/research/causal-rank-order/SENSOR.md)，不改用几何级差，不因容差改变物理核。令 \(x=\rho/k\)，公开预混，允许每个入口独立审计的超支概率多 \(\delta\ge0\)。无论只验该入口原本必守的一条上限，还是要求同一台机器同时保持所有支出上尾，风险松弛在常数意义上都是
   \[
      \boxed{\displaystyle \Phi(W,k,\delta)=
      \frac{x}{1+\min(\delta/x,k)}.}
   \]
   当 \(\delta\le x\) 时为 \(x\) 阶；当 \(x\le\delta\le\rho\) 时为 \(x^2/\delta\) 阶；\(\delta\ge\rho\) 后为 \(x/k\) 阶。两个口径的数值不必处处相等。两者的通用比较方向、此族上下界及无均费反例见正文。

只漏最高一阶 \(k=W-1\) 时，在这对设备上，严格不超时的额外错判为 \(W^{-2}\) 阶。允许 \(W^{-1}\) 量级的超支概率而仍保持均费，额外错判可降至 \(W^{-3}\) 阶。这里预算按**实际发生的动作**计，不是实时账单或硬件实测。一个审计条件被数学上放宽，不等于实际运行得到了放宽授权。

## 最小可复算点

\(W=2,k=1\)，两个地址，第二拍只有停或买。保持原均费时，准确额外风险为
\[
 \max\{3/256,\ 1/80-\delta/16\}.
\]
只需把允许超支率从 0 增至 \(1/80\) 就达到仅看严格均费时的水平。反过来，去掉均费约束，\(\delta=1/10\) 时只查一条原始上限给 \(1/160\)，同时查所有门槛则须 \(3/320\)。

另有一组可实装的反例，逐入口错误率、平均费用、买入率、真值和回答的联合分布全同，甚至抹去入口后的整份后缀轨迹分布也相同。接到相同预算前缀，第一入口的超支概率却是 0 对 \(1/8\)。**这只是诊断**；新结果是替代误差阶、连续过渡及最小例的三条精确曲线，不是再次把“边际不能代替联合”当作定理。

## 阅读顺序

- [MODEL.md](MODEL.md)：类型、时序、支持路径、抽签、如何接到前缀及硬预算上界。
- [LOWER.md](LOWER.md)：同一物理族、槽位缺口、不可改写的硬预算代价、稀有超支的二阶约束。
- [UPPER.md](UPPER.md)：只替换已付费名字的显式控制器；全上尾同时成立。
- [TWO.md](TWO.md)：所有两名程序的定价证书、精确最优混合、相同未分型账单反例。
- [核验与范围](VERIFY.md) · [Lean](Tails.lean) · [CPU](exact.py) · [精确输出](records/exact.json) · [清单](SHA256SUMS)

本包研究的是有限、固定时钟、一次穿过切口、无写距限制的控制器。不是任意系统的通用尾律，不是现实计费系统的安全认证。
