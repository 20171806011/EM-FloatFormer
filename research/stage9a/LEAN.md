# Lean 4 核验范围

`SharedRouting.lean` 使用 Lean 4.36.0 自带的 `Init`。每一行代表可缓存的旧观测，每个码字代表揭题前就已定义的一整张选窗表。输入效用表时，已按题目概率对各题效用求和。行权重和效用取有理数，行权重仅在比较两个期望大小时要求非负。

| 声明 | 机器核验的结论 |
|---|---|
| `winnerMember`、`winnerDominates`、`optimalSharedEncoder` | 任意非空有限码本上，逐行比较所得码字属于码本。任何合法编码器在每行和非负加权总效用上都无法取得更高分。 |
| `codebookMonotone` | 将全部原码字保留下来并扩充码本，最优期望效用单调。 |
| `codewordMarginal` | 固定原码本，追加指定码字的精确增益等于逐行正部超额的加权和。重新设计整套码本的最优位宽曲线由书面推导给出。 |
| `oracleWordRegret` | 对任一行，逐坐标最优符号与给定码字的中心化带符号总分之差，恰为双倍的按优势绝对值加权的选错代价。零优势坐标贡献零。 |
| `antipodalFibreZero` | 在同一旧观测的有限条件纤维内，成对枚举同质量、反号效用的状态，条件均值的分子为零。 |
| `relativeUnitRotation` | 任意有理复数采样对共同乘以有理单位圆元素后，其共轭乘积的实部与虚部均保持。 |
| `binaryPilotReliability` | 将两个独立翻转的奇校验概率代入有符号可靠度，可得两个可靠度的乘积。 |

Haar 测度下的消去、复高斯似然与贝塞尔积分，以及一般可积随机效用的外层码本优化见书面证明。相干度估计、实录的同步及物理效用由实验检验。

在本目录运行 `python check_lean.py`。脚本重新编译 `SharedRouting.lean`，启用 `-DwarningAsError=true`，核对每条公开定理均有公理输出，并逐项检查公理是否属于 `propext`、`Classical.choice` 和 `Quot.sound`。核验记录在 `results/lean.json`。
