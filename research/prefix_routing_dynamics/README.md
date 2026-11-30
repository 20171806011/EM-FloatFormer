# 非交换递归中的物理记忆擦除、前缀路由与末端读出

Stage 8B 提出了两个不同的问题：一次残差为什么能同时损伤文本和物理读出？给宿主写入波形是否有独立于末端读头的价值？本目录给出显式构造、充要判据和可复算的资源界。定理适用于所列模型和接口；4B checkpoint 的因果归因仍需干预实验。

## 冻结证据

| 4B 原始指标 | 数值 | 可支持的判断 |
|---|---:|---|
| S0 → S3 末层 16 态准确率 | 53.90625% → 35.7421875% | 下降 18.164 个百分点 |
| S3 纯文本平均下一词 NLL 增量 | +2.063154 nat | 对观测语料的指标；模型间序列 KL 需要两个预测分布 |
| S2 状态 NLL | 0.7963 | 优于指定 L8_last_soft 的 0.9476；同轮选出的另一单抽头与读头为 0.6945 |
| S2 状态准确率、宿主文本漂移 | 73.4375%、0 nat | 零漂移来自宿主前向和文本头冻结 |

原始 JSON 将此次宿主精度记为 BF16，量化选层定理是对有限精度主干的另行建模。S3 在 4B 报告中的有效位置是 L8→L24。JSON 的 arm 标识沿用了 L16_to_L48 命名。[实验报告](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/REPORT.md) · [4B 原始 JSON](https://github.com/20171806011/EM-FloatFormer/blob/81719112d67af7c141a32973c1b160ad588e1182/research/stage8_experiments/stage8b/results/stage8b2_4b_results.json) · [开放问题 10、11、19、M6](https://github.com/20171806011/EM-FloatFormer/blob/7c3cf9f47e5aba3cfc2d1ca979077a278547e663/docs/OPEN_QUESTIONS.md) · [已有的 T11.1–T11.3](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M6_M7_T11_HOST_FRONTIER.md)

## 定理与证据

| 问题 | 精确结论 | 证明 |
|---|---|---|
| 全序列扰动 | 精确有限差和一阶式保留右乘次序。对共享参数方向、任意 token 方向分别给出增益充要判据 | [DYNAMICS.md](DYNAMICS.md) |
| 窗口稳定性 | 用传输后的键构造耗散矩阵 $W$。任意窗口内的能量损失得到逐步精确分解；固定长度窗口上 $W$ 一致正定，当且仅当齐次传播一致指数稳定 | [WINDOW_TEST.md](WINDOW_TEST.md) |
| 非交换双输 | 同一秩一扰动使文本序列 KL 正比于完整三步块数，物理 SNR 比值按二步块数指数下降。基线与扰动后每步谱范数均为 1 | [DYNAMICS.md](DYNAMICS.md) |
| 随机旋转与存活 | 定理 A 给出带符号正交基的平均漂移、单步改善的精确 Beta 概率和逐步重新抽样时的行能量集中界。重复同一投影时，任意长后缀仍只有一次擦除 | [INEVITABILITY.md](INEVITABILITY.md) |
| 同一梯度步能否双输 | 定理 B 构造初始 MSE、梯度和首步完全相同的非门控臂 U 和前缀门控臂 G。越过阈值后，U 的物理和文本指标同时恶化，G 的物理读出改善且文本 KL 为零。式 (4) 给出全序列共享一个随机方向时逃过物理恶化的概率 | [INEVITABILITY.md](INEVITABILITY.md) |
| 读出可重放性 | 目标在终端观测的每个原像上取同值，当且仅当存在精确读头。参数界另由可读的双线性分解给出；整项统计观测的参数无关随机模拟给出 Fisher 与 Bayes 支配 | [SEPARATION.md](SEPARATION.md) |
| 题序通信 | 有序 $AB/BA$ 分别读出相反符号。末端即使持有完整波形摘要，也需 $n[1-h_2(p)]$ 个题序比特才能达到错误率 $p$ | [SEPARATION.md](SEPARATION.md) |
| 波形通信 | 末端即使持有完整题目，只要冻结宿主不传物理信息，一次连续浅层摘要在一致误差小于 1 时仍需至少 $n$ 维。前缀仅需每步跨层传一个标量，并占用 $2n$ 个宿主状态单元 | [PREFIX_WIDTH.md](PREFIX_WIDTH.md) |
| 有信息、缺运算 | 二维状态以 $4n$ 个冻结微步、$O(1)$ 个新增参数求带符号复合，分类间隔恒为 $1/2$。相同查询无损打包在一个实数中时，固定深度 $D$ 的无权重共享 ReLU 读头需要 $\Omega(2^{n/D})$ 宽度 | [HEAD_DEPTH.md](HEAD_DEPTH.md) |
| 样本复杂度 | 独立均匀抽取信道、未知逐信道符号约定下，两个模型均能表达真值。II 用 1 个无噪声标签，III 用 $m$ 个标签后的精确极小极大期望错误率为 $(1-1/n)^m/2$ | [SEPARATION.md](SEPARATION.md) |
| 量化与层位 | 在明确的条件二阶噪声模型下，外层选层对，内层在所有题共享的秩约束上优化可解释方差。两投影例的最优位置在乘性噪声方差 $v=1$ 翻转 | [QUANTIZATION.md](QUANTIZATION.md) |

这里的谱现象是一个物理子空间上的乘积增益变小。齐次状态差无法在这些单步收缩下爆炸。原设定若只匹配可训练参数数目，允许终端读头保留完整前缀和查询、无限复用冻结算子，就无法推出普遍的严格分离。必须分别计量摘要位宽、状态、读头深度和序列工作量。两边的信息都充分时，差异仍可来自处理给定信息的计算代价。

## CPU 与形式化复现

主脚本用固定随机种子复算全部结果，`--check` 与已存 JSON 逐字段比较，省略此参数会重新生成 `results.json`。球面概率用标准库按维数递推计算，采样使用 NumPy。第二个脚本穷举波形和题序，给末端读头完整题目。

~~~sh
python -m pip install numpy
python research/prefix_routing_dynamics/verify.py --check
python research/prefix_routing_dynamics/full_query.py
~~~

在安装了固定版本 Mathlib 的工程根目录执行下列命令，最后的路径指向本仓库的文件。CI 配置固定了 Mathlib 提交和所需缓存路径。

~~~sh
lake env lean -DwarningAsError=true /absolute/path/to/EM-FloatFormer/research/prefix_routing_dynamics/Routing.lean
~~~

| 合成对照 | 结果 |
|---|---|
| 四轮，物理问题 8 步、纯文本另计 12 步 | 基线 SNR 2.814750，未门控 0.028211；文本序列 KL 0.017926 nat，前缀门控 KL 为零 |
| 静态坐标选择，24 个留出样本 | II 和 III 均为 100% |
| 6 信道、384 个留出组合，各拟合一个标量 | II 为 100%；题序被末态丢弃时，III 的最优准确率为 50%；将完整题序交给 III 后恢复为 100% |
| 完整题目、3 个波形符号 | 216 个有符号和的最大误差为 $1.332\times10^{-15}$；单坐标题上 II 为 24/24，穷举 256 个一比特浅层编码器得到 III 最优 18/24，完整浅层缓存恢复 24/24 |
| 无损标量题码，14 条指令 | 穷举 16,384 个词，物理读数相对目标的最大误差为 $1.665\times10^{-15}$；按码值排序后至少有 8,192 对不重叠的异号相邻样本 |
| 4 个未知信道约定，6 个独立标签 | II 期望错误率 0，III 为 0.0889892578125 |
| A2，单步改善概率（公式 / 131,072 次抽样） | 低擦除区边缘为 0.682688 / 0.684479（极限 0.682689），小重叠 $d=64,\ c=0.0025$ 时为 0.022116 / 0.021477。边缘处的正平均漂移仅 $7.63\times10^{-12}$，其符号由 A1 确定，本次数值抽样无法分辨 |
| A3，96 步逐次重新抽取方向，4,096 条轨迹 | $R_0=0.795455$，扰动能量相对基线的中位比值为 0.003517。持平或改善的观测次数为 0，式 (2) 的概率上界为 $6.94\times10^{-7}$ |
| B，学习率 0.0025，键映射斜率 4 | 两臂梯度均为 −0.5，首步均为 0.00125。U 的 SNR 在第 49、50 块分别为 1.00004847、0.99999847，基线为 1，G 为 1.00250156。每个完整文本周期的 U / G 序列 KL 增量为 $3.12492\times10^{-6}$ / 0 nat |
| 式 (4)，每条序列只抽一个方向，$d=64$ | 4,096 块的双输概率为 0.384921，65,536 次抽样得 0.383942。262,144 块的公式值为 0.913773，抽样得 0.912674 |

[Python](verify.py) · [完整题目对照](full_query.py) · [原始输出](results.json) · [Lean 核](Routing.lean) · [核验工作流](../../.github/workflows/prefix-routing.yml)

**Lean 4.36.0 的 22 条公开定理。** 本轮在固定的 Mathlib 提交上将警告视为错误，逐条输出公理依赖。旧版主实验的 101 个数值字段曾在 Windows 和 Linux 上交叉核验，最大绝对差为 $1.78\times10^{-15}$。[本轮 Lean 记录](LEAN_CHECK.txt) · [旧版两套 Python 实验的 Actions 记录](https://github.com/20171806011/EM-FloatFormer/actions/runs/46439571041)

| 证明对象 | Lean 定理 |
|---|---|
| 单步与矩阵差分 | `erase_energy`、`erase_nonexpansive`、`erase_key_increment`、`update_difference` |
| 原有投影、次序与末端读头 | `retain_is_erase`、`pair_iterate`、`strict_erasure`、`strict_witness_noncommutes`、`order_reads_a_bit`、`replay_iff`、`index_cardinality` |
| 定理 A 与有序乘积 | `signed_frame_drift`、`shifted_fourth_le_three`、`quadratic_flux_telescope` |
| 定理 B 的振幅与初始导数 | `normalized_block_iterate`、`hasDerivAt_writeGain`、`hasDerivAt_readGain_zero`、`full_mse_deriv_zero`、`gated_mse_deriv_zero` |
| 越界充分条件、门控改善与精确有理数见证 | `readGain_overshoot`、`gated_write_gain`、`lr_0025_witness` |

式 (1) 和 (4) 的 Beta 概率、式 (2) 的鞅界、式 (3) 的锐利阈值与序列 KL 在 [INEVITABILITY.md](INEVITABILITY.md) 中给出书面证明。此前的带误差熵下界、连续宽度、ReLU 复杂度、样本风险和量化选择也采用书面证明。

**可区分机制的宿主检验。** 同一包上记录零注入和 S3 的门、键、值、读向量。分别替换有序后缀的键和标量门，固定写项与读向量，比较物理对照方向上的末端增益。再单独替换写项和读向量，最后重放完整两条轨迹。该离线干预能区分这个局部递归组件里的擦除、写入失真和读取失配；闭环整机归因还需要让下游隐状态重新前向。纯文本面板应同时记录相同历史的预测分布及语料 NLL。
